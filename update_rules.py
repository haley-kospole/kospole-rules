#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""
사규 자동갱신 — 한국스포츠레저(주) 내부규정

알리오(공공기관 경영정보 공개시스템)에 공시된 내부규정을 확인해서,
개정된 규정이 있으면 원본 한글 파일을 내려받고 '사규검색.html' 을 다시 만든다.

  사용법
    python 사규갱신.py                  설정된 폴더로 실행
    python 사규갱신.py "D:\경로\사규"    폴더를 직접 지정
    python 사규갱신.py --확인만          무엇이 바뀌었는지만 보고 끝냄
    python 사규갱신.py --전체재생성       원본을 모두 다시 받아 처음부터 (느리고 거의 쓸 일 없음)
    python 사규갱신.py --화면만           알리오에 접속하지 않고 화면만 다시 만듦
    python 사규갱신.py --ssl무시          사내 보안장비 때문에 인증서 오류가 날 때만

  필요한 것
    파이썬 3.8 이상.  한글(.hwp/.hwpx) 은 추가 설치 없이 읽는다.
    정관처럼 PDF 로 공시된 것까지 읽으려면:  pip install pdfplumber pypdf

  폴더 구조
    <사규폴더>\
      00. 정관 ~ 07. 기타     원본 한글/PDF (이 프로그램이 새 파일을 여기에 넣는다)
      사규검색.html            결과물
      _자동화\
        manifest.json         규정별 시행일 기록 (개정 감지의 기준)
        변환본\               텍스트 변환 결과 (다시 안 바꾸려고 쌓아둠)
        변환캐시.json          위 변환본의 유효성 판단용
        index.json            검색 색인
        실행이력.txt           실행 결과 로그

  돌려받는 값: 0 정상 / 2 폴더없음 / 3 알리오조회실패 / 4 내려받기실패 / 1 기타오류
"""

# ====== 설정 ==============================================================
BASE_DIR  = r"D:\클로드\99. 사규"   # 사규 폴더. 실행 인자로 덮어쓸 수 있다.
APBA_ID   = "C1410"                  # 알리오 기관코드 (한국스포츠레저(주))
REPORT_NO = "21110"                  # 공시항목코드 (내부규정)
# ==========================================================================

import os, sys, re, json, struct, zlib, zipfile, time, datetime, unicodedata, traceback, subprocess
from xml.etree import ElementTree as ET
import urllib.request, urllib.error, http.cookiejar, ssl
import json as _json


FREE, ENDOFCHAIN, FATSECT, DIFSECT = 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFFFFD, 0xFFFFFFFC
SIG = b'\xd0\xcf\x11\xe0\xa1\xb1\x1a\xe1'


class OleError(Exception):
    pass


class OleFile:
    def __init__(self, data):
        if data[:8] != SIG:
            raise OleError('OLE 서명이 아닙니다')
        self.d = data
        self.ssz = 1 << struct.unpack_from('<H', data, 0x1E)[0]
        self.msz = 1 << struct.unpack_from('<H', data, 0x20)[0]
        nfat = struct.unpack_from('<I', data, 0x2C)[0]
        self.dir0 = struct.unpack_from('<I', data, 0x30)[0]
        self.cutoff = struct.unpack_from('<I', data, 0x38)[0]
        mini0 = struct.unpack_from('<I', data, 0x3C)[0]
        nmini = struct.unpack_from('<I', data, 0x40)[0]
        dif0 = struct.unpack_from('<I', data, 0x44)[0]
        ndif = struct.unpack_from('<I', data, 0x48)[0]

        # DIFAT: 헤더에 109개 + 추가 섹터
        difat = list(struct.unpack_from('<109I', data, 0x4C))
        sid, guard = dif0, 0
        while sid not in (ENDOFCHAIN, FREE) and guard < 1 << 20:
            blk = self._sect(sid)
            per = self.ssz // 4 - 1
            difat += list(struct.unpack_from('<%dI' % per, blk, 0))
            sid = struct.unpack_from('<I', blk, self.ssz - 4)[0]
            guard += 1

        # FAT
        self.fat = []
        for s in difat[:nfat]:
            if s in (FREE, ENDOFCHAIN):
                continue
            self.fat += list(struct.unpack_from('<%dI' % (self.ssz // 4), self._sect(s), 0))

        # MiniFAT
        self.mfat = []
        sid, guard = mini0, 0
        while sid not in (ENDOFCHAIN, FREE) and guard < nmini + 16:
            self.mfat += list(struct.unpack_from('<%dI' % (self.ssz // 4), self._sect(sid), 0))
            sid = self.fat[sid] if sid < len(self.fat) else ENDOFCHAIN
            guard += 1

        self._dir()

    def _sect(self, sid):
        off = (sid + 1) * self.ssz
        b = self.d[off:off + self.ssz]
        if len(b) < self.ssz:
            b += b'\x00' * (self.ssz - len(b))
        return b

    def _chain(self, start, fat):
        out, sid, guard = [], start, 0
        lim = len(fat) + 16
        while sid not in (ENDOFCHAIN, FREE, FATSECT, DIFSECT) and guard < lim:
            out.append(sid)
            sid = fat[sid] if sid < len(fat) else ENDOFCHAIN
            guard += 1
        return out

    def _dir(self):
        raw = b''.join(self._sect(s) for s in self._chain(self.dir0, self.fat))
        self.entries = []
        for i in range(len(raw) // 128):
            e = raw[i * 128:(i + 1) * 128]
            nlen = struct.unpack_from('<H', e, 0x40)[0]
            name = e[:max(0, nlen - 2)].decode('utf-16-le', 'replace') if nlen >= 2 else ''
            self.entries.append({
                'name': name,
                'type': e[0x42],
                'child': struct.unpack_from('<I', e, 0x4C)[0],
                'left': struct.unpack_from('<I', e, 0x44)[0],
                'right': struct.unpack_from('<I', e, 0x48)[0],
                'start': struct.unpack_from('<I', e, 0x74)[0],
                'size': struct.unpack_from('<Q', e, 0x78)[0],
            })
        # 루트의 미니스트림 컨테이너
        root = self.entries[0]
        self.mini_start, self.mini_size = root['start'], root['size']
        self.paths = {}
        self._walk(root['child'], '')

    def _walk(self, idx, prefix, depth=0):
        if idx == FREE or idx >= len(self.entries) or depth > 64:
            return
        e = self.entries[idx]
        self._walk(e['left'], prefix, depth + 1)
        path = (prefix + '/' + e['name']) if prefix else e['name']
        if e['type'] == 2:
            self.paths[path] = e
        elif e['type'] == 1:
            self.paths[path] = e
            self._walk(e['child'], path, depth + 1)
        self._walk(e['right'], prefix, depth + 1)

    def exists(self, path):
        return path in self.paths

    def listdir(self):
        return sorted(p for p, e in self.paths.items() if e['type'] == 2)

    def read(self, path):
        e = self.paths.get(path)
        if e is None or e['type'] != 2:
            raise OleError('스트림 없음: %s' % path)
        size = e['size']
        if size < self.cutoff:
            cont = b''.join(self._sect(s) for s in self._chain(self.mini_start, self.fat))
            out = b''.join(cont[s * self.msz:(s + 1) * self.msz]
                           for s in self._chain(e['start'], self.mfat))
        else:
            out = b''.join(self._sect(s) for s in self._chain(e['start'], self.fat))
        return out[:size]


# ==========================================================================
# 문서 → 텍스트
# ==========================================================================

# ---- .hwp (바이너리) ----
_T_PARA_TEXT, _T_CTRL_HEADER, _T_LIST_HEADER, _T_TABLE = 67, 71, 72, 76
_T_MEMO_LIST = 93          # 메모(주석) 블록의 시작 — 본문이 아니다
_INLINE = {4, 5, 6, 7, 8, 9, 19, 20}
_EXTENDED = {1, 2, 3, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23}


def _records(buf):
    i, n = 0, len(buf)
    while i + 4 <= n:
        (h,) = struct.unpack_from('<I', buf, i); i += 4
        tag, lvl, size = h & 0x3FF, (h >> 10) & 0x3FF, (h >> 20) & 0xFFF
        if size == 0xFFF:
            (size,) = struct.unpack_from('<I', buf, i); i += 4
        yield tag, lvl, buf[i:i + size]
        i += size


def _para_text(data):
    units = bytearray()
    def put(s): units.extend(s.encode('utf-16-le'))
    i, n = 0, len(data) // 2
    while i < n:
        (c,) = struct.unpack_from('<H', data, i * 2)
        if c in _INLINE or c in _EXTENDED:
            if c == 9: put('\t')
            i += 8; continue
        if c in (10, 13): put('\n'); i += 1; continue
        if c == 24: put('-'); i += 1; continue
        if c in (30, 31): put(' '); i += 1; continue
        if c < 32: i += 1; continue
        units.extend(data[i * 2:i * 2 + 2]); i += 1
    return bytes(units).decode('utf-16-le', 'replace')


def _tbl_html(cells):
    """(row, col, rowspan, colspan, 텍스트) 목록을 병합이 살아있는 표로."""
    rows = {}
    for r, c, rs, cs, txt in cells:
        txt = re.sub(r'\s+', ' ', txt).strip()
        rows.setdefault(r, []).append((c, max(1, rs or 1), max(1, cs or 1), txt))
    if not rows or not any(t for v in rows.values() for *_x, t in v):
        return ''

    # 기구표·조직도처럼 '칸을 합쳐 그린 그림'은 표가 아니다.
    # 격자로 내보내면 빈 칸만 수백 개짜리 모눈종이가 되므로 글자만 추려 적는다.
    ncell = sum(len(v) for v in rows.values())
    nfill = sum(1 for v in rows.values() for *_x, t in v if t)
    ncol = max(len(v) for v in rows.values())
    if ncell and nfill / ncell < 0.12 and (ncol > 20 or ncell > 300):
        words, seen = [], set()
        for r in sorted(rows):
            for _c, _rs, _cs, txt in sorted(rows[r]):
                if txt and txt not in seen:
                    seen.add(txt)
                    words.append(txt)
        if not words:
            return ''
        return '[표를 그림으로 그린 부분입니다. 원본 한글 파일에서 확인하세요.]\n' + ' · '.join(words)

    out = ['<table>']
    for r in sorted(rows):
        line = ['<tr>']
        for c, rs, cs, txt in sorted(rows[r]):
            a = ''
            if rs > 1: a += ' rowspan=%d' % min(rs, 999)
            if cs > 1: a += ' colspan=%d' % min(cs, 999)
            line.append('<td%s>%s</td>' % (a, txt))
        line.append('</tr>')
        out.append(''.join(line))
    out.append('</table>')
    return '\n'.join(out)


class _Tbl:
    def __init__(self, level):
        self.level, self.cells = level, []
    def render(self):
        return _tbl_html([(r, c, rs, cs, ' '.join(x.strip() for x in parts if x.strip()))
                          for r, c, rs, cs, parts in self.cells])


def _open_ole(path):
    data = open(path, 'rb').read()
    try:
        import olefile                                   # 있으면 쓰고
        o = olefile.OleFileIO(path)
        names = ['/'.join(e) for e in o.listdir()]
        return (lambda p: o.openstream(p).read()), names, o.close
    except ImportError:
        o = OleFile(data)                                # 없으면 내장 구현
        return o.read, o.listdir(), (lambda: None)


def hwp_to_text(path):
    read, names, close = _open_ole(path)
    try:
        hdr = read('FileHeader')
        compressed = bool(hdr[36] & 0x01)
        secs = sorted((n for n in names if n.startswith('BodyText/Section')),
                      key=lambda s: int(re.search(r'(\d+)$', s).group(1)))
        if not secs:
            secs = sorted((n for n in names if re.search(r'Section\d+$', n)),
                          key=lambda s: int(re.search(r'(\d+)$', s).group(1)))
        out = []
        for s in secs:
            raw = read(s)
            data = zlib.decompress(raw, -15) if compressed else raw
            stack, cur_cell, memo_lv = [], None, None
            for tag, level, body in _records(data):
                if tag == _T_MEMO_LIST:
                    memo_lv = level          # 여기부터 메모 본문이 따라온다
                    continue
                if memo_lv is not None:
                    if level >= memo_lv:
                        continue             # 메모에 딸린 문단은 버린다
                    memo_lv = None
                while stack and level <= stack[-1].level:
                    out.append(stack.pop().render())
                    cur_cell = stack[-1].cells[-1][4] if stack and stack[-1].cells else None
                if tag == _T_CTRL_HEADER and len(body) >= 4:
                    if body[:4][::-1].decode('ascii', 'replace') == 'tbl ':
                        stack.append(_Tbl(level)); cur_cell = None
                    continue
                if tag == _T_LIST_HEADER and stack and level == stack[-1].level + 1 and len(body) >= 16:
                    col, row, cs, rs = struct.unpack_from('<HHHH', body, 8)
                    parts = []
                    stack[-1].cells.append((row, col, rs, cs, parts))
                    cur_cell = parts
                    continue
                if tag == _T_PARA_TEXT:
                    t = _para_text(body)
                    if stack and cur_cell is not None:
                        cur_cell.append(t)
                    elif not stack:
                        out.append(t)
            while stack:
                out.append(stack.pop().render())
    finally:
        close()
    txt = '\n'.join(out).replace('\r', '')
    return re.sub(r'\n{3,}', '\n\n', re.sub(r'[ \t]+\n', '\n', txt)).strip()


# ---- .hwpx / .hwtx (압축 XML) ----
def _tg(el): return el.tag.rsplit('}', 1)[-1]


class _Hx:
    def __init__(self):
        self.dele, self.notes = 0, []
        self.gone = set()        # 변경 추적에서 '삭제'로 표시된 변경 번호
    def emit(self, parts, s):
        if s and not self.dele:
            parts.append(s)
    def walk(self, el, parts):
        for ch in el:
            n = _tg(ch)
            if n == 'deleteBegin':
                self.dele += 1
            elif n == 'deleteEnd':
                self.dele = max(0, self.dele - 1)
            elif n == 'insertBegin' and ch.get('TcId') in self.gone:
                self.dele += 1           # 넣었다가 다시 지운 글. 화면에는 안 보인다
            elif n == 'insertEnd' and ch.get('TcId') in self.gone:
                self.dele = max(0, self.dele - 1)
            elif n == 'ctrl':
                self.ctrl(ch)
            elif n == 'tbl':
                t = self.table(ch)
                if t and not self.dele:
                    parts.append('\n' + t + '\n')
            elif n == 't':
                self.emit(parts, ch.text); self.walk(ch, parts)
            elif n == 'tab':
                self.emit(parts, '\t')
            elif n in ('linesegarray', 'secPr'):
                pass
            else:
                self.walk(ch, parts)
            if ch.tail and _tg(el) == 't':
                self.emit(parts, ch.tail)
    def para(self, p):
        parts = []; self.walk(p, parts); return ''.join(parts)
    def ctrl(self, c):
        for sl in c.iter():
            if _tg(sl) == 'subList':
                keep, self.dele = self.dele, 0
                txt = '\n'.join(x for x in (self.para(p) for p in sl.iter() if _tg(p) == 'p') if x.strip())
                self.dele = keep
                if txt.strip():
                    self.notes.append(txt.strip())
    def table(self, tbl):
        cells, nextr = [], 0
        for tr in tbl:
            if _tg(tr) != 'tr':
                continue
            for tc in tr:
                if _tg(tc) != 'tc':
                    continue
                addr = tc.find('./{*}cellAddr')
                span = tc.find('./{*}cellSpan')
                r = int(addr.get('rowAddr')) if addr is not None else nextr
                c = int(addr.get('colAddr')) if addr is not None else 0
                rs = int(span.get('rowSpan')) if span is not None and span.get('rowSpan') else 1
                cs = int(span.get('colSpan')) if span is not None and span.get('colSpan') else 1
                txt = ' '.join(x for x in (self.para(p) for p in tc.iter() if _tg(p) == 'p') if x.strip())
                cells.append((r, c, rs, cs, txt))
            nextr += 1
        return _tbl_html(cells)


def hwpx_to_text(path):
    ex, buf = _Hx(), []
    with zipfile.ZipFile(path) as z:
        names = [n for n in z.namelist() if re.search(r'Contents/section\d+\.xml$', n)]
        names.sort(key=lambda n: int(re.search(r'section(\d+)', n).group(1)))
        if 'Contents/header.xml' in z.namelist():
            ex.gone = {e.get('id') for e in ET.fromstring(z.read('Contents/header.xml')).iter()
                       if _tg(e) == 'trackChange' and e.get('type') == 'Delete'}
        for n in names:
            root = ET.fromstring(z.read(n))
            ex.dele = 0
            for p in root:
                if _tg(p) == 'p':
                    buf.append(ex.para(p))
    txt = re.sub(r'\n{3,}', '\n\n', re.sub(r'[ \t]+\n', '\n', '\n'.join(buf))).strip()
    # 메모·각주는 규정 본문이 아니므로 변환본에 남기지 않는다. 흔적도 남기지 않는다.
    return txt


# ---- .pdf ----
PDF_VER = 3          # 추출기를 크게 고치면 올린다. PDF 뿐인 규정은 원본을 다시 받아 새로 읽는다.

_MARK = re.compile(r'^\s*(?:[\u3141\u25a1\u25a0\u3147\u25cb\u25cf\u25e6\u25aa\u00b7\u2022\u2024\u2027\u22c5\u203b*※<\[(（〈【-]'
                   r'|[\u2460-\u2473\u2160-\u216b\ue000-\uf8ff\U000f0000-\U0010ffff]'
                   r'|제\s*\d+\s*조(?:\s*의\s*\d+)?\s*(?:[(（][^)）]*[)）](?!\s*(?:에|의|를|을|와|과|및|부터|까지|내지|또는))|삭\s*제)'
                   r'|제\s*\d+\s*[장절관](?:\s|$)|\d{1,2}\s*[.)]|[가-힣]\s*[.)]\s|부\s*칙)')


def _pdf_words(ln, size):
    """한 줄의 글자를 이어 낱말로. 자간을 좁힌 글은 빈칸도 좁아서 고정된 폭으로는 못 가린다.
    그 줄 글자들의 보통 간격보다 눈에 띄게 벌어진 곳을 빈칸으로 본다."""
    gaps = sorted(b['x0'] - a['x1'] for a, b in zip(ln, ln[1:]) if a['text'].strip() and b['text'].strip())
    mid = min(gaps[len(gaps) // 2], 0) if gaps else 0
    if len(gaps) < 4:
        mid = max(mid, -.1 * size)
    out, last = [], None
    for c in ln:
        if last is not None and c['x0'] - last['x1'] > mid + .18 * size:
            out.append(' ')
        out.append(c['text']); last = c
    txt = ' '.join(''.join(out).split())
    txt = re.sub('gfedcb?', '□', txt)          # 한글 양식의 선택 상자
    # 가운뎃점이 PDF 로 넘어오며 엉뚱한 글자(ž, ᆞ, ･)로 바뀐 것
    return re.sub('(?<=[가-힣])[\u017e\u119e\uff65](?=[가-힣])', '·', txt)


def _pdf_lines(chars):
    """글자 목록을 줄로 묶는다. [(글, 왼쪽, 오른쪽, 위, 글자크기, 빈칸으로 끝났나)]"""
    from pdfplumber.utils import cluster_objects
    out = []
    cs = [c for c in chars if c['text']]
    if not cs:
        return out
    for ln in cluster_objects(cs, lambda c: (c['top'] + c['bottom']) / 2, 3):
        ln = sorted(ln, key=lambda c: c['x0'])
        ink = [c for c in ln if c['text'].strip()]
        if not ink:
            continue
        size = sorted(c['size'] for c in ink)[len(ink) // 2]
        txt = _pdf_words(ln, size)
        out.append((txt, ink[0]['x0'], ink[-1]['x1'], min(c['top'] for c in ink), size,
                    ln[-1] is not ink[-1]))
    out.sort(key=lambda t: t[3])
    return out


_VOC = {}            # 지금 읽는 문서의 낱말
_KNOWN = {'w': set(), 'p': set()}   # 온전한 한글 변환본에서 배운 낱말과 이웃한 두 낱말


def _pdf_learn(texts):
    for t in texts:
        for ln in re.sub(r'<[^>]+>', '\n', t).split('\n'):
            ws = ln.split()
            _KNOWN['w'].update(ws)
            _KNOWN['p'].update(zip(ws, ws[1:]))


_JOSA = re.compile(r'^(?:은|는|을|를|의|에|에게|에서|에는|에도|와|과|로|으로|로서|로써|으로서|으로써|도|만|까지|부터|한다|하여|하는|하고|된다|되는|하거나|한)(?![가-힣])')


def _pdf_glue(a, b, spaced):
    """줄 끝에서 끊긴 a 와 b 사이에 빈칸이 있었는가.
    빈칸 글자가 찍혀 있으면 그것을 믿고, 없으면 문서의 다른 곳에 나온 낱말로 가린다."""
    if spaced or not a or not b:
        return ' '
    x, y = a.split()[-1], b.split()[0]
    if re.fullmatch(r'[\d.,%]+', x) and re.fullmatch(r'[\d.,%]+', y) and y[0].isdigit():
        return ' '                            # 숫자 두 줄은 서로 다른 값이다. 붙이면 없는 숫자가 된다
    if (x, y) in _KNOWN['p'] and (x + y) not in _KNOWN['w']:
        return ' '
    if (x + y) in _KNOWN['w'] and (x, y) not in _KNOWN['p']:
        return ''
    if _VOC.get(x + y) or _JOSA.match(y) or re.match(r'다[.),]', y):
        g = ''
    elif x[-1] in ',.:;)' or y[0] in '(\u2018\u201c\u300c' or x.isdigit() is False and y[0].isdigit() and not x[0].isdigit():
        g = ' '
    else:
        g = ' ' if _VOC.get(y) and (len(y) > 1 or _VOC.get(x)) else ''
    return g


def _pdf_full(l, right, left):
    """오른쪽 끝까지 찬 줄인가. 가운데·오른쪽 맞춤으로 끝에 닿은 줄은 아니다."""
    return l[2] >= right - 1.6 * l[4] and l[1] - left <= max(24, .25 * (right - left))


_HEADLINE = re.compile(r'^\s*[\[(（<〈]\s*(?:별표|별지|서식)[^\])）>〉]*[\])）>〉]')
_TAILJOSA = re.compile(r'^(?:에|의|를|을|와|과|로|으로|및|는|은|또는|부터|까지|에서|에는|에도|에게|로서|으로서)(?:\s|,|$)|.*다\.\s*$')


def _pdf_newpara(txt):
    """이 줄이 새 문단의 첫 줄인가. 문장 가운데서 넘어온 '[별지 제1호 서식]에 따라' 는 아니다."""
    m = _HEADLINE.match(txt)
    if m:
        return not _TAILJOSA.match(txt[m.end():].strip())
    return bool(_MARK.match(txt))


def _pdf_titled(txt):
    """'[별지 제15호서식] 표창장' 처럼 제목까지 다 나온 줄. 뒤에 본문을 이어 붙이지 않는다."""
    m = _HEADLINE.match(txt)
    return bool(m and txt[m.end():].strip())


def _pdf_join(lines, right):
    """오른쪽 끝까지 찬 줄은 다음 줄과 한 문단이다. 낱말 가운데서 끊겼는지는
    줄 끝에 빈칸 글자가 찍혀 있는지로 안다."""
    out = []
    prev = None
    left = min([l[1] for l in lines] or [0])
    for ln in lines:
        txt = ln[0]
        if prev and _pdf_full(prev, right, left) and not _pdf_newpara(txt) and not _pdf_titled(prev[0]):
            out[-1] += _pdf_glue(out[-1], txt, prev[5]) + txt
        else:
            out.append(txt)
        prev = ln
    return out


def _pdf_rules(pg):
    """표의 선. 점선은 0.5pt 짜리 조각 수백 개로 그려져 있어 이어 붙여야 선이 된다."""
    got = {'h': [], 'v': []}
    # 글자 뒤에 깔린 흰 바탕과 형광펜은 표의 선이 아니다. 회색 상자를 나란히 놓아 만든 표는 살린다
    pg_w = pg.width

    def back(o):
        w, h = o['x1'] - o['x0'], o['bottom'] - o['top']
        if o['object_type'] != 'rect' or o.get('stroke'):
            return False
        if o['x0'] < -5 or o['x1'] > float(pg_w) + 5:
            return True                       # 그라데이션 제목 상자. 종이 밖까지 띠로 칠한다
        if min(w, h) <= 3:
            return False
        c = o.get('non_stroking_color')
        c = tuple(c) if isinstance(c, (list, tuple)) else (c,)
        c = [x for x in c if isinstance(x, (int, float))]
        white = bool(c) and (max(c) < .01 if len(c) == 4 else min(c) > .99)
        return white or h < 16
    pg = pg.filter(lambda o: not back(o))
    for e in pg.edges:
        o = e.get('orientation')
        if o not in got:
            continue
        got[o].append((e['top'], e['x0'], e['x1']) if o == 'h' else (e['x0'], e['top'], e['bottom']))
    out = {'h': [], 'v': []}
    for o, segs in got.items():
        segs.sort()
        groups = []
        for s in segs:
            if groups and s[0] - groups[-1][-1][0] <= 0.6:
                groups[-1].append(s)
            else:
                groups.append([s])
        for g in groups:
            pos = sum(s[0] for s in g) / len(g)
            cur = None
            for _, a, b in sorted(g, key=lambda s: s[1]):
                if cur and a - cur[1] <= 3:
                    cur[1] = max(cur[1], b)
                else:
                    if cur and cur[1] - cur[0] >= 6:
                        out[o].append((pos, cur[0], cur[1]))
                    cur = [a, b]
            if cur and cur[1] - cur[0] >= 6:
                out[o].append((pos, cur[0], cur[1]))
    # 관공서 서식은 왼쪽·오른쪽 테두리를 긋지 않는다. 폭이 같은 가로선 두 개 사이에
    # 거기 닿는 세로선이 있으면 옆이 트인 표의 행이므로 양옆을 막아 준다.
    side = []
    hs = sorted(out['h'])
    for i, (p, a, b) in enumerate(hs):
        if b - a < .3 * float(pg.width):
            continue
        q = next((x[0] for x in hs[i + 1:] if abs(x[1] - a) < 3 and abs(x[2] - b) < 3 and x[0] - p > 6), None)
        if q and any(p + 3 < z < q - 3 and l < a + 3 and r > b - 3 for z, l, r in hs):
            continue                          # 사이에 더 넓은 선이 있으면 서로 다른 표의 선이다
        if q and any(a + 12 < x < b - 12 and (abs(t - p) < 3 or abs(z - q) < 3 or (t < p + 3 and z > q - 3))
                     and min(z, q) - max(t, p) > 5 for x, t, z in out['v']):
            side += [(a, p, q), (b, p, q)]
    out['v'] += side
    H = [{'object_type': 'line', 'orientation': 'h', 'x0': a, 'x1': b, 'top': p, 'bottom': p,
          'width': b - a, 'height': 0} for p, a, b in out['h']]
    V = [{'object_type': 'line', 'orientation': 'v', 'x0': p, 'x1': p, 'top': a, 'bottom': b,
          'width': 0, 'height': b - a} for p, a, b in out['v']]
    return H, V


def _pdf_edges(vals, tol=2.5):
    out = []
    for v in sorted(vals):
        if not out or v - out[-1][-1] > tol:
            out.append([v])
        else:
            out[-1].append(v)
    return [sum(g) / len(g) for g in out]


def _pdf_near(es, v):
    return min(range(len(es)), key=lambda i: abs(es[i] - v))


_BUL = re.compile(r'\s*[◦○●•ㅇ□■▪·∙※＊*-]\s*\S')
_ENUM = re.compile(r'\s*(?:[가나다라마바사아자차카타파하]\.|\d{1,2}[.)]|[①-⑳])\s*\S')


def _pdf_grid(boxes, chars):
    """선으로 둘러싸인 칸들을 병합이 살아있는 표로. 글자는 가운데 점이 든 칸에 넣는다."""
    xs = _pdf_edges([b[0] for b in boxes] + [b[2] for b in boxes])
    ys = _pdf_edges([b[1] for b in boxes] + [b[3] for b in boxes])
    cells, occ = [], set()
    for b in boxes:
        c0, c1, r0, r1 = _pdf_near(xs, b[0]), _pdf_near(xs, b[2]), _pdf_near(ys, b[1]), _pdf_near(ys, b[3])
        if c1 <= c0 or r1 <= r0:
            continue
        spot = {(r, c) for r in range(r0, r1) for c in range(c0, c1)}
        if spot & occ:
            continue
        occ |= spot
        cells.append([r0, c0, r1, c1, b, []])
    used = set()
    for i, ch in enumerate(chars):
        x, y = (ch['x0'] + ch['x1']) / 2, (ch['top'] + ch['bottom']) / 2
        for ce in cells:
            b = ce[4]
            if b[0] - .5 <= x <= b[2] + .5 and b[1] - .5 <= y <= b[3] + .5:
                ce[5].append(ch); used.add(i)
                break
    for ce in cells:
        ce[5] = _pdf_lines(ce[5])
    if len(cells) == 1:                       # 글상자. 표가 아니라 문단이다
        return [(l, cells[0][4][2] - 4) for l in cells[0][5]], used

    # 가로줄을 안 그은 행: 옆 칸끼리 글줄 높이가 똑같이 맞으면 줄마다 한 행으로 본다
    cut, edge = {}, {}
    for r in range(len(ys) - 1):
        band = [ce for ce in cells if ce[0] == r and ce[2] == r + 1 and ce[5]]
        multi = [ce for ce in band if len(ce[5]) >= 2]
        if len(multi) < 2:
            continue
        tops = [[l[3] + l[4] / 2 for l in ce[5]] for ce in multi]
        base = max(tops, key=len)
        ok = all(all(min(abs(t - u) for u in base) < 4 for t in tp) for tp in tops)
        full = sum(1 for ce in multi for l in ce[5][:-1] if l[2] >= ce[4][2] - 1.6 * l[4]
                   and not re.fullmatch(r'[\d\s.,%~-]+', l[0]))
        # 첫 줄에만 말머리가 있으면 그 칸은 한 문장이 여러 줄로 넘어간 것이다
        if any(_BUL.match(ce[5][0][0]) and not any(_BUL.match(l[0]) for l in ce[5][1:]) for ce in multi):
            ok = False
        tot = sum(len(ce[5]) - 1 for ce in multi)
        shared = sum(1 for u in base if sum(any(abs(u - t) < 4 for t in tp) for tp in tops) >= 2)
        short = all(len(l[0]) == 1 for ce in multi for l in ce[5])
        if ok and not short and full <= tot * .4 and shared >= len(base) * .7:
            cut[r] = base
            continue
        # 왼쪽 칸이 '가. 나. 다.' 목록이고 옆 칸들이 그 개수만큼 한 줄씩 있으면 항목마다 한 행이다
        # (징계양정기준처럼 항목 글이 두세 줄이라 높이가 서로 안 맞는 표)
        key = min(multi, key=lambda ce: ce[1])
        st = [i for i, l in enumerate(key[5]) if _ENUM.match(l[0])]
        oth = [ce for ce in multi if ce is not key]
        if len(st) >= 2 and st[0] == 0 and all(len(ce[5]) == len(st) for ce in oth) \
                and not any(_ENUM.match(l[0]) for ce in oth for l in ce[5]):
            ed = [key[5][i][3] - 3 for i in st]
            at = lambda l: sum(l[3] + l[4] / 2 >= e for e in ed) - 1
            if all([at(l) for l in ce[5]] == list(range(len(st))) for ce in oth):
                cut[r], edge[r] = [e + 3 for e in ed], ed
    rowat, n = {}, 0
    for r in range(len(ys) - 1):
        rowat[r] = n
        n += len(cut.get(r, [0]))
    rowat[len(ys) - 1] = n

    def cell_text(ls, b):
        if len(ls) > 1 and all(len(l[0].replace(' ', '')) <= 1 for l in ls):
            return ''.join(l[0].strip() for l in ls)          # 세로로 쓴 머리글자
        return ' '.join(_pdf_join(ls, b[2] - 3))

    fin, done = [], set()
    for r0, c0, r1, c1, b, ls in cells:
        if r1 == r0 + 1 and r0 in cut and len(ls) != 0 and any(
                True for _ in ls):
            base = cut[r0]
            if r0 not in edge and len(ls) == 1 and all(abs(ls[0][3] + ls[0][4] / 2 - u) >= 4 for u in base[:1] + base[-1:]):
                fin.append((rowat[r0], c0, len(base), c1 - c0, ls[0][0]))
                done |= {(r, c) for r in range(rowat[r0], rowat[r1]) for c in range(c0, c1)}
                continue
            for k, u in enumerate(base):
                if r0 in edge:
                    t = cell_text([l for l in ls if max(0, sum(l[3] + l[4] / 2 >= e for e in edge[r0]) - 1) == k], b)
                    fin.append((rowat[r0] + k, c0, 1, c1 - c0, t))
                    continue
                t = ' '.join(l[0] for l in ls if min(range(len(base)), key=lambda q: abs(base[q] - l[3] - l[4] / 2)) == k)
                fin.append((rowat[r0] + k, c0, 1, c1 - c0, t))
        else:
            fin.append((rowat[r0], c0, rowat[r1] - rowat[r0], c1 - c0, cell_text(ls, b)))
        done |= {(r, c) for r in range(rowat[r0], rowat[r1]) for c in range(c0, c1)}
    for r in range(n):
        for c in range(len(xs) - 1):
            if (r, c) not in done:
                fin.append((r, c, 1, 1, ''))
    return _tbl_html(fin), used


def _pdf_groups(cells):
    """맞닿은 칸끼리 한 표로 묶는다. 높이가 같은 글상자가 나란히 있으면 그것도 한 행이다."""
    cs = [list(c) for c in cells if c[2] - c[0] > 4 and c[3] - c[1] > 4]
    par = list(range(len(cs)))

    def root(i):
        while par[i] != i:
            par[i] = par[par[i]]
            i = par[i]
        return i
    for i, a in enumerate(cs):
        for j in range(i):
            b = cs[j]
            ox = min(a[2], b[2]) - max(a[0], b[0])
            oy = min(a[3], b[3]) - max(a[1], b[1])
            if min(ox, oy) > 3 and ox > .9 * min(a[2] - a[0], b[2] - b[0]) and oy > .9 * min(a[3] - a[1], b[3] - b[1]):
                continue                      # 칸 안에 든 칸 — 안쪽 표는 따로 묶는다
            if ox > -2 and oy > -2 and (ox > 2 or oy > 2):
                par[root(i)] = root(j)
    gr = {}
    for i, c in enumerate(cs):
        gr.setdefault(root(i), []).append(c)
    gs = sorted(gr.values(), key=lambda g: (min(c[1] for c in g), min(c[0] for c in g)))
    out = []
    for g in gs:
        if out and len(g) == 1:
            p, q = out[-1][-1], g[0]
            if (len(out[-1]) == 1 or p[1] == out[-1][0][1]) and abs(p[1] - q[1]) < 3 \
                    and abs(p[3] - q[3]) < 3 and 0 <= q[0] - p[2] <= 12:
                q[0], q[1], q[3] = p[2], p[1], p[3]
                out[-1].append(q)
                continue
        out.append(g)
    area = lambda g: (max(c[2] for c in g) - min(c[0] for c in g)) * (max(c[3] for c in g) - min(c[1] for c in g))
    return sorted(out, key=area)              # 안쪽 표가 제 글자를 먼저 가져간다


def _pdf_foot(pg, body):
    """쪽 아래 짧은 줄 밑의 작은 글씨는 각주다. 본문 문장이 다음 쪽으로 이어질 때
    그 사이에 끼어들지 않게 따로 뺀다."""
    if len(body) < 4:
        return body, []
    size = sorted(l[4] for l in body)[len(body) // 2]
    for o in pg.lines + pg.rects:
        if o['bottom'] - o['top'] < 2 and 90 < o['x1'] - o['x0'] < 220 and o['top'] > pg.height * .5:
            low = [l for l in body if l[3] > o['top'] - 2]
            if low and all(l[4] < size - 1 for l in low):
                return [l for l in body if l not in low], \
                    _pdf_join(low, max(l[2] for l in low))
    return body, []


def _pdfplumber_text(path):
    """PDF 의 표를 선 그대로 읽는다. 칸 합치기까지 살아난다.
    글자는 칸 아니면 본문 어느 한쪽에 반드시 들어가므로 빠지는 글자가 없다."""
    import pdfplumber
    out, prev, notes = [], None, []   # prev: 앞 본문 줄 (쪽을 넘어 이어질 수 있다), notes: 각주
    with pdfplumber.open(path) as pdf:
        _VOC.clear()
        for pg in pdf.pages:
            # 줄의 처음과 끝 낱말은 잘린 조각일 수 있어 세지 않는다
            for l in (pg.extract_text() or '').split('\n'):
                for w in l.split()[1:-1]:
                    _VOC[w] = _VOC.get(w, 0) + 1
        for pg in pdf.pages:
            pg = pg.dedupe_chars(tolerance=0.5)
            chars = pg.chars
            items, used = [], set()
            H, V = _pdf_rules(pg)
            boxes_all = pg.debug_tablefinder({
                'vertical_strategy': 'explicit', 'horizontal_strategy': 'explicit',
                'explicit_vertical_lines': V, 'explicit_horizontal_lines': H,
                'snap_tolerance': 2.5}).cells if len(H) > 1 and len(V) > 1 else []
            for boxes in _pdf_groups(boxes_all):
                rest = [(i, c) for i, c in enumerate(chars) if i not in used]
                html, u = _pdf_grid(boxes, [c for _, c in rest])
                if not u:
                    continue
                used |= {rest[k][0] for k in u}
                if isinstance(html, list):    # 글상자는 표가 아니라 문단이다
                    items += [(l[3], 'L', l, r) for l, r in html]
                elif html.strip():
                    items.append((min(b[1] for b in boxes), 'T', html, 0))
            body = _pdf_lines([c for i, c in enumerate(chars) if i not in used])
            body = [l for l in body if not _PAGENO.match(l[0])]
            body, foot = _pdf_foot(pg, body)
            right = sorted(l[2] for l in body)[int(len(body) * .9)] if body else 0
            left = min([l[1] for l in body] or [0])
            items += [(l[3], 'L', l, right) for l in body if not _PAGENO.match(l[0])]
            for _, k, v, rt in sorted(items, key=lambda z: z[0]):
                if k == 'T':
                    out += notes + [v]; prev = None; notes = []
                    continue
                if prev and _pdf_full(prev[0], prev[1], prev[2]) and not _pdf_newpara(v[0]) \
                        and not _pdf_titled(prev[0][0]):
                    out[-1] += _pdf_glue(out[-1], v[0], prev[0][5]) + v[0]
                else:
                    out += notes + [v[0]]; notes = []
                prev = (v, rt, left if rt == right else v[1])
            notes += foot
    return re.sub(r'\n{3,}', '\n\n', '\n'.join(out + notes)).strip()


def pdf_to_text(path):
    # pdfplumber 가 글자 좌표를 보고 띄어쓰기와 표를 함께 살린다. 이것이 본줄기다.
    # 아래 예비 수단들은 글자가 다 붙어 나오고 표가 사라지므로, 쓰이면 반드시 알린다.
    try:
        return _pdfplumber_text(path)
    except ImportError:
        print('  [경고] pdfplumber 가 없습니다. pip install pdfplumber — 변환 품질이 크게 떨어집니다')
    except Exception as e:
        print('  [경고] pdfplumber 변환 실패(%s: %s) — 예비 수단으로 넘어갑니다: %s'
              % (type(e).__name__, str(e)[:80], os.path.basename(path)))
    try:
        from pypdf import PdfReader               # 예비: 띄어쓰기·표가 깨진다
        return '\n'.join((p.extract_text() or '') for p in PdfReader(path).pages).strip()
    except ImportError:
        pass
    try:
        r = subprocess.run(['pdftotext', '-layout', path, '-'],
                           capture_output=True, timeout=120)
        if r.returncode == 0:
            return r.stdout.decode('utf-8', 'replace').strip()
    except Exception:
        pass
    raise RuntimeError('PDF를 읽으려면 pdfplumber 가 필요합니다 — pip install pdfplumber')


# ==========================================================================
# 조문 단위 색인
# ==========================================================================
RE_ART   = re.compile(r'^\s*제\s*(\d+)\s*조(?:\s*의\s*(\d+))?\s*(?:[(（]\s*([^)）\n]*?)\s*[)）])?')
RE_CHAP  = re.compile(r'^\s*제\s*(\d+)\s*장\s+(.*)$')
RE_ADD   = re.compile(r'^\s*부\s*칙\s*$')
RE_ATT   = re.compile(r'^\s*[\[(（<〈]\s*(별표|별지|서식)\s*([^\])）>〉]*)[\])）>〉]\s*(.*)$')
RE_DATE  = re.compile(r'\(?(\d{4})년\s*도?\s*(\d{1,2})월\s*(\d{1,2})일\s*(제정|개정|전문개정)\)')


def meta_from_name(fn):
    base = os.path.splitext(fn)[0]
    m = RE_DATE.search(base)
    if m:
        y, mo, d, kind = m.groups()
        date = f"{y}-{int(mo):02d}-{int(d):02d}"
    else:
        date, kind = '', ''
    name = RE_DATE.sub('', base).replace('_PDF본', '').replace('_한국스포츠레저(주)', '').strip(' ()')
    name = re.sub(r'\s{2,}', ' ', name)
    return name, date, kind


# 한글 전용 글꼴의 사용자 정의 영역(PUA) 글자. 유니코드에 짝이 없어 화면에서 네모로 뜬다.
# 기본 평면(U+E000~U+F8FF)뿐 아니라 15·16 보조 평면(U+F0000~)에도 들어 있다.
# 보조 평면까지 봐야 한다는 것은 공개 프로젝트
# Public-Regulation-MCP-Builder(koul777, MIT)의 mojibake 처리에서 확인했다.
# 쓰임이 분명한 것만 제 글자로 바꾸고 나머지는 버린다.
_PUA_MAP = {
    '\uf000': '\u00b7',          # 말머리
    '\uf09e': '\u00b7',          # 가운뎃점
    '\U000f02ef': '\u00b7',      # 말머리 (예산집행지침 계열)
    '\U000f02fa': '\u00b7',
    '\U000f02fb': '\u00b7',
    '\U000f02fc': '\u00b7',
    '\U000f03da': '\u25a1',      # 체크 칸 □
    '\U000f02b1': '\u2460',      # ①
    '\U000f02b2': '\u2461',      # ②
    '\U000f02b3': '\u2462',      # ③
}
_PUA_ANY = re.compile('[\ue000-\uf8ff\ufffd\U000f0000-\U000ffffd\U00100000-\U0010fffd]')

# 가운뎃점 자리에 쓰인 다른 점들. 보기에도 어색하지만 검색이 더 문제다.
# '행정·민사'로 찾으면 '행정⋅민사'가 안 걸린다. 한 글자로 모은다.
_DOTS = re.compile('[\u2024\u2027\u22c5\u30fb]')


# 줄 끝에 남은 공백. 끊긴 낱말을 이어 붙일 때 가운데에 끼어들어
# '집행      과목의' 처럼 벌어져 보인다.
# 글자 사이의 연속 공백은 손대지 않는다. 별지 서식의 빈칸(제    호, 직    위)과
# 연혁의 칸 맞춤이라서, 지우면 서식이 깨진다.
_TAIL_SP = re.compile(r'[ \t\u00a0\u3000]+$', re.M)


def fix_glyphs(t):
    for a, b in _PUA_MAP.items():
        t = t.replace(a, b)
    t = _PUA_ANY.sub('', t)
    t = _DOTS.sub('\u00b7', t)
    t = _TAIL_SP.sub('', t)          # 줄 끝 공백
    # 쪽바닥의 쪽수(- 12 -)는 신구대조표에서 '바뀐 조문'으로 잡히고 문장도 끊는다.
    return '\n'.join(l for l in t.split('\n') if not _PAGENO.match(l.strip()))


_HEAD_ROW = re.compile(
    r'^(<table>\n)?<tr><td[^>]*>\s*([\[(\uff08<\u3008]\s*(?:별표|별지|서식)[^<\n]{0,70})</td>((?:<td[^>]*></td>)*)</tr>\n', re.M)


def drop_repeat(t):
    """규정 전문이 끝난 뒤 같은 전문이 통째로 한 번 더 들어 있는 한글 파일이 있다.
    화면에는 보이지 않는 사본이므로 뒤엣것을 버린다. 글자가 같을 때만 버린다."""
    m = [x.start() for x in re.finditer(r'^[ \t]*제\s*1\s*조\s*[(（]목\s*적[)）]', t, re.M)]
    if len(m) != 2:
        return t
    sq = lambda x: re.sub(r'<[^>]+>|[\W_]', '', x)
    a, b = sq(t[:m[1]]), sq(t[m[1]:])
    if len(b) < 1000 or b[:1000] not in a or b[-200:] not in a:
        return t
    cut = t.rfind('</table>', 0, m[1])
    return t[:cut + 8] if cut > 0 and m[1] - cut < 300 else t[:m[1]]


def drop_echo(t):
    """칸 안에 든 표는 hwpx 에서 '표' 와 '그 글자만 이어 쓴 줄' 로 두 번 나온다. 뒤엣것을 지운다."""
    out, i, depth = [], 0, 0
    start = 0
    for m in re.finditer(r'</?table>', t):
        if m.group(0) == '<table>':
            depth += 1
            if depth == 2:
                start = m.start()
        else:
            depth -= 1
            if depth == 1:
                want = re.sub(r'<[^>]+>|\s', '', t[start:m.end()])
                j, k = m.end(), 0
                while j < len(t) and k < len(want) and (t[j].isspace() or t[j] == want[k]):
                    k += 0 if t[j].isspace() else 1
                    j += 1
                if want and k == len(want):
                    out.append(t[i:m.end()])
                    i = j
    out.append(t[i:])
    return ''.join(out)


def lift_heads(t):
    """표의 첫 칸에 적힌 서식 제목을 표 밖으로 꺼낸다.
    그대로 두면 제목으로 알아보지 못해 앞 서식에 통째로 묻힌다."""
    return _HEAD_ROW.sub(lambda m: (m.group(2) + '\n<table>\n') if m.group(1)
                         else '</table>\n' + m.group(2) + '\n<table>\n', t)


def _real_art(m, ln, cur, mode):
    """'제20조' 로 시작하는 줄이 정말 조문의 첫 줄인가.
    문장이 '…법률 / 제20조에 따라…' 로 넘어온 것을 새 조문으로 보면 없는 조문이 생긴다."""
    rest = ln[m.end():].strip()
    if m.group(3) is None and rest and not re.match(r'삭\s*제|[<\[(①]', rest):
        prev = cur.get('no') if cur and cur['kind'] in ('조문', '부칙') else 0
        near = (prev or 0) <= int(m.group(1)) <= (prev or 0) + 1
        return near and not re.match(r'(?:에|의|를|을|와|과|및|부터|까지|제|내지|또는|,|·)', rest)
    if m.group(3) is not None and re.match(r'(?:에|의|를|을|와|과|및|내지|또는)\s', rest):
        return False
    return True


def parse(path, category):
    raw = lift_heads(drop_repeat(drop_echo(fix_glyphs(open(path, encoding='utf-8').read()))))
    raw = raw.split('## [문서에 남아 있는 메모')[0]          # 공유용: 메모 제거
    raw = raw.split('## [문서 내 메모')[0]
    raw = re.sub(r'[ \t]*<!--.*?-->[ \t]*\n?', '', raw, flags=re.S)   # 변환 흔적 주석 제거
    lines = raw.split('\n')
    name, date, kind = meta_from_name(os.path.basename(path))

    units, cur = [], None
    chapter, mode = '', '본칙'

    def flush():
        nonlocal cur
        if cur:
            cur['text'] = re.sub(r'\n{3,}', '\n\n', '\n'.join(cur['_buf'])).strip()
            del cur['_buf']
            if cur['text']:
                units.append(cur)
        cur = None

    for ln in lines:
        m = RE_ATT.match(ln)
        if m and not _TAILJOSA.match(m.group(3).strip()):
            flush()
            mode = '별표'
            label = (m.group(1) + ' ' + m.group(2)).strip()
            rest = m.group(3).strip()
            cur = {'kind': '별표', 'no': None,
                   'title': (label + (' ' + rest if rest else '')).strip(),
                   'chapter': '', '_buf': []}
            continue
        if RE_ADD.match(ln):
            flush(); mode = '부칙'
            cur = {'kind': '부칙', 'no': None, 'title': '부칙', 'chapter': '', '_buf': []}
            continue
        mc = RE_CHAP.match(ln)
        if mc and mode == '본칙':
            chapter = f"제{mc.group(1)}장 {mc.group(2).strip()}"
            chapter = re.sub(r'\s{2,}', ' ', chapter)
            continue
        ma = RE_ART.match(ln)
        if ma and mode in ('본칙', '부칙') and _real_art(ma, ln, cur, mode):
            flush()
            cur = {'kind': '조문' if mode == '본칙' else '부칙',
                   'no': int(ma.group(1)),
                   'sub': int(ma.group(2)) if ma.group(2) else None,
                   'title': (ma.group(3) or '').strip(),
                   'chapter': chapter if mode == '본칙' else '부칙',
                   '_buf': [ln.strip()]}
            continue
        if cur is None:
            cur = {'kind': '머리', 'no': None, 'title': '제정·개정 연혁',
                   'chapter': '', '_buf': []}
        cur['_buf'].append(ln)
    flush()

    # 조문이 거의 없는 문서(예산집행지침 등)는 블록 단위로 분할
    arts = [u for u in units if u['kind'] == '조문']
    if len(arts) < 3:
        units = outline_units(raw) or chunk_plain(raw)

    for u in units:
        u['reg'] = name
        u['cat'] = category
        u['date'] = date
        u['rev'] = kind
        # 본문 서두에 라벨이 그대로 반복되면 제거 (화면 중복 방지)
        t = u['text']
        if u['kind'] in ('조문', '부칙') and u['no'] is not None:
            t = re.sub(r'^\s*제\s*' + str(u['no']) + r'\s*조(?:\s*의\s*\d+)?\s*(?:[(（][^)）\n]*[)）])?\s*', '', t, count=1)
        elif u['kind'] == '별표':
            first = t.split('\n', 1)
            head = first[0].strip()
            if head.startswith('<table') or '<td' in head:
                head = ''          # 표를 제목으로 오인해 지우지 않도록
            core = re.sub(r'^(별표|별지|서식)\s*[0-9제호]*\s*', '', u['title']).strip()
            if head and core and (head == core or (len(head) < 60 and head in core) or (len(core) < 60 and core in head)):
                t = first[1] if len(first) > 1 else ''
        u['text'] = t.strip()

        num = ''
        if u['no'] is not None:
            num = f"제{u['no']}조" + (f"의{u['sub']}" if u.get('sub') else '')
        if u['kind'] == '조문':
            u['label'] = num + (f"({u['title']})" if u['title'] else '')
        elif u['kind'] == '부칙':
            u['label'] = ('부칙 ' + num + (f"({u['title']})" if u['title'] else '')) if u['no'] else '부칙'
        else:
            u['label'] = u['title']
    return units, name, date, kind


_DOT_LEAD = re.compile(r'[·\u2024.]{4,}')          # 목차 줄의 점선
_H_ROMAN  = re.compile(r'^([\u2160-\u2169]+)\s*\.\s*(\S.*)$')      # Ⅰ. Ⅱ.
_H_NUM    = re.compile(r'^(\d{1,2})\s*\.\s*(\S.*)$')               # 1. 2.
_H_KOR    = re.compile(r'^([가-힣])\s*\.\s*(\S.*)$')                # 가. 나.
_PAGENO   = re.compile(r'^[-\u2010-\u2015\u2212]\s*\d{1,3}\s*[-\u2010-\u2015\u2212]$')
_H_ATT    = re.compile(r'^[\[(（]\s*(별표|별지|첨부|서식)\s*(\d*)\s*[\])）]')


def _head_text(s):
    """'가. 예산관리자 : 예산총괄책임자(…)' -> '가. 예산관리자'"""
    t = re.split(r'\s[:\uff1a]\s', s)[0]
    t = re.split(r'[(（]', t)[0]
    return t.strip(' ,\u00b7')[:30]


def _att_title(s, end, lines, i):
    """'(첨부 9) <개정 …> 부서당경비 지출내역서' → (제목, 본문 첫 줄로 남길 표시, 제목으로 쓴 다음 줄 번호).
    제목이 다음 줄에 있으면 거기서 가져온다."""
    lab, rest = s[:end].strip(), s[end:].strip()
    tag = ''
    m = re.match(r'<(?:개정|신설)[^>]*>', rest)
    if m:
        tag, rest = m.group(), rest[m.end():].strip()
    used = None
    if not rest:
        for j in range(i + 1, min(i + 4, len(lines))):
            t = re.sub(r'\s+', ' ', lines[j].strip())
            if not t:
                continue
            if len(t) <= 45 and not re.match(r'[<□◦○ㅇ•·※*\-\[(（]|\d+\s*[.)]|[가-힣]\.', t):
                rest, used = t, j
            break
    return (lab + ' ' + rest).strip()[:60], tag, used


def outline_units(raw):
    """문서가 제 목차(Ⅰ. / 1. / 가. / [별표])를 갖고 있으면 그것을 단위로 삼는다.

    조문이 없는 지침류는 글자 수로 토막 내면 제목 자리에 문장 조각이 올라와
    목록과 신구대조표가 못 쓰게 된다. 목차를 쓰면 판본이 달라도 같은 이름이
    나와서 맞대어 볼 수 있다. 목차를 못 찾으면 None 을 돌려준다."""
    lines = raw.split('\n')
    body = None
    for i, ln in enumerate(lines):
        s = re.sub(r'\s+', ' ', ln.strip())
        if _H_ROMAN.match(s) and not _DOT_LEAD.search(ln):
            body = i
            break
    if body is None:
        return None

    marks, intbl, inatt, atts = [], False, False, {}
    for i in range(body, len(lines)):
        ln = lines[i]
        if '<table' in ln:
            intbl = True
        if '</table>' in ln:
            intbl = False
            continue
        if intbl or _DOT_LEAD.search(ln):
            continue
        s = re.sub(r'\s+', ' ', ln.strip())
        if not s:
            continue
        m = _H_ATT.match(s)
        if m:                                   # 별표·첨부부터는 서식이라 안쪽은 보지 않는다
            title, tag, used = _att_title(s, m.end(), lines, i)
            marks.append((i, title))
            atts[i] = (tag, used, s)
            inatt = True
            continue
        if RE_ADD.match(s):
            marks.append((i, '부칙'))
            inatt = True
            continue
        if inatt:
            continue
        if _H_ROMAN.match(s):
            marks.append((i, _head_text(s)))
            continue
        m = _H_NUM.match(s) or _H_KOR.match(s)
        if m and not re.match(r'^[\d.()]+$', re.sub(r'\s+', '', m.group(2))):
            h = _head_text(s)
            if 4 <= len(h) <= 30:
                marks.append((i, h))
    if len(marks) < 4:                          # 목차라고 보기 어렵다
        return None

    out, seen = [], {}
    for k, (ln_no, title) in enumerate(marks):
        end = marks[k + 1][0] if k + 1 < len(marks) else len(lines)
        body = lines[ln_no + 1:end]
        rest = lines[ln_no].strip()
        # 표제 줄은 제목으로 이미 쓰였다. 뒤에 덧붙은 설명이 있으면 그것만 남긴다.
        head_src = re.sub(r'\s+', ' ', rest)
        extra = head_src[len(title):].strip(' :\uff1a,\u00b7') if head_src.startswith(title) else ''
        if ln_no in atts:
            tag, used, src = atts[ln_no]
            if used is not None:
                body = lines[used + 1:end]
            full = re.sub(r'<(?:개정|신설)[^>]*>\s*', '', src)
            extra = (tag + ' ' + (full[len(title):] if len(full) > len(title) else '')).strip()
        if extra:
            body = [extra] + body
        # 하위 항목만 있고 제 본문이 없는 표제(예: '4. 세부집행지침')는 제목만 남긴다.
        txt = '\n'.join(body).strip()
        seen[title] = seen.get(title, 0) + 1
        if seen[title] > 1:
            title = '%s (%d)' % (title, seen[title])
        out.append({'kind': '항목', 'no': len(out) + 1, 'title': title,
                    'chapter': '', 'text': txt})
    return out or None


def chunk_plain(raw, size=1400):
    """조문 형식이 아닌 지침·별표를 덩어리로 나눈다.

    제목은 덩어리 앞머리의 짧은 줄에서 가져오는데, 문장 조각이나 서식 이름이
    섞여 들어오면 목록이 못 쓰게 된다(예: '부서가 그 결과를 확인하고 …').
    아래 _good_head 로 걸러 내고, 같은 제목이 겹치면 번호를 붙인다.
    """
    blocks, cur, n, depth = [], [], 0, 0
    head = ''
    for para in raw.split('\n'):
        s = para.strip()
        if _good_head(s):
            head = s
        cur.append(para); n += len(para)
        depth += para.count('<table>') - para.count('</table>')
        if n >= size and depth <= 0 and not s.startswith('|'):
            blocks.append((head, '\n'.join(cur))); cur, n = [], 0
    if cur:
        blocks.append((head, '\n'.join(cur)))

    seen, out = {}, []
    for i, (h, txt) in enumerate(blocks, 1):
        txt = txt.strip()
        if not txt:
            continue
        h = re.sub(r'\s+', ' ', h).strip()
        if not h:
            h = '본문 %d' % i
        seen[h] = seen.get(h, 0) + 1
        if seen[h] > 1:
            h = '%s (%d)' % (h, seen[h])
        out.append({'kind': '항목', 'no': i, 'title': h, 'chapter': '', 'text': txt})
    return out


# 문장 끝맺음·목록기호·서식 이름처럼 제목이 될 수 없는 줄
_BAD_HEAD_END = ('다', '다.', '함', '함.', '음', '음.', '것', '것.', '바람', '요망')
_BAD_HEAD_WORD = ('서식', '신고서', '신청서', '확인서', '보고서', '회의록', '목차', '목 차')


def _good_head(s):
    if not s or len(s) > 24 or len(s) < 2:
        return False
    if s.startswith(('|', '-', '·', '○', '□', '※', '*')):
        return False
    if '<' in s:
        return False
    if not re.match(r'^[Ⅰ-Ⅹⅰ-ⅹ0-9가-힣A-Za-z\s.·\-]+$', s):
        return False
    flat = re.sub(r'\s+', '', s)
    if flat.endswith(_BAD_HEAD_END):
        return False
    for w in _BAD_HEAD_WORD:
        if re.sub(r'\s+', '', w) in flat:
            return False
    if re.match(r'^\d+$', flat):                 # 쪽번호
        return False
    return True


def build_index(src_root):
    all_units, regs, excluded = [], [], []
    picked = {}            # (규정명, 시행일) -> 그 중 채택한 파일
    cand = {}              # (규정명, 시행일) -> 후보 전부
    origin = load_origin(src_root)
    order = []             # 읽은 순서를 지킨다
    for cat in sorted(os.listdir(src_root)):
        cd = os.path.join(src_root, cat)
        if not os.path.isdir(cd):
            continue
        for fn in sorted(os.listdir(cd)):
            if not fn.endswith('.md'):
                continue
            us, name, date, kind = parse(os.path.join(cd, fn), cat)
            if sum(len(x['text']) for x in us) < 200:
                excluded.append({'reg': name, 'cat': cat, 'date': date, 'rev': kind,
                                 'why': '본문 텍스트를 추출하지 못함 (스캔 이미지 등)'})
                continue
            key = (norm(name), date or '')
            rec = {'cat': cat, 'fn': fn, 'us': us, 'name': name, 'date': date, 'kind': kind,
                   'src': origin.get('%s/%s' % (cat, fn), '옛PDF'),
                   'score': (1 if any('<table' in x['text'] for x in us) else 0,
                             sum(len(x['text']) for x in us))}
            if key not in cand:
                order.append(key)
            cand.setdefault(key, []).append(rec)

    # 같은 규정·같은 시행일이 두 벌 이상이면(한글본·PDF본) 하나만 쓴다.
    # 한글본이 으뜸이다. 다만 현행판이 PDF 뿐이면 과거본도 PDF 끼리 맞춘다.
    # 출처가 다르면 표를 나눈 모양이 달라 신구대조표에 바뀌지 않은 곳까지 뜬다.
    fam = lambda k: re.sub(r'^\d{4}년도', '', k[0])
    newest = {}
    for k in order:
        if k[1] >= newest.get(fam(k), ('', ''))[1]:
            newest[fam(k)] = k
    for k in order:
        srcs = {r['src'] for r in cand[newest[fam(k)]]}
        rank = {'한글': 2, '옛PDF': 0}
        top = 1 if '한글' in srcs or srcs == {'옛PDF'} else 3
        picked[k] = max(cand[k], key=lambda r: (rank.get(r['src'], top), r['score']))

    for key in order:
        rec = picked[key]
        us = rec['us']
        # 조문이 없는 지침류(예산집행지침 등)는 목차 항목을 본문 단위로 센다.
        # 0 으로 두면 화면이 '본문 없는 스캔본'으로 보고 신구대조표를 포기한다.
        n_art = len([u for u in us if u['kind'] == '조문'])
        if not n_art:
            n_art = len([u for u in us if u['kind'] == '항목'])
        regs.append({'reg': rec['name'], 'cat': rec['cat'], 'date': rec['date'],
                     'rev': rec['kind'], 'units': len(us), 'arts': n_art})
        all_units.extend(us)

    split_units = []
    for u in all_units:
        t = u['text']
        if u['kind'] == '별표' and len(t) > 4000:
            lines, parts, cur, n, depth = t.split('\n'), [], [], 0, 0
            for ln in lines:
                cur.append(ln); n += len(ln) + 1
                depth += ln.count('<table>') - ln.count('</table>')
                if n >= 3200 and depth <= 0:      # 표 한가운데서는 자르지 않는다
                    parts.append('\n'.join(cur)); cur, n = [], 0
            if cur:
                parts.append('\n'.join(cur))
            tot = len(parts)
            for i, pt in enumerate(parts, 1):
                v = dict(u); v['text'] = pt.strip()
                v['label'] = '%s (%d/%d)' % (u['label'], i, tot)
                if v['text']:
                    split_units.append(v)
        else:
            split_units.append(u)
    all_units = split_units

    latest = {}
    for u in all_units:
        if u['date'] and u['date'] > latest.get(u['reg'], ''):
            latest[u['reg']] = u['date']
    for u in all_units:
        u['cur'] = (u['date'] == latest.get(u['reg'], u['date']))
        u['rkey'] = u['reg'] + ('|' + u['date'] if u['date'] else '')
    for r in regs:
        r['cur'] = (r['date'] == latest.get(r['reg'], r['date']))
        r['rkey'] = r['reg'] + ('|' + r['date'] if r['date'] else '')
    mark_wide(all_units, regs)
    for i, u in enumerate(all_units):
        u['id'] = i
        u.pop('_buf', None)
    return {'units': all_units, 'regs': regs, 'excluded': excluded}


# ==========================================================================
# 검색 페이지 조립 (CSS/JS 내장)
# ==========================================================================
_CSS = r"""*,*::before,*::after{box-sizing:border-box}
:root{
  /* 로고색 — 네이비 / 블루 / 스카이 / 골드 */
  --navy:#28467C; --blue:#3F6CAF; --sky:#609EDB; --gold:#DE9C50;
  --ink:#16213d; --ink-2:#47536b; --ink-3:#8290a7;
  --line:#dfe5ee; --line-2:#eef2f7;
  --bg:#ffffff; --panel:#ffffff; --accent:#28467C; --accent-soft:#eef3fa;
  --mark:#fbe0bc; --warn:#b26a16; --warn-bg:#fdf7ee;
  --sans:-apple-system,BlinkMacSystemFont,"Malgun Gothic","맑은 고딕","Apple SD Gothic Neo",sans-serif;
  --serif:-apple-system,BlinkMacSystemFont,"Malgun Gothic","맑은 고딕","Apple SD Gothic Neo",sans-serif;
}
html,body{margin:0;height:100%}
body{font-family:var(--sans);background:var(--bg);color:var(--ink);font-size:15px;line-height:1.6;-webkit-text-size-adjust:100%;display:flex;flex-direction:column}
/* ── 로고 띠 ── */
.flag{display:flex;height:3px;flex-shrink:0}
.flag i{flex:1}
.flag i:nth-child(1){background:var(--navy)}
.flag i:nth-child(2){background:var(--blue)}
.flag i:nth-child(3){background:var(--sky)}
.flag i:nth-child(4){background:var(--gold)}
button{font-family:inherit;font-size:inherit;cursor:pointer}
input{font-family:inherit}

/* ── 레이아웃 ── */
.wrap{display:grid;grid-template-columns:286px 1fr;flex:1;min-height:0;overflow:hidden}
.side{border-right:1px solid var(--line);background:var(--panel);display:flex;flex-direction:column;overflow:hidden}
.main{display:flex;flex-direction:column;overflow:hidden}

/* ── 헤더 ── */
.brand{padding:18px 20px 14px;border-bottom:1px solid var(--line-2);display:flex;align-items:flex-start;gap:8px}
.brand .bt{flex:1;display:block;min-width:0;background:none;border:0;padding:0;text-align:left;border-radius:6px}
.mapbtn{flex-shrink:0;margin-top:1px;padding:4px 11px;border:1px solid var(--line);background:var(--panel);
  border-radius:99px;font-size:11.5px;font-weight:700;color:var(--ink-2);letter-spacing:-.02em;white-space:nowrap}
.mapbtn:hover{border-color:var(--navy);color:var(--navy);background:var(--accent-soft)}
.mapbtn.on{background:var(--navy);border-color:var(--navy);color:#fff}
.mhead,.sideclose,.menu-btn{display:none}
body.dark .mapbtn.on{color:#0f1620}
.brand .bt:hover h1{color:var(--blue)}
.brand h1{margin:0;font-size:19.5px;font-weight:800;letter-spacing:-.035em;color:var(--navy)}
.sitever{font-size:11.5px;font-weight:600;color:var(--ink-3);letter-spacing:0;white-space:nowrap}
.brand .sitever{margin-left:8px}
.brand p{margin:3px 0 0;font-size:11.5px;color:var(--ink-3);letter-spacing:.01em}

/* ── 사이드 ── */
.side-scroll{overflow-y:auto;flex:1;padding:4px 0 20px}

/* ── 왼쪽 아래 로고 ── */
.side-foot{flex-shrink:0;border-top:1px solid var(--line-2);padding:14px 20px 17px;background:var(--panel);text-align:center}
.side-foot img{display:block;width:100%;max-width:170px;height:auto;margin:0 auto}
.qrbox{display:block;width:118px;margin:0 auto 8px;padding:5px;background:#fff;
  border:1px solid var(--line);border-radius:6px}
.qrbox img{display:block;width:100%;max-width:none;margin:0}
.qrbox:hover{border-color:var(--navy)}
.qrcap{margin:0 0 13px;font-size:10.5px;color:var(--ink-3);line-height:1.5;letter-spacing:-.03em}
body.dark .qrbox{border-color:#2d3a4d}
body.dark .side-foot img{background:#fff;border-radius:5px;padding:7px 9px;box-sizing:border-box}
.cat{border-bottom:1px solid var(--line-2)}
.cat>button{width:100%;display:flex;align-items:center;gap:8px;padding:10px 20px;background:none;border:0;text-align:left;color:var(--ink-2);font-size:12.5px;font-weight:600;letter-spacing:.01em}
.cat>button:hover{background:var(--line-2)}
.cat .tw{margin-left:auto;font-size:11px;color:var(--ink-3);font-variant-numeric:tabular-nums}
.cat .car{font-size:9px;color:var(--ink-3);transition:transform .15s;display:inline-block}
.cat.open .car{transform:rotate(90deg)}
.cat ul{display:none;margin:0;padding:0 0 8px;list-style:none}
.cat.open ul{display:block}
.cat li button{width:100%;text-align:left;padding:6px 20px 6px 36px;background:none;border:0;font-size:12.5px;color:var(--ink-2);line-height:1.45;display:block}
.cat li button:hover{background:var(--accent-soft);color:var(--accent)}
.cat li button.on{background:var(--accent-soft);color:var(--accent);font-weight:600;box-shadow:inset 2px 0 0 var(--accent)}
.old{display:inline-block;margin-left:5px;padding:0 4px;font-size:9.5px;font-weight:600;color:#fff;background:var(--ink-3);border-radius:2px;vertical-align:1px}

/* ── 검색바 ── */
.searchbar{padding:14px 26px;border-bottom:1px solid var(--line);background:var(--panel);flex-shrink:0}
.searchbar .sfield,.searchbar .tools{max-width:900px}
body.docview .searchbar{display:none}
.sfield{display:flex;align-items:center;gap:9px;border:1.5px solid var(--line);border-radius:7px;padding:9px 13px;background:var(--panel);transition:border-color .12s}
.sfield:focus-within{border-color:var(--accent)}
.sfield svg{flex-shrink:0;color:var(--ink-3)}
.sfield input{flex:1;border:0;outline:0;font-size:15px;background:none;color:var(--ink);min-width:0}
.sfield input::placeholder{color:#a8a8a0}
.clr{border:0;background:none;color:var(--ink-3);font-size:17px;line-height:1;padding:0 2px}
.clr:hover{color:var(--ink)}
.tools{display:flex;align-items:center;gap:7px;margin-top:10px;flex-wrap:wrap}
.chip{padding:3.5px 11px;border:1px solid var(--line);background:var(--panel);border-radius:99px;font-size:11.5px;color:var(--ink-2)}
.chip:hover{border-color:var(--ink-3)}
.chip.on{background:var(--accent-soft);border-color:var(--navy);color:var(--navy);font-weight:700;
  box-shadow:inset 0 0 0 1px var(--navy)}
.chip.reset{color:var(--ink-3)}
.chip.reset:hover{border-color:var(--ink-3);color:var(--ink-2)}
.chip.reset.dim{opacity:.4;pointer-events:none}
.iconbtn{display:inline-flex;align-items:center;justify-content:center;width:30px;height:28px;
  border:1px solid var(--line);background:var(--panel);border-radius:6px;flex-shrink:0;color:var(--ink-2)}
.iconbtn:hover{border-color:var(--navy);color:var(--navy)}
.tools .sp{flex:1}
.tools .right{display:flex;align-items:center;gap:8px;margin-left:auto;flex-shrink:0}
.cnt{font-size:11.5px;color:var(--ink-3);font-variant-numeric:tabular-nums}

/* ── 본문 ── */
.body{flex:1;overflow-y:auto;padding:0 26px 80px}
.inner{max-width:900px;padding-top:22px}

/* ── 검색 결과: 사규 하나당 상자 하나 ── */
.rbox{border:1px solid var(--line);border-radius:9px;background:var(--panel);margin:0 0 12px;overflow:hidden}
.rbox-h{display:flex;align-items:center;gap:8px;flex-wrap:wrap;padding:10px 15px;
  background:var(--line-2);border-bottom:1px solid var(--line)}
.rb-n{background:none;border:0;padding:0;font-size:13.5px;font-weight:800;
  color:var(--navy);letter-spacing:-.025em;text-align:left}
.rb-n:hover{text-decoration:underline;text-underline-offset:3px}
.rb-m{font-size:11px;color:var(--ink-3)}
.rb-m .ov{color:#9a3412;font-weight:700}
.rb-r{margin-left:auto;display:flex;align-items:center;gap:8px;flex-shrink:0}
.rb-s{font-size:11px;color:var(--ink-3);opacity:.75;white-space:nowrap}
.rb-c{font-size:11px;font-weight:700;color:var(--ink-2);background:var(--panel);
  border:1px solid var(--line);border-radius:99px;padding:2px 10px;white-space:nowrap}
.rbox-b{max-height:432px;overflow-y:auto;padding:0 15px;overscroll-behavior:contain}
.rbox-b .hit{border:0;border-radius:0;background:none;margin:0;padding:13px 0;
  border-bottom:1px solid var(--line-2)}
.rbox-b .hit:last-child{border-bottom:0}
.nobody{color:var(--ink-3);font-size:12.5px}
.rbox-b .hit:hover{border-color:var(--line-2)}
body.dark .rb-m .ov{color:#f0a79e}

/* 결과 카드 */
.hit{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:14px 17px;margin-bottom:9px}
.hit:hover{border-color:var(--sky)}
.hit-top{display:flex;align-items:center;gap:7px;flex-wrap:wrap;margin-bottom:7px}
.hit-reg{font-size:12px;font-weight:700;color:var(--accent)}
.hit-meta{font-size:11px;color:var(--ink-3)}
.hit-lab{font-size:15.5px;font-weight:700;margin:0 0 6px;line-height:1.4;letter-spacing:-.01em}
.hit-txt{font-size:13.5px;color:var(--ink-2);line-height:1.68;white-space:pre-wrap;word-break:break-word}
.hit-act{display:flex;gap:6px;margin-top:11px;padding-top:10px;border-top:1px solid var(--line-2)}
.mini{padding:3px 9px;border:1px solid var(--line);background:var(--panel);border-radius:4px;font-size:11.5px;color:var(--ink-2)}
.mini:hover{background:var(--line-2)}
.mini.done{background:var(--blue);border-color:var(--blue);color:#fff}
mark{background:var(--mark);color:inherit;padding:0 1px;border-radius:2px}

/* 규정 전문 보기 */
.doc-head{margin-bottom:16px;padding-bottom:14px;border-bottom:1px solid var(--line)}
.doc-head h2{font-size:24px;font-weight:800;margin:0 0 7px;letter-spacing:-.03em}
.doc-head .m{font-size:12.5px;color:var(--ink-3)}
.art{margin-bottom:17px;scroll-margin-top:16px}
.art h3{font-family:var(--serif);font-size:16px;margin:0 0 6px;line-height:1.45}
.art .ch{font-size:11px;color:var(--ink-3);margin-bottom:3px}
.art pre{margin:0;font-family:inherit;font-size:14px;color:var(--ink-2);line-height:1.72;white-space:pre-wrap;word-break:break-word}

/* ── 조문 계층 들여쓰기 ── */
.artbody{font-size:14px;color:var(--ink-2);line-height:1.74;word-break:break-word}
.artbody .ln{max-width:none}
.artbody .ln{margin:0 0 7px;padding-left:1.25em;text-indent:-1.25em}
.artbody .ln:last-child{margin-bottom:0}
.artbody .lv0{padding-left:0;text-indent:0}
.artbody .lv1{padding-left:1.25em}
.artbody .lv2{padding-left:2.5em}
.artbody .lv3{padding-left:3.75em}
.artbody .lv4{padding-left:5em}
.artbody .lv5{padding-left:6.25em}
.artbody table{margin:10px 0 12px}
.chap-h{font-size:16px;font-weight:700;color:var(--navy);margin:30px 0 14px;padding:7px 0;border-top:1px solid var(--line);border-bottom:1px solid var(--line);text-align:center;letter-spacing:.04em}
.art-cite{float:right;margin-left:10px}

/* 표 */
.hit-txt table,.art table{border-collapse:collapse;margin:9px 0;font-size:12px;width:100%;display:table}
.art th,.art td,.hit-txt th,.hit-txt td{border:1px solid var(--line);padding:5px 7px;vertical-align:top;text-align:left;line-height:1.5;max-width:430px;min-width:46px;word-break:break-word}
.hit-txt table,.art table{table-layout:auto}
.art pre,.hit-txt{overflow-x:auto}
.art thead th{background:var(--line-2);font-weight:600}
.tscroll{overflow-x:auto;max-width:100%}

/* 안내 / 빈 상태 */
.empty{text-align:center;padding:72px 20px;color:var(--ink-3)}
.empty strong{display:block;font-size:16px;color:var(--ink-2);margin-bottom:7px;font-weight:600}
.note{background:var(--warn-bg);border:1px solid #f0dcbd;border-left:3px solid var(--gold);border-radius:6px;
  padding:13px 16px;margin-bottom:18px;font-size:12.5px;color:#6f4a11;line-height:1.7}
.note b{display:block;font-weight:800;font-size:13px;margin-bottom:5px;color:#5c3c08}
.note p{margin:0 0 6px}
.note p:last-child{margin-bottom:0}
.note .exc{margin-top:8px;padding-top:7px;border-top:1px solid #f0dcbd;font-size:11.5px;opacity:.85}
.home-h{font-size:22px;font-weight:800;letter-spacing:-.03em;margin:4px 0 6px}
.home-p{font-size:13.5px;color:var(--ink-2);margin:0 0 20px;max-width:620px}
.tiles{display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:9px;margin-bottom:26px}
.tile{background:var(--panel);border:1px solid var(--line);border-radius:7px;padding:12px 14px;text-align:left}
.tile:nth-child(4n+1){box-shadow:inset 3px 0 0 var(--navy)}
.tile:nth-child(4n+2){box-shadow:inset 3px 0 0 var(--gold)}
.tile:nth-child(4n+3){box-shadow:inset 3px 0 0 var(--blue)}
.tile:nth-child(4n+4){box-shadow:inset 3px 0 0 var(--sky)}
.tile:hover{border-color:var(--sky)}
.tile b{display:block;font-size:12.5px;margin-bottom:2px}
.tile span{font-size:11px;color:var(--ink-3)}
.kbd{display:inline-block;padding:1px 6px;border:1px solid var(--line);border-bottom-width:2px;border-radius:4px;background:var(--panel);font-size:11px;font-family:ui-monospace,monospace}
.toast{position:fixed;left:50%;bottom:26px;transform:translateX(-50%) translateY(12px);background:var(--ink);color:#fff;padding:9px 18px;border-radius:7px;font-size:13px;opacity:0;pointer-events:none;transition:all .2s;z-index:99}
.toast.show{opacity:1;transform:translateX(-50%) translateY(0)}

/* 모바일 */
@media (max-width:780px){
  .wrap{grid-template-columns:1fr;grid-template-rows:auto minmax(0,1fr)}
  .mhead{display:flex;align-items:center;gap:10px;flex-shrink:0;
    padding:9px 14px;background:var(--panel);border-bottom:1px solid var(--line)}
  .brand .sitever{display:none}
  .mhead span{font-size:14.5px;font-weight:800;color:var(--navy);letter-spacing:-.03em}
  .menu-btn{display:inline-flex;align-items:center;justify-content:center;
    width:32px;height:30px;border:1px solid var(--line);background:var(--panel);
    border-radius:7px;color:var(--ink-2);font-size:15px;line-height:1;padding:0}
  .menu-btn:active{background:var(--line-2)}
  .wrap{grid-template-rows:minmax(0,1fr)}
  .side{position:fixed;top:0;bottom:0;left:0;width:286px;max-height:none;z-index:60;
    border-right:1px solid var(--line);border-bottom:0;
    transform:translateX(-100%);transition:transform .2s ease;
    box-shadow:2px 0 16px rgba(10,20,40,.18)}
  body.side-open .side{transform:none}
  body.side-open::after{content:'';position:fixed;inset:0;z-index:55;
    background:rgba(10,20,40,.38)}
  .sideclose{display:inline-flex;align-items:center;justify-content:center;flex-shrink:0;
    width:28px;height:28px;margin-top:1px;border:1px solid var(--line);background:var(--panel);
    border-radius:7px;color:var(--ink-3);font-size:16px;line-height:1;padding:0}
  .side-foot{display:block;padding-bottom:22px}
  .qrbox,.qrcap{display:none}
  .brand{padding:11px 15px 9px}
  .brand h1{font-size:16.5px}
  .brand p{font-size:10.5px;margin-top:2px}
  .cat>button{padding:8px 15px;font-size:12px}
  .cat li button{padding:6px 15px 6px 29px;font-size:12px}
  .doc-head{margin-bottom:12px;padding-bottom:11px}
  .doc-head .m .backbtn{order:0}
  .doc-head .m .fxbox{order:1}
  .doc-head h2{font-size:19.5px}
  .fxbox{margin:8px 0 0;width:100%}
  .fxbox input{flex:1;width:auto;min-width:0}
  .searchbar{padding:9px 14px 11px}
  .body{padding:0 14px 70px}
  .inner{padding-top:16px}
  .art th,.art td,.hit-txt th,.hit-txt td{max-width:240px;min-width:68px;font-size:11.5px;padding:4px 6px}
  .art table,.hit-txt table{width:auto;min-width:100%}
  .artbody .lv2{padding-left:1.9em}
  .artbody .lv3{padding-left:2.7em}
  .artbody .lv4{padding-left:3.5em}
  .artbody .lv5{padding-left:4.3em}
  .doc-top{position:static;margin:0;padding:0}
  .doc-top::after{display:none}
  .rl-head{padding:12px 0 10px}
  .rl-t{font-size:15.5px}
  .rl-f{margin-left:0;width:100%}
  .rl-f select{flex:1;max-width:none}
  .rl li button{flex-wrap:wrap;gap:4px 10px;padding:13px 2px}
  .rl-name{flex:1 1 100%;font-size:13.5px}
  .rl-meta{gap:12px}
  .rl-d i{display:inline;margin-right:5px}
  .rl-go{margin-left:auto}
  .tools{gap:6px}
  .sfield input{font-size:16px}
}
@media print{
  .side,.searchbar,.hit-act,.art-cite,.note,.flag{display:none!important}
  .wrap{display:block;height:auto;overflow:visible}
  .body{overflow:visible;padding:0}
  body{background:#fff;font-size:11pt}
}

/* ── 다크모드 ── */
body.dark{
  --navy:#7fb0e8; --blue:#5e8fc9; --sky:#4a7bb0; --gold:#DE9C50;
  --ink:#e6ebf2; --ink-2:#aab6c7; --ink-3:#7d8ba0;
  --line:#2b3545; --line-2:#222a37;
  --bg:#141a24; --panel:#1a2230; --accent:#7fb0e8; --accent-soft:#1e2a3b;
  --mark:#6b4a12; --warn:#e0a860; --warn-bg:#242017;
}
body.dark .note{border-color:#45392a;color:#e4c89c}
body.dark .note b{color:#f0d7ac}
body.dark .note .exc{border-top-color:#45392a}
body.dark .mini.done{background:#2d6a4f;border-color:#2d6a4f}
body.dark .old{background:var(--ink-3);color:var(--bg)}
body.dark .chip.on{background:var(--accent-soft);border-color:var(--accent);color:var(--accent)}
body.dark .toast{background:var(--ink);color:var(--bg)}
body.dark .recent .new{color:#2a1a05}
body.dark mark{color:#fff}
.themebtn{border:1px solid var(--line);background:var(--panel);border-radius:99px;padding:4px 15px;
  display:inline-flex;align-items:center;justify-content:center;color:var(--ink-2);font-size:11.5px;
  font-weight:600;line-height:1.4;letter-spacing:-.01em;margin:0 auto 13px;white-space:nowrap}
.themebtn:hover{border-color:var(--navy);color:var(--navy)}

/* ── AI에게 물어보기 ── */
.askbtn{display:inline-flex;align-items:center;gap:5px;padding:4px 13px;border-radius:99px;
  border:1px solid var(--navy);background:var(--navy);color:#fff;font-size:11.5px;font-weight:700;
  letter-spacing:-.01em;white-space:nowrap}
.askbtn:hover{background:#1d3660;border-color:#1d3660}
.askbtn svg{flex-shrink:0;color:var(--gold)}
body.dark .askbtn{color:#0f1620}
body.dark .askbtn svg{color:#6b4a12}

.ask-box{max-width:620px;height:auto;max-height:90vh}
.ask-body{padding:18px 20px 20px;overflow:auto}
.ask-l{display:block;font-size:13px;font-weight:600;color:var(--ink-2);margin-bottom:8px}
#askq{width:100%;box-sizing:border-box;font-family:inherit;font-size:14.5px;line-height:1.6;
  color:var(--ink);background:var(--panel);border:1.5px solid var(--line);border-radius:8px;
  padding:11px 13px;resize:vertical}
#askq:focus{outline:0;border-color:var(--navy)}
.ask-meta{margin:11px 0 3px;font-size:12px;color:var(--ink-2);line-height:1.6}
.ask-meta b{color:var(--navy)}
.ask-meta .dim{color:var(--ink-3)}
.ask-meta .warn-s{display:block;margin-top:3px;color:var(--warn)}
.ask-scope{margin:11px 0 16px;border:1px solid var(--line);border-radius:8px;overflow:hidden}
.ask-scope label{display:flex;align-items:baseline;gap:8px;padding:10px 13px;font-size:12.5px;
  color:var(--ink-2);cursor:pointer;border-bottom:1px solid var(--line-2)}
.ask-scope label:last-child{border-bottom:0}
.ask-scope label:hover{background:var(--accent-soft)}
.ask-scope input{margin:0;flex-shrink:0;position:relative;top:1px}
.ask-scope i{margin-left:auto;font-style:normal;font-size:11px;color:var(--ink-3);text-align:right}
.ask-scope input:checked+ :is(i){color:var(--navy)}
.pop{position:fixed;inset:0;z-index:260;background:rgba(14,22,38,.55);display:flex;align-items:center;justify-content:center;padding:24px}
.pop-box{width:100%;max-width:360px;background:var(--panel);border-radius:14px;padding:22px 20px 16px;text-align:center;box-shadow:0 18px 50px rgba(10,18,32,.4)}
.pop-box b{display:block;font-size:16.5px;font-weight:800;color:var(--navy);margin-bottom:8px}
.pop-box p{margin:0 0 18px;font-size:14px;line-height:1.7;color:var(--ink-2);word-break:keep-all}
.pop-box p em{font-style:normal;font-weight:800;color:var(--ink)}
.pop-box p small{display:block;margin-top:6px;font-size:12.5px;color:var(--ink-3)}
.pop-go{display:flex;gap:8px}
.pop-go>*{flex:1;padding:11px 10px;border-radius:8px;font-family:inherit;font-size:14px;font-weight:700;text-align:center;text-decoration:none;cursor:pointer;
  border:1px solid var(--line);background:var(--panel);color:var(--ink-2)}
.pop-go>a{flex:2;border-color:#29467c;background:#29467c;color:#fff}
.ask-go{display:flex;gap:8px;flex-wrap:wrap}
.aibtn{flex:1;min-width:132px;padding:10px 12px;border-radius:7px;border:1px solid var(--navy);
  background:var(--accent-soft);color:var(--navy);font-size:13px;font-weight:700;
  display:inline-flex;align-items:center;justify-content:center;text-align:center;
  text-decoration:none;box-sizing:border-box;cursor:pointer;line-height:1.3}
.aibtn:hover:not([disabled]):not([data-off]){background:var(--navy);color:#fff}
.aibtn.plain{flex:1 1 100%;border-color:var(--line);background:var(--panel);color:var(--ink-2);font-weight:600}
.aibtn.plain:hover:not([disabled]):not([data-off]){border-color:var(--ink-3);background:var(--line-2);color:var(--ink)}
.aibtn[disabled],.aibtn[data-off]{opacity:.4;cursor:default}
.ask-pin{display:flex;flex-wrap:wrap;align-items:center;gap:6px;margin:0 0 8px}
.ask-pin:empty{display:none}
.pin-l{font-size:11px;color:var(--ink-3);margin-right:2px;letter-spacing:-.02em}
.pin{display:inline-flex;align-items:center;padding:3px 12px;border-radius:99px;
  background:var(--accent-soft);border:1px solid var(--navy);color:var(--navy);
  font-size:12.5px;font-weight:700;letter-spacing:-.02em}
body.dark .pin{color:var(--sky);border-color:var(--sky)}
.ask-big{margin:10px 0 0;font-size:12px;color:var(--warn);line-height:1.65}
.ask-big:empty{display:none}
.ask-big b{color:var(--warn);font-weight:800}
.ask-note{margin:10px 0 0;padding:11px 13px;border:1px dashed var(--line);
  border-radius:7px;background:var(--line-2);
  font-size:11.5px;color:var(--ink-3);line-height:1.75}
.ask-note b{color:var(--ink-2);font-weight:700}
@media (max-width:780px){
  .ask-box{max-height:100vh;height:100%}
  .askbtn{width:100%;justify-content:center;margin-top:3px}
  .aibtn{flex:1 1 100%}
}

/* ── 신구대조표 ── */
.cmpbtn{margin-left:12px;padding:3px 11px;border:1px solid var(--navy);background:var(--panel);
  border-radius:99px;font-size:11.5px;font-weight:700;color:var(--navy);vertical-align:1px}
.cmpbtn:hover{background:var(--navy);color:#fff}

.dlg{position:fixed;inset:0;z-index:200;background:rgba(14,22,38,.55);display:none;
  align-items:center;justify-content:center;padding:26px}
.dlg.on{display:flex}
body.noscroll{overflow:hidden}
.dlg-box{background:var(--panel);border-radius:10px;width:100%;max-width:1180px;height:100%;
  max-height:92vh;display:flex;flex-direction:column;overflow:hidden;box-shadow:0 18px 50px rgba(10,18,32,.4)}
.dlg-top{display:flex;align-items:center;gap:10px;padding:13px 16px;border-bottom:1px solid var(--line);
  flex-shrink:0;flex-wrap:wrap}
.dlg-top b{font-size:14.5px;font-weight:800;color:var(--navy);letter-spacing:-.02em}
.dlg-top>span:not(.dlg-sp){font-size:13px;color:var(--ink-2);font-weight:600}
.dlg-sp{flex:1}
.dlg-top select{font-family:inherit;font-size:12px;color:var(--ink-2);background:var(--panel);
  border:1px solid var(--line);border-radius:6px;padding:4px 8px;cursor:pointer}
.dlg-chk{display:inline-flex;align-items:center;gap:5px;font-size:12px;color:var(--ink-2);cursor:pointer;white-space:nowrap}
.dlg-x{border:0;background:none;font-size:22px;line-height:1;color:var(--ink-3);padding:0 2px}
.dlg-x:hover{color:var(--ink)}
.dlg-sum{padding:9px 16px;background:var(--accent-soft);border-bottom:1px solid var(--line);
  font-size:12.5px;color:var(--ink-2);flex-shrink:0}
.dlg-sum b{color:var(--navy);font-weight:800}
.dlg-note{display:block;margin-top:3px;font-size:11.5px;color:var(--ink-3)}
.dlg-body{flex:1;overflow:auto;background:var(--bg)}
.dlg-none{padding:64px 24px;text-align:center}
.dlg-none b{display:block;font-size:15px;color:var(--ink-2);margin-bottom:8px}
.dlg-none p{margin:0 0 18px;font-size:13px;color:var(--ink-3)}

.cmp{width:100%;border-collapse:collapse;table-layout:fixed;font-size:13px;line-height:1.72}
.cmp col{width:50%}
.cmp th{position:sticky;top:0;z-index:2;background:var(--line-2);color:var(--ink);text-align:center;
  padding:11px 14px;border:1px solid var(--line);font-weight:700;font-size:13.5px;line-height:1.5}
.cmp th.now{background:var(--accent-soft);color:var(--navy)}
.cmp th i{display:block;font-style:normal;font-size:11.5px;font-weight:600;color:var(--ink-3);margin-top:2px}
.cmp th.now i{color:var(--blue)}
.dvt{display:inline-block;margin-right:7px;padding:1px 8px;border-radius:99px;background:var(--ink-3);
  color:#fff;font-size:10.5px;font-weight:700;vertical-align:2px}
.dvt.now{background:var(--navy)}
.cmp td{border:1px solid var(--line);padding:9px 14px;vertical-align:top;color:var(--ink-2);
  word-break:break-word;background:var(--panel)}
.cmp tr.r-head td{background:var(--line-2);font-weight:700;color:var(--ink);font-size:13.5px}
.c-skip{color:var(--ink-3)}
.c-new{color:#1b4f9c}
.c-old.strike{color:#b4231a;text-decoration:line-through}
.c-tag{font-weight:700;letter-spacing:.3em}
.c-tag.add{color:#b4231a}
.c-tag.del{color:#b4231a}
.w-old{background:#fbe3e0;color:#b4231a;border-radius:2px;padding:0 2px}
.w-new{background:#dfeaf9;color:#1b4f9c;border-radius:2px;padding:0 2px}
.c-tbl{max-height:360px;overflow:auto}
.c-tbl table{border-collapse:collapse;font-size:11.5px;width:100%}
.c-tbl td,.c-tbl th{border:1px solid var(--line);padding:4px 6px}
body.dark .w-old{background:#4a201c;color:#f0a79e}
body.dark .w-new{background:#17304f;color:#9cc4f0}
body.dark .c-new{color:#9cc4f0}
body.dark .c-old.strike{color:#f0a79e}
body.dark .c-tag.add,body.dark .c-tag.del{color:#f0a79e}

@media (max-width:780px){
  .dlg{padding:0}
  .dlg-box{max-height:100vh;border-radius:0}
  .dlg-top{padding:10px 12px;gap:7px;position:relative}
  .dlg-top b+span{max-width:calc(100% - 130px)}
  .dlg-top .dlg-x{position:absolute;top:0;right:2px;width:44px;height:44px;padding:0;font-size:26px}
  .dlg-sp{flex:0 0 100%;height:0}
  .cmp{font-size:12px}
  .cmp td{padding:7px 9px}
  .cmp th{padding:9px 10px;font-size:12.5px}
  .cmpbtn{display:block;margin:9px 0 0}
}

/* ── 규정 목록 (알리오식) ── */
.rlist{border-top:2px solid var(--navy);margin:0 0 6px}
.rl-head{display:flex;align-items:center;gap:12px;flex-wrap:wrap;padding:14px 2px 12px}
.rl-t{font-size:17px;font-weight:800;letter-spacing:-.02em;color:var(--ink)}
.rl-n{margin-left:10px;font-size:12.5px;font-weight:600;color:var(--ink-3);letter-spacing:0}
.rl-n b{color:var(--navy);font-weight:800}
.rl-f{margin-left:auto;display:flex;gap:7px}
.rl-f select{font-family:inherit;font-size:12.5px;color:var(--ink-2);background:var(--panel);
  border:1px solid var(--line);border-radius:6px;padding:5px 9px;cursor:pointer;max-width:190px}
.rl-f select:hover{border-color:var(--navy)}
.rl{margin:0;padding:0;list-style:none;border-top:1px solid var(--line)}
.rl li{border-bottom:1px solid var(--line-2)}
.rl li button{width:100%;display:flex;align-items:center;gap:14px;padding:15px 6px;
  background:none;border:0;text-align:left}
.rl li button:hover{background:var(--accent-soft)}
.rl li button:hover .rl-name{color:var(--navy)}
.rl li button:hover .rl-go{color:var(--navy);transform:translateX(2px)}
.rl-name{font-size:14.5px;font-weight:600;color:var(--ink);line-height:1.45;flex:1;min-width:0}
.rl-v{display:inline-block;margin-left:7px;padding:1px 7px;border-radius:3px;
  background:var(--line-2);color:var(--ink-3);font-size:10.5px;font-weight:700;vertical-align:1px}
.rl-meta{display:flex;align-items:center;gap:18px;flex-shrink:0}
.rl-cat{font-size:11.5px;color:var(--ink-3);white-space:nowrap}
.rl-d{font-size:12.5px;color:var(--ink-2);white-space:nowrap;font-variant-numeric:tabular-nums}
.rl-d i{display:block;font-style:normal;font-size:10.5px;font-weight:700;color:var(--ink-3);letter-spacing:.02em}
.rl-go{flex-shrink:0;font-size:19px;color:var(--line);line-height:1;transition:all .12s}
.rl-empty{padding:40px 6px;text-align:center;color:var(--ink-3);font-size:13px}

/* ── 최근 개정 ── */
.recent{background:var(--panel);border:1px solid var(--line);border-radius:8px;overflow:hidden;margin-bottom:22px}
.recent h3{margin:0;padding:11px 16px;font-size:12.5px;font-weight:700;color:var(--navy);
  border-bottom:1px solid var(--line-2);background:var(--line-2);letter-spacing:.01em}
.recent ul{margin:0;padding:0;list-style:none}
.recent li{border-bottom:1px solid var(--line-2)}
.recent li:last-child{border-bottom:0}
.recent button{width:100%;display:flex;align-items:baseline;gap:10px;padding:9px 16px;background:none;border:0;text-align:left}
.recent button:hover{background:var(--accent-soft)}
.recent .d{font-size:11.5px;color:var(--ink-3);font-variant-numeric:tabular-nums;flex-shrink:0;width:78px}
.recent .n{font-size:13px;color:var(--ink);font-weight:600}
.recent .c{font-size:11px;color:var(--ink-3);margin-left:auto;flex-shrink:0}
.recent .new{display:inline-block;margin-left:6px;padding:0 5px;font-size:9.5px;font-weight:800;
  color:#4a2f07;background:var(--gold);border-radius:2px;vertical-align:1px;letter-spacing:.02em}

/* ── 법령 링크 ── */
a.law{color:var(--accent);text-decoration:none;border-bottom:1px dotted var(--accent)}
a.law:hover{border-bottom-style:solid}

/* ── 알리오 바로가기 ── */
.go{display:inline-flex;align-items:center;gap:3px;padding:2px 9px;border:1px solid var(--line);
  border-radius:99px;font-size:11px;font-weight:600;color:var(--navy);text-decoration:none;
  background:var(--panel);white-space:nowrap;line-height:1.5;flex-shrink:0}
.go:hover{border-color:var(--navy);background:var(--accent-soft)}
.doc-head h2 .go{font-size:12px;margin-left:10px;vertical-align:5px}

/* ── 사규 현황판 ── */
.mapbox{border:1px solid var(--line);border-radius:8px;overflow:auto;margin:0 0 14px}
.mapt{width:100%;border-collapse:collapse;font-size:12.5px;table-layout:fixed;min-width:760px}
.mapt th,.mapt td{border:1px solid var(--line);padding:9px 10px;vertical-align:top}
.mapt thead th{background:var(--line-2);color:var(--navy);text-align:center;font-weight:700;
  padding:9px 8px;line-height:1.45;border-bottom:1px solid var(--line);white-space:nowrap}
.mapt thead th i{display:block;font-style:normal;font-size:15px;font-weight:800;margin-top:1px;
  font-variant-numeric:tabular-nums}
.mapt thead th.ch{background:var(--accent-soft)}
.mapt tbody th.rh{background:var(--line-2);text-align:center;font-weight:700;color:var(--ink);
  line-height:1.4;vertical-align:middle}
.mapt tbody th.rh span{display:block;font-weight:600;font-size:11px;color:var(--ink-3);margin-top:3px}
.mapt td.e{background:var(--line-2);opacity:.45}
.mlink{display:block;width:100%;text-align:left;background:none;border:0;padding:3px 3px;
  font-size:12.5px;color:var(--blue);text-decoration:underline;text-underline-offset:2px;
  line-height:1.5;letter-spacing:-.01em;border-radius:3px}
.mlink:hover{color:var(--navy);background:var(--accent-soft)}
.mapnote{margin:0 0 30px;font-size:11.5px;color:var(--ink-3);line-height:1.85}
.mapnote b{color:var(--ink-2);font-weight:700}

/* ── 목록으로 돌아가기 ── */
.doc-head .m{display:flex;align-items:center;flex-wrap:wrap}
.doc-head .m .m-t{white-space:nowrap}
.doc-head h2 .dh-home{margin-right:10px;vertical-align:4px}
.backbtn{margin-left:auto;display:inline-flex;align-items:center;padding:4px 13px 4px 10px;
  border:1px solid var(--line);background:var(--panel);border-radius:99px;
  font-size:11.5px;font-weight:600;color:var(--ink-2);letter-spacing:-.01em;white-space:nowrap}
.backbtn:hover{border-color:var(--navy);color:var(--navy);background:var(--accent-soft)}

/* ── 세부 조문 페이지의 찾기 박스 ── */
.fxbox{display:inline-flex;align-items:center;gap:4px;margin-left:11px;vertical-align:middle}
.fxbox input{width:124px;border:1px solid var(--line);border-radius:5px;padding:3px 8px;
  font-size:11.5px;color:var(--ink);background:var(--panel);outline:0}
.fxbox input:focus{border-color:var(--navy)}
.fxn{font-size:11px;color:var(--ink-3);font-variant-numeric:tabular-nums;min-width:36px;text-align:center}
.fxn.none{color:#b3261e}
.fxb{width:22px;height:22px;padding:0;border:1px solid var(--line);background:var(--panel);
  border-radius:4px;color:var(--ink-2);font-size:8.5px;line-height:1;
  display:inline-flex;align-items:center;justify-content:center}
.fxb:hover{border-color:var(--navy);color:var(--navy)}
.fxb.off{opacity:.35;pointer-events:none}
span.fx{background:#ffe6a3;border-radius:2px;box-shadow:inset 0 0 0 1px #e9c88a}
span.fx.cur{background:var(--gold);color:#fff;border-radius:2px}
body.dark span.fx{background:#5c4512;color:#fff}
body.dark span.fx.cur{background:var(--gold);color:#1b1206}

/* ── 버전 게시판 ── */
/* 제목·게시판은 화면에 고정하고 조문만 흐르게 한다 */
.doc-top{position:sticky;top:0;z-index:6;background:var(--bg);
  margin:-22px -26px 0;padding:22px 26px 0}
.doc-top>.doc-head{margin-top:0}
.doc-top::after{content:'';display:block;height:14px;
  background:linear-gradient(var(--bg),rgba(255,255,255,0))}
body.dark .doc-top::after{background:linear-gradient(var(--bg),rgba(20,26,36,0))}

.vboard{border:1px solid var(--line);border-radius:8px;overflow:hidden;margin:0 0 16px}
.vboard table{width:100%;border-collapse:collapse;font-size:12.5px;table-layout:fixed}
.vboard .c1{width:7%}
.vboard .c2{width:34%}
.vboard .c3{width:23%}
.vboard .c4{width:16%}
.vboard .c5{width:11%}
.vboard .c6{width:9%}
.vboard th{background:var(--line-2);color:var(--navy);font-weight:700;padding:10px 12px;
  text-align:center;border-bottom:1px solid var(--line);white-space:nowrap;line-height:21px}
.vboard td{padding:10px 12px;border-bottom:1px solid var(--line-2);vertical-align:middle;
  line-height:21px;height:21px;text-align:center;overflow:hidden;text-overflow:ellipsis}
.vboard td.tl,.vboard th.tl{text-align:left}
.vboard td.gb{padding:10px 4px}
.vboard td.gb .tag{margin:0 auto}
.vboard tbody tr:last-child td{border-bottom:0}
.vboard tbody tr{cursor:pointer}
.vboard tbody tr:hover{background:var(--accent-soft)}
.vboard tbody tr.on{background:var(--accent-soft)}
.vboard tbody tr.on .vt{color:var(--navy)}
.vboard .num{color:var(--ink-3);font-variant-numeric:tabular-nums}
.vboard tbody tr.on td:first-child{box-shadow:inset 3px 0 0 var(--navy)}
.vboard .vt{font-weight:600;color:var(--ink)}
.vboard .rv{font-weight:400;color:var(--ink-3);font-size:11.5px}
.vboard .dt{white-space:nowrap;color:var(--ink-2);font-variant-numeric:tabular-nums}
.vboard .vt,.vboard .hc.dim{white-space:nowrap}
.vboard .dim{color:var(--ink-3)}
.tag{display:flex;align-items:center;justify-content:center;width:54px;height:21px;
  border-radius:3px;font-size:10.5px;font-weight:700;white-space:nowrap;letter-spacing:.02em}
.tag.cur{background:var(--navy);color:#fff}
.tag.old{background:var(--line-2);color:var(--ink-3)}
body.dark .tag.cur{color:#0f1620}

/* ── 본문 구분선 ── */
.doc-sep{display:flex;align-items:baseline;gap:10px;margin:0 0 16px;padding-bottom:8px;
  border-bottom:2px solid var(--navy)}
.doc-sep b{font-size:14px;font-weight:800;color:var(--navy);letter-spacing:-.01em}
.doc-sep span{font-size:12px;color:var(--ink-3)}

/* ── 링크 복사 안내 ── */
.linkrow{display:flex;align-items:center;gap:8px;margin-bottom:14px;padding:9px 13px;
  background:var(--accent-soft);border:1px solid var(--line);border-radius:7px;font-size:12px;color:var(--ink-2)}
.linkrow code{font-family:ui-monospace,monospace;font-size:11px;color:var(--ink-3);
  background:var(--panel);padding:2px 6px;border-radius:3px;word-break:break-all}

/* ══ 모바일 전용 — PC 규칙 뒤에 두어 확실히 덮어쓴다 ══ */
@media (max-width:780px){
  /* 머리글을 낮춘다 */
  .doc-head h2 .go{display:inline-block;margin:0 0 0 8px;vertical-align:3px}
  .cmpbtn{display:inline-block;margin:0 0 0 9px;padding:3px 10px}

  /* 게시판: 칸 너비를 글자에 맞추고 카드를 꽉 채운다 */
  .vboard .hc,.vboard .num{display:none}
  .vboard .c1,.vboard .c2,.vboard .c3,.vboard .c4,.vboard .c5,.vboard .c6{width:auto}
  .vboard table{table-layout:auto;width:100%;font-size:11px}
  .vboard th,.vboard td{padding:9px 7px;font-size:11px;overflow:visible;text-overflow:clip}
  .vboard td.tl,.vboard th.tl{padding-left:11px;white-space:normal}
  .vboard td.gb{padding:9px 6px}
  .vboard .dt{white-space:nowrap;letter-spacing:-.02em}
  .vboard .rv{font-size:10.5px}
  .tag{width:46px;height:19px;font-size:9.5px}
}

@media (max-width:780px){
  .brand{padding-right:13px}
  .mapbtn{padding:3px 9px;font-size:11px}
  .mapt{font-size:11.5px;min-width:680px}
  .mapt th,.mapt td{padding:7px 7px}
  .mlink{font-size:11.5px}
  .mapnote{margin-bottom:24px}
}

@media (max-width:780px){
  .rbox-h{padding:9px 12px;gap:6px}
  .rb-n{font-size:12.5px}
  .rb-c{font-size:10.5px;padding:2px 8px}
  .rb-s{font-size:10px}
  .rbox-b{max-height:360px;padding:0 12px}
}

/* ══════════════════════════════════════════════════════════════
   개선의견 접수 — 카드형 게시판
   ══════════════════════════════════════════════════════════════ */
.talkbtn{display:block;width:100%;margin:10px 0 2px;padding:9px 11px;border:1px solid var(--line);
  border-radius:8px;background:var(--panel);color:var(--ink);font:inherit;font-size:13.5px;
  text-align:left;cursor:pointer;line-height:1.4}
.talkbtn:hover{background:var(--accent-soft);border-color:var(--navy)}
.talkbtn.on{background:var(--navy);border-color:var(--navy);color:#fff}
.talkbtn b{font-weight:700;letter-spacing:-.02em}
.talkbtn span{display:block;font-size:11.5px;color:var(--ink-3);margin-top:2px}
.talkbtn.on span{color:#cdd8e8}

/* 카드 묶음 */
.tkwrap{border:1px solid var(--line);border-radius:8px;background:var(--panel);overflow:hidden}
.tkc{border-bottom:1px solid var(--line-2);padding:14px 16px 13px}
.tkc:last-child{border-bottom:0}
.tkc-h{display:flex;align-items:baseline;gap:9px;flex-wrap:wrap}
.tkc-n{font-size:13.5px;font-weight:700;color:var(--ink);letter-spacing:-.02em}
.tkc-d{font-size:11.5px;color:var(--ink-3);font-variant-numeric:tabular-nums}
.tkc-h .sp{flex:1 1 auto}
.tkc-s{font-size:11px;font-weight:700;padding:2px 9px;border-radius:999px;border:1px solid;
  white-space:nowrap;letter-spacing:-.01em}
.s0{background:#f1f5f9;border-color:#dde5ee;color:#55657a}
.s1{background:#eef3fa;border-color:#c6d8ef;color:#28467C}
.s2{background:#eaf6ee;border-color:#bfe2cb;color:#1e6b3a}
.s3{background:#f6f2ee;border-color:#e4d7c8;color:#7a5a32}
body.dark .s0{background:#2a323c;border-color:#3b4653;color:#9fb0c0}
body.dark .s1{background:#22314a;border-color:#38506f;color:#9dc0ea}
body.dark .s2{background:#1f3a29;border-color:#2f5b40;color:#8fd6a9}
body.dark .s3{background:#3a3228;border-color:#54483a;color:#d9bb93}
.tkc-b{margin:8px 0 0;font-size:14.5px;line-height:1.72;white-space:pre-wrap;word-break:break-word;
  color:var(--ink)}
.tkc-x{margin-top:11px;padding:10px 13px 11px;border-left:3px solid var(--sky);
  background:var(--accent-soft);border-radius:0 7px 7px 0}
body.dark .tkc-x{background:#222c38}
.tkc-x + .tkc-x{margin-top:7px}
.tka-h{display:flex;align-items:baseline;gap:8px;flex-wrap:wrap;font-size:12px}
.tka-h b{color:var(--navy);font-weight:800;letter-spacing:-.02em}
body.dark .tka-h b{color:#9dc0ea}
.tka-h i{font-style:normal;color:var(--ink-3);font-variant-numeric:tabular-nums;font-size:11.5px}
.tka-b{margin:5px 0 0;font-size:14px;line-height:1.7;white-space:pre-wrap;word-break:break-word;
  color:var(--ink-2)}
.tkc-f{display:flex;align-items:center;gap:6px;flex-wrap:wrap;margin-top:11px;padding-top:10px;
  border-top:1px dashed var(--line)}
.tkc-f .lb{font-size:11.5px;color:var(--ink-3);margin-right:1px}
.tkc-f .sp{flex:1 1 auto}
.tkst{font-size:11.5px;padding:3px 10px;border-radius:999px;border:1px solid var(--line);
  background:var(--panel);color:var(--ink-3);cursor:pointer;line-height:1.5}
.tkst:hover{border-color:var(--navy);color:var(--navy)}
.tkst.on{background:var(--navy);border-color:var(--navy);color:#fff;font-weight:700}
.tkre{font-size:12px;padding:4px 12px;border-radius:7px;border:1px solid var(--navy);
  background:var(--panel);color:var(--navy);font-weight:700;cursor:pointer}
.tkre:hover{background:var(--accent-soft)}

.tkempty{text-align:center;color:var(--ink-3);font-size:13.5px;padding:48px 14px;line-height:1.8}
.tkempty b{display:block;color:var(--ink-2);font-size:14.5px;margin-bottom:6px}

/* 쓰는 칸 */
.tkform{margin-top:14px;border:1px solid var(--line);border-radius:8px;background:var(--panel);
  padding:13px 16px 14px}
.tkform .tkrt{font-size:12.5px;color:var(--ink-3);margin:0 0 10px}
.tkform .tkrt b{color:var(--ink)}
.tkf1{display:flex;gap:8px;align-items:center;margin-bottom:8px;flex-wrap:wrap}
.tkf1 input{flex:0 0 200px;max-width:100%;padding:7px 10px;border:1px solid var(--line);
  border-radius:6px;background:var(--bg);color:var(--ink);font:inherit;font-size:13.5px}
.tkf1 input:focus{outline:none;border-color:var(--blue)}
.tkf1 label{font-size:12.5px;color:var(--ink-3)}
.tkf1 .hint{font-size:12px;color:var(--ink-3)}
.tkta{width:100%;box-sizing:border-box;min-height:78px;resize:vertical;padding:9px 11px;
  border:1px solid var(--line);border-radius:7px;background:var(--bg);color:var(--ink);
  font:inherit;font-size:14px;line-height:1.7}
.tkta:focus{outline:none;border-color:var(--blue)}
.tkbar{display:flex;gap:8px;align-items:center;margin-top:9px;flex-wrap:wrap}
.tkbar .sp{flex:1 1 auto}
.tksend{padding:8px 18px;border:1px solid var(--navy);border-radius:7px;background:var(--navy);
  color:#fff;font:inherit;font-size:13.5px;font-weight:700;cursor:pointer}
.tksend:disabled{opacity:.5;cursor:default}
.tkcan{padding:8px 13px;border:1px solid var(--line);border-radius:7px;background:var(--panel);
  color:var(--ink-2);font:inherit;font-size:13.5px;cursor:pointer}
.tkmod{padding:5px 11px;border:1px solid var(--line);border-radius:999px;background:var(--panel);
  color:var(--ink-3);font:inherit;font-size:12px;cursor:pointer}
.tkmod.on{background:var(--navy);border-color:var(--navy);color:#fff;font-weight:700}
/* 카드 안에서 답변을 쓰는 칸 */
.tkrf{margin-top:10px;padding-top:11px;border-top:1px dashed var(--line)}
@media (max-width:780px){
  .tkc{padding:12px 13px 11px}
  .tkf1 input{flex:1 1 150px}
  .tkf1 .hint{flex:1 1 100%}
}

/* ── 안내문: 점 목록, 줄바꿈은 화면 너비에 맡긴다 ─── */
.note-h{display:block;margin:0 0 7px}
.note-l{margin:0;padding:0;list-style:none}
.note-l li{position:relative;padding:0 0 0 15px;margin:0 0 5px;
  line-height:1.75;word-break:keep-all;overflow-wrap:break-word}
.note-l li:last-child{margin-bottom:0}
.note-l li::before{content:"\2022";position:absolute;left:3px;top:0;color:var(--ink-3)}

/* ── 방문자 집계: 오른쪽 위 건수 자리 ─────────── */
.cnt.cnt-hit{font-variant-numeric:tabular-nums;letter-spacing:.01em;white-space:nowrap}
.cnt.cnt-hit b{font-weight:700;color:var(--ink);margin-left:4px}
.cnt.cnt-hit i{font-style:normal;margin-left:10px}
.cnt.cnt-old{opacity:.45}
.cnt.cnt-hit{transition:opacity .25s}
.tkkey{display:inline-flex;gap:6px;align-items:center;margin-left:8px;flex-wrap:wrap}
.tkkey input{width:150px;padding:5px 9px;border:1px solid var(--line);border-radius:7px;
  background:var(--bg);color:var(--ink);font:inherit;font-size:12.5px}
.tkkey input:focus{outline:none;border-color:var(--blue)}

/* 말머리 칸 — 기호 폭이 달라도 둘째 줄이 첫 글자에 맞게 떨어진다 */
.artbody .ln.mkln{display:flex;align-items:flex-start;text-indent:0}
.artbody .ln.mkln>.mk{flex:0 0 auto;margin-right:.3em;white-space:pre}
.artbody .ln.mkln>.tx{flex:1 1 auto;min-width:0}

/* 신구대조표를 잠시 닫아 둔 규정의 표시 */
.cmpbtn.cmpbtn-off{color:var(--ink-3);border-style:dashed;cursor:default;opacity:.75}

/* 신구대조표 안의 표 비교 — 바뀐 칸만 짚는다 */
.cmp .t-cmp{width:100%;border-collapse:collapse;font-size:12.5px;margin:2px 0}
.cmp .t-cmp td{border:1px solid var(--line);padding:3px 5px;vertical-align:top;word-break:break-word}
.cmp .t-cmp tr.t-gap td{border:0;background:repeating-linear-gradient(135deg,transparent,transparent 5px,var(--line) 5px,var(--line) 6px);height:10px;padding:0}
.cmp .t-cmp td.t-hot{background:var(--hl-bg,#fff3cd);font-weight:600}
.cmp .t-cmp tr.t-del td{text-decoration:line-through;opacity:.65}
.cmp .t-cmp tr.t-add td{background:var(--add-bg,#e7f5ec)}

/* 가로로 넓은 별표가 있는 사규 안내 — 그 사규에만 붙는다 */
.widenote{
  margin:10px 0 0; padding:9px 12px;
  font-size:13px; line-height:1.55; color:var(--ink-2);
  background:var(--warn-bg); border:1px solid var(--line);
  border-radius:8px;
}
.widenote .go{ font-size:13px; }

/* 넓은 표는 표만 옆으로 민다. 쪽 전체가 밀려 왼쪽이 잘리지 않게 */
.artbody table,.hit-txt table{display:block;max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border:0}
.artbody table br,.hit-txt table br{line-height:1.7}
.c-fold{text-align:center;color:var(--ink-3)!important;font-size:12px;background:var(--line-2)!important;padding:6px!important}
.cmp td.c-wide{padding:8px}
.c-full .c-tag{display:block;margin:2px 4px 8px;padding:0;border:0;background:none}
.c-full table{display:block;max-width:100%;overflow-x:auto;-webkit-overflow-scrolling:touch;border-collapse:collapse;margin:4px 0}
.c-full table td{min-width:58px;word-break:keep-all;border:1px solid var(--line);padding:4px 6px}
.cmp .t-cmp th{position:static;padding:3px 6px;font-size:11px;white-space:nowrap;background:var(--line-2);color:var(--ink-3);text-align:center;border:1px solid var(--line)}
.cmp .t-stack td{min-width:52px}
.cmp .t-cmp tr.t-skip td{text-align:center;color:var(--ink-3);font-size:11.5px;background:var(--line-2)}
@media (max-width:780px){ .art th,.art td,.hit-txt th,.hit-txt td{min-width:38px} }
.art td.tw,.hit-txt td.tw{min-width:104px}
.cmp .t-cmp td.t-hot{font-weight:400}
.w-cut{font-style:normal;color:var(--ink-3);font-size:11px}
@media (max-width:780px){ .doc-top{margin-left:0;margin-right:0;padding-left:0;padding-right:0} }
"""

_JS = r"""(function(){
"use strict";
var U=DATA.units, REGS=DATA.regs, EXC=DATA.excluded||[];
var CATS=[]; (function(){var seen={};REGS.forEach(function(r){if(!seen[r.cat]){seen[r.cat]=1;CATS.push(r.cat);}});})();
var byKey={}; U.forEach(function(u){ (byKey[u.rkey]=byKey[u.rkey]||[]).push(u); });

/* 규정명 → 그 규정의 모든 버전(최신순) */
var byReg={};
REGS.forEach(function(r){ (byReg[r.reg]=byReg[r.reg]||[]).push(r); });
Object.keys(byReg).forEach(function(k){
  byReg[k].sort(function(a,b){ return a.date<b.date?1:(a.date>b.date?-1:0); });
});
var ALIO_LIST = DATA.alioList || 'https://www.alio.go.kr/item/itemOrganList.do?apbaId=C1410&reportFormRootNo=21110';
function alioOf(reg){
  var vs=byReg[reg]||[];
  for(var i=0;i<vs.length;i++){ if(vs[i].alio) return vs[i].alio; }
  return ALIO_LIST;
}
/* ── 조문 계층 들여쓰기 ──────────────────────────────────────────
   줄머리 기호로 단계를 매긴다.  항 ①  >  호 1.  >  목 가.  >  세목 1)
   표(<table> …) 안은 건드리지 않는다.                                 */
var LV = [
  [/^[\u3141\u25a1]\s/, 1],                  /* ㅁ □              지침류 큰 묶음 */
  [/^[\u2460-\u2473]/, 1],                 /* ① ② ③ … ⑳        항   */
  [/^\(?\d{1,2}\s*[.]\s/, 2],              /* 1.  2.            호   */
  [/^[\u3147\u25cb\u25cf\u25e6]\s/, 3],         /* ㅇ ○ ● ◦          지침류 항목 */
  [/^[가-힣]\s*[.]\s/, 3],                 /* 가. 나. 다.        목   */
  [/^\(?\d{1,2}\s*\)\s/, 4],               /* 1)  (1)           세목 */
  [/^[-\u2013\u2014]\s/, 4],                   /* -  –              지침류 세목 */
  [/^[가-힣]\s*\)\s/, 5],                  /* 가) 나)                 */
  [/^[\u00b7\u2022\u25aa]\s?/, 5]                /* ·  •  ▪           가장 안쪽 */
];
function levelOf(s){
  for(var i=0;i<LV.length;i++) if(LV[i][0].test(s)) return LV[i][1];
  return -1;                                /* 기호 없음 */
}
/* 한글 원본의 글자 너비(한글 2, 영문 1) */
function lnW(t){
  var n=0;
  for(var i=0;i<t.length;i++) n += (t.charCodeAt(i) >= 0x1100 ? 2 : 1);
  return n;
}
var LN_END = /[.!?:>\u2026\u300d\u300f\u3011]$/;   /* 문장이 끝난 표시 */
function plainOf(s){ return s.replace(/<[^>]*>/g,'').replace(/\s+/g,' ').trim(); }

var PAGENO = /^[-\u2010-\u2015\u2212]\s*\d{1,3}\s*[-\u2010-\u2015\u2212]$/;

/* 말머리(ㅇ, -, ·, 1., 가. …)를 따로 칸에 담는다.
   기호마다 폭이 달라서 text-indent 하나로는 둘째 줄이 글자에 안 맞는다.
   기호 칸을 두고 나머지를 옆에 붙이면 폭과 상관없이 맞는다. */
var MK_HEAD = /^(\s*(?:[\u3141\u25a1\u3147\u25cb\u25cf\u25e6\u00b7\u2022\u25aa\u2013\u2014-]|[\u2460-\u2473]|\(?\d{1,2}\s*[.)]|[가-힣]\s*[.)])\s*)/;
function mkLine(lv, s){
  if(lv < 0) return '<p class="ln lv' + lv + '">' + s + '</p>';
  var m = MK_HEAD.exec(s.replace(/^(<[^>]+>)+/, ''));
  if(!m || !m[1].trim()) return '<p class="ln lv' + lv + '">' + s + '</p>';
  var cut = s.indexOf(m[1]);
  if(cut < 0) return '<p class="ln lv' + lv + '">' + s + '</p>';
  var head = s.slice(0, cut + m[1].length), rest = s.slice(cut + m[1].length);
  if(!rest) return '<p class="ln lv' + lv + '">' + s + '</p>';
  return '<p class="ln mkln lv' + lv + '"><span class="mk">' + head.replace(/\s+$/, '') +
         '</span><span class="tx">' + rest + '</span></p>';
}

function indentBody(html){
  var lines = html.split('\n'), out = [], depth = 0, last = 0, buf = [];
  function flushTable(){ if(buf.length){ out.push(buf.join('\n')); buf=[]; prevIdx=-1; } }

  /* 이 조문에서 가장 긴 줄을 재어 '꽉 찬 줄'의 기준을 잡는다.
     원본의 오른쪽 여백에서 끊긴 줄만 다음 줄과 잇기 위해서다. */
  var maxW = 0;
  for(var j=0;j<lines.length;j++){
    var t = lines[j].trim();
    if(!t || t.indexOf('<table')>=0 || t.indexOf('</table>')>=0 || t.indexOf('<t')===0) continue;
    var ww = lnW(plainOf(t));
    if(ww > maxW) maxW = ww;
  }
  var FULL = Math.max(40, maxW - 16);     /* 오른쪽 여백이 들쭉날쭉해 여유를 둔다 */

  var prevIdx = -1, prevPlain = '', prevSp = false;
  for(var i=0;i<lines.length;i++){
    var raw = lines[i], s = raw.trim();
    /* 원본 쪽바닥의 쪽수(- 12 -)는 문장 한가운데를 끊어 놓는다. 표 밖에서만 뺀다. */
    if(depth === 0 && PAGENO.test(s)) continue;
    if(depth > 0){                            /* 표 안 */
      buf.push(raw);
      depth += (raw.split('<table').length-1) - (raw.split('</table>').length-1);
      if(depth<=0){ depth=0; flushTable(); }
      continue;
    }
    if(s.indexOf('<table')>=0){
      buf.push(raw);
      depth = (raw.split('<table').length-1) - (raw.split('</table>').length-1);
      if(depth<=0){ depth=0; flushTable(); }
      continue;
    }
    if(!s){ prevIdx=-1; continue; }           /* 빈 줄은 문단을 끊는다 */
    var endsSp = /[ \t\u00a0]$/.test(raw);     /* 원본이 낱말 사이에서 끊겼는지 */
    var plain = plainOf(s);

    var lv = levelOf(plain);
    if(lv < 0){
      /* 기호가 없고, 앞 줄이 여백까지 꽉 찬 채 문장이 안 끝났으면 같은 문단이다 */
      if(prevIdx >= 0 && lnW(prevPlain) >= FULL && !LN_END.test(prevPlain)){
        /* 낱말 사이에서 끊겼으면 빈칸을 넣고, 글자 사이에서 끊겼으면 그냥 붙인다 */
        (function(add, gap){
          /* 기호가 있는 줄은 <span class="tx"> 안에 넣어야 한다.
             <p>가 flex 라서 밖에 두면 따로 떨어진 칸이 되어 두 단으로 갈라진다. */
          var t = out[prevIdx];
          out[prevIdx] = /<\/span><\/p>$/.test(t)
            ? t.replace(/<\/span><\/p>$/, function(){ return gap + add + '</span></p>'; })
            : t.replace(/<\/p>$/, function(){ return gap + add + '</p>'; });
        })(s, prevSp ? ' ' : '');
        prevPlain = plain; prevSp = endsSp;
        continue;
      }
      lv = last;                              /* 기호 없는 줄은 앞 단계를 잇는다 */
    } else last = lv;
    out.push(mkLine(lv, s));
    prevIdx = out.length-1; prevPlain = plain; prevSp = endsSp;
  }
  flushTable();
  return out.join('\n');
}

function goLink(reg,label){
  return '<a class="go" href="'+esc(alioOf(reg))+'" target="_blank" rel="noopener" '+
         'title="알리오 공시 페이지에서 한글 원본 내려받기">'+(label||'알리오 원문')+' &#8599;</a>';
}

var $=function(s){return document.querySelector(s);};
var esc=function(s){return String(s==null?'':s).replace(/[&<>"]/g,function(c){return{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c];});};
var state={q:'',cat:'',kind:'',reg:'',cur:true,sort:'date',fx:'',map:false,talk:false};

/* 규정명 → 그 규정의 현행 rkey */
var regIndex={};
(function(){
  var ORG=normReg(DATA.org||'한국스포츠레저(주)');
  function put(k,r){ if(!k||k.length<4) return;
    if(!regIndex[k] || (r.cur && !regIndex[k].cur)) regIndex[k]=r; }
  REGS.forEach(function(r){
    var k=normReg(r.reg);
    put(k,r);
    if(ORG && k.indexOf(ORG)===0) put(k.slice(ORG.length),r);   // 기관명 떼고도 등록
  });
})();
function lookupReg(name){
  var k=normReg(name);
  if(k.length<4) return null;
  if(regIndex[k]) return regIndex[k];
  for(var kk in regIndex){                                       // 꼬리 일치 허용
    if(kk.length>=k.length && kk.slice(-k.length)===k) return regIndex[kk];
  }
  return null;
}
function normReg(s){ return String(s||'').replace(/[\s·ㆍ()（）「」]/g,''); }

/* 조문 고유 주소: #규정명/23  ·  #규정명/별표10 */
function hashFor(u){
  var tail;
  if(u.kind==='조문' && u.no!=null) tail=u.no+(u.sub?'-'+u.sub:'');
  else tail=u.label.replace(/\s*\(\d+\/\d+\)$/,'').replace(/\s+/g,'');
  return '#'+encodeURIComponent(u.reg)+'/'+encodeURIComponent(tail);
}
function findByHash(h){
  h=decodeURIComponent(String(h||'').replace(/^#/,''));
  if(!h) return null;
  var i=h.lastIndexOf('/'); if(i<0) return null;
  var rq=normReg(h.slice(0,i)), tq=h.slice(i+1).replace(/\s+/g,'');
  var best=null;
  for(var j=0;j<U.length;j++){
    var u=U[j];
    if(normReg(u.reg)!==rq) continue;
    var t = (u.kind==='조문'&&u.no!=null) ? (u.no+(u.sub?'-'+u.sub:'')) :
            u.label.replace(/\s*\(\d+\/\d+\)$/,'').replace(/\s+/g,'');
    if(t===tq && (!best || u.cur)) best=u;
  }
  return best;
}
function shareUrl(u){
  return location.origin==='null'
    ? location.href.split('#')[0]+hashFor(u)
    : location.origin+location.pathname+hashFor(u);
}

/* ───── 검색 ───── */
// "인사규정 23조", "복무규정 제33조" 같은 입력에서 조 번호를 분리
function parseQ(q){
  var art=null;
  var m=q.match(/제?\s*(\d+)\s*조(?:\s*의\s*(\d+))?/);
  if(m){art={no:+m[1],sub:m[2]?+m[2]:null}; q=q.replace(m[0],' ');}
  var terms=q.split(/\s+/).map(function(t){return t.trim();}).filter(function(t){return t.length>0;});
  return {terms:terms,art:art};
}
function score(u,p,loose){
  var s=0, hay=u.text, lab=u.label, reg=u.reg;
  if(p.art){
    if(u.no!==p.art.no) return -1;
    if(p.art.sub && (u.sub||null)!==p.art.sub) return -1;
    s+=400;
  }
  var miss=0;
  for(var i=0;i<p.terms.length;i++){
    var t=p.terms[i];
    var inReg=reg.indexOf(t)>=0, inLab=lab.indexOf(t)>=0, inTxt=hay.indexOf(t)>=0;
    if(!inReg&&!inLab&&!inTxt){                     // 기본은 AND
      if(!loose) return -1;
      miss++; continue;
    }
    if(inReg) s+=120;
    if(inLab) s+=90;
    if(inTxt){
      var c=hay.split(t).length-1;
      s+=20+Math.min(c,8)*4;
    }
  }
  if(loose && miss>=p.terms.length) return -1;      // 하나도 못 맞추면 제외
  if(u.kind==='조문') s+=12;
  if(u.cur) s+=30;
  return s - miss*60;
}
function runPass(p,loose){
  var out=[];
  for(var i=0;i<U.length;i++){
    var u=U[i];
    if(state.cat && u.cat!==state.cat) continue;
    if(state.kind && u.kind!==state.kind) continue;
    if(state.cur && !u.cur) continue;
    var sc=(p.terms.length||p.art)?score(u,p,loose):0;
    if(sc<0) continue;
    out.push([sc,u]);
  }
  out.sort(function(a,b){ return b[0]-a[0] || a[1].id-b[1].id; });
  return out.map(function(x){return x[1];});
}
function search(){
  var p=parseQ(state.q);
  var active=(state.q.trim()||state.kind||state.cat);
  var hits=runPass(p,false), loose=false;
  if(!hits.length && p.terms.length>1){            // 모두 든 조문이 없으면 느슨하게
    hits=runPass(p,true); loose=hits.length>0;
  }
  return {hits:hits,p:p,active:!!active,loose:loose};
}

/* ───── 하이라이트 / 발췌 ───── */
function hi(text,terms){
  return hiHtml(esc(text), terms);
}
/* 이미 태그가 섞인 글에 형광펜을 칠한다.
   태그 안쪽(<td colspan=2> 의 2 같은 것)은 건드리지 않는다.
   건드리면 태그가 깨져 화면에 <td></td> 가 글자로 보인다. */
function hiHtml(html, terms){
  if(!terms || !terms.length) return html;
  var parts = String(html).split(/(<[^>]*>)/);
  for(var i=0;i<parts.length;i++){
    if(i % 2) continue;                       /* 홀수 칸은 태그 그대로 둔다 */
    var h = parts[i];
    terms.forEach(function(t){
      if(!t) return;
      h = h.replace(new RegExp(t.replace(/[.*+?^${}()|[\]\\]/g,'\\$&'),'g'),
                    function(m){ return '\u0001'+m+'\u0002'; });
    });
    parts[i] = h.replace(/\u0001/g,'<mark>').replace(/\u0002/g,'</mark>');
  }
  return parts.join('');
}
/* 「인사규정」 → 우리 페이지 내부로, 「근로기준법」 → 국가법령정보센터로 */
function linkify(html){
  return html.replace(/「([^」<>]{2,40})」/g, function(m, name){
    var hit = lookupReg(name);
    if(hit) return '「<a class="law" href="#" data-goreg="'+esc(hit.rkey)+'">'+esc(name)+'</a>」';
    if(/(법|법률|령|규칙|조약|협약|헌법)$/.test(name.replace(/\s*시행(령|규칙)$/,'$&')))
      return '「<a class="law" target="_blank" rel="noopener" href="https://www.law.go.kr/LSW/lsSc.do?query='
             +encodeURIComponent(name)+'">'+esc(name)+'</a>」';
    return m;
  });
}

/* 잘린 조각에 반쪽짜리 태그가 남지 않게 다듬는다.
   표가 중간에서 끊겼으면 표 자체를 들어낸다 — 미리보기에 깨진 격자를 보이느니 낫다 */
/* 잘린 조각의 표 태그 짝을 맞춘다.
   짝 없는 닫는 태그는 버리고, 끝에 남은 열린 태그는 닫아 준다.
   짝이 안 맞으면 뒤따르는 상자까지 표 안으로 빨려 들어간다. */
function balanceTags(s){
  var RE=/<(\/?)(table|thead|tbody|tr|th|td)\b[^>]*>/g;
  var out='', stack=[], pos=0, m;
  while((m=RE.exec(s))){
    out += s.slice(pos, m.index);
    pos = RE.lastIndex;
    var tag = m[2];
    if(m[1] === '/'){
      var k = stack.lastIndexOf(tag);
      if(k < 0) continue;                       /* 짝 없는 닫는 태그는 버린다 */
      while(stack.length > k+1) out += '</' + stack.pop() + '>';
      out += m[0]; stack.pop();
    }else{
      if(tag !== 'table' && stack.indexOf('table') < 0){ out += '<table>'; stack.push('table'); }
      out += m[0]; stack.push(tag);
    }
  }
  out += s.slice(pos);
  while(stack.length) out += '</' + stack.pop() + '>';
  return out;
}
function tidySnip(s){
  s = s.replace(/<[^>]*$/, '');                 /* 끝에 걸린 반쪽 태그 */
  s = balanceTags(s);
  return s.replace(/\n{3,}/g,'\n\n').trim();
}
function snip(text,terms,len,fromStart){
  len=len||300;
  if(fromStart || !terms.length || text.length<=len)
    return tidySnip(text.slice(0,len))+(text.length>len?'\n…':'');
  var at=-1;
  for(var i=0;i<terms.length;i++){var k=text.indexOf(terms[i]); if(k>=0&&(at<0||k<at)) at=k;}
  if(at<0) return tidySnip(text.slice(0,len))+' …';
  var s=Math.max(0,at-90), e=Math.min(text.length,s+len);
  return (s>0?'… ':'')+tidySnip(text.slice(s,e))+(e<text.length?' …':'');
}
/* 변환기가 넣은 표 태그만 되살린다. rowspan/colspan 숫자 외에는 허용하지 않는다. */
var TBL_RE = /&lt;(\/?)(table|thead|tbody|tr|th|td)((?:\s+(?:rowspan|colspan)=\d{1,3})*)\s*&gt;/g;
function liveTables(html){
  return html.replace(TBL_RE, function(m, slash, tag, attrs){
    return '<' + slash + tag + attrs + '>';
  }).replace(/<td([^>]*)>(?=[^<]{9})/g, '<td$1 class="tw">').replace(/(<td[^>]*>)([^<]{40,})(?=<\/td>)/g, function(m, td, tx){
    /* 한 칸에 몰린 항목을 기호마다 줄을 바꿔 보여 준다 */
    return td + tx.replace(/\s+(?=[\u25e6\u2022\u2460-\u2473]\s?\S)/g, '<br>')
                  .replace(/\s+(?=[-*\u203b]\s\S)/g, function(x){ return /[\u25e6\u2022]/.test(tx) ? '<br>' : x; });
  });
}

function mdTable(t){
  return t.replace(/((?:^\|.*\|[ \t]*\n?)+)/gm,function(blk){
    var rows=blk.trim().split('\n').filter(function(r){return /^\|/.test(r)&&!/^\|[\s\-|:]+\|$/.test(r);});
    if(rows.length<1) return blk;
    var html='<div class="tscroll"><table>';
    rows.forEach(function(r,i){
      var cells=r.replace(/^\||\|$/g,'').split('|');
      var tag=i===0?'th':'td';
      html+='<tr>'+cells.map(function(c){return '<'+tag+'>'+c.trim()+'</'+tag+'>';}).join('')+'</tr>';
    });
    return html+'</table></div>';
  });
}
function cite(u){
  return u.reg+' '+u.label.replace(/\(.*$/,'').replace(/\s*\(\d+\/\d+\)$/,'');
}

/* ───── 렌더 ───── */
/* 켜진 조건에 음영을 입힌다 */
function syncChips(){
  var cs=document.querySelectorAll('.searchbar .chip');
  for(var i=0;i<cs.length;i++){
    var b=cs[i], d=b.dataset, on=false;
    if(d.kind!==undefined) on=(state.kind===d.kind);
    else if(d.old!==undefined) on=!state.cur;
    b.classList.toggle('on', on);
  }
  var any = !!(state.kind || !state.cur || state.cat || state.q);
  var r=$('#resetbtn'); if(r) r.classList.toggle('dim', !any);
}

function render(){
  syncChips();
  renderSide();
  /* 세부 조문 페이지와 현황판에서는 위 검색창을 쓰지 않는다 */
  document.body.classList.toggle('docview', !!state.reg || state.map || state.talk);
  var mb=$('#mapbtn'); if(mb) mb.classList.toggle('on', !!state.map);
  if(state.talk){ renderTalk(); return; }
  if(state.map){ renderMap(); return; }
  if(state.reg){ renderDoc(); return; }
  var r=search();
  var nreg={}, nr=0;
  r.hits.forEach(function(u){ if(!nreg[u.rkey]){ nreg[u.rkey]=1; nr++; } });
  if(r.active && r.hits.length){
    $('#cnt').textContent = '규정 ' + nr + '개 · 조문 ' + r.hits.length.toLocaleString('ko-KR') + '건';
    $('#cnt').classList.remove('cnt-hit');
  }else{
    showHit();          /* 찾는 중이 아니면 방문자수를 보여준다 */
  }
  if(!r.active){ renderHome(); return; }
  if(!r.hits.length){
    $('#body').innerHTML='<div class="inner"><div class="empty"><strong>결과가 없습니다</strong>'+
      '다른 낱말로 찾아보세요. 두 낱말을 띄어 쓰면 둘 다 들어간 조문만 나옵니다.</div></div>';
    $('#body').scrollTop=0;
    return;
  }
  var terms=r.p.terms, h=['<div class="inner">'];
  if(r.loose) h.push('<div class="note" style="background:#f8fafc;border-color:#cbd5e1;border-left-color:#475569;color:#334155">',
    '넣으신 낱말을 <b>모두</b> 포함하는 조문은 없습니다. 일부만 포함하는 조문을 관련도 순으로 보여드립니다.</div>');
  /* 한 사규는 한 상자에 담고, 상자 안에서만 스크롤한다.
     여러 사규를 가로질러 보는 질의에서 사규끼리 견주기 쉽도록. */
  var order=[], grp={};
  r.hits.slice(0,250).forEach(function(u){
    if(!grp[u.rkey]){ grp[u.rkey]=[]; order.push(u.rkey); }
    grp[u.rkey].push(u);
  });
  order.forEach(function(k){
    var us=grp[k], u0=us[0];
    h.push('<div class="rbox"><div class="rbox-h">',
      '<button class="rb-n" data-sreg="',esc(k),'" title="이 사규의 전문을 봅니다">',esc(u0.reg),'</button>',
      goLink(u0.reg,'알리오'),
      '<span class="rb-m">',esc(u0.date),' ',esc(u0.rev),' · ',esc(u0.cat.replace(/^\d+\.\s*/,'')),
        (u0.cur?'':' · <b class="ov">구버전</b>'),'</span>',
      '<span class="rb-r">',
        (us.length>1 ? '<span class="rb-s">관련도순 정렬</span>' : ''),
        '<span class="rb-c">조문 ',us.length,'개</span>',
      '</span>',
      '</div><div class="rbox-b">');
    us.forEach(function(u){
      var tx = hiHtml(linkify(liveTables(mdTable(esc(snip(u.text,terms,u.kind==='별표'?1400:300,u.kind==='별표'))))),terms);
      h.push('<div class="hit">',
        '<p class="hit-lab">',hi(u.label,terms),'</p>',
        '<div class="hit-txt">',tx,'</div>',
        '<div class="hit-act">',
          '<button class="mini" data-open="',u.id,'">규정 전문에서 보기</button>',
          '<button class="mini" data-cite="',u.id,'">조항 복사</button>',
          '<button class="mini" data-full="',u.id,'">본문 복사</button>',
        '</div></div>');
    });
    h.push('</div></div>');
  });
  if(r.hits.length>250) h.push('<div class="empty">상위 250건만 표시했습니다. 낱말을 더 넣어 범위를 좁혀 보세요.</div>');
  h.push('</div>');
  $('#body').innerHTML=h.join('');
  /* 표·서식 조각은 브라우저가 미리보기를 통째로 걸러 내기도 한다. 빈칸으로 두지 않는다 */
  var tts=$('#body').querySelectorAll('.rbox .hit-txt');
  for(var ti=0;ti<tts.length;ti++){
    if(!tts[ti].textContent.trim())
      tts[ti].innerHTML='<span class="nobody">표·서식으로만 이루어진 조각이라 미리보기가 없습니다. 아래 ‘규정 전문에서 보기’로 확인하세요.</span>';
  }
  $('#body').scrollTop=0;
}

var QUICK=['여비 숙박비','연차휴가','경조사 휴가','법인카드','출장','징계','겸직 외부강의','복무 근무시간','채용','성과급'];

function recentPanel(){
  var cur=REGS.filter(function(r){return r.cur && r.date;});
  cur.sort(function(a,b){ return a.date<b.date?1:(a.date>b.date?-1:0); });
  var top=cur.slice(0,8);
  if(!top.length) return '';
  var newest=top[0].date;
  var h=['<div class="recent"><h3>최근 시행된 규정</h3><ul>'];
  top.forEach(function(r){
    h.push('<li><button data-reg="',esc(r.rkey),'">',
      '<span class="d">',esc(r.date),'</span>',
      '<span class="n">',esc(r.reg),(r.date===newest?'<span class="new">최신</span>':''),'</span>',
      '<span class="c">',esc(r.cat.replace(/^\d+\.\s*/,'')),'</span>',
      '</button></li>');
  });
  h.push('</ul></div>');
  return h.join('');
}

function regList(){
  var rows = REGS.filter(function(r){ return r.cur; });
  if(state.cat) rows = rows.filter(function(r){ return r.cat===state.cat; });
  if(state.sort==='name') rows.sort(function(a,b){ return a.reg.localeCompare(b.reg,'ko'); });
  else rows.sort(function(a,b){ return a.date<b.date?1:(a.date>b.date?-1:0); });

  var h=['<div class="rlist">',
    '<div class="rl-head">',
      '<div class="rl-t">내부규정<span class="rl-n">Total <b>',rows.length,'</b></span></div>',
      '<div class="rl-f">',
        '<select id="fcat"><option value="">전체 분류</option>',
          CATS.map(function(c){
            return '<option value="'+esc(c)+'"'+(state.cat===c?' selected':'')+'>'+esc(c)+'</option>';
          }).join(''),
        '</select>',
        '<select id="fsort">',
          '<option value="date"'+(state.sort==='date'?' selected':'')+'>제·개정일순</option>',
          '<option value="name"'+(state.sort==='name'?' selected':'')+'>가나다순</option>',
        '</select>',
      '</div>',
    '</div>',
    '<ul class="rl">'];
  if(!rows.length) h.push('<li class="rl-empty">해당 분류에 현행 규정이 없습니다.</li>');
  rows.forEach(function(r){
    var vs=(byReg[r.reg]||[]).length;
    h.push('<li><button data-reg="',esc(r.rkey),'">',
      '<span class="rl-name">',esc(r.reg),
        (vs>1?'<span class="rl-v">'+vs+'건</span>':''),'</span>',
      '<span class="rl-meta">',
        '<span class="rl-cat">',esc(r.cat.replace(/^\d+\.\s*/,'')),'</span>',
        '<span class="rl-d"><i>제·개정일</i>',esc(r.date),'</span>',
      '</span>',
      '<span class="rl-go">&#8250;</span>',
      '</button></li>');
  });
  h.push('</ul></div>');
  return h.join('');
}

function renderHome(){
  var nReg=REGS.filter(function(r){return r.cur;}).length;
  var nArt=U.filter(function(u){return u.kind==='조문'&&u.cur;}).length;
  $('#body').innerHTML='<div class="inner">'+
    '<div class="note">'+
      '<b class="note-h">&#128680; 사용하기 전에 확인하세요.</b>'+
      '<ul class="note-l">'+
        '<li>이 페이지는 한글 원본을 자동 변환하였으며 키워드 중심으로 규정을 검색할 때 사용하는 검색용 사본입니다. 두 단어 이상 검색하시면 더 정확히 검색하실 수 있습니다.</li>'+
        '<li>사규 목록은 매일 오전 8시 자동 업데이트 됩니다.</li>'+
      '</ul>'+
    '</div>'+
    '<h2 class="home-h">사규 조문 검색</h2>'+
    '<p class="home-p">현행 규정 '+nReg+'건, 조문 '+nArt.toLocaleString('ko-KR')+'개를 조 단위로 찾습니다. '+
      '낱말을 넣으면 해당 조문이, <span class="kbd">인사규정 23조</span>처럼 넣으면 그 조문이 바로 나옵니다.</p>'+
    '<div class="tools" style="margin:0 0 26px">'+
      QUICK.map(function(q){return '<button class="chip" data-q="'+esc(q)+'">'+esc(q)+'</button>';}).join('')+
    '</div>'+
    regList()+
    '<p class="home-p" style="margin-top:22px;font-size:12.5px;color:var(--ink-3)">'+
      '검색창 단축키 <span class="kbd">/</span> · 초기화 <span class="kbd">Esc</span> · '+
      '규정명을 누르면 과거 개정본까지 함께 볼 수 있습니다.</p>'+
    '</div>';
  $('#body').scrollTop=0;
  var fc=$('#fcat'), fs=$('#fsort');
  if(fc) fc.onchange=function(){ state.cat=this.value; render(); };
  if(fs) fs.onchange=function(){ state.sort=this.value; render(); };
}

function renderDoc(){
  var list=(byKey[state.reg]||[]).slice();
  if(!list.length){ state.reg=''; render(); return; }
  var r0=list[0];
  var vs=byReg[r0.reg]||[];
  var terms=parseQ(state.q).terms;

  var h=['<div class="inner">','<div class="doc-top">'];

  /* 제목 + 알리오 바로가기 */
  h.push('<div class="doc-head"><h2>',
      '<button class="iconbtn dh-home" data-home="1" title="처음으로" aria-label="처음으로">',HOME_SVG,'</button>',
      esc(r0.reg),goLink(r0.reg),'</h2>',
    '<div class="m"><span class="m-t">전체 ',vs.length,'건 · 현행 ',esc((vs[0]||r0).date),'</span>',
      (vs.length>1
        ? (diffOff(r0.reg)
            ? '<span class="cmpbtn cmpbtn-off" title="본문이 대부분 표로 되어 있어 비교 방식을 손보는 중입니다">신구대조표 준비 중</span>'
            : '<button class="cmpbtn" data-diff="'+esc(r0.reg)+'">신구대조표</button>')
        : ''),
      '<span class="fxbox">',
        '<input id="fxq" type="text" placeholder="찾기 (Ctrl+F)" autocomplete="off" spellcheck="false" value="',esc(state.fx||''),'">',
        '<span class="fxn" id="fxn"></span>',
        '<button class="fxb" data-fx="-1" title="이전 (Shift+Enter)">&#9650;</button>',
        '<button class="fxb" data-fx="1" title="다음 (Enter)">&#9660;</button>',
      '</span>',
      '<button class="backbtn" data-back="1" title="',
        (fromMap ? '현황판으로 돌아갑니다' : (state.q ? '검색 결과로 돌아갑니다' : '규정 목록으로 돌아갑니다')),
        '">&#8249;&nbsp;', (fromMap ? '현황판으로' : '목록으로'), '</button>',
    '</div></div>');
  h.push('</div>');                      /* doc-top 끝 — 표 위까지만 고정한다 */
  /* 가로로 넓은 별표가 있는 사규에만 붙인다. 깨진 것으로 오해하지 않도록. */
  var rv=null;
  for(var wi=0; wi<REGS.length; wi++){ if(REGS[wi].rkey===state.reg){ rv=REGS[wi]; break; } }
  if(rv && rv.wide){
    h.push('<p class="widenote">가로로 넓은 표가 있습니다. 표를 옆으로 밀면 나머지 칸이 보입니다. ',
           '원본 서식은 ', goLink(r0.reg, '알리오 원문'), '에서 확인하세요.</p>');
  }

  /* 게시판 — 과거 버전까지 */
  h.push('<div class="vboard"><table>',
    '<colgroup><col class="c1"><col class="c2"><col class="c3 hc">',
      '<col class="c4"><col class="c5"><col class="c6 hc"></colgroup>',
    '<thead><tr>',
    '<th class="num">번호</th><th class="tl">규정명</th><th class="hc tl">분류</th>',
    '<th>시행일</th><th>구분</th><th class="hc">조문</th></tr></thead><tbody>');
  vs.forEach(function(r,i){
    h.push('<tr class="',(r.rkey===state.reg?'on':''),'" data-ver="',esc(r.rkey),'">',
      '<td class="num">',vs.length-i,'</td>',
      '<td class="vt tl">',esc(r.reg),' <span class="rv">',esc(r.rev),'</span></td>',
      '<td class="hc dim tl">',esc(r.cat.replace(/^\d+\.\s*/,'')),'</td>',
      '<td class="dt">',esc(r.date),'</td>',
      '<td class="gb">',(r.cur?'<span class="tag cur">현행</span>':'<span class="tag old">구버전</span>'),'</td>',
      '<td class="hc dim">',(r.arts||'&mdash;'),'</td></tr>');
  });
  h.push('</tbody></table></div>');

  /* 본문 */
  h.push('<div class="doc-sep"><b>본문</b><span>',esc(r0.date),' ',esc(r0.rev),
    (r0.cur?'':' · 개정으로 대체된 구버전입니다'),' · 조문 ',
    list.filter(function(u){return u.kind==='조문';}).length,'개</span></div>');

  h.push('<div id="docbody">');
  var lastChap='';
  list.forEach(function(u){
    if(u.chapter && u.chapter!==lastChap && u.kind==='조문'){
      lastChap=u.chapter; h.push('<div class="chap-h">',esc(u.chapter),'</div>');
    }
    h.push('<div class="art" id="a',u.id,'">',
      '<button class="mini art-cite" data-cite="',u.id,'">조항 복사</button>',
      '<h3>',hi(u.label,terms),'</h3>',
      '<div class="artbody">',indentBody(hiHtml(linkify(liveTables(mdTable(esc(u.text)))),terms)),'</div>','</div>');
  });
  h.push('</div>');   /* #docbody */
  h.push('</div>');
  $('#body').innerHTML=h.join('');
  var jEl = state.jump ? document.getElementById('a'+state.jump) : null;
  state.jump=null;
  if(state.fx) fxRun(state.fx, !!jEl); else fxReset();
  if(jEl){ jEl.scrollIntoView(); return; }
  if(!FX.hits.length) $('#body').scrollTop=0;
}

/* ───── 사규 현황판 ─────
   사규관리규정 제26조의 효력순위(정관·규정·시행세칙·지침)를 가로축으로,
   알리오 공시 분류를 세로축으로 놓고 현행 사규를 한 장에 편다. */
var MAPKIND = ['정관','규정','시행세칙','지침'];
/* '~기준'으로 끝나는 사규는 이름만으로 갈리지 않아 사내 현황판을 따른다 */
var KINDFIX = {'법인카드사용및관리기준':'지침','체육진흥투표권판매인선정기준':'지침'};
function mapKind(name){
  var n = String(name||'').replace(/[\s·ㆍ()（）]/g,'');
  if(KINDFIX[n])               return KINDFIX[n];
  if(n.indexOf('정관') === 0)  return '정관';
  if(/세칙$/.test(n))          return '시행세칙';
  if(/지침$|강령$/.test(n))    return '지침';
  return '규정';                       /* ~규정, 상임임원 복무에 관한 기준 */
}
function renderMap(){
  var cur = REGS.filter(function(r){ return r.cur; });
  var grid = {}, kc = {};
  MAPKIND.forEach(function(k){ kc[k]=0; });
  CATS.forEach(function(c){ grid[c]={}; MAPKIND.forEach(function(k){ grid[c][k]=[]; }); });
  cur.forEach(function(r){
    if(!grid[r.cat]) { grid[r.cat]={}; MAPKIND.forEach(function(k){ grid[r.cat][k]=[]; }); }
    var k = mapKind(r.reg);
    grid[r.cat][k].push(r); kc[k]++;
  });
  MAPKIND.forEach(function(k){
    CATS.forEach(function(c){
      if(grid[c]) grid[c][k].sort(function(a,b){ return a.reg.localeCompare(b.reg,'ko'); });
    });
  });

  var h=['<div class="inner">','<div class="doc-top">'];
  h.push('<div class="doc-head"><h2>',
    '<button class="iconbtn dh-home" data-home="1" title="처음으로" aria-label="처음으로">',HOME_SVG,'</button>',
    '사규 현황판',
    '<a class="go" href="',esc(DATA.alioList||'#'),'" target="_blank" rel="noopener">알리오 목록 &#8599;</a>',
    '</h2>',
    '<div class="m"><span class="m-t">현행 ',cur.length,'건 · 분류 ',CATS.filter(function(c){
      return cur.some(function(r){return r.cat===c;}); }).length,'개 · 구분은 사규관리규정 제26조 효력순위</span>',
      '<button class="backbtn" data-mapx="1" title="현황판을 닫고 보던 화면으로 돌아갑니다">&times;&nbsp;닫기</button>',
    '</div>',
    '</div>');
  h.push('</div>');

  h.push('<div class="mapbox"><table class="mapt"><colgroup>',
    '<col style="width:15%"><col style="width:7%"><col style="width:23%">',
    '<col style="width:22%"><col style="width:33%"></colgroup>');
  h.push('<thead><tr><th class="ch">구분<i>',cur.length,'</i></th>');
  MAPKIND.forEach(function(k){ h.push('<th>',k,'<i>',kc[k],'</i></th>'); });
  h.push('</tr></thead><tbody>');
  CATS.forEach(function(c){
    var n = MAPKIND.reduce(function(t,k){ return t + (grid[c]?grid[c][k].length:0); },0);
    if(!n) return;
    h.push('<tr><th class="rh">',esc(c.replace(/^\d+\.\s*/,'')),'<span>',n,'종</span></th>');
    MAPKIND.forEach(function(k){
      var rs = grid[c][k];
      if(!rs.length){ h.push('<td class="e"></td>'); return; }
      h.push('<td>');
      rs.forEach(function(r){
        h.push('<button class="mlink" data-mreg="',esc(r.rkey),'">',esc(r.reg),'</button>');
      });
      h.push('</td>');
    });
    h.push('</tr>');
  });
  h.push('</tbody></table></div>');
  h.push('<p class="mapnote">',
    '&middot; 알리오에 공시된 <b>현행 사규</b>만 담았습니다. 과거 개정본은 규정명을 누르면 게시판으로 나옵니다.<br>',
    '&middot; 분류와 구분은 <b>사내 전자규정집 현황판</b>을 따르고, 사규 목록과 시행일은 ',
    '<b>매일 오전 8시</b> 알리오 공시정보와 자동으로 맞춰집니다.',
    '</p>');
  h.push('</div>');
  $('#body').innerHTML=h.join('');
  $('#body').scrollTop=0;
}

function closeMap(){
  var b = mapBack; mapBack = null;
  state.map = false; fromMap = false; state.fx = '';
  if(b){
    state.q = b.q; $('#q').value = b.q;
    state.cat = b.cat; state.kind = b.kind; state.reg = b.reg;
  }
  render();
  if(b && b.sc) $('#body').scrollTop = b.sc;
}

/* ───── 세부 조문 페이지의 찾기 (Ctrl+F 처럼) ───── */
var HOME_SVG='<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M3 10.6 12 3.2l9 7.4"/><path d="M5.4 9.4V20.3h13.2V9.4"/><path d="M9.8 20.3v-5.4h4.4v5.4"/></svg>';
/* 휴대폰에서는 규정 목록을 왼쪽 서랍으로 연다. 넓은 화면은 늘 펼쳐 둔다. */
function isNarrow(){ return window.innerWidth <= 780; }
function setSide(v){ document.body.classList.toggle('side-open', !!v); }

var listScroll=0;          /* 목록에서 조문으로 들어가기 직전의 스크롤 위치 */
var fromMap=false;         /* 현황판에서 들어왔는지 */
var mapBack=null;          /* 현황판을 열기 직전 화면 */
var talkBack=null;         /* 의견 창구를 열기 직전 화면 */

/* 창구를 닫고 보던 화면으로 돌아간다 */
function closeTalk(){
  var b = talkBack; talkBack = null;
  state.talk = false; state.fx = '';
  talk.reply = ''; talk.rtx = '';
  if(b){
    state.q = b.q; $('#q').value = b.q;
    state.cat = b.cat; state.kind = b.kind; state.reg = b.reg; state.map = !!b.map;
  }
  render();
  if(b && b.sc) $('#body').scrollTop = b.sc;
}
var FX={q:'',hits:[],i:-1};
function fxReset(){ FX.q=''; FX.hits=[]; FX.i=-1; fxNum(); }
function fxNum(){
  var bs=document.querySelectorAll('.fxb');
  for(var i=0;i<bs.length;i++) bs[i].classList.toggle('off', !FX.hits.length);
  var e=$('#fxn'); if(!e) return;
  if(!FX.q){ e.textContent=''; e.classList.remove('none'); return; }
  if(!FX.hits.length){ e.textContent='0건'; e.classList.add('none'); return; }
  e.classList.remove('none');
  e.textContent=(FX.i+1)+'/'+FX.hits.length;
}
function fxStrip(){
  var host=document.getElementById('docbody'); if(!host) return;
  var sp=host.querySelectorAll('span.fx');
  for(var i=0;i<sp.length;i++){
    var n=sp[i], p=n.parentNode;
    while(n.firstChild) p.insertBefore(n.firstChild,n);
    p.removeChild(n); p.normalize();
  }
}
function fxRun(q,noScroll){
  fxStrip();
  FX.q=q||''; FX.hits=[]; FX.i=-1;
  var host=document.getElementById('docbody');
  if(!host || !FX.q){ fxNum(); return; }
  var needle=FX.q.toLowerCase(), L=FX.q.length;
  var tw=document.createTreeWalker(host, NodeFilter.SHOW_TEXT, null, false);
  var nodes=[], n;
  while((n=tw.nextNode())){
    if(n.nodeValue && n.nodeValue.toLowerCase().indexOf(needle)>=0) nodes.push(n);
  }
  for(var k=0;k<nodes.length;k++){
    var node=nodes[k], txt=node.nodeValue, low=txt.toLowerCase();
    var frag=document.createDocumentFragment(), pos=0, at;
    while((at=low.indexOf(needle,pos))>=0){
      if(at>pos) frag.appendChild(document.createTextNode(txt.slice(pos,at)));
      var m=document.createElement('span');
      m.className='fx'; m.textContent=txt.substr(at,L);
      frag.appendChild(m); FX.hits.push(m);
      pos=at+L;
    }
    if(pos<txt.length) frag.appendChild(document.createTextNode(txt.slice(pos)));
    node.parentNode.replaceChild(frag,node);
  }
  if(FX.hits.length){ FX.i=0; fxMark(!noScroll); }
  fxNum();
}
function fxMark(scroll){
  for(var i=0;i<FX.hits.length;i++) FX.hits[i].classList.toggle('cur', i===FX.i);
  var cur=FX.hits[FX.i];
  if(cur && scroll){
    try{ cur.scrollIntoView({block:'center'}); }catch(e){ cur.scrollIntoView(); }
  }
}
function fxStep(d){
  if(!FX.hits.length) return;
  FX.i=(FX.i+d+FX.hits.length)%FX.hits.length;
  fxMark(true); fxNum();
}

/* ══════════════════════════════════════════════════════════════════
   개선의견 접수  —  카드형 게시판

   창구 주소(TALK_URL)가 비어 있으면 '연습 모드'로 돈다.
   연습 모드에서는 남긴 글이 그 사람 기기에만 쌓이고 담당자에게 가지 않는다.
   실제로 의견을 모으려면 구글 앱스스크립트 웹앱 주소를 아래에 넣는다.
   ══════════════════════════════════════════════════════════════════ */
var TALK_URL = 'https://script.google.com/macros/s/AKfycbxPT6Nzxg1LoAnelP_jXHU63xyM-pd67Ev6tp414JxMNLyiSgWyiFcBaBOMKtSsgbg/exec';

var TK_ST = ['접수','검토 중','반영 완료','미반영'];
var talk = { items:null, loading:false, err:'', reply:'', nm:'', tx:'', rtx:'', busy:false, askKey:false, kx:'' };

function tkAdmin(){ try{ return localStorage.getItem('사규검색.담당자')==='1'; }catch(e){ return false; } }
function tkSetAdmin(v){ try{ localStorage.setItem('사규검색.담당자', v?'1':'0'); }catch(e){} }

/* 담당자 암호. 화면 소스에는 들어가지 않고, 담당자가 켤 때 입력한 것을 이 기기에만 둔다. */
function tkKey(v){
  try{
    if(v === undefined) return localStorage.getItem('사규검색.열쇠') || '';
    if(v === null) localStorage.removeItem('사규검색.열쇠');
    else localStorage.setItem('사규검색.열쇠', v);
    return v || '';
  }catch(e){ return ''; }
}

/* 기기마다 하나씩 주는 번호. 같은 기기가 하루에 몇 번 와도 한 사람으로 세기 위한 것이다.
   무작위 숫자일 뿐 누구인지는 알 수 없다. */
function tkVid(){
  try{
    var v = localStorage.getItem('사규검색.기기');
    if(!v){ v = 'd' + Date.now().toString(36) + Math.random().toString(36).slice(2,8); localStorage.setItem('사규검색.기기', v); }
    return v;
  }catch(e){ return 'd0'; }
}
function tkMyName(){ try{ return localStorage.getItem('사규검색.이름')||''; }catch(e){ return ''; } }
function tkSaveName(n){ try{ localStorage.setItem('사규검색.이름', n||''); }catch(e){} }

function tkLocal(){ try{ return JSON.parse(localStorage.getItem('사규검색.의견')||'[]'); }catch(e){ return []; } }
function tkPutLocal(a){ try{ localStorage.setItem('사규검색.의견', JSON.stringify(a)); }catch(e){} }

/* 받아오기. 주소가 있으면 JSONP 로 가져온다(브라우저 교차출처 제한을 타지 않는다) */
function tkLoad(){
  if(talk.loading) return;
  if(!TALK_URL){ talk.items = tkLocal(); return; }
  talk.loading = true; talk.err = '';
  var fn = 'tkcb' + Date.now().toString(36);
  var s = document.createElement('script');
  var tm = setTimeout(function(){ done('접수함에 연결하지 못했습니다. 잠시 뒤 다시 열어 보세요.'); }, 9000);
  function done(err, items){
    clearTimeout(tm);
    try{ delete window[fn]; }catch(e){ window[fn] = undefined; }
    if(s.parentNode) s.parentNode.removeChild(s);
    talk.loading = false; talk.err = err || '';
    if(items) talk.items = items;
    if(state.talk) renderTalk();
  }
  window[fn] = function(d){ done('', (d && d.items) || []); };
  s.onerror = function(){ done('접수함에 연결하지 못했습니다. 잠시 뒤 다시 열어 보세요.'); };
  s.src = TALK_URL + (TALK_URL.indexOf('?') < 0 ? '?' : '&') + 'cb=' + fn + '&t=' + Date.now();
  document.body.appendChild(s);
}

/* 보내기. act 가 'state' 면 처리상태만 바꾼다 */
function tkSave(o, after){
  if(o.role === '담당자' || o.act === 'state') o.key = tkKey();   /* 담당자 일에만 붙인다 */
  if(!TALK_URL){
    var a = tkLocal();
    if(o.act === 'state'){
      for(var i=0;i<a.length;i++) if(a[i].id === o.id) a[i].st = o.st;
    }else{
      o.id = 'L' + Date.now().toString(36) + Math.random().toString(36).slice(2,5);
      o.at = new Date().toISOString();
      if(!o.to) o.st = TK_ST[0];
      a.push(o);
    }
    tkPutLocal(a); talk.items = a; after(true); return;
  }
  talk.busy = true; renderTalk();
  fetch(TALK_URL, { method:'POST', body: JSON.stringify(o) })
    .then(function(r){ return r.json(); })
    .then(function(d){
      talk.busy = false;
      if(d && d.ok){ if(d.items) talk.items = d.items; after(true); }
      else if(d && d.why === '열쇠'){ tkKey(null); tkSetAdmin(false); talk.reply=''; renderTalk();
        toast('담당자 암호가 맞지 않습니다. 다시 켜 주세요'); after(null); }
      else after(false);
    })
    .catch(function(){ talk.busy = false; after(false); });
}

/* 2026-12-09 13:57 */
function tkWhen(s){
  var d = new Date(s); if(isNaN(d.getTime())) return '';
  function z(n){ return ('0'+n).slice(-2); }
  return d.getFullYear() + '-' + z(d.getMonth()+1) + '-' + z(d.getDate()) +
         ' ' + z(d.getHours()) + ':' + z(d.getMinutes());
}
function tkStIdx(v){ var i = TK_ST.indexOf(v); return i < 0 ? 0 : i; }

/* 접수 건을 최신순으로, 답변은 그 건 안에 시간순으로 */
function tkCards(items){
  var top = [], kid = {};
  items.forEach(function(x){
    if(x.to){ (kid[x.to] = kid[x.to] || []).push(x); } else top.push(x);
  });
  function at(x){ return new Date(x.at||0).getTime() || 0; }
  top.sort(function(a,b){ return at(b) - at(a); });
  var seen = {}; top.forEach(function(p){ seen[p.id] = 1; });
  /* 원글이 사라진 답변도 한 건으로 세워 빠뜨리지 않는다 */
  items.forEach(function(x){ if(x.to && !seen[x.to] && !seen[x.id]){ seen[x.id]=1; top.push(x); } });
  return top.map(function(p){
    var re = (kid[p.id] || []).sort(function(a,b){ return at(a) - at(b); });
    return { it:p, re:re };
  });
}

function renderTalk(){
  var admin = tkAdmin();
  var items = talk.items || [];
  var cards = tkCards(items);
  var done = items.filter(function(x){ return !x.to && tkStIdx(x.st) === 2; }).length;

  var h = ['<div class="inner">'];

  h.push('<div class="dhead">',
    '<button class="iconbtn dh-home" data-home="1" title="처음으로" aria-label="처음으로">', HOME_SVG, '</button>',
    '<div class="dh-t"><h2>개선의견 접수</h2>',
    '<div class="m"><span class="m-t">접수 ', cards.length, '건 · 반영 완료 ', done, '건</span>',
    '<button class="backbtn" data-tkx="1" title="접수함을 닫고 보던 화면으로 돌아갑니다">&times;&nbsp;닫기</button>',
    '</div></div></div>');

  if(!TALK_URL){
    h.push('<div class="note"><b>&#9888;&#65039; 연습 모드입니다.</b>',
      '<p>지금은 남긴 글이 <u>이 기기에만</u> 저장되고 담당자에게 전달되지 않습니다.</p>',
      '<p>접수함 주소를 연결하면 모든 의견이 한곳에 모이고 답변도 모두에게 보입니다.</p></div>');
  }
  if(talk.err){
    h.push('<div class="note" style="background:#fdf2f2;border-color:#f0c9c9;border-left-color:#b91c1c;color:#7f1d1d">',
      esc(talk.err), '</div>');
  }

  h.push('<div class="tkwrap">');
  if(talk.loading && !items.length){
    h.push('<div class="tkempty">접수함을 불러오고 있습니다…</div>');
  }else if(!cards.length){
    h.push('<div class="tkempty"><b>접수된 개선의견이 없습니다.</b>',
      '찾기 어려웠던 규정, 틀린 조문, 있으면 좋겠는 기능을<br>아래에 남겨 주시면 담당자가 확인 후 답변합니다.</div>');
  }else{
    cards.forEach(function(c){
      var x = c.it, si = tkStIdx(x.st);
      h.push('<div class="tkc">',
        '<div class="tkc-h">',
          '<span class="tkc-n">', esc(x.name || '익명'), '</span>',
          '<span class="tkc-d">', esc(tkWhen(x.at)), '</span>',
          '<span class="sp"></span>',
          '<span class="tkc-s s', si, '">', esc(TK_ST[si]), '</span>',
        '</div>',
        '<p class="tkc-b">', esc(String(x.text || '')), '</p>');

      c.re.forEach(function(r){
        h.push('<div class="tkc-x"><div class="tka-h"><b>답변</b>',
          '<span>', esc(r.name || '담당자'), '</span>',
          '<i>', esc(tkWhen(r.at)), '</i></div>',
          '<p class="tka-b">', esc(String(r.text || '')), '</p></div>');
      });

      if(admin && talk.reply === x.id){
        h.push('<div class="tkrf">',
          '<textarea class="tkta" id="tkrta" placeholder="답변 내용을 적어 주세요.">', esc(talk.rtx), '</textarea>',
          '<div class="tkbar"><span class="sp"></span>',
          '<button class="tkcan" data-tkcan="1">취소</button>',
          '<button class="tksend" data-tksend="re"', (talk.busy ? ' disabled' : ''), '>답변 등록</button>',
          '</div></div>');
      }else if(admin){
        h.push('<div class="tkc-f"><span class="lb">처리상태</span>');
        TK_ST.forEach(function(v, i){
          h.push('<button class="tkst', (i === si ? ' on' : ''), '" data-tkst="', esc(x.id), '" data-v="', i, '">',
            esc(v), '</button>');
        });
        h.push('<span class="sp"></span>',
          '<button class="tkre" data-tkre="', esc(x.id), '">답변 달기</button></div>');
      }
      h.push('</div>');
    });
  }
  h.push('</div>');

  h.push('<div class="tkform">',
    '<p class="tkrt">', (admin
      ? '<b>담당자로 등록합니다.</b> 처리상태를 함께 정해 주시면 접수자가 진행 상황을 알 수 있습니다.'
      : '<b>소속과 이름, 개선의견을 남겨 주세요.</b> 담당자가 확인 후 이 화면에 답변을 올립니다.'), '</p>',
    '<div class="tkf1"><label for="tknm">소속·이름</label>',
    '<input id="tknm" maxlength="20" placeholder="예) ESG성과팀 김해인" value="', esc(talk.nm), '">',
    '<span class="hint">답변을 드릴 때 필요합니다.</span></div>',
    '<textarea class="tkta" id="tktx" maxlength="1000" placeholder="찾기 어려웠던 규정, 틀린 조문, 있으면 좋겠는 기능을 적어 주세요.">',
      esc(talk.tx), '</textarea>',
    '<div class="tkbar">',
      '<button class="tkmod', (admin ? ' on' : ''), '" data-tkmod="1" title="담당자가 답변하고 처리상태를 정할 때 켭니다">',
        (admin ? '담당자 모드 켜짐' : '담당자 모드'), '</button>',
      (talk.askKey
        ? '<span class="tkkey"><input id="tkkx" type="password" placeholder="담당자 암호" value="' + esc(talk.kx) + '">' +
          '<button class="tkcan" data-tkkgo="1">확인</button>' +
          '<button class="tkcan" data-tkkno="1">취소</button></span>'
        : ''),
      '<span class="sp"></span>',
      '<button class="tksend" data-tksend="new"', (talk.busy ? ' disabled' : ''), '>',
        (talk.busy ? '등록 중…' : '등록'), '</button>',
    '</div></div>');

  h.push('</div>');
  $('#body').innerHTML = h.join('');
}

function tkSend(which){
  var admin = tkAdmin();
  if(which === 're'){
    var rt = String(talk.rtx || '').trim();
    if(!rt){ toast('답변 내용을 적어 주세요'); return; }
    tkSave({ name: (talk.nm || tkMyName() || '담당자').trim(), role:'담당자', to: talk.reply, text: rt },
      function(ok){
        if(!ok){ toast('답변을 등록하지 못했습니다'); renderTalk(); return; }
        talk.rtx = ''; talk.reply = ''; renderTalk(); toast('답변을 등록했습니다');
      });
    return;
  }
  var nm = String(talk.nm || '').trim(), tx = String(talk.tx || '').trim();
  if(!nm){ toast('소속과 이름을 적어 주세요'); var e1 = $('#tknm'); if(e1) e1.focus(); return; }
  if(!tx){ toast('개선의견을 적어 주세요'); var e2 = $('#tktx'); if(e2) e2.focus(); return; }
  tkSaveName(nm);
  tkSave({ name: nm, role: (admin ? '담당자' : '직원'), to:'', text: tx }, function(ok){
    if(!ok){ toast('등록하지 못했습니다'); renderTalk(); return; }
    talk.tx = ''; renderTalk();
    toast(TALK_URL ? '접수했습니다. 확인 후 답변드리겠습니다' : '등록했습니다(연습 모드 · 이 기기에만 저장)');
  });
}

function tkState(id, i){
  var v = TK_ST[+i] || TK_ST[0];
  tkSave({ act:'state', id:id, st:v }, function(ok){
    if(!ok){ toast('처리상태를 바꾸지 못했습니다'); renderTalk(); return; }
    renderTalk(); toast('처리상태를 ' + v + '(으)로 바꿨습니다');
  });
}


/* ══════════════════════════════════════════════════════════════════
   방문자 집계

   페이지가 열릴 때 접수함(구글 시트)에 한 번 알린다.
   남기는 것은 '오늘 처음인가(0/1)' 뿐이다. 이름·부서·주소는 보내지 않는다.
   같은 기기에서 하루에 여러 번 열면 열람수만 올라간다.
   ══════════════════════════════════════════════════════════════════ */
function hitToday(){
  var d = new Date();
  return d.getFullYear() + '-' + ('0'+(d.getMonth()+1)).slice(-2) + '-' + ('0'+d.getDate()).slice(-2);
}
var HIT = null;                         /* 접수함이 알려 준 방문자 수 */
var HIT_OLD = false;                    /* 아직 지난번 숫자를 보여주는 중인가 */

/* 지난번 숫자를 기기에 저장해 둔다. 접수함 응답이 4~5초 걸려서,
   그 동안 빈칸을 보여주지 않으려는 것이다. */
function hitCache(v){
  try{
    if(v){ localStorage.setItem('사규검색.방문수', JSON.stringify(v)); return v; }
    return JSON.parse(localStorage.getItem('사규검색.방문수') || 'null');
  }catch(e){ return null; }
}

/* 찾는 중이 아닐 때 오른쪽 위에 방문자 수를 보여준다 */
function showHit(){
  var el = $('#cnt'); if(!el) return;
  if(!HIT){ el.textContent = ''; el.classList.remove('cnt-hit','cnt-old'); return; }
  function n(v){ return (Number(v)||0).toLocaleString('en-US'); }
  /* 날이 바뀌었는데 아직 새 숫자가 안 왔으면 오늘치는 숨긴다(틀린 수를 띄우지 않는다) */
  var sameDay = (HIT.day === hitToday());
  var td = (HIT_OLD && !sameDay) ? '&ndash;' : '<b>' + n(HIT.today) + '</b>';
  el.innerHTML = 'Today ' + td + '<i>Total</i><b>' + n(HIT.total) + '</b>';
  el.title = HIT_OLD
    ? '지난번에 본 숫자입니다. 새 숫자를 불러오는 중입니다.'
    : '오늘 ' + n(HIT.today) + '명 열람 ' + n(HIT.todayViews) + '회 · ' +
      '누적 ' + n(HIT.total) + '명 열람 ' + n(HIT.totalViews) + '회';
  el.classList.add('cnt-hit');
  el.classList.toggle('cnt-old', HIT_OLD);
}

function sendHit(){
  if(!TALK_URL) return;                 /* 접수함을 안 붙였으면 세지 않는다 */
  var day = hitToday(), fresh = 1;
  try{
    if(localStorage.getItem('사규검색.방문일') === day) fresh = 0;
    else localStorage.setItem('사규검색.방문일', day);
  }catch(e){}
  /* 먼저 지난번 숫자를 바로 띄운다 */
  var cached = hitCache();
  if(cached){ HIT = cached; HIT_OLD = true; showHit(); }

  fetch(TALK_URL, { method:'POST', body: JSON.stringify({ act:'hit', 'new': fresh, vid: tkVid() }) })
    .then(function(r){ return r.json(); })
    .then(function(x){
      if(!x || !x.ok) return;
      x.day = day;
      HIT = x; HIT_OLD = false;
      hitCache(x);
      showHit();
    })
    .catch(function(){});                /* 실패하면 지난번 숫자를 그대로 둔다 */
}

function renderSide(){
  /* 왼쪽 목록에는 현행만 둔다. 과거본은 규정을 열면 게시판에 나온다 */
  var openReg='';
  for(var i=0;i<REGS.length;i++) if(REGS[i].rkey===state.reg){ openReg=REGS[i].reg; break; }
  var h=[];
  CATS.forEach(function(c){
    var rs=REGS.filter(function(r){ return r.cat===c && r.cur; });
    if(!rs.length) return;
    var open=rs.some(function(r){return r.reg===openReg;})||state.cat===c;
    h.push('<div class="cat',(open?' open':''),'"><button data-tog="',esc(c),'">',
      '<span class="car">▶</span><span>',esc(c),'</span><span class="tw">',rs.length,'</span></button><ul>');
    rs.forEach(function(r){
      h.push('<li><button data-reg="',esc(r.rkey),'" class="',(r.reg===openReg?'on':''),'">',
        esc(r.reg),'</button></li>');
    });
    h.push('</ul></div>');
  });
  h.push('<button class="talkbtn',(state.talk?' on':''),'" data-talk="1">',
    '<b>개선의견 접수</b>',
    '<span>찾기 어려운 규정·틀린 조문·바라는 기능을 남겨 주세요</span>',
    '</button>');
  $('#side').innerHTML=h.join('');
}


/* ══════════════════════════════════════════════════════════════════
   신구대조표  —  국가법령정보센터 방식의 좌우 대조
   ══════════════════════════════════════════════════════════════════ */

/* 비교용 본문 정규화: 띄어쓰기 차이는 '다름'으로 보지 않는다 */
function dNorm(s){
  /* <신설 2025. 6. 27.> 같은 표시가 앞말에 붙어 있는지 여부는 '다름'이 아니다 */
  return String(s||'').replace(/</g,' <').replace(/>/g,'> ').replace(/\s+/g,' ').trim();
}

/* '같다/다르다' 판정 전용. 낱말 안 띄어쓰기(목 적 ↔ 목적)까지 무시한다.
   한글 공문은 제목을 '목  적'처럼 벌려 쓰는 일이 잦고, 한글본과 PDF본에서
   그 간격이 달라진다. 뜻이 같으므로 '바뀐 조문'으로 세면 안 된다.
   dNorm 은 낱말 단위 비교(dWords)에 쓰이므로 공백을 남겨 두어야 한다. */
function dBare(s){ return dNorm(s).replace(/\s+/g, ''); }

/* 조문 짝짓기 열쇠. 별표는 (1/3) 같은 쪽수 꼬리를 떼고 하나로 묶는다 */
function dKey(u){
  if(u.kind==='조문' && u.no!=null) return 'A'+u.no+'-'+(u.sub||'');
  var at=/^[(（]\s*첨부\s*(\d+)\s*[)）]/.exec(String(u.label||''));
  if(at) return 'C'+at[1];                  /* 서식 이름이 바뀌어도 같은 번호면 같은 자리 */
  return 'B'+String(u.label||'').replace(/\s*\(\d+\/\d+\)\s*$/,'').replace(/\s+/g,'');
}
function dUnits(rkey){
  var list=(byKey[rkey]||[]).filter(function(u){ return u.kind!=='머리'; });
  var map={}, order=[];
  list.forEach(function(u){
    var k=dKey(u);
    if(!map[k]){ map[k]={key:k,label:String(u.label||'').replace(/\s*\(\d+\/\d+\)\s*$/,''),
                        no:u.no, kind:u.kind, text:''}; order.push(k); }
    map[k].text += (map[k].text?'\n':'') + u.text;
  });
  return {map:map, order:order};
}

/* 공통부분 찾기(LCS). 너무 크면 null 을 돌려 보내 통째 비교로 떨어뜨린다 */
function dLCS(a,b,eq){
  var n=a.length, m=b.length;
  if(n*m > 400000) return null;
  var w=m+1, T=new Uint32Array((n+1)*w);
  for(var i=n-1;i>=0;i--){
    for(var k=m-1;k>=0;k--){
      T[i*w+k] = eq(a[i],b[k]) ? T[(i+1)*w+k+1]+1
               : Math.max(T[(i+1)*w+k], T[i*w+k+1]);
    }
  }
  var ops=[], x=0, y=0;
  while(x<n && y<m){
    if(eq(a[x],b[y])){ ops.push(['=',x,y]); x++; y++; }
    else if(T[(x+1)*w+y] >= T[x*w+y+1]){ ops.push(['-',x,-1]); x++; }
    else { ops.push(['+',-1,y]); y++; }
  }
  while(x<n){ ops.push(['-',x,-1]); x++; }
  while(y<m){ ops.push(['+',-1,y]); y++; }
  return ops;
}

/* 낱말 단위 비교 → 바뀐 낱말만 음영 */
/* 낱말 끝의 쉼표는 따로 뗀다. '영수증' → '영수증, …' 에서 영수증까지 칠하지 않게 */
function dWords(s){ return dNorm(s).replace(/([^\s,]),(?=\s|$)/g,'$1 ,').split(' ').filter(function(t){return t!=='';}); }
function dJoin(L){ return L.join(' ').replace(/ ((?:<[^>]*>)*),(?=\s|<|$)/g,'$1,'); }
function dWordDiff(oldS,newS,brief){
  var A=dWords(oldS), B=dWords(newS);
  var ops=dLCS(A,B,function(x,y){ return x===y; });
  if(!ops) return ['<span class="w-old">'+esc(oldS)+'</span>','<span class="w-new">'+esc(newS)+'</span>'];
  var L=[], R=[], i=0;
  while(i<ops.length){
    var op=ops[i][0];
    if(op==='='){
      if(brief){                       /* 긴 칸에서는 바뀐 데 둘레만 남긴다 */
        var e=i; while(e<ops.length && ops[e][0]==='=') e++;
        var run=ops.slice(i,e).map(function(o){ return esc(A[o[1]]); });
        if(run.length>22) run=(i===0?run.slice(0,4):run.slice(0,9)).concat(['<i class="w-cut">… 중략 …</i>'], e===ops.length?[]:run.slice(-9));
        L.push(run.join(' ')); R.push(run.join(' ')); i=e; continue;
      }
      var t=A[ops[i][1]]; L.push(esc(t)); R.push(esc(t)); i++; continue; }
    /* 아래에서 조각을 이어 붙일 때 앞뒤로 한 칸씩 띄운다 */
    var dl=[], ad=[];
    while(i<ops.length && ops[i][0]!=='='){
      if(ops[i][0]==='-') dl.push(A[ops[i][1]]); else ad.push(B[ops[i][2]]);
      i++;
    }
    if(dl.length) L.push('<span class="w-old">'+esc(dl.join(' '))+'</span>');
    if(ad.length) R.push('<span class="w-new">'+esc(ad.join(' '))+'</span>');
  }
  return [dJoin(L), dJoin(R)];
}

/* 한 조문 안을 줄 단위로 맞추고, 바뀐 줄만 낱말 비교 */
function dReflow(t){
  var out=[];
  String(t||'').split('\n').forEach(function(ln){
    var s=ln.trim();
    if(!s) return;
    var cont = out.length && levelOf(s)<0 && s.indexOf('<table')<0 &&
               out[out.length-1].indexOf('<table')<0 && !/^제\s*\d+\s*조/.test(s) &&
               !/^(부\s*칙|별\s*표|별\s*지)/.test(s);
    if(cont) out[out.length-1] += ' ' + s;
    else out.push(s);
  });
  return out;
}
/* ───── 표가 든 조문의 비교 ─────
   표를 글자 줄로 늘어놓으면 빈 칸과 숫자까지 한 줄로 세어서,
   한 군데만 어긋나도 그 뒤가 전부 밀린다. 그래서 바뀌지 않은 데까지 다 떠 버린다.
   표는 통째로 한 덩이로 짝지은 뒤, 안에서 행과 칸으로 다시 짝지어야 한다. */

/* 표 한 덩이는 한 토막으로, 나머지는 줄 단위로 끊는다 */
function dTokens(t){
  var s = String(t || ''), out = [], re = /<(\/?)table[^>]*>/gi, last = 0, m, dep = 0, st = 0;
  function text(chunk){
    chunk.split('\n').forEach(function(ln){
      var x = ln.trim();
      if(!x) return;
      var prev = out.length ? out[out.length-1] : '';
      var cont = out.length && levelOf(x) < 0 && !dIsTbl(prev) &&
                 !/^제\s*\d+\s*조/.test(x) && !/^(부\s*칙|별\s*표|별\s*지)/.test(x);
      if(cont) out[out.length-1] += ' ' + x; else out.push(x);
    });
  }
  while((m = re.exec(s))){
    if(!m[1]){ if(dep++ === 0) st = m.index; continue; }   /* 표 안의 표까지 한 덩이로 */
    if(dep === 0 || --dep) continue;
    if(st > last) text(s.slice(last, st));
    out.push(s.slice(st, re.lastIndex));
    last = re.lastIndex;
  }
  if(last < s.length) text(s.slice(last));
  return out;
}
function dIsTbl(t){ return /^\s*<table/i.test(String(t||'')); }
function dShow(t){ return dIsTbl(t) ? liveTables(esc(t)) : esc(t); }

/* 표 하나를 행 배열(행마다 칸 배열)로 */
function dParseTable(src){
  /* 칸을 {t:글, cs:가로로 합친 수} 로. 세로로 합친 칸은 아래 행에도 같은 글을 채운다.
     그래야 바뀐 행만 떼어 보여 줘도 무엇에 관한 행인지 알 수 있다. */
  src = String(src).replace(/^\s*<table[^>]*>|<\/table>\s*$/gi, '');
  src = src.replace(/<table[^>]*>(?:(?!<table)[\s\S])*?<\/table>/gi, function(x){ return x.replace(/<[^>]*>/g, ' '); });
  var rows = [], hang = [], re = /<tr[^>]*>([\s\S]*?)<\/tr>/gi, m;
  while((m = re.exec(src))){
    var cells = [], col = 0, c = /<t[dh]([^>]*)>([\s\S]*?)<\/t[dh]>/gi, x, next = [];
    var fill = function(){
      while(hang[col]){ var h = hang[col]; cells.push({t:h.t, cs:h.cs});
        if(h.n > 1) next[col] = {t:h.t, cs:h.cs, n:h.n-1};
        col += h.cs; }
    };
    fill();
    while((x = c.exec(m[1]))){
      var cs = +((/colspan=(\d+)/.exec(x[1])||[])[1]||1), rs = +((/rowspan=(\d+)/.exec(x[1])||[])[1]||1);
      var t = x[2].replace(/<[^>]*>/g,'').replace(/\s+/g,' ').trim();
      cells.push({t:t, cs:cs});
      if(rs > 1) next[col] = {t:t, cs:cs, n:rs-1};
      col += cs;
      fill();
    }
    hang = next;
    rows.push(cells);
  }
  return rows;
}
function dRowKey(cells){ return cells.map(function(c){ return dBare(c.t); }).join('\u0001'); }
function dCellSame(a,b){ return dBare(a ? a.t : '') === dBare(b ? b.t : ''); }

/* 표 두 개를 나란히 — 바뀐 칸에만 색을 입힌다 */
function dTablePair(aSrc, bSrc){
  var A = dParseTable(aSrc), B = dParseTable(bSrc);
  var ops = dLCS(A.map(dRowKey), B.map(dRowKey), function(x,y){ return x === y; });
  if(!ops) return [liveTables(esc(aSrc)), liveTables(esc(bSrc))];
  var wide = 1;
  A.concat(B).forEach(function(r){ var w = r.reduce(function(n,c){ return n+c.cs; },0); if(w > wide) wide = w; });
  /* 칸이 많거나 화면이 좁으면 반으로 가르지 않고 이전 행 아래 현행 행을 놓는다 */
  var stack = wide >= 4 || (window.innerWidth||1000) <= 780;
  function row(cells, cls, html, tag){
    var h = '<tr'+(cls ? ' class="'+cls+'"' : '')+'>'+(stack ? '<th>'+(tag||'')+'</th>' : '');
    if(!cells) return h+'<td colspan="'+wide+'">&nbsp;</td></tr>';
    return h+cells.map(function(c, ix){
      var hot = html && html[ix] != null;
      return '<td'+(c.cs > 1 ? ' colspan="'+c.cs+'"' : '')+(hot ? ' class="t-hot"' : '')+'>'+(hot ? html[ix] : esc(c.t))+'</td>';
    }).join('')+'</tr>';
  }
  function skip(n){ return '<tr class="t-skip"><td colspan="'+(wide+(stack?1:0))+'">⋯ 같은 줄 '+n+'개 생략</td></tr>'; }
  var ra = [], rb = [], i = 0;
  while(i < ops.length){
    if(ops[i][0] === '='){
      var j0 = i;
      while(i < ops.length && ops[i][0] === '=') i++;
      var keep = {}; if(j0 === 0) keep[0] = 1;
      if(j0 > 0) keep[j0] = 1;
      if(i < ops.length) keep[i-1] = 1;
      var gap = 0;
      for(var q = j0; q <= i; q++){
        if(q < i && !keep[q]){ gap++; continue; }
        if(gap === 1){ ra.push(row(A[ops[q-1][1]])); rb.push(row(B[ops[q-1][2]])); }
        else if(gap){ ra.push(skip(gap)); rb.push(skip(gap)); }
        gap = 0;
        if(q < i){ ra.push(row(A[ops[q][1]])); rb.push(row(B[ops[q][2]])); }
      }
      continue;
    }
    var dl = [], ad = [];
    while(i < ops.length && ops[i][0] !== '='){
      if(ops[i][0] === '-') dl.push(A[ops[i][1]]); else ad.push(B[ops[i][2]]);
      i++;
    }
    var n = Math.max(dl.length, ad.length);
    for(var k = 0; k < n; k++){
      var a = dl[k], b = ad[k];
      if(a && b){
        var ha = {}, hb = {}, w = Math.max(a.length, b.length);
        for(var j = 0; j < w; j++) if(!dCellSame(a[j], b[j])){
          var wd = dWordDiff(a[j] ? a[j].t : '', b[j] ? b[j].t : '', true);
          ha[j] = wd[0]; hb[j] = wd[1];
        }
        ra.push(row(a, 't-mod', ha, '이전')); rb.push(row(b, 't-mod', hb, '현행'));
      } else if(a){ ra.push(row(a, 't-del', null, '삭제')); rb.push(row(null, 't-gap')); }
      else { ra.push(row(null, 't-gap')); rb.push(row(b, 't-add', null, '신설')); }
    }
  }
  if(!stack) return ['<table class="t-cmp">'+ra.join('')+'</table>', '<table class="t-cmp">'+rb.join('')+'</table>'];
  var out = [];
  for(var z = 0; z < ra.length; z++){
    if(ra[z].indexOf('t-gap') < 0) out.push(ra[z]);
    if(rb[z] !== ra[z] && rb[z].indexOf('t-gap') < 0 && rb[z].indexOf('class="t-') > 0) out.push(rb[z]);
  }
  return ['<div class="tscroll"><table class="t-cmp t-stack">'+out.join('')+'</table></div>', null];
}

function dLineRows(oldT,newT){
  var A=dTokens(oldT), B=dTokens(newT);
  var ops=dLCS(A,B,function(x,y){ return dBare(x)===dBare(y); });
  if(!ops) return [['mod', dShow(oldT), dShow(newT)]];
  var rows=[], i=0;
  while(i<ops.length){
    if(ops[i][0]==='='){ var t=A[ops[i][1]]; rows.push(['same',dShow(t),dShow(t)]); i++; continue; }
    var dl=[], ad=[];
    while(i<ops.length && ops[i][0]!=='='){
      if(ops[i][0]==='-') dl.push(A[ops[i][1]]); else ad.push(B[ops[i][2]]);
      i++;
    }
    var n=Math.max(dl.length, ad.length);
    for(var k=0;k<n;k++){
      if(k<dl.length && k<ad.length){
        if(dIsTbl(dl[k]) && dIsTbl(ad[k])){
          var tp=dTablePair(dl[k], ad[k]);
          rows.push(['mod', tp[0], tp[1]]);
        } else if(dIsTbl(dl[k]) || dIsTbl(ad[k])){
          rows.push(['mod', dShow(dl[k]), dShow(ad[k])]);
        } else {
          var wd=dWordDiff(dl[k], ad[k]);
          rows.push(['mod', wd[0], wd[1]]);
        }
      } else if(k<dl.length){
        rows.push(['del', dShow(dl[k]), '']);
      } else {
        rows.push(['add', '', dShow(ad[k])]);
      }
    }
  }
  return rows;
}

/* 표가 든 조문은 줄 단위까지만 — 낱말 음영은 알아보기 어렵다 */
function dHasTable(t){ return String(t||'').indexOf('<table')>=0; }

function buildDiff(oldKey,newKey,showAll){
  var O=dUnits(oldKey), N=dUnits(newKey);
  var keys=[], seen={};
  N.order.forEach(function(k){ if(!seen[k]){seen[k]=1;keys.push(k);} });
  O.order.forEach(function(k){ if(!seen[k]){seen[k]=1;keys.push(k);} });
  keys.sort(function(a,b){
    var ia=N.order.indexOf(a), ib=N.order.indexOf(b);
    if(ia<0) ia=1000+O.order.indexOf(a);
    if(ib<0) ib=1000+O.order.indexOf(b);
    return ia-ib;
  });

  var html=[], nMod=0, nAdd=0, nDel=0;
  /* 표가 든 신설·삭제는 반쪽 칸에 넣으면 글자가 세로로 선다. 양쪽을 합쳐 넓게 보여 준다 */
  function wideRow(cls, tag, h){
    return '<tr><td colspan="2" class="c-wide c-full"><span class="c-tag '+cls+'">&lt;'+tag+'&gt;</span>'+h+'</td></tr>';
  }
  keys.forEach(function(k){
    var a=O.map[k], b=N.map[k];
    var head = esc((b||a).label);

    if(a && !b){                                   /* 조문 삭제 */
      nDel++;
      html.push('<tr class="r-head"><td>'+head+'</td><td>'+head+'</td></tr>');
      if(dHasTable(a.text)){ html.push(wideRow('del','삭 제',dTokens(a.text).map(dShow).join('<br>'))); return; }
      html.push('<tr><td class="c-old">'+dTokens(a.text).map(dShow).join('<br>')+
                '</td><td class="c-tag del">&lt;삭 제&gt;</td></tr>');
      return;
    }
    if(!a && b){                                   /* 조문 신설 */
      nAdd++;
      html.push('<tr class="r-head"><td>&nbsp;</td><td>'+head+'</td></tr>');
      if(dHasTable(b.text)){ html.push(wideRow('add','신 설',dTokens(b.text).map(dShow).join('<br>'))); return; }
      html.push('<tr><td class="c-tag add">&lt;신 설&gt;</td>'+
                '<td class="c-new">'+dTokens(b.text).map(dShow).join('<br>')+'</td></tr>');
      return;
    }

    var same = dBare(a.text)===dBare(b.text) && dBare(a.label)===dBare(b.label);
    if(same){
      if(!showAll) return;
      html.push('<tr class="r-head"><td>'+head+'</td><td>'+head+'</td></tr>');
      html.push('<tr><td class="c-skip">(생 략)</td><td class="c-skip">(현행과 같음)</td></tr>');
      return;
    }

    nMod++;
    html.push('<tr class="r-head"><td>'+esc(a.label)+'</td><td>'+head+'</td></tr>');
    var lr = dLineRows(a.text, b.text), many = lr.length > 8 && !showAll, folded = 0;
    function near(i){                             /* 바뀐 줄 바로 앞뒤만 남긴다. 큰 표는 남기지 않는다 */
      if(!((lr[i-1] && lr[i-1][0]!=='same') || (lr[i+1] && lr[i+1][0]!=='same'))) return false;
      return !(/<table/.test(lr[i][1]) && lr[i][1].replace(/<[^>]*>/g,'').length > 80);
    }
    lr.forEach(function(r, ri){
      var t=r[0], hide=function(i){ return lr[i] && lr[i][0]==='same' && !near(i); };
      if(many && hide(ri)){
        folded++;
        if(!hide(ri+1)){
          html.push('<tr><td colspan="2" class="c-fold">⋯ 바뀌지 않은 '+folded+'줄 생략</td></tr>'); folded=0;
        }
        return;
      }
      if(t==='mod' && r[2]===null){ html.push('<tr><td colspan="2" class="c-wide">'+r[1]+'</td></tr>'); return; }
      if(t==='same') html.push('<tr><td>'+r[1]+'</td><td>'+r[2]+'</td></tr>');
      else if(t==='mod') html.push('<tr><td class="c-old">'+r[1]+'</td><td class="c-new">'+r[2]+'</td></tr>');
      else if(t==='del' && /<table/.test(r[1])) html.push(wideRow('del','삭 제',r[1]));
      else if(t==='add' && /<table/.test(r[2])) html.push(wideRow('add','신 설',r[2]));
      else if(t==='del') html.push('<tr><td class="c-old strike">'+r[1]+'</td><td class="c-tag del">&lt;삭 제&gt;</td></tr>');
      else html.push('<tr><td class="c-tag add">&lt;신 설&gt;</td><td class="c-new">'+r[2]+'</td></tr>');
    });
  });
  return {rows:html.join(''), mod:nMod, add:nAdd, del:nDel};
}

var diffState={reg:'',oi:1,ni:0,all:false};

function kdate(d){ var p=String(d||'').split('-');
  return p.length===3 ? p[0]+'. '+(+p[1])+'. '+(+p[2])+'.' : String(d||''); }

/* 신구대조표를 잠시 닫아 둔 규정.
   본문이 거의 표로만 되어 있으면 표 안쪽까지 줄 단위로 짝지어야 하는데,
   지금 비교 방식은 표를 글자 그대로 늘어놓아 바뀐 데를 찾을 수 없다.
   고칠 때까지 잘못된 비교를 보여 주느니 막아 둔다. */
var DIFF_OFF = [];

function diffOff(reg){ return DIFF_OFF.indexOf(String(reg)) >= 0; }

function openDiff(reg){
  var vs=(byReg[reg]||[]);
  if(vs.length<2){ toast('비교할 과거본이 없습니다'); return; }
  if(diffOff(reg)){ toast('신구대조표 준비 중입니다'); return; }
  diffState.reg=reg;
  if(diffState.ni>=vs.length||diffState.oi>=vs.length){ diffState.ni=0; diffState.oi=1; }
  var el=$('#dlg');
  if(!el){
    el=document.createElement('div');
    el.id='dlg'; el.className='dlg';
    el.innerHTML='<div class="dlg-box" role="dialog" aria-label="신구대조표">'+
      '<div class="dlg-top"><b>신구대조표</b><span id="dlg-reg"></span>'+
        '<span class="dlg-sp"></span>'+
        '<select id="dlg-pair"></select>'+
        '<label class="dlg-chk"><input type="checkbox" id="dlg-all"> 같은 조문도 보기</label>'+
        '<button class="dlg-x" title="닫기" aria-label="닫기">&times;</button></div>'+
      '<div class="dlg-sum" id="dlg-sum"></div>'+
      '<div class="dlg-body" id="dlg-body"></div></div>';
    document.body.appendChild(el);
    el.addEventListener('click',function(e){
      if(e.target===el || e.target.closest('.dlg-x')) closeDiff();
    });
    $('#dlg-all').addEventListener('change',function(){ diffState.all=this.checked; drawDiff(); });
    $('#dlg-pair').addEventListener('change',function(){
      var v=this.value.split(','); diffState.ni=+v[0]; diffState.oi=+v[1]; drawDiff();
    });
  }
  el.classList.add('on');
  document.body.classList.add('noscroll');
  $('#dlg-all').checked=diffState.all;
  drawDiff();
}
function closeDiff(){
  var el=$('#dlg'); if(el) el.classList.remove('on');
  document.body.classList.remove('noscroll');
}
function drawDiff(){
  var vs=byReg[diffState.reg]||[];
  $('#dlg-reg').textContent=diffState.reg;
  var opts=[];
  for(var i=0;i<vs.length-1;i++){
    opts.push('<option value="'+i+','+(i+1)+'"'+
      ((diffState.ni===i&&diffState.oi===i+1)?' selected':'')+'>'+
      esc(vs[i+1].date)+' → '+esc(vs[i].date)+(i===0?' (현행)':'')+'</option>');
  }
  $('#dlg-pair').innerHTML=opts.join('');
  $('#dlg-pair').style.display = opts.length>1 ? '' : 'none';

  var nw=vs[diffState.ni], od=vs[diffState.oi];

  if(!od.arts || !nw.arts){            /* 스캔본 등 본문이 없는 판 */
    var side = !od.arts ? od : nw;
    $('#dlg-sum').innerHTML='<b>비교할 수 없습니다.</b>'+
      '<span class="dlg-note">'+esc(side.date)+' 판은 알리오에 스캔 이미지로만 공시되어 '+
      '본문 글자가 없습니다. 알리오 원문을 내려받아 확인해 주세요.</span>';
    $('#dlg-body').innerHTML='<div class="dlg-none">'+
      '<b>'+esc(side.date)+' 판은 본문이 없습니다</b>'+
      '<p>정관 제정본은 알리오에서 확인해 주세요.</p>'+
      '<a class="go" href="'+esc(alioOf(diffState.reg))+'" target="_blank" rel="noopener">알리오 원문 &#8599;</a>'+
      '</div>';
    return;
  }

  var r=buildDiff(od.rkey, nw.rkey, diffState.all);
  var n=r.mod+r.add+r.del;
  $('#dlg-sum').innerHTML = n
    ? '조문 <b>'+n+'곳</b>이 다릅니다 &mdash; 바뀜 '+r.mod+' · 신설 '+r.add+' · 삭제 '+r.del+
      '<span class="dlg-note">띄어쓰기·줄바꿈만 다른 곳과 머리의 연혁표는 빼고 보여 줍니다.</span>'
    : '두 판의 조문이 같습니다. 띄어쓰기나 줄바꿈만 다를 수 있습니다.';
  $('#dlg-body').innerHTML =
    '<table class="cmp"><colgroup><col><col></colgroup><thead><tr>'+
      '<th><span class="vt">이전</span> · '+esc(diffState.reg)+
        '<i>[시행 '+kdate(od.date)+'] '+esc(od.rev)+'</i></th>'+
      '<th class="now"><span class="vt now">현행</span> · '+esc(diffState.reg)+
        '<i>[시행 '+kdate(nw.date)+'] '+esc(nw.rev)+'</i></th>'+
    '</tr></thead><tbody>'+(r.rows||
      '<tr><td class="c-skip" colspan="2">다른 곳이 없습니다.</td></tr>')+'</tbody></table>';
  $('#dlg-body').scrollTop=0;
}


/* ══════════════════════════════════════════════════════════════════
   AI 에게 물어보기
   페이지가 질문 + 근거 조문을 한 덩어리로 묶어 클립보드에 넣는다.
   사용자는 쓰던 AI 창에 붙여넣기만 한다. 서버도 API 키도 쓰지 않는다.
   ══════════════════════════════════════════════════════════════════ */

/* 사규관리규정 제5조·제26조 — 정관 > 규정 > 시행세칙 > 지침 */
function regRank(name){
  var n = String(name||'');
  if(n.indexOf('정관') === 0) return 1;
  if(/세칙$/.test(n)) return 3;
  if(/규정$/.test(n)) return 2;
  return 4;
}
var RANKNAME = {1:'정관', 2:'규정', 3:'시행세칙', 4:'지침'};

/* 규정 지도 — 규정명과 장 제목. 본문에서 그때그때 뽑으므로 손볼 일이 없다 */
var regMap = (function(){
  var m = {}, order = [];
  U.forEach(function(u){
    if(!u.cur || u.kind!=='조문') return;
    if(!m[u.reg]){ m[u.reg] = []; order.push(u.reg); }
    var c = (u.chapter||'').trim();
    if(c && m[u.reg].indexOf(c) < 0) m[u.reg].push(c);
  });
  order.sort(function(a,b){ return regRank(a) - regRank(b) || a.localeCompare(b,'ko'); });
  return order.map(function(r){
    return '[' + RANKNAME[regRank(r)] + '] ' + r + ' — ' +
           (m[r].length ? m[r].join(' / ') : '(장 구분 없음)');
  }).join('\n');
})();

/* 현행 조문·별표 제목 전체 */
var titleList = U.filter(function(u){ return u.cur; })
  .map(function(u){ return u.reg + ' ' + u.label; }).join('\n');

/* 본문 전체를 한 덩어리로 — 낱말이 규정에 있는 말인지 가늠하는 데 쓴다 */
var ALLTEXT = (function(){
  var s = [];
  U.forEach(function(u){ if(u.cur) s.push(u.label, u.text); });
  return s.join('\n');
})();

/* '아버지가' → '아버지', '휴가를' → '휴가'.
   조사·어미를 한 글자씩 깎아 가며 규정에 실제로 있는 말을 찾는다.
   형태소 분석기 없이 할 수 있는 가장 단순한 방법이고, 한국어에서 꽤 잘 듣는다. */
var STOP = {};
('그리고 하지만 그러면 그런데 경우 때문 대해 대하여 관해 관하여 해당 사항 내용 방법 기준 '+
 '무엇 어떻게 얼마 언제 어디 누가 어느 몇일 며칠 '+
 '있나 있나요 있어 있어요 있는 있을 있다 없나 없어 없는 없다 '+
 '하나 하나요 하면 한다 하는 해도 해야 했나 했는 '+
 '되나 되나요 되면 된다 되는 돼요 '+
 '받나 받나요 받으 받으면 받는 받을 '+
 '주나 주나요 주는 줄까 '+
 '쓰면 쓰나 쓰는 쓸까 '+
 '인가 인가요 입니 입니까 인지 일까 일까요 '+
 '같은 같이 따라 따른 대한 의한 '+
 '알려 주세 주시 싶은 싶습 건가 건가요 한가 그것 이것 저것'
).split(' ').forEach(function(w){ STOP[w]=1; });

/* 긴 것부터 — 한 번만 뗀다 */
var JOSA = ('에서는 으로는 에게서 에서도 으로도 까지는 부터는 에서 에게 으로 이나 라도 마다 보다 '+
            '처럼 조차 까지 부터 에는 와는 과는 만큼 이란 이라 은 는 이 가 을 를 의 에 도 만 로 와 과 나 랑 께'
           ).split(' ');

function askTerms(q){
  var raw = String(q||'').split(/[^0-9A-Za-z가-힣]+/);
  var out = [];
  for(var i=0;i<raw.length;i++){
    var w = raw[i];
    if(w.length < 2 || STOP[w]) continue;
    var found = '';
    for(var L = w.length; L >= 2; L--){
      var s = w.slice(0, L);
      if(STOP[s]) continue;
      if(ALLTEXT.indexOf(s) >= 0){ found = s; break; }
    }
    /* 조사가 붙은 채로 걸린 경우 한 번 더 떼어 본다. 육아휴직은 → 육아휴직 */
    if(found){
      for(var k=0;k<JOSA.length;k++){
        var jo = JOSA[k];
        if(found.length - jo.length >= 2 && found.slice(-jo.length) === jo){
          var base = found.slice(0, found.length - jo.length);
          if(!STOP[base] && ALLTEXT.indexOf(base) >= 0){ found = base; }
          break;
        }
      }
    }
    if(found && out.indexOf(found) < 0) out.push(found);
  }
  return out;
}

/* 낱말이 몇 개 조문에 나오는지 — 흔한 말은 점수를 거의 안 준다 */
var DF = {};
function dfOf(term){
  if(DF[term] !== undefined) return DF[term];
  var n = 0;
  for(var i=0;i<U.length;i++){
    var u = U[i];
    if(!u.cur) continue;
    if((u.reg + '\n' + u.label + '\n' + u.text).indexOf(term) >= 0) n++;
  }
  return (DF[term] = n);
}

/* 질문에 걸리는 조문을 관련도 순으로.
   '있어' '되나' 같은 말은 어디에나 나오므로 사실상 무시한다 */
function askHits(q, limit){
  var terms = askTerms(q);
  if(!terms.length) return [];
  var N = 0;
  for(var i=0;i<U.length;i++) if(U[i].cur) N++;

  var good = [];
  terms.forEach(function(t){
    var df = dfOf(t);
    if(df === 0 || df > N * 0.25) return;        /* 너무 흔하면 버린다 */
    if(t.length <= 3 && df <= 3) return;         /* 짧은데 드물면 우연히 걸린 토막이다 */
    var w = Math.log(N / df);
    if(/\d/.test(t)) w *= 0.35;                  /* 4명·100만원 같은 수치는 우연히 겹치기 쉽다 */
    good.push({t: t, w: w});
  });
  if(!good.length) return [];
  good.sort(function(a,b){ return b.w - a.w; });

  var out = [];
  U.forEach(function(u){
    if(!u.cur) return;
    var blob = u.reg + '\n' + u.label + '\n' + u.text;
    var sc = 0, hit = 0;
    for(var i=0;i<good.length;i++){
      if(blob.indexOf(good[i].t) >= 0){ sc += good[i].w; hit++; }
    }
    if(!hit) return;
    sc *= (1 + 0.5 * (hit - 1));                 /* 여러 낱말이 겹치면 가산 */
    if(blob.indexOf(good[0].t) >= 0) sc *= 1.3;  /* 가장 귀한 낱말이 있으면 가산 */
    if(u.kind === '조문') sc *= 1.15;            /* 서식보다 조문을 앞세운다 */
    out.push({u: u, sc: sc});
  });
  out.sort(function(a,b){ return b.sc - a.sc; });

  /* 점수순으로 담되 한 사규에서 다섯 조문까지만.
     한 사안이 여러 사규에 나뉘어 있으니 한 곳이 자리를 다 먹으면 안 되고,
     반대로 핵심 사규를 한 조문으로 깎아도 안 된다. 나머지 사규는 위의 '규정 지도'가 알려 준다. */
  var cap = limit || 14, perReg = 5, pick = [], cnt = {};
  for(var i=0;i<out.length && pick.length<cap;i++){
    var u = out[i].u;
    if((cnt[u.reg] || 0) >= perReg) continue;
    cnt[u.reg] = (cnt[u.reg] || 0) + 1;
    pick.push(out[i]);
  }
  return pick.map(function(x){ return x.u; });
}

/* 실제로 점수에 쓰인 낱말만 보여 준다 */
function askUsedTerms(q){
  var N = 0;
  for(var i=0;i<U.length;i++) if(U[i].cur) N++;
  return askTerms(q).filter(function(t){
    var df = dfOf(t);
    return df > 0 && df <= N * 0.25 && !(t.length <= 3 && df <= 3);
  });
}

var FULLART = null;
function fullArticles(){
  if(FULLART === null){
    FULLART = U.filter(function(u){ return u.cur && u.kind==='조문'; });
  }
  return FULLART;
}

function buildPrompt(question, units, withTitles){
  var p = [];
  p.push('당신은 한국스포츠레저(주)의 사내규정을 찾아 주는 도우미입니다.');
  p.push('');
  p.push('## 질문');
  p.push(question);
  p.push('');
  p.push('위 질문에 지금 답하세요. 아래 자료를 읽고 바로 답변을 작성하면 됩니다.');
  p.push('자료를 접수했다는 안내만 하지 말고, 반드시 답까지 쓰세요.');
  p.push('');
  p.push('## 지켜야 할 것');
  p.push('1. 아래 자료에 적힌 내용만 근거로 답하세요. 추측해서 지어내지 마세요.');
  p.push('2. 관련 조문이 여럿이면 하나만 고르지 말고 전부 찾아 쓰세요. 이 회사 사규는');
  p.push('   정관 → 규정 → 시행세칙 → 지침 으로 짜여 있어, 한 사안이 여러 사규에');
  p.push('   나뉘어 있는 것이 보통입니다. 기준은 규정에, 절차와 서식은 시행세칙·지침에');
  p.push('   있는 식입니다. 한쪽만 보고 답하면 틀립니다.');
  p.push('3. 사규끼리 어긋나면 이 회사 사규관리규정 제26조를 따르세요.');
  p.push('   ① 정관·규정·시행세칙·지침 순으로 효력을 가지며, 상위 사규가 하위 사규에 우선한다.');
  p.push('   ② 같은 순위끼리는 나중에 시행된 사규가 앞선다.');
  p.push('   어긋나는 곳이 있으면 어느 쪽이 우선인지 밝혀 주세요.');
  p.push('4. 자료에 없으면 "발췌에 없습니다"라고 말하고 어느 규정을 더 찾아보면 좋을지');
  p.push('   알려 주세요. 일부만 있으면 어디까지가 자료에 있고 어디부터 없는지 나눠 주세요.');
  p.push('');
  p.push('## 답 형식');
  p.push('### 답');
  p.push('결론만 2~4줄.');
  p.push('');
  p.push('### 근거');
  p.push('관련 조문을 빠짐없이, 사규 순위가 높은 것부터.');
  p.push('- 규정명 제N조(제목) — 그 조문이 정한 것 한 줄');
  p.push('시행세칙이나 지침이 어느 규정을 구체화하는 관계면 그 관계도 적어 주세요.');
  p.push('');
  p.push('### 확인할 점');
  p.push('어긋나는 곳, 자료에 없는 부분, 예외·단서 조항. 없으면 "없음".');
  p.push('');
  p.push('마지막 줄에 이렇게 적으세요:');
  p.push('결재·보고·감사에 인용할 조문은 원본 한글 파일에서 확인하세요.');
  p.push('');
  p.push('## 규정 지도 (현행 ' + REGS.filter(function(r){return r.cur;}).length + '건)');
  p.push(regMap);
  p.push('');
  if(units.length){
    p.push(units.length > 100
      ? '## 현행 조문 전문 (' + units.length + '개 · 별표와 서식은 뺐습니다)'
      : '## 조문 발췌 (' + units.length + '개 · 사규 순위가 높은 것부터)');
    units = units.slice().sort(function(a,b){
      return regRank(a.reg) - regRank(b.reg) ||
             a.reg.localeCompare(b.reg,'ko') || (a.no||0) - (b.no||0);
    });
    units.forEach(function(u){
      p.push('### [' + RANKNAME[regRank(u.reg)] + '] ' + u.reg + ' ' + u.label +
             '  (시행 ' + u.date + ')');
      p.push(u.text.replace(/<\/?(table|thead|tbody|tr|th|td)[^>]*>/g, ' ')
                   .replace(/[ \t]+/g,' ').trim());
      p.push('');
    });
  }
  if(withTitles){
    p.push('## 현행 조문·별표 제목 전체');
    p.push('(본문은 없습니다. 어느 조문을 봐야 하는지 번호로 짚어 주세요.)');
    p.push(titleList);
    p.push('');
  }
  p.push('## 질문 (다시 적음)');
  p.push(question);
  p.push('');
  p.push('위 질문에 「답 / 근거 / 확인할 점」 형식으로 지금 답하세요.');
  return p.join('\n');
}

/* 검색창에서 가져온 낱말은 고정으로 두고, 질문칸은 자연어 전용으로 쓴다.
   한 칸에 섞어 쓰면 '나는', '유리' 같은 말이 검색어로 끌려 들어간다. */
var askPin = [];
function askSearchQ(){ return askPin.length ? askPin.join(' ') : $('#askq').value.trim(); }
function askAskQ(){ var t = $('#askq').value.trim(); return t || askPin.join(' '); }

var AIS = [
  ['ChatGPT', 'https://chatgpt.com/'],
  ['Claude',  'https://claude.ai/new'],
  ['Gemini',  'https://gemini.google.com/app']
];

function openAsk(){
  var el = $('#ask');
  if(!el){
    el = document.createElement('div');
    el.id='ask'; el.className='dlg';
    el.innerHTML='<div class="dlg-box ask-box" role="dialog" aria-label="AI에게 물어보기">'+
      '<div class="dlg-top"><b>AI에게 물어보기</b>'+
        '<span class="dlg-sp"></span>'+
        '<button class="dlg-x" title="닫기" aria-label="닫기">&times;</button></div>'+
      '<div class="ask-body">'+
        '<label class="ask-l" for="askq">무엇이 궁금하신가요? 평소 말투로 입력하셔도 됩니다.</label>'+
        '<div class="ask-pin" id="askpin"></div>'+
        '<textarea id="askq" rows="3" placeholder="예) 경조사 휴가 며칠 쓸 수 있나요?"></textarea>'+
        '<div class="ask-meta" id="askmeta"></div>'+
        '<p class="ask-note">이 페이지의 사규는 모두 알리오에 공시된 문서입니다. 다만 <b>질문에 적은 개인 사정은 외부 서비스로 전달</b>되니 유의하세요.</p>'+
        '<div class="ask-scope">'+
          '<label><input type="radio" name="askscope" value="hit" checked> 걸린 조문만<i>[로그인 불필요] 가볍습니다. 어느 AI든 됩니다.</i></label>'+
          '<label><input type="radio" name="askscope" value="full"> 조문 본문 전체<i>[로그인 필요] 약 400KB · 파일 업로드 기반 AI 작동</i></label>'+
        '</div>'+
        '<div class="ask-go" id="askgo"></div>'+
        '<p class="ask-big" id="askbig"></p>'+
      '</div></div>';
    document.body.appendChild(el);
    el.addEventListener('click', function(e){
      if(e.target===el || e.target.closest('.dlg-x')) closeAsk();
    });
    $('#askq').addEventListener('input', refreshAsk);
    el.querySelectorAll('input[name=askscope]').forEach(function(r){
      r.addEventListener('change', function(){ askTouched = true; refreshAsk(); });
    });
    $('#askgo').addEventListener('click', function(e){
      var b=e.target.closest('[data-ai]'); if(!b) return;
      if(b.dataset.off){ e.preventDefault(); return; }
      var link = (b.tagName === 'A');
      e.preventDefault();
      var go = sendAsk(b.dataset.ai, b, link);
      if(link && go) askPop(b.dataset.ai, b.href, go);   /* 바로 열지 않고 붙여넣기 안내를 먼저 */
    });
  }
  el.classList.add('on');
  document.body.classList.add('noscroll');

  /* 열 때마다 새로 시작한다. 검색창에 적어 둔 말이 있으면 그걸 출발점으로 */
  askTouched = false;
  var sc = el.querySelector('input[name=askscope][value="hit"]');
  if(sc) sc.checked = true;
  askPin = String(state.q || '').split(/\s+/).filter(function(w){ return w; });
  $('#askpin').innerHTML = askPin.length
    ? '<span class="pin-l">검색어</span>' +
      askPin.map(function(w){ return '<span class="pin">' + esc(w) + '</span>'; }).join('')
    : '';
  var q = $('#askq');
  q.value = '';
  q.placeholder = askPin.length ? '관련 질문을 입력해 주세요.'
                                : '예) 경조사 휴가 며칠 쓸 수 있나요?';

  refreshAsk();
  setTimeout(function(){ q.focus(); q.select(); }, 30);
}
function closeAsk(){
  var el=$('#ask'); if(el) el.classList.remove('on');
  document.body.classList.remove('noscroll');
}

var askTouched = false;
function askScope(){
  var r = document.querySelector('input[name=askscope]:checked');
  return r ? r.value : 'hit';
}
function askPack(q){
  var hits = q ? askHits(q, 14) : [];
  var sc = askScope();
  if(sc === 'full')  return {hits: fullArticles(), titles:false, kind:'full',  found:hits.length};
  if(sc === 'title') return {hits: hits,           titles:true,  kind:'title', found:hits.length};
  return {hits: hits, titles:false, kind:'hit', found:hits.length};
}
function refreshAsk(){
  var q  = askSearchQ();          /* 조문을 고르는 말 */
  var aq = askAskQ();             /* AI 에게 보낼 질문 */
  var hits = q ? askHits(q, 14) : [];

  /* 걸리는 조문이 없으면 본문 전체로 자동 전환 — 사람이 손대기 전까지만 */
  if(q && !askTouched){
    var want = hits.length ? 'hit' : 'full';
    var r = document.querySelector('input[name=askscope][value="'+want+'"]');
    if(r) r.checked = true;
  }

  var pack = askPack(q);
  var size = aq ? buildPrompt(aq, pack.hits, pack.titles).length : 0;
  var terms = askUsedTerms(q);

  $('#askmeta').innerHTML = !aq
    ? '<span class="dim">질문을 적으면 보낼 자료를 고릅니다.</span>'
    : ((terms.length ? '찾은 낱말 <b>' + terms.map(esc).join('</b> · <b>') + '</b> — ' : '') +
       '조문 <b>' + hits.length + '개</b>' +
       (hits.length ? ' (' + hits.slice(0,3).map(function(u){
          return esc(u.reg + ' ' + u.label); }).join(' · ') + (hits.length>3?' 외':'') + ')' : '') +
       (!hits.length ? '<span class="warn-s">규정에 그대로 쓰인 말이 없습니다. ' +
          (askScope()==='full' ? '조문 본문 전체를 보냅니다.' : '아래에서 <b>조문 본문 전체</b>를 골라 주세요.') +
          '</span>' : '') +
       '<span class="dim"> · 보낼 꾸러미 ' + (size/1024).toFixed(1) + 'KB</span>');

  var big = size > 60000;
  $('#askgo').innerHTML = AIS.map(function(a){
    /* window.open 으로 열면 휴대폰이 앱으로 넘기지 않는다. 진짜 링크여야 한다 */
    return '<a class="aibtn" href="'+a[1]+'" target="_blank" rel="noopener"'+
           ' data-ai="'+a[0]+'"'+(aq?'':' data-off="1"')+'>'+a[0]+'에서 열기</a>';
  }).join('') +
    '<button class="aibtn plain" data-ai="파일"'+(aq?'':' disabled')+'>' +
      (big ? '파일로 내려받기 (권장)' : '파일로 내려받기') + '</button>' +
    '<button class="aibtn plain" data-ai="복사"'+(aq?'':' disabled')+'>프롬프트만 복사</button>';
  var warn = $('#askbig');
  if(warn) warn.innerHTML = big
    ? '꾸러미가 큽니다. <b>파일을 AI 창에 끌어다 놓고, 이어서 Ctrl+V 로 질문을 붙여넣으세요.</b> ' +
      '질문을 같이 보내지 않으면 AI 가 “자료 접수했습니다”라고만 답하고 끝냅니다.'
    : '';
}

/* 파일을 첨부할 때 대화창에 함께 붙일 짧은 글.
   질문이 큰 파일 속에 묻히면 AI 가 '자료 접수했습니다'로만 답하고 끝낸다. */
function askLine(q){
  return [
    '첨부한 사규 자료의 조문만 근거로 아래 질문에 답해 주세요.',
    '',
    '질문: ' + q,
    '',
    '지켜 주세요.',
    '- 자료에 적힌 내용만 근거로 하고 추측해서 지어내지 마세요.',
    '- 관련 조문이 여럿이면 하나만 고르지 말고 전부 찾아 쓰세요.',
    '  이 회사 사규는 정관 → 규정 → 시행세칙 → 지침 으로 짜여 있어,',
    '  기준은 규정에, 절차와 서식은 시행세칙·지침에 나뉘어 있는 것이 보통입니다.',
    '- 사규끼리 어긋나면 사규관리규정 제26조에 따라 상위 사규를 우선하고,',
    '  같은 순위끼리는 나중에 시행된 것을 우선하여 어느 쪽이 맞는지 밝혀 주세요.',
    '- 자료에 없으면 "발췌에 없습니다"라고 말하고 어느 규정을 더 봐야 할지 알려 주세요.',
    '',
    '아래 형식으로 답해 주세요.',
    '### 답 — 결론만 2~4줄',
    '### 근거 — 관련 조문 전부, 사규 순위가 높은 것부터. 「규정명 제N조(제목) — 정한 내용」',
    '### 확인할 점 — 어긋나는 곳, 자료에 없는 부분, 예외·단서. 없으면 "없음"',
    '',
    '마지막 줄: 결재·보고·감사에 인용할 조문은 원본 한글 파일에서 확인하세요.'
  ].join('\n');
}

function copyText(text){
  try{
    var ta=document.createElement('textarea');
    ta.value=text; ta.style.cssText='position:fixed;top:-9999px';
    document.body.appendChild(ta); ta.select();
    var ok=document.execCommand('copy'); document.body.removeChild(ta);
    if(ok) return true;
  }catch(e){}
  if(navigator.clipboard){ try{ navigator.clipboard.writeText(text); return true; }catch(e){} }
  return false;
}
function dlPrompt(text, clip){
  copyText(clip === undefined ? text : clip);
  try{
    var blob = new Blob([text], {type:'text/plain;charset=utf-8'});
    var a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = '사규질문_' + new Date().toISOString().slice(0,10) + '.txt';
    document.body.appendChild(a); a.click();
    setTimeout(function(){ URL.revokeObjectURL(a.href); a.remove(); }, 2000);
    return true;
  }catch(e){ return false; }
}

/* AI 창을 열기 전 안내. 여는 단추는 진짜 링크여야 휴대폰이 앱으로 넘긴다 */
function askPop(name, href, how){
  var phone = /Android|iPhone|iPad|Mobile/i.test(navigator.userAgent) || (navigator.maxTouchPoints > 1 && window.innerWidth < 1100);
  var paste = phone ? '입력칸을 길게 눌러 붙여넣기' : 'Ctrl + V';
  var t = {
    copy: ['질문을 복사했습니다', esc(name)+' 입력칸에 <em>붙여넣기</em>를 해야<br>질문이 들어갑니다.<small>'+paste+'</small>'],
    file: ['파일을 내려받고 질문을 복사했습니다', esc(name)+'에 <em>파일을 올린 뒤 붙여넣기</em>를 해야<br>질문이 들어갑니다.<small>'+paste+'</small>'],
    fail: ['복사하지 못했습니다', '취소한 뒤 <em>파일로 내려받기</em>를 눌러<br>그 파일을 '+esc(name)+'에 올려 주세요.']
  }[how];
  var el = document.createElement('div');
  el.className = 'pop';
  el.innerHTML = '<div class="pop-box" role="alertdialog" aria-label="'+t[0]+'"><b>'+t[0]+'</b><p>'+t[1]+'</p>'+
    '<div class="pop-go"><button type="button">취소</button>'+
    '<a href="'+esc(href)+'" target="_blank" rel="noopener">'+esc(name)+' 열기</a></div></div>';
  function shut(){ window.removeEventListener('keydown', key, true); el.remove(); }
  function key(e){ if(e.key === 'Escape'){ e.stopPropagation(); shut(); } }
  el.addEventListener('click', function(e){
    if(e.target === el || e.target.closest('button')) shut();
    else if(e.target.closest('a')) setTimeout(shut, 50);
  });
  window.addEventListener('keydown', key, true);   /* 뒤의 질문창까지 닫히지 않게 먼저 받는다 */
  document.body.appendChild(el);
  el.querySelector('a').focus();
}

function sendAsk(which, btn, fromLink){
  var q  = askSearchQ();
  var aq = askAskQ();
  if(!aq){ toast('질문을 적어 주세요'); return false; }
  var pack = askPack(q);
  var text = buildPrompt(aq, pack.hits, pack.titles);
  var big = text.length > 60000;

  if(which === '파일'){
    var okf = dlPrompt(text, askLine(aq));
    toast(okf ? '파일을 내려받고 질문을 복사했습니다. 파일을 끌어다 놓고 Ctrl+V 하세요'
              : '내려받기가 막혀 질문만 복사했습니다');
    return false;
  }

  /* 복사를 먼저 — 새 탭이 뜨면 클립보드 권한을 잃는 브라우저가 있다 */
  var ok = copyText(text);

  if(which === '복사'){
    toast(ok ? '복사했습니다. AI 창에 붙여넣으세요' : '복사에 실패했습니다');
    if(btn){ var t=btn.textContent; btn.textContent='복사됨'; setTimeout(function(){btn.textContent=t;},1200); }
    return false;
  }
  if(big){ dlPrompt(text, askLine(aq)); }   /* 붙여넣기가 잘리므로 파일 + 짧은 질문 */
  else { ok = copyText(text); }
  if(!fromLink){                      /* 링크가 아닌 경로(옛 브라우저 등)에서만 직접 연다 */
    var url='';
    for(var i=0;i<AIS.length;i++) if(AIS[i][0]===which) url=AIS[i][1];
    window.open(url, '_blank', 'noopener');
  }
  return big ? 'file' : (ok ? 'copy' : 'fail');
}

/* ───── 이벤트 ───── */
function toast(msg){ var t=$('#toast'); t.textContent=msg; t.className='toast show';
  clearTimeout(toast.t); toast.t=setTimeout(function(){t.className='toast';},1600); }
function copy(txt,btn,msg){
  var ok=function(){ toast(msg); if(btn){var o=btn.textContent;btn.textContent='복사됨';btn.className='mini done';
    setTimeout(function(){btn.textContent=o;btn.className=btn.className.replace(' done','');},1200);} };
  if(navigator.clipboard&&navigator.clipboard.writeText){
    navigator.clipboard.writeText(txt).then(ok,function(){fallback(txt,ok);});
  } else fallback(txt,ok);
}
function fallback(txt,ok){
  var ta=document.createElement('textarea'); ta.value=txt;
  ta.style.cssText='position:fixed;top:-999px'; document.body.appendChild(ta);
  ta.select(); try{document.execCommand('copy'); ok();}catch(e){ toast('복사에 실패했습니다'); }
  document.body.removeChild(ta);
}

document.addEventListener('click',function(e){
  var row=e.target.closest('.vboard tr[data-ver]');
  if(row){ if(row.dataset.ver!==state.reg){ state.reg=row.dataset.ver; render(); } return; }
  var t=e.target.closest('button, a[data-goreg]'); if(!t) return;
  var d=t.dataset;
  if(d.goreg!==undefined) e.preventDefault();
  if(d.tog!==undefined){ t.parentNode.classList.toggle('open'); return; }
  if(d.reg!==undefined){ listScroll=0; fromMap=false; state.map=false; state.talk=false; state.reg=d.reg; state.cat=''; state.fx=''; setSide(false); render(); return; }
  if(d.cat!==undefined){ state.map=false; state.talk=false; state.cat=d.cat; state.reg=''; state.q=''; $('#q').value=''; render(); return; }
  if(d.sreg!==undefined){ listScroll=$('#body').scrollTop; fromMap=false; state.map=false; state.reg=d.sreg; state.fx=''; render(); return; }
  if(d.open!==undefined){ var u=U[+d.open]; listScroll=$('#body').scrollTop; state.reg=u.rkey; state.jump=u.id; render(); return; }
  if(d.cite!==undefined){ copy(cite(U[+d.cite]),t,'조항 표기를 복사했습니다'); return; }
  if(d.q!==undefined){ state.q=d.q; $('#q').value=d.q; state.reg=''; render(); return; }
  if(d.goreg!==undefined){ listScroll=0; state.reg=d.goreg; state.cat=''; state.fx=''; render(); return; }
  if(d.side!==undefined){ setSide(!document.body.classList.contains('side-open')); return; }
  if(d.map!==undefined){
    state.talk=false;
    if(!state.map) mapBack={q:state.q,cat:state.cat,kind:state.kind,reg:state.reg,sc:$('#body').scrollTop};
    fromMap=false; state.map=true; state.reg=''; state.fx=''; setSide(false); render(); return;
  }
  if(d.mapx!==undefined){ closeMap(); return; }
  if(d.talk!==undefined){
    if(!state.talk){
      talkBack={q:state.q,cat:state.cat,kind:state.kind,reg:state.reg,map:state.map,sc:$('#body').scrollTop};
      talk.nm = talk.nm || tkMyName();
      talk.reply=''; talk.rtx=''; talk.err='';
      state.talk=true; state.map=false; state.reg=''; state.fx=''; setSide(false);
      render(); tkLoad(); return;
    }
    closeTalk(); return;
  }
  if(d.tkx!==undefined){ closeTalk(); return; }
  if(d.tkre!==undefined){ talk.reply=d.tkre; talk.rtx=''; renderTalk();
    var rt=$('#tkrta'); if(rt) rt.focus(); return; }
  if(d.tkst!==undefined){ tkState(d.tkst, d.v); return; }
  if(d.tkcan!==undefined){ talk.reply=''; talk.rtx=''; renderTalk(); return; }
  if(d.tksend!==undefined){ tkSend(d.tksend); return; }
  if(d.tkmod!==undefined){
    if(tkAdmin()){ tkSetAdmin(false); tkKey(null); talk.reply=''; talk.askKey=false; renderTalk();
      toast('담당자 모드를 껐습니다'); return; }
    talk.askKey = true; talk.kx = ''; renderTalk();
    var kx = $('#tkkx'); if(kx) kx.focus(); return;
  }
  if(d.tkkno!==undefined){ talk.askKey=false; talk.kx=''; renderTalk(); return; }
  if(d.tkkgo!==undefined){
    var k = String(talk.kx || '').trim();
    if(!k){ toast('암호를 입력해 주세요'); return; }
    if(!TALK_URL){ tkKey(k); tkSetAdmin(true); talk.askKey=false; renderTalk(); toast('담당자 모드를 켰습니다'); return; }
    talk.busy = true; renderTalk();
    fetch(TALK_URL, { method:'POST', body: JSON.stringify({ act:'auth', key:k }) })
      .then(function(r){ return r.json(); })
      .then(function(x){
        talk.busy = false;
        if(x && x.ok){ tkKey(k); tkSetAdmin(true); talk.askKey=false; talk.kx=''; renderTalk();
          toast('담당자 모드를 켰습니다 — 답변과 처리상태를 정할 수 있습니다'); }
        else { talk.kx=''; renderTalk(); toast('암호가 맞지 않습니다'); }
      })
      .catch(function(){ talk.busy=false; renderTalk(); toast('확인하지 못했습니다'); });
    return;
  }
  if(d.mreg!==undefined){
    fromMap=true; listScroll=0; state.map=false; state.reg=d.mreg; state.fx=''; render(); return;
  }
  if(d.back!==undefined){
    if(fromMap){ fromMap=false; state.map=true; state.reg=''; state.fx=''; render(); return; }
    var sc = listScroll; listScroll = 0;
    state.reg=''; state.fx=''; render();
    if(sc) $('#body').scrollTop = sc;
    return;
  }
  if(d.fx!==undefined){ fxStep(+d.fx); var fq=$('#fxq'); if(fq) fq.focus(); return; }
  if(d.diff!==undefined){ openDiff(d.diff); return; }
  if(d.ask!==undefined){ openAsk(); return; }
  if(d.reset!==undefined){
    state.kind=''; state.cur=true; state.cat=''; state.sort='date';
    state.q=''; $('#q').value=''; state.reg='';
    render(); toast('조건을 모두 껐습니다'); return; }
  if(d.theme!==undefined){ toggleTheme(); return; }
  if(d.full!==undefined){ var v=U[+d.full]; copy(cite(v)+'\n\n'+v.text,t,'조문 본문을 복사했습니다'); return; }
  if(d.kind!==undefined){ state.kind=(state.kind===d.kind?'':d.kind); state.reg=''; render(); return; }
  if(d.old!==undefined){ state.cur=!state.cur; render(); return; }
  if(d.home!==undefined){ state.q=''; $('#q').value=''; state.cat=''; state.kind=''; state.reg=''; state.fx=''; state.map=false; state.talk=false; fromMap=false; setSide(false); render(); return; }
});
$('#q').addEventListener('input',function(e){
  state.q=e.target.value; state.reg=''; state.map=false; state.talk=false; render();
});
/* 찾기 박스는 render 로 다시 그려지므로 위임한다 */
document.addEventListener('input',function(e){
  if(e.target && e.target.id==='fxq'){ state.fx=e.target.value; fxRun(state.fx); return; }
  if(e.target && e.target.id==='tknm'){ talk.nm=e.target.value; return; }
  if(e.target && e.target.id==='tktx'){ talk.tx=e.target.value; return; }
  if(e.target && e.target.id==='tkrta'){ talk.rtx=e.target.value; return; }
  if(e.target && e.target.id==='tkkx'){ talk.kx=e.target.value; return; }
});
document.addEventListener('keydown',function(e){
  if(!e.target || e.target.id!=='fxq') return;
  if(e.key==='Enter'){ e.preventDefault(); fxStep(e.shiftKey?-1:1); return; }
  if(e.key==='Escape'){ e.preventDefault(); e.stopPropagation();
    e.target.value=''; state.fx=''; fxRun(''); return; }
}, true);
document.addEventListener('keydown',function(e){
  if(!(e.ctrlKey||e.metaKey) || (e.key!=='f' && e.key!=='F')) return;
  var fq=$('#fxq'); if(!fq) return;
  e.preventDefault(); fq.focus(); fq.select();
}, true);
$('#clr').addEventListener('click',function(){ state.q=''; $('#q').value=''; $('#q').focus(); state.reg=''; render(); });
document.addEventListener('click', function(e){
  if(!isNarrow() || !document.body.classList.contains('side-open')) return;
  if(e.target.closest('.side') || e.target.closest('[data-side]')) return;
  setSide(false);
}, true);
document.addEventListener('keydown',function(e){
  var ae=document.activeElement, tg=ae?ae.tagName:'';
  if(e.key==='Escape' && document.body.classList.contains('side-open')){ setSide(false); return; }
  if(e.key==='/' && tg!=='INPUT' && tg!=='TEXTAREA' && !state.reg){ e.preventDefault(); $('#q').focus(); }
  if(e.key==='Escape'){
    if(state.talk){ closeTalk(); return; }
    if(state.map){ closeMap(); return; }
    state.q=''; $('#q').value=''; state.fx='';
    state.reg=''; state.cat=''; state.kind=''; fromMap=false; render(); }
});
document.querySelectorAll('[data-kind]').forEach(function(b){
  b.addEventListener('click',function(){ document.querySelectorAll('[data-kind]').forEach(function(x){x.classList.toggle('on',x.dataset.kind===state.kind&&state.kind!=='');}); });
});
/* 다크모드 */
function applyTheme(dark){
  document.body.classList.toggle('dark', !!dark);
  var b=$('#themebtn'); if(b) b.textContent = dark ? '일반 모드' : '다크 모드';
  try{ localStorage.setItem('사규검색.dark', dark?'1':'0'); }catch(e){}
}
function toggleTheme(){ applyTheme(!document.body.classList.contains('dark')); }
try{ applyTheme(localStorage.getItem('사규검색.dark')==='1'); }catch(e){ applyTheme(false); }

/* 주소로 특정 조문 열기 */
document.addEventListener('keydown',function(e){
  if(e.key!=='Escape') return;
  var a=$('#ask'); if(a && a.classList.contains('on')){ closeAsk(); e.stopPropagation(); return; }
  var el=$('#dlg'); if(el && el.classList.contains('on')){ closeDiff(); e.stopPropagation(); }
}, true);

function openFromHash(){
  var u=findByHash(location.hash);
  if(!u) return false;
  state.reg=u.rkey; state.jump=u.id; state.q=''; $('#q').value=''; state.fx='';
  if(!u.cur) state.cur=false;
  render();
  return true;
}
window.addEventListener('hashchange', function(){ openFromHash(); });

if(!openFromHash()) render();
sendHit();
})();
"""

_HEAD = r"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>사규 한눈에 - 한국스포츠레저 전자규정집</title>
<style>
"""
_MID  = r"""</style>
</head>
<body>
<div class="flag"><i></i><i></i><i></i><i></i></div>
<div class="mhead">
  <button class="menu-btn" data-side="1" aria-label="규정 목록 열기">&#9776;</button>
  <span>전자규정집</span><small class="sitever"></small>
</div>
<div class="wrap">
  <aside class="side" id="sidewrap">
    <div class="brand">
      <button class="bt" data-home="1" title="처음으로">
        <h1>전자규정집<small class="sitever"></small></h1>
        <p>한국스포츠레저(주) 내부규정</p>
      </button>
      <button class="mapbtn" data-map="1" id="mapbtn" title="사규 현황판 — 분류와 구분으로 한눈에 보기">현황판</button>
      <button class="sideclose" data-side="1" title="목록 닫기" aria-label="목록 닫기">&times;</button>
    </div>
    <div class="side-scroll" id="side"></div>
    <div class="side-foot">
      <button class="themebtn" id="themebtn" data-theme="1">다크 모드</button>
      <a class="qrbox" href="https://haley-kospole.github.io/kospole-rules/" target="_blank" rel="noopener" title="사규 한눈에 주소"><img src="data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAYgAAAGICAIAAADUIeBxAAAH7ElEQVR42u3d0Y1bRwyG0V+Bm0klqSpPqSqVpJybCgxYwNAk557zbOxqJfnDXIAYfp7nCcAkf3gLAGECECZAmACECRAmAGEChAlAmACECRAmAGEChAlAmABhAhAmQJgAhAlAmABhAhAmQJgAhAkQJgBhAhAmQJgAhAkQJgBhAoQJ4Hf6Uf0L/vzr7xVvxH///tPye3/2/nz7ek79nFM//9vP/dTPqf58u97nt/1/cWICPMoBCBMgTADCBAgTgDABMceUd84NZdhcyak5oGlzOtP+3i3zRFv+vzgxAR7lAIQJECYAYQIQJkCYALJsjinFcxNdcx/V9w1N+7um3dN06t9/+3O2zH9t+V45MQEe5QCECRAmAGEChAlAmICYYyJv3k83bb9b13wQTkwAwgQIE4AwAcIEIEyAMAHEHNOFqudxqueDtt8Ddeqepi33GTkxAQgTIEwAwgQIE4AwAQgTEHNMuWm/VfW9RdV71rrmnrbsO6ueV5o2v+bEBCBMgDABCBMgTADCBCBMQMwxpWLOJcv3zZ2aD6qeq5r2+rf8e/9fnJgAYQIQJkCYAIQJQJgAYQL4JZ/nebwLmbcnbss8TvU9UNXzPtWflz10TkyAMAEIEyBMAMIEIEyAMAFk5RxT13xNhu2b67qP6da9Zl1797q+P9s/XycmwKMcgDABwgQgTIAwAQgTEHvlsmuv3LT7d6r/rlOvf/setwzb97d93mra++DEBHiUAxAmQJgAhAkQJgBhAuI+ptyx5+vWe5qmzbN03Wc07e+ddp/R9nu4nJgAj3IAwgQIE4AwAcIEIExAzDFl116w6vuVuuZcps3RvO1epFv3x3XNqTkxAR7lAIQJECYAYQKEyVsACBNAmvfKTdsj1nUfU/V81rd77qrnhqbtZTv191a//i3zXE5MgEc5AGECECZAmACECRAmgCybY5qmax5n2h636jmaLff+ZNi9YNP2OXbN/TkxAR7lAIQJECYAYQKECUCYgJhjyq45oxTPodx6380Wt97rVD3Ptf1768QECBOAMAHCBCBMgDABCBPwOp/nefKme2Sq7505NT9SfQ/Oqfukpn0uXT+n+v182946JybAoxyAMAHCBCBMgDABCBMQ9zFl5n06p/599fxI9T0+W+456vrcu+bXps2dOTEBCBMgTADCBAgTgDABCBMQ9zHlpr1gWX5fT9dcUvXrn7bHbcv9SlvuaXJiAjzKAQgTIEwAwgQIE4AwAXEfU+7YK5dL99ZNux+q6/Oatoeua45s2j44JybAoxyAMAHCBCBMAMIECBNAhs4xnZqnqN5HlmF74qbdZ5Rh82tb5qS69utN24vnxAR4lAMQJkCYAIQJECZvASBMAGneK5flcyu33ic17edvmQvrurfr1v1xTkyARzkAYQKECUCYAGECECaADN0rl+L9X9U/Z9pc1bTfW33PUdfr7LrP6NTrnDbf5MQEeJQDECZAmACECRAmAGECYo4pu+aVuuZNqu8t6prDyrA5qWn7AafdRzbtHiUnJsCjHIAwAcIEIEwAwgQIE0CGzjFV74+r3ju2fY5m2h66ru9V1x63NM39OTEBCBMgTADCBAgTgDABCBOwzOd5nkyaQ6meG0rxnMiWuaGu+5iyZM9g1/d82p5EJyYAYQKECUCYAGECECZAmADy0r1yOTQPUj0fVH0PVJrmnk7N3XTtB6z+OVv21m2fe3JiAjzKAQgTIEwAwgQIE4AwATHHlDvuXeqaH+m6T6d63qRrP+CWfXNZsj9uy7yVExPgUQ5AmABhAhAmQJgAhAmIOaZluuZQtty7VP3+nLrnqPrvzZL9hl3fq2lzW05MgEc5AGEChAlAmABhAhAm4HU+z/Nkw564rntkquc4uuaPpt2rNe0+rK7Xs/376cQEeJQDECZAmACECUCYAGECyLL7mG6dP/r29Zx6H269l2fLvsIt/y+cmACECRAmAGEChAlAmACECchL55iq52um3ddzaj7o1Puw/b6krr17W9z6dzkxAcIEIEyAMAEIEyBMAMIExF65vHPOZct8Vtc9Vlv2+nXd09T1Ple/D/bKAQgTIEwAwgQIE4AwAcIEkEvmmKr3YU2bDzo1JzJtH9z2e3+6Xn/XPjj3MQEIEyBMAMIECBOAMAEIExBzTFepvodoyxzNlvmsaXND7odyYgI8ygEIEyBMAMIEIEyAMAH8kh9ZsicuL7u/pnoe6tu5lWnzOF33fG25N8p9TADCBAgTgDABwgQgTADCBMQcUzbOiXTdyzPt3qKuz6X6dVa/P133XnX9vU5MgEc5AGECECZAmACECRAmgFwyx5Rhe9C6fk7XvEn1Xrwt+/K2f89z6X1kTkyARzkAYQKECUCYAGECECYg5pjIhL1v1XvWuvbBVe9H69pPt2Vua8s9TU5MgEc5AGEChAlAmABhAhAmIOaYyO/cL9Y1PzJtn93b5tpO3W9V/Tk6MQEIEyBMAMIECBOAMAHCBJCXzjFN22/Vta8tS/aXTdu7N+170vX+/+z3bnk/nZgAj3IAwgQIE4AwAcIEIExAzDHljvmaafc0bX8/u/bWbfkcb73fyl45AGEChAlAmABhAhAmQJgAfpPP8zzeBcCJCUCYAGECECZAmACECRAmAGECECZAmACECRAmAGEChAlAmABhAhAmAGEChAlAmABhAhAmQJgAhAlAmABhAhAmQJgAhAkQJgBhAt7rf2cmlNQIp5EnAAAAAElFTkSuQmCC" alt="사규 한눈에 QR"></a>
      <p class="qrcap">휴대폰으로 스캔하면 어디서나 열립니다</p>
      <img src="data:image/png;base64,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" alt="한국스포츠레저(주)" width="420" height="114">
    </div>
  </aside>
  <div class="main">
    <div class="searchbar">
      <div class="sfield">
        <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><circle cx="11" cy="11" r="7"/><path d="m20 20-3.5-3.5"/></svg>
        <input id="q" type="text" autocomplete="off" spellcheck="false"
               placeholder="낱말 또는 조문 번호로 찾기  (예: 경조사 휴가 / 인사규정 23조 / 법인카드)">
        <button class="clr" id="clr" title="지우기" aria-label="지우기">&times;</button>
      </div>
      <div class="tools">
        <button class="chip" data-kind="조문">조문만</button>
        <button class="chip" data-kind="별표">별표·서식만</button>
        <button class="chip" data-old="1" id="oldbtn">구버전 포함</button>
        <button class="chip reset dim" data-reset="1" id="resetbtn">조건초기화</button>
        <button class="askbtn" data-ask="1" title="질문과 근거 조문을 복사해 AI 창을 엽니다"><svg width="13" height="13" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 3.5 13.7 9l5.5 1.7-5.5 1.7L12 18l-1.7-5.6L4.8 10.7 10.3 9z"/><path d="M18.5 16.5l.7 2.1 2.1.7-2.1.7-.7 2.1-.7-2.1-2.1-.7 2.1-.7z"/></svg>AI에게 물어보기</button>
        <span class="sp"></span>
        <span class="right">
          <span class="cnt" id="cnt"></span>
        </span>
      </div>
    </div>
    <div class="body" id="body"></div>
  </div>
</div>
<div class="toast" id="toast"></div>
<script>var DATA=
"""
_TAIL = r""";
"""
_FOOT = r"""
</script>
<script>
/* 버전 표시: 번호와 날짜는 version.json 에서만 고친다. 'v2.0 26.12.25.' 꼴로 제목 옆에 보인다 */
(function(){
  fetch('version.json',{cache:'no-store'}).then(function(r){ return r.json(); }).then(function(v){
    var t=v.version+' '+String(v.released).replace(/^20/,'').replace(/\.$/,'')+'.';
    document.querySelectorAll('.sitever').forEach(function(e){ e.textContent=t; });
  }).catch(function(){});
})();
</script>
</body>
</html>
"""


def assemble(data):
    payload = json.dumps(data, ensure_ascii=False, separators=(',', ':'))
    return _HEAD + _CSS + _MID + payload + _TAIL + _JS + _FOOT


# ==========================================================================
# 알리오 클라이언트
# ==========================================================================

LIST_PAGE = 'https://www.alio.go.kr/item/itemOrganList.do?apbaId={apba}&reportFormRootNo={rpt}'
LIST_API  = 'https://www.alio.go.kr/item/itemReportListSusi.json'
BOARD     = ('https://www.alio.go.kr/item/itemBoard{rpt}.do?disclosureNo=null&apbaId={apba}'
             '&nowcode={rpt}&reportFormNo={rpt}&table_name=COMM_RULE&idx_name=RULE_NO'
             '&idx={idx}&reportGbn=N&bid_type={bt}')
DOWNLOAD  = 'https://www.alio.go.kr/download/rulefiledown.json?fileNo={no}'

UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
      '(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36')


class Alio:
    """알리오 내부규정 공시 조회. 쿠키를 들고 다녀야 목록 API가 응답한다."""

    def __init__(self, apba_id, report_no, timeout=40, insecure=False):
        self.apba, self.rpt, self.timeout = apba_id, report_no, timeout
        cj = http.cookiejar.CookieJar()
        handlers = [urllib.request.HTTPCookieProcessor(cj)]
        if insecure:                      # 사내 SSL 검사 장비가 있는 망을 위한 탈출구
            ctx = ssl.create_default_context()
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
            handlers.append(urllib.request.HTTPSHandler(context=ctx))
        self.op = urllib.request.build_opener(*handlers)
        self.referer = LIST_PAGE.format(apba=self.apba, rpt=self.rpt)
        self._warm = False

    def _req(self, url, data=None, ctype=None):
        req = urllib.request.Request(url, data=data)
        req.add_header('User-Agent', UA)
        req.add_header('Accept-Language', 'ko-KR,ko;q=0.9')
        req.add_header('Referer', self.referer)
        if ctype:
            req.add_header('Content-Type', ctype)
            req.add_header('X-Requested-With', 'XMLHttpRequest')
        return self.op.open(req, timeout=self.timeout)

    def warm(self):
        """목록 페이지를 먼저 열어 세션 쿠키를 받는다."""
        if not self._warm:
            self._req(self.referer).read()
            self._warm = True

    def list_rules(self):
        """공시된 규정 전체를 [{제목, 시행일, idx, bt}] 로 돌려준다."""
        self.warm()
        out, page = [], 1
        while page <= 30:
            body = _json.dumps({
                'pageNo': page, 'apbaId': self.apba, 'apbaType': 'A2005',
                'reportFormRootNo': self.rpt, 'search_word': '',
                'search_flag': 'title', 'bid_type': '', 'enfc_istt': ''
            }).encode('utf-8')
            r = self._req(LIST_API, body, 'application/json; charset=UTF-8')
            j = _json.loads(r.read().decode('utf-8'))
            d = (j or {}).get('data') or {}
            res = d.get('result') or []
            if not res:
                break
            for x in res:
                out.append({
                    '규정명': (x.get('title') or '').strip(),
                    '시행일': (x.get('stDate') or '').replace('.', '-'),
                    '공시일': (x.get('idate') or '').replace('.', '-'),
                    'idx': str(x.get('idx') or ''),
                    'bt': str(x.get('bidType') or ''),
                })
            total = (d.get('page') or {}).get('totalPage') or 1
            if page >= total:
                break
            page += 1
        if not out:
            raise RuntimeError('알리오 목록이 비어 있습니다. 공시 페이지 구조가 바뀌었을 수 있습니다.')
        return out

    def files_of(self, idx, bt):
        """상세 페이지에서 첨부파일 [(fileNo, 파일명)] 을 뽑는다."""
        import re as _re, html as _html
        url = BOARD.format(rpt=self.rpt, apba=self.apba, idx=idx, bt=bt)
        page = self._req(url).read().decode('utf-8', 'replace')
        found, seen = [], set()
        for m in _re.finditer(
                r'/download/rulefiledown\.json\?fileNo=(\d+)"[^>]*>(.*?)</a>', page, _re.S):
            no = m.group(1)
            nm = _html.unescape(_re.sub(r'<[^>]+>', '', m.group(2))).strip()
            if no not in seen and nm:
                seen.add(no)
                found.append((no, nm))
        if not found:   # 파일명이 링크 밖에 있는 변형 대응
            for m in _re.finditer(r'rulefiledown\.json\?fileNo=(\d+)', page):
                if m.group(1) not in seen:
                    seen.add(m.group(1))
                    found.append((m.group(1), 'file_%s' % m.group(1)))
        return found

    def download(self, file_no):
        self.warm()
        return self._req(DOWNLOAD.format(no=file_no)).read()


# ==========================================================================
# 본체
# ==========================================================================

CATS = ['00. 정관', '01. 조직운영 관련 규정', '02. 인사·보수 관련 규정',
        '03. 예산·회계 관련 규정', '04. 정보보호 관련 규정', '05. 계약 관련 규정',
        '06. 문서·자산·안전 관련 규정', '07. 기타']

# 새로 제정될 사규의 분류를 미리 정해 둔 것. 이름에 이 낱말이 들어 있으면 그 분류로 넣는다.
# 처음 올라올 때 한 번만 쓰고, 그 뒤로는 manifest 의 '분류폴더' 가 정본이다.
NEWCAT = [('임금피크', '02. 인사·보수 관련 규정'), ('인권경영', '01. 조직운영 관련 규정'),
          ('윤리강령', '01. 조직운영 관련 규정'), ('기록물관리', '06. 문서·자산·안전 관련 규정'),
          ('민원사무', '07. 기타')]


def first_cat(name):
    return next((c for w, c in NEWCAT if w in norm(name)), '07. 기타')


def norm(s):
    s = unicodedata.normalize('NFC', s or '')
    s = s.replace('한국스포츠레저(주)', '')
    return re.sub(r'[\s·ㆍ()（）]', '', s)


def date_in_name(name):
    m = re.search(r'(\d{4})년\s*도?\s*(\d{1,2})월\s*(\d{1,2})일', name)
    if not m:
        return ''
    y, mo, d = m.groups()
    return '%s-%02d-%02d' % (y, int(mo), int(d))


def log(base, line):
    p = os.path.join(base, '_자동화', '실행이력.txt')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    stamp = datetime.datetime.now().strftime('%Y-%m-%d %H:%M')
    with open(p, 'a', encoding='utf-8') as f:
        f.write('%s  %s\n' % (stamp, line))
    print('[기록] %s' % line)


def load_manifest(base):
    p = os.path.join(base, '_자동화', 'manifest.json')
    if os.path.exists(p):
        try:
            return json.load(open(p, encoding='utf-8'))
        except Exception:
            print('[경고] manifest.json 을 읽지 못해 새로 만듭니다.')
    return {'기관': '', 'apbaId': '', '규정': []}


def save_manifest(base, man):
    p = os.path.join(base, '_자동화', 'manifest.json')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    man['최종확인'] = datetime.date.today().isoformat()
    man['규정수'] = len(man.get('규정', []))
    json.dump(man, open(p, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
    # 화면의 '자료 갱신' 날짜 (한국시간)
    kst = datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(hours=9)
    with open(os.path.join(base, 'checked.txt'), 'w', encoding='utf-8') as f:
        f.write(kst.date().isoformat() + '\n')


def scan_sources(base):
    """분류 폴더의 원본 파일 목록."""
    out = []
    for cat in sorted(os.listdir(base)):
        d = os.path.join(base, cat)
        if not os.path.isdir(d) or cat.startswith('_'):
            continue
        for f in sorted(os.listdir(d)):
            if f.lower().endswith(('.hwp', '.hwpx', '.hwtx', '.pdf')):
                out.append((cat, f, os.path.join(d, f)))
    return out


def sniff(path):
    """파일 앞머리로 진짜 형식을 알아낸다. 이름은 믿지 않는다."""
    try:
        with open(path, 'rb') as f:
            head = f.read(8)
    except Exception:
        return ''
    if head[:4] == b'%PDF':
        return 'pdf'
    if head[:2] == b'PK':
        return 'hwpx'                       # 압축 XML (hwpx / hwtx)
    if head == b'\xd0\xcf\x11\xe0\xa1\xb1\x1a\xe1':
        return 'hwp'                        # OLE 복합문서 (한글 5.0)
    return ''


def pick_reader(path, fn):
    """내용으로 고른 리더로 읽고, 어긋나면 확장자 쪽으로 한 번 더 시도한다."""
    kind = sniff(path)
    ext = os.path.splitext(fn)[1].lower()
    guess = 'hwpx' if ext in ('.hwpx', '.hwtx') else 'hwp' if ext == '.hwp' else 'pdf'
    tries = [kind] if kind else []
    if guess not in tries:
        tries.append(guess)
    last = None
    for k in tries:
        try:
            txt = hwpx_to_text(path) if k == 'hwpx' else \
                  hwp_to_text(path) if k == 'hwp' else pdf_to_text(path)
            if (txt or '').strip():
                return txt
        except Exception as e:
            last = e
    if last:
        raise last
    return ''


def load_origin(mdroot):
    """변환본마다 무엇에서 뽑았는지. '한글' 또는 'PDF<추출기 판>'. 없으면 옛 추출기로 뽑은 PDF."""
    p = os.path.join(os.path.dirname(mdroot), '변환출처.json')
    try:
        return json.load(open(p, encoding='utf-8'))
    except Exception:
        return {}


def convert_all(base, verbose=True):
    """원본 → 텍스트(.md). 내용이 그대로면 기존 변환본을 재사용한다."""
    mdroot = os.path.join(base, '_자동화', '변환본')
    cachep = os.path.join(base, '_자동화', '변환캐시.json')
    cache = {}
    if os.path.exists(cachep):
        try:
            cache = json.load(open(cachep, encoding='utf-8'))
        except Exception:
            cache = {}
    new_cache, done, reused, failed = {}, 0, 0, []
    origin = load_origin(mdroot)
    good = []
    for rel, src in origin.items():
        f = os.path.join(mdroot, rel)
        if src == '한글' and os.path.exists(f):
            good.append(open(f, encoding='utf-8').read())
    _pdf_learn(good)
    for cat, fn, path in scan_sources(base):
        key = '%s/%s' % (cat, fn)
        st = os.stat(path)
        sig = '%d-%d' % (st.st_size, int(st.st_mtime))
        outp = os.path.join(mdroot, cat, os.path.splitext(fn)[0] + '.md')
        if cache.get(key) == sig and os.path.exists(outp):
            new_cache[key] = sig
            reused += 1
            continue
        try:
            # 확장자가 아니라 파일 앞머리를 보고 고른다.
            # 이름과 속이 다른 파일이 오면 한글 리더가 조용히 실패하고 본문이 통째로 빈다.
            txt = pick_reader(path, fn)
            if not (txt or '').strip():
                # 글자가 없는 스캔 문서. 빈 파일은 만들지 않는다.
                failed.append((fn, '본문 텍스트를 추출하지 못함 (스캔 이미지)'))
                new_cache[key] = sig
                continue
            # 알리오가 한글을 거두고 같은 이름의 PDF 만 다시 올리는 일이 있다.
            # 한글에서 뽑아 둔 변환본이 늘 더 정확하므로 PDF 로 덮어쓰지 않는다.
            # (2026-12-14 에 이 확인이 없어서 표가 한꺼번에 망가졌다)
            rel = '%s/%s.md' % (cat, os.path.splitext(fn)[0])
            is_pdf = sniff(path) == 'pdf'
            if is_pdf and origin.get(rel) == '한글' and os.path.exists(outp):
                # PDF 에서 뽑은 것은 옆에 따로 둔다. 다음 개정이 PDF 로만 올라오면
                # 신구대조표는 PDF 끼리 견줘야 바뀌지 않은 곳이 뜨지 않는다.
                rel = rel[:-3] + '_PDF본.md'
                outp = outp[:-3] + '_PDF본.md'
                print('  [따로 둠] %s — 한글 변환본은 그대로 두고 PDF본은 비교용으로 둠' % fn[:48])
            os.makedirs(os.path.dirname(outp), exist_ok=True)
            open(outp, 'w', encoding='utf-8').write(txt)
            origin[rel] = 'PDF%d' % PDF_VER if is_pdf else '한글'
            new_cache[key] = sig
            done += 1
            if verbose:
                print('  변환 %s (%,d자)'.replace(',', '') % (fn[:48], len(txt)))
        except Exception as e:
            failed.append((fn, str(e)[:90]))
            if os.path.exists(outp):      # 실패해도 이전 변환본은 살려 둔다
                new_cache[key] = cache.get(key, '')
    json.dump(new_cache, open(cachep, 'w', encoding='utf-8'), ensure_ascii=False)
    if origin:
        json.dump(origin, open(os.path.join(base, '_자동화', '변환출처.json'), 'w', encoding='utf-8'),
                  ensure_ascii=False, indent=0, sort_keys=True)
    return mdroot, done, reused, failed


def attach_alio(base, data):
    """manifest 에 기록된 알리오 idx/bt 로 규정별 원문 링크를 붙인다."""
    man = load_manifest(base)
    apba = man.get('apbaId') or APBA_ID
    rpt = man.get('reportFormRootNo') or REPORT_NO
    data['alioList'] = LIST_PAGE.format(apba=apba, rpt=rpt)
    amap = {}
    for e in man.get('규정', []):
        if e.get('alioIdx'):
            amap[norm(e['규정명'])] = (e['alioIdx'], e.get('alioBt') or '')
    for r in data.get('regs', []):
        k = norm(r['reg'])
        hit = amap.get(k)
        if hit is None:
            cand = [v for kk, v in amap.items()
                    if kk and len(kk) >= 4 and (k.endswith(kk) or kk.endswith(k))]
            hit = cand[0] if len(cand) == 1 else None
        if hit:
            r['alio'] = BOARD.format(rpt=rpt, apba=apba, idx=hit[0], bt=hit[1])
    return data


WIDE_COLS = 10      # 폰 화면에서 줄이 어긋나기 시작하는 열 수


def mark_wide(units, regs):
    """가로로 넓은 표가 있는 판본에 표시를 남긴다.

    전결기준표·여비 지급표처럼 열이 열 개를 넘는 별표는 어떤 변환기를 써도
    좁은 화면에 그대로 담기지 않는다. 깨진 것으로 오해하지 않도록
    그 판본에만 안내를 띄우려는 것이다."""
    wide = {}
    for u in units:
        t = u.get('text') or ''
        if '<table' not in t:
            continue
        w = 0
        for tb in re.findall(r'<table>.*?</table>', t, re.S):
            for tr in re.findall(r'<tr>.*?</tr>', tb, re.S):
                c = len(re.findall(r'<td', tr))
                if c > w:
                    w = c
        k = u.get('rkey')
        if w > wide.get(k, 0):
            wide[k] = w
    for r in regs:
        w = wide.get(r.get('rkey'), 0)
        if w >= WIDE_COLS:
            r['wide'] = w


def canonize(base, data):
    """파일명에서 뽑은 규정명을 manifest 의 공식 규정명으로 모은다.

    알리오가 같은 규정의 과거본을 다른 제목으로 올려두는 경우가 있어
    ('예산집행지침' ↔ '2025년도 예산집행지침') 그대로 두면 한 규정이
    둘로 갈라져 현행 건수가 틀어진다.
    """
    man = load_manifest(base)
    canon = {}
    for e in man.get('규정', []):
        canon[norm(e['규정명'])] = e['규정명']

    cache = {}

    def fix(name):
        if name in cache:
            return cache[name]
        k = norm(name)
        out = canon.get(k)
        if out is None:
            cands = [v for kk, v in canon.items()
                     if kk and len(kk) >= 4 and (k.endswith(kk) or kk.endswith(k))]
            out = cands[0] if len(cands) == 1 else name
        cache[name] = out
        return out

    for x in data.get('units', []):
        x['reg'] = fix(x['reg'])
    for x in data.get('regs', []):
        x['reg'] = fix(x['reg'])
    for x in data.get('excluded', []):
        x['reg'] = fix(x['reg'])

    # 분류는 manifest 의 '분류폴더' 를 정본으로 삼는다.
    # 알리오 공시에는 분류 항목이 없어 폴더 이름에 기대고 있었는데,
    # 사내 전자규정집 현황판과 어긋나는 건이 생겨 manifest 로 바로잡는다.
    catmap = {}
    for e in man.get('규정', []):
        c = (e.get('분류폴더') or '').strip()
        if c:
            catmap[norm(e['규정명'])] = c
    moved = 0
    for x in data.get('units', []) + data.get('regs', []) + data.get('excluded', []):
        c = catmap.get(norm(x['reg']))
        if c and c != x.get('cat'):
            x['cat'] = c
            moved += 1
    if moved:
        print('  분류 보정 %d건 (manifest 기준)' % moved)

    latest = {}
    for u in data.get('units', []):
        if u['date'] and u['date'] > latest.get(u['reg'], ''):
            latest[u['reg']] = u['date']
    for u in data.get('units', []):
        u['cur'] = (u['date'] == latest.get(u['reg'], u['date']))
        u['rkey'] = u['reg'] + ('|' + u['date'] if u['date'] else '')
    for r in data.get('regs', []):
        r['cur'] = (r['date'] == latest.get(r['reg'], r['date']))
        r['rkey'] = r['reg'] + ('|' + r['date'] if r['date'] else '')
    return data


def rebuild_html(base, mdroot):
    idxp = os.path.join(base, '_자동화', 'index.json')
    data = attach_alio(base, canonize(base, build_index(mdroot)))
    json.dump(data, open(idxp, 'w', encoding='utf-8'), ensure_ascii=False)
    html = assemble(data)
    outp = os.path.join(base, '사규검색.html')
    open(outp, 'w', encoding='utf-8').write(html)
    return outp, len(html), data


def run_html_only(base):
    """알리오에 접속하지 않고, 이미 받아 둔 변환본으로 화면만 다시 만든다.
    알리오가 멎은 날에도 되고, 원본을 다시 받지 않으니 중복이 생길 일이 없다."""
    base = os.path.abspath(base)
    if not os.path.isdir(base):
        print('[중단] 폴더가 없습니다: %s' % base)
        return 2
    mdroot = os.path.join(base, '_자동화', '변환본')
    if not os.path.isdir(mdroot):
        print('[중단] 변환본 폴더가 없습니다: %s' % mdroot)
        return 2
    print('화면만 다시 만들기 — %s' % datetime.datetime.now().strftime('%Y-%m-%d %H:%M'))
    outp, size, data = rebuild_html(base, mdroot)
    n, u = len(data.get('regs') or []), len(data.get('units') or [])
    print('  %s (%d자, 규정 %d건, 조문 %d건)' % (os.path.basename(outp), size, n, u))
    log(base, '화면만 다시 만듦 (규정 %d건, 조문 %d건)' % (n, u))
    return 0


def _page_data(path):
    s = open(path, encoding='utf-8').read()
    m = re.search(r'var DATA\s*=\s*', s)
    return json.JSONDecoder().raw_decode(s[m.end():])[0]


def _page_stats(d):
    st = {}
    for r in d['regs']:
        st[r['rkey']] = {'reg': r['reg'], 'cur': r['cur'], 'len': 0, 'cell': 0}
    for u in d['units']:
        v = st.get(u['rkey'])
        if v:
            v['len'] += len(re.sub(r'<[^>]+>|\s', '', u['text']))
            v['cell'] += len(re.findall(r'<td[^>]*>[^<\s]', u['text']))
    return st


def _fam(reg):
    return norm(re.sub(r'^\d{4}년도\s*', '', reg))


def _new_version_check(d_old, d_new):
    """처음 올라온 판본은 견줄 같은 판본이 없다. 바로 앞 판본과 견주고, 조문 번호가 이어지는지 본다.
    (멈출 일, 올리되 사람이 볼 일) 을 돌려준다."""
    stop, look = [], []
    had = {r['rkey'] for r in d_old['regs']}
    had |= {(_fam(r['reg']), r['date']) for r in d_old['regs']}
    un = {}
    for u in d_new['units']:
        un.setdefault(u['rkey'], []).append(u)
    ink = lambda us: sum(len(re.sub(r'<[^>]+>|\s', '', u['text'])) for u in us)
    cell = lambda us: sum(len(re.findall(r'<td[^>]*>[^<\s]', u['text'])) for u in us)
    art = lambda us: [(int(m.group(1)), int(m.group(2) or 0)) for m in
                      (re.match(r'제\s*(\d+)조(?:의\s*(\d+))?', u['label']) for u in us
                       if u['kind'] == '조문') if m]
    for r in d_new['regs']:
        if r['rkey'] in had or (_fam(r['reg']), r['date']) in had:
            continue
        who = '%s (%s %s)' % (r['reg'], r['date'], r.get('rev') or '')
        us = un.get(r['rkey'], [])
        seen, no = set(), art(us)
        dup = [x for x in no if x in seen or seen.add(x)]
        back = [b for a, b in zip(no, no[1:]) if b < a]
        nums = sorted({x[0] for x in no})
        hole = [n for n in range(1, nums[-1]) if n not in nums] if nums else []
        fmt = lambda xs: ', '.join('제%d조%s' % (x[0], '의%d' % x[1] if x[1] else '') for x in xs[:5])
        if dup or back:
            look.append('%s — 조문 번호가 겹치거나 거꾸로 감: %s' % (who, fmt(dup or back)))
        if hole:
            look.append('%s — 빠진 조문 번호: %s' % (who, fmt([(n, 0) for n in hole])))
        junk = len(re.findall(r'\(cid:\d+\)|[\ufffd\ue000-\uf8ff]', ' '.join(u['text'] for u in us)))
        if junk > 5:
            look.append('%s — 읽지 못한 글자 %d개' % (who, junk))
        td = re.findall(r'<td[^>]*>([^<]*)</td>', ' '.join(u['text'] for u in us))
        td = [x.strip() for x in td if x.strip()]
        if len(td) >= 40 and sum(bool(re.fullmatch('[가-힣]', x)) for x in td) > .4 * len(td):
            look.append('%s — 표가 한 글자씩 쪼개진 것 같음' % who)
        prev = [x for x in d_new['regs'] if _fam(x['reg']) == _fam(r['reg']) and x['date'] < r['date']]
        if not prev:
            continue
        ps = un.get(max(prev, key=lambda x: x['date'])['rkey'], [])
        li, lj, ci, cj = ink(ps), ink(us), cell(ps), cell(us)
        whole = '전' in (r.get('rev') or '')              # 전부개정·전문개정은 크게 달라질 수 있다
        if lj < li * .5:
            (look if whole else stop).append('%s — 앞 판본보다 글자가 절반 아래로 줄어듦 (%d → %d)' % (who, li, lj))
        elif lj < li * .8 or lj > li * 1.6:
            look.append('%s — 앞 판본과 분량 차이가 큼 (%d → %d)' % (who, li, lj))
        if ci >= 20 and cj < ci * .3:
            (look if whole else stop).append('%s — 앞 판본보다 표 칸이 크게 줄어듦 (%d → %d)' % (who, ci, cj))
        if not whole:
            pa = {re.sub(r'\W', '', u['label']) for u in ps if u['kind'] == '조문'}
            na = {re.sub(r'\W', '', u['label']) for u in us if u['kind'] == '조문'}
            if len(pa) >= 8 and len(pa - na) > .4 * len(pa):
                look.append('%s — 앞 판본 조문 %d개 가운데 %d개가 안 보임' % (who, len(pa), len(pa - na)))
    old_ex = {(x['reg'], x['date']) for x in d_old.get('excluded') or []}
    for x in d_new.get('excluded') or []:
        if (x['reg'], x['date']) not in old_ex:
            look.append('%s (%s) — 글자를 읽을 수 없는 파일(스캔본)이라 싣지 못함. 지금은 앞 판본이 보임'
                        % (x['reg'], x['date']))
    return stop, look


def run_check(base):
    """올리기 전 점검. 지금 사이트(index.html)보다 나빠졌으면 멈춘다.
    규정이 사라지거나, 같은 판본의 글자·표 칸이 뭉텅이로 줄면 변환이 깨진 것이다.
    멈출 정도는 아니어도 사람이 볼 것이 있으면 [확인 필요] 로 적는다."""
    old, new = os.path.join(base, 'index.html'), os.path.join(base, '사규검색.html')
    if not (os.path.exists(old) and os.path.exists(new)):
        print('점검할 화면이 없습니다.')
        return 0
    da, db = _page_data(old), _page_data(new)
    a, b = _page_stats(da), _page_stats(db)
    bad, look = _new_version_check(da, db)
    # 새 판본이 PDF 로만 오면 과거본도 PDF 에서 뽑은 것으로 바꿔 견준다. 표 칸 수가 조금 달라지는 것은 정상이다
    fresh = {_fam(r['reg']) for r in db['regs'] if r['rkey'] not in a}
    for k, v in a.items():
        w = b.get(k)
        if not w:
            bad.append('%s — 판본이 사라짐' % k)
        elif w['len'] < v['len'] * .85:
            (look if _fam(v['reg']) in fresh and w['len'] > v['len'] * .6 else bad).append(
                '%s — 글자가 %d → %d 로 줄어듦' % (k, v['len'], w['len']))
        elif v['cell'] >= 20 and w['cell'] < v['cell'] * .3:
            (look if _fam(v['reg']) in fresh else bad).append(
                '%s — 표 칸이 %d → %d 로 줄어듦' % (k, v['cell'], w['cell']))
    for k, w in b.items():
        if w['len'] < 200 and a.get(k, {'len': 999})['len'] >= 200:
            bad.append('%s — 본문이 거의 비어 있음' % k)
    for x in look:
        print('[확인 필요] ' + x)
    if bad:
        print('[점검 실패] 화면을 올리지 않습니다.')
        for x in bad:
            print('  ' + x)
        return 5
    print('[점검 통과] 판본 %d건' % len(b))
    return 0


def run_convert_only(base):
    """알리오에 접속하지 않고, 이미 내려받아 둔 원본을 다시 변환한 뒤 화면을 만든다.
    변환기를 고친 뒤 기존 원본에 새 변환기를 입힐 때 쓴다."""
    base = os.path.abspath(base)
    if not os.path.isdir(base):
        print('[중단] 폴더가 없습니다: %s' % base)
        return 2
    print('변환 + 화면 다시 만들기 — %s' % datetime.datetime.now().strftime('%Y-%m-%d %H:%M'))
    mdroot, done, reused, failed = convert_all(base)
    print('  변환 %d건, 재사용 %d건, 실패 %d건' % (done, reused, len(failed)))
    for fn, why in failed:
        print('  [실패] %s — %s' % (fn[:52], why))
    outp, size, data = rebuild_html(base, mdroot)
    n, u = len(data.get('regs') or []), len(data.get('units') or [])
    print('  %s (%d자, 규정 %d건, 조문 %d건)' % (os.path.basename(outp), size, n, u))
    log(base, '원본 다시 변환 %d건 후 화면 생성 (규정 %d건, 조문 %d건)' % (done, n, u))
    return 0


def run(base, check_only=False, force=False, insecure=False):
    base = os.path.abspath(base)
    if not os.path.isdir(base):
        print('[중단] 폴더가 없습니다: %s' % base)
        return 2
    man = load_manifest(base)
    apba = man.get('apbaId') or APBA_ID
    rpt = man.get('reportFormRootNo') or REPORT_NO

    print('사규 자동갱신 — %s' % datetime.datetime.now().strftime('%Y-%m-%d %H:%M'))
    print('폴더: %s' % base)
    print('알리오 조회 중...')
    for turn in range(4):                     # 알리오는 잠깐씩 멎는 일이 잦다. 쉬었다 다시 건다
        try:
            alio = Alio(apba, rpt, insecure=insecure)
            rules = alio.list_rules()
            err = None
            break
        except Exception as e:
            err = e
            if turn < 3:
                print('  응답 없음 — %d분 뒤 다시 시도 (%s)' % (turn + 1, str(e)[:60]))
                time.sleep(60 * (turn + 1))
    if err:
        e = err
        msg = '알리오 조회 실패: %s' % (str(e)[:160],)
        print('[중단] %s' % msg)
        log(base, msg)
        return 3
    print('  공시 %d건 확인' % len(rules))

    have = {norm(r['규정명']): r for r in man.get('규정', [])}
    for r in rules:                           # 원문 링크용 idx/bt 최신화
        ent = have.get(norm(r['규정명']))
        if ent is not None and r.get('idx'):
            ent['alioIdx'], ent['alioBt'] = r['idx'], r.get('bt', '')
    changed, added = [], []
    for r in rules:
        k = norm(r['규정명'])
        old = have.get(k)
        if old is None:
            added.append(r)
        elif r['시행일'] and r['시행일'] > (old.get('시행일') or ''):
            changed.append((r, old.get('시행일') or '?'))
    gone = [o['규정명'] for k, o in have.items()
            if not any(norm(r['규정명']) == k for r in rules)]

    # 알리오 게시물에 과거본이 더 있는데 아직 안 받은 규정
    backfill = [r for r in rules
                if not (have.get(norm(r['규정명'])) or {}).get('파일번호')]

    # 추출기를 고쳤으면, PDF 뿐인 규정은 원본을 다시 받아 새로 읽는다.
    # 원본은 저장소에 없으므로 이렇게 하지 않으면 고친 것이 영영 반영되지 않는다.
    origin = load_origin(os.path.join(base, '_자동화', '변환본'))
    hangul = {(norm(re.sub(r'^\d{4}년도\s*', '', meta_from_name(os.path.basename(k))[0])),
               meta_from_name(os.path.basename(k))[1]) for k, v in origin.items() if v == '한글'}
    for r in rules:
        ent = have.get(norm(r['규정명']))
        if ent and r not in backfill and ent.get('PDF판') != PDF_VER \
                and (norm(r['규정명']), ent.get('시행일') or '') not in hangul:
            backfill.append(r)

    if not changed and not added and not backfill and not force:
        for r in rules:                       # 공시일 등 부가정보 최신화
            k = norm(r['규정명'])
            if k in have:
                have[k]['공시일'] = r.get('공시일', '')
        save_manifest(base, man)
        log(base, '변경 없음 (%d건 확인)' % len(rules))
        if gone:
            print('[참고] 알리오에서 사라진 규정: %s' % ', '.join(gone))
        print('\n변경 없음. 할 일이 없습니다.')
        return 0

    print('\n■ 개정 %d건' % len(changed))
    for r, oldd in changed:
        print('   %s : %s → %s' % (r['규정명'], oldd, r['시행일']))
    if added:
        print('■ 신규 %d건' % len(added))
        for r in added:
            print('   %s (시행 %s)' % (r['규정명'], r['시행일']))
    if gone:
        print('■ 알리오에서 사라짐 %d건 (폐지 여부 확인 필요)' % len(gone))
        for g in gone:
            print('   %s' % g)
    if backfill:
        print('■ 과거본 확인 %d건 (알리오 게시물의 첨부 전체를 맞춘다)' % len(backfill))

    if check_only:
        print('\n--확인만 모드라 내려받지 않았습니다.')
        return 0

    # ---- 내려받기 ----
    # 알리오 게시물 하나에 제정본·개정본이 함께 올라오므로 첨부를 전부 맞춘다.
    seen_t = set()
    targets = []
    for r, is_new in ([(x, False) for x, _ in changed] + [(x, True) for x in added]
                      + [(x, False) for x in backfill] + ([(x, False) for x in rules] if force else [])):
        k = norm(r['규정명'])
        if k in seen_t:
            continue
        seen_t.add(k)
        targets.append((r, is_new))

    got, dl_fail, filenos, newfiles = [], [], {}, 0
    for r, is_new in targets:
        try:
            files = alio.files_of(r['idx'], r['bt'])
            if not files:
                dl_fail.append((r['규정명'], '첨부파일을 찾지 못함'))
                continue
            files.sort(key=lambda x: (date_in_name(x[1]), x[0]))

            ent = None
            for e2 in man.get('규정', []):
                if norm(e2['규정명']) == norm(r['규정명']):
                    ent = e2
                    break
            cat = (ent or {}).get('분류폴더') or first_cat(r['규정명'])
            known = set((ent or {}).get('파일번호') or [])

            kept, grabbed = [], 0
            for no, nm in files:
                nm = re.sub(r'[\\/:*?"<>|]', '_', nm)
                dest = os.path.join(base, cat, nm)
                kept.append(no)
                if not force and os.path.exists(dest) and os.path.getsize(dest) > 0:
                    continue                  # 이미 가지고 있다 (파일명에 시행일이 들어 있다)
                blob = alio.download(no)
                if blob[:4] not in (b'PK\x03\x04', b'\xd0\xcf\x11\xe0') and blob[:5] != b'%PDF-':
                    dl_fail.append(('%s / %s' % (r['규정명'], nm), '파일 형식이 올바르지 않음'))
                    kept.remove(no)
                    continue
                os.makedirs(os.path.dirname(dest), exist_ok=True)
                if not (os.path.exists(dest) and open(dest, 'rb').read() == blob):
                    open(dest, 'wb').write(blob)
                grabbed += 1
                newfiles += 1
                print('  받음 %s  (%s, %.0fKB)' % (nm[:52], cat, len(blob) / 1024))
                time.sleep(0.7)               # 알리오에 부담 주지 않도록

            filenos[norm(r['규정명'])] = kept
            if ent is not None:
                ent['파일번호'] = kept
            last = re.sub(r'[\\/:*?"<>|]', '_', files[-1][1])
            got.append((r, cat, last, grabbed, is_new))
            time.sleep(0.3)
        except Exception as e:
            dl_fail.append((r['규정명'], str(e)[:90]))

    if not got or ((changed or added) and newfiles == 0):
        log(base, '내려받기 실패 (대상 %d건)' % len(targets))
        print('\n[중단] 내려받기에 모두 실패했습니다.')
        for t, why in dl_fail:
            print('   %s — %s' % (t, why))
        return 4

    # ---- 변환 · 재생성 ----
    print('\n변환 중...')
    mdroot, done, reused, conv_fail = convert_all(base)
    print('  새로 변환 %d / 재사용 %d' % (done, reused))
    outp, size, data = rebuild_html(base, mdroot)
    print('  생성 %s (%.2fMB, 규정 %d건, 검색단위 %d개)'
          % (os.path.basename(outp), size / 1048576,
             len(data['regs']), len(data['units'])))

    # ---- manifest 갱신 ----
    byname = {norm(e['규정명']): e for e in man.get('규정', [])}
    for r, cat, nm, _n, is_new in got:
        k = norm(r['규정명'])
        ent = byname.get(k)
        if ent is None:
            ent = {'규정명': r['규정명'], '분류폴더': cat, '파일': []}
            man.setdefault('규정', []).append(ent)
            byname[k] = ent
        ent['시행일'] = r['시행일']
        ent['공시일'] = r.get('공시일', '')
        ent['분류폴더'] = cat
        if r.get('idx'):
            ent['alioIdx'], ent['alioBt'] = r['idx'], r.get('bt', '')
        if filenos.get(k):
            ent['파일번호'] = filenos[k]
        ent['PDF판'] = PDF_VER
        rel = '%s/%s' % (cat, nm)
        if rel not in ent.get('파일', []):
            ent.setdefault('파일', []).append(rel)
    man['기관'] = man.get('기관') or '한국스포츠레저(주)'
    man['apbaId'] = apba
    man['reportFormRootNo'] = rpt
    save_manifest(base, man)

    parts = ['%s(%s)' % (r['규정명'], r['시행일'])
             for r, _c, _n, g, _i in got if g]
    log(base, '파일 %d개 내려받음%s' % (newfiles, (': ' + ', '.join(parts)) if parts else ''))
    if dl_fail:
        log(base, '실패 %d건: %s' % (len(dl_fail), '; '.join('%s-%s' % x for x in dl_fail)))
    if conv_fail:
        log(base, '변환실패 %d건: %s' % (len(conv_fail), '; '.join(x[0] for x in conv_fail)))

    print('\n완료. 새로 받은 파일 %d개.' % newfiles)
    for t, why in dl_fail:
        print('  [실패] %s — %s' % (t, why))
    for t, why in conv_fail:
        print('  [변환실패] %s — %s' % (t, why))
    if added:
        print('  신규 규정은 미리 정한 분류(NEWCAT)에, 없으면 07. 기타에 넣었습니다. 분류 확인이 필요할 수 있습니다.')
    return 0


def main(argv):
    base = BASE_DIR
    check_only = force = insecure = html_only = conv_only = chk = False
    rest = []
    for a in argv[1:]:
        if a in ('--확인만', '--check'):
            check_only = True
        elif a in ('--전체재생성', '--force'):
            force = True
        elif a in ('--화면만', '--html-only'):
            html_only = True
        elif a in ('--점검', '--verify'):
            chk = True
        elif a in ('--다시변환', '--reconvert'):
            conv_only = True
        elif a in ('--ssl무시', '--insecure'):
            insecure = True
        elif a in ('-h', '--help', '--도움말'):
            print(__doc__)
            return 0
        else:
            rest.append(a)
    if rest:
        base = rest[0]
    try:
        if chk:
            return run_check(os.path.abspath(base))
        if conv_only:
            return run_convert_only(base)
        if html_only:
            return run_html_only(base)
        return run(base, check_only, force, insecure)
    except KeyboardInterrupt:
        print('\n중단했습니다.')
        return 130
    except Exception:
        traceback.print_exc()
        try:
            log(base, '예기치 못한 오류로 중단')
        except Exception:
            pass
        return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
