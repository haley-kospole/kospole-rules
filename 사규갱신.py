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
    python 사규갱신.py --전체재생성       변경이 없어도 HTML 다시 만듦
    python 사규갱신.py --ssl무시          사내 보안장비 때문에 인증서 오류가 날 때만

  필요한 것
    파이썬 3.8 이상.  한글(.hwp/.hwpx) 은 추가 설치 없이 읽는다.
    정관처럼 PDF 로 공시된 것까지 읽으려면:  pip install pypdf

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
        for n in names:
            root = ET.fromstring(z.read(n))
            ex.dele = 0
            for p in root:
                if _tg(p) == 'p':
                    buf.append(ex.para(p))
    txt = re.sub(r'\n{3,}', '\n\n', re.sub(r'[ \t]+\n', '\n', '\n'.join(buf))).strip()
    # 메모·각주는 규정 본문이 아니며 대외 공개 시 쟁점이 될 수 있어 변환본에 남기지 않는다.
    # (몇 건이 있었는지만 기록)
    if ex.notes:
        txt += '\n\n<!-- 원본에 검토 메모 %d건이 있었으나 변환본에서 제외함 -->' % len(ex.notes)
    return txt


# ---- .pdf ----
def pdf_to_text(path):
    try:
        from pypdf import PdfReader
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
    raise RuntimeError('PDF를 읽으려면 pypdf 가 필요합니다 — pip install pypdf')


# ==========================================================================
# 조문 단위 색인
# ==========================================================================
RE_ART   = re.compile(r'^\s*제\s*(\d+)\s*조(?:\s*의\s*(\d+))?\s*(?:[(（]\s*([^)）\n]*?)\s*[)）])?')
RE_CHAP  = re.compile(r'^\s*제\s*(\d+)\s*장\s+(.*)$')
RE_ADD   = re.compile(r'^\s*부\s*칙\s*$')
RE_ATT   = re.compile(r'^\s*[\[(（]\s*(별표|별지|서식)\s*([^\])）]*)[\])）]\s*(.*)$')
RE_DATE  = re.compile(r'\(?(\d{4})년\s*도?\s*(\d{1,2})월\s*(\d{1,2})일\s*(제정|개정|전문개정)\)')


def meta_from_name(fn):
    base = os.path.splitext(fn)[0]
    m = RE_DATE.search(base)
    if m:
        y, mo, d, kind = m.groups()
        date = f"{y}-{int(mo):02d}-{int(d):02d}"
    else:
        date, kind = '', ''
    name = RE_DATE.sub('', base).replace('_한국스포츠레저(주)', '').strip(' ()')
    name = re.sub(r'\s{2,}', ' ', name)
    return name, date, kind


def parse(path, category):
    raw = open(path, encoding='utf-8').read()
    raw = raw.split('## [문서에 남아 있는 메모')[0]          # 공유용: 메모 제거
    raw = raw.split('## [문서 내 메모')[0]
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
        if m:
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
        if ma and mode in ('본칙', '부칙'):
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
        units = chunk_plain(raw)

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


def chunk_plain(raw, size=1400):
    blocks, cur, n, depth = [], [], 0, 0
    head = ''
    for para in raw.split('\n'):
        s = para.strip()
        if (s and len(s) < 40 and not s.startswith('|') and '<' not in s
                and re.match(r'^[Ⅰ-Ⅹⅰ-ⅹ0-9가-힣\s.·\-]+$', s)):
            head = s
        cur.append(para); n += len(para)
        depth += para.count('<table>') - para.count('</table>')
        if n >= size and depth <= 0 and not s.startswith('|'):
            blocks.append((head, '\n'.join(cur))); cur, n = [], 0
    if cur:
        blocks.append((head, '\n'.join(cur)))
    out = []
    for i, (h, t) in enumerate(blocks, 1):
        t = t.strip()
        if t:
            out.append({'kind': '항목', 'no': i, 'title': h or f'본문 {i}',
                        'chapter': '', 'text': t})
    return out




def build_index(src_root):
    all_units, regs, excluded = [], [], []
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
            regs.append({'reg': name, 'cat': cat, 'date': date, 'rev': kind,
                         'units': len(us),
                         'arts': len([u for u in us if u['kind'] == '조문'])})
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
.wrap{display:grid;grid-template-columns:286px 1fr;flex:1;min-height:0;overflow:hidden;transition:grid-template-columns .18s}
@media (min-width:781px){                      /* 접기는 넓은 화면에서만 격자를 줄인다 */
  .wrap.side-closed{grid-template-columns:0 1fr}
  .wrap.side-closed .side{transform:translateX(-100%);border-right:0}
}
.side{border-right:1px solid var(--line);background:var(--panel);display:flex;flex-direction:column;overflow:hidden;transition:transform .18s}
.main{display:flex;flex-direction:column;overflow:hidden}

/* ── 헤더 ── */
.brand{padding:18px 20px 14px;border-bottom:1px solid var(--line-2);display:flex;align-items:flex-start;gap:8px}
.brand .bt{flex:1;min-width:0}
.sideclose{flex-shrink:0;width:28px;height:28px;border:1px solid var(--line);background:var(--panel);
  border-radius:6px;color:var(--ink-3);font-size:15px;line-height:1;display:inline-flex;align-items:center;justify-content:center}
.sideclose:hover{border-color:var(--ink-3);color:var(--ink)}
.brand h1{margin:0;font-size:18px;font-weight:800;letter-spacing:-.03em;color:var(--navy)}
.brand p{margin:3px 0 0;font-size:11.5px;color:var(--ink-3);letter-spacing:.01em}

/* ── 사이드 ── */
.side-scroll{overflow-y:auto;flex:1;padding:4px 0 24px}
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
.chip.on{background:var(--navy);border-color:var(--navy);color:#fff;font-weight:600}
.tools .sp{flex:1}
.tools .right{display:flex;align-items:center;gap:8px;margin-left:auto;flex-shrink:0}
.cnt{font-size:11.5px;color:var(--ink-3);font-variant-numeric:tabular-nums}

/* ── 본문 ── */
.body{flex:1;overflow-y:auto;padding:22px 26px 80px}
.inner{max-width:900px}

/* 결과 카드 */
.hit{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:14px 17px;margin-bottom:9px}
.hit:hover{border-color:var(--sky)}
.hit-top{display:flex;align-items:baseline;gap:8px;flex-wrap:wrap;margin-bottom:7px}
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
.doc-head{margin-bottom:20px;padding-bottom:16px;border-bottom:2px solid var(--navy)}
.doc-head h2{font-size:24px;font-weight:800;margin:0 0 7px;letter-spacing:-.03em}
.doc-head .m{font-size:12.5px;color:var(--ink-3)}
.art{margin-bottom:17px;scroll-margin-top:16px}
.art h3{font-family:var(--serif);font-size:16px;margin:0 0 6px;line-height:1.45}
.art .ch{font-size:11px;color:var(--ink-3);margin-bottom:3px}
.art pre{margin:0;font-family:inherit;font-size:14px;color:var(--ink-2);line-height:1.72;white-space:pre-wrap;word-break:break-word}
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
.mhead{display:none}
.menu-btn{display:inline-flex;align-items:center;justify-content:center;width:30px;height:28px;
  border:1px solid var(--line);background:var(--panel);border-radius:6px;flex-shrink:0;color:var(--ink-2);font-size:13px;line-height:1}
.menu-btn:hover{border-color:var(--ink-3);color:var(--ink)}
@media (max-width:780px){
  .wrap{grid-template-columns:1fr}
  .side{position:fixed;inset:0 auto 0 0;width:282px;z-index:50;transition:transform .2s;box-shadow:0 0 0 100vw rgba(0,0,0,.35)}
  .wrap.side-closed .side{transform:translateX(-100%);box-shadow:none;pointer-events:none}
  .mhead{display:block;padding:11px 14px 0;font-size:15.5px;font-weight:800;letter-spacing:-.03em;color:var(--navy)}
  .searchbar{padding:9px 14px 11px}
  .body{padding:16px 14px 70px}
  .art th,.art td,.hit-txt th,.hit-txt td{max-width:240px;min-width:68px;font-size:11.5px;padding:4px 6px}
  .art table,.hit-txt table{width:auto;min-width:100%}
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
body.dark .chip.on{background:var(--accent);border-color:var(--accent);color:#0f1620}
body.dark .toast{background:var(--ink);color:var(--bg)}
body.dark .recent .new{color:#2a1a05}
body.dark mark{color:#fff}
.themebtn{border:1px solid var(--line);background:var(--panel);border-radius:6px;width:30px;height:26px;
  display:inline-flex;align-items:center;justify-content:center;color:var(--ink-2);font-size:13px;line-height:1}
.themebtn:hover{border-color:var(--ink-3)}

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

/* ── 링크 복사 안내 ── */
.linkrow{display:flex;align-items:center;gap:8px;margin-bottom:14px;padding:9px 13px;
  background:var(--accent-soft);border:1px solid var(--line);border-radius:7px;font-size:12px;color:var(--ink-2)}
.linkrow code{font-family:ui-monospace,monospace;font-size:11px;color:var(--ink-3);
  background:var(--panel);padding:2px 6px;border-radius:3px;word-break:break-all}
"""

_JS = r"""(function(){
"use strict";
var U=DATA.units, REGS=DATA.regs, EXC=DATA.excluded||[];
var CATS=[]; (function(){var seen={};REGS.forEach(function(r){if(!seen[r.cat]){seen[r.cat]=1;CATS.push(r.cat);}});})();
var byKey={}; U.forEach(function(u){ (byKey[u.rkey]=byKey[u.rkey]||[]).push(u); });

var $=function(s){return document.querySelector(s);};
var esc=function(s){return String(s==null?'':s).replace(/[&<>"]/g,function(c){return{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c];});};
var state={q:'',cat:'',kind:'',reg:'',cur:true};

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
  var h=esc(text);
  terms.forEach(function(t){
    if(!t) return;
    h=h.replace(new RegExp(t.replace(/[.*+?^${}()|[\]\\]/g,'\\$&'),'g'),function(m){return '\u0001'+m+'\u0002';});
  });
  return h.replace(/\u0001/g,'<mark>').replace(/\u0002/g,'</mark>');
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

function snip(text,terms,len,fromStart){
  len=len||300;
  if(fromStart || !terms.length || text.length<=len) return text.slice(0,len)+(text.length>len?'\n…':'');
  var at=-1;
  for(var i=0;i<terms.length;i++){var k=text.indexOf(terms[i]); if(k>=0&&(at<0||k<at)) at=k;}
  if(at<0) return text.slice(0,len)+' …';
  var s=Math.max(0,at-90), e=Math.min(text.length,s+len);
  return (s>0?'… ':'')+text.slice(s,e)+(e<text.length?' …':'');
}
/* 변환기가 넣은 표 태그만 되살린다. rowspan/colspan 숫자 외에는 허용하지 않는다. */
var TBL_RE = /&lt;(\/?)(table|thead|tbody|tr|th|td)((?:\s+(?:rowspan|colspan)=\d{1,3})*)\s*&gt;/g;
function liveTables(html){
  return html.replace(TBL_RE, function(m, slash, tag, attrs){
    return '<' + slash + tag + attrs + '>';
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
function render(){
  renderSide();
  if(state.reg){ renderDoc(); return; }
  var r=search();
  $('#cnt').textContent=r.hits.length.toLocaleString('ko-KR')+'건';
  if(!r.active){ renderHome(); return; }
  if(!r.hits.length){
    $('#body').innerHTML='<div class="inner"><div class="empty"><strong>결과가 없습니다</strong>'+
      '다른 낱말로 찾아보세요. 두 낱말을 띄어 쓰면 둘 다 들어간 조문만 나옵니다.</div></div>';
    return;
  }
  var terms=r.p.terms, h=['<div class="inner">'];
  if(r.loose) h.push('<div class="note" style="background:#f8fafc;border-color:#cbd5e1;border-left-color:#475569;color:#334155">',
    '넣으신 낱말을 <b>모두</b> 포함하는 조문은 없습니다. 일부만 포함하는 조문을 관련도 순으로 보여드립니다.</div>');
  r.hits.slice(0,250).forEach(function(u){
    h.push('<div class="hit"><div class="hit-top">',
      '<span class="hit-reg">',esc(u.reg),'</span>',
      '<span class="hit-meta">',esc(u.date),' ',esc(u.rev),' · ',esc(u.cat),
        (u.cur?'':' · <b style="color:#9a3412">구버전</b>'),'</span></div>',
      '<p class="hit-lab">',hi(u.label,terms),'</p>',
      '<div class="hit-txt">',linkify(liveTables(mdTable(hi(snip(u.text,terms,u.kind==='별표'?1400:300,u.kind==='별표'),terms)))),'</div>',
      '<div class="hit-act">',
        '<button class="mini" data-open="',u.id,'">규정 전문에서 보기</button>',
        '<button class="mini" data-cite="',u.id,'">조항 복사</button>',
        '<button class="mini" data-full="',u.id,'">본문 복사</button>',
        '<button class="mini" data-link="',u.id,'">링크 복사</button>',
      '</div></div>');
  });
  if(r.hits.length>250) h.push('<div class="empty">상위 250건만 표시했습니다. 낱말을 더 넣어 범위를 좁혀 보세요.</div>');
  h.push('</div>');
  $('#body').innerHTML=h.join('');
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

function renderHome(){
  var topCats=CATS.map(function(c){
    var n=U.filter(function(u){return u.cat===c&&u.cur;}).length;
    return '<button class="tile" data-cat="'+esc(c)+'"><b>'+esc(c)+'</b><span>'+n+'개 조문·별표</span></button>';
  }).join('');
  var nReg=REGS.filter(function(r){return r.cur;}).length;
  var nArt=U.filter(function(u){return u.kind==='조문'&&u.cur;}).length;
  $('#body').innerHTML='<div class="inner">'+
    '<div class="note">'+
      '<b>&#128680; 인용하기 전에 확인하세요.</b>'+
      '<p>이 페이지는 한글 원본을 자동 변환하였으며 키워드 중심으로 규정을 검색할 때 사용하는 검색용 사본입니다.</p>'+
      '<p>결재·보고·감사 대응에 인용할 조문은 최종적으로 원본 한글 파일에서 확인하시기 바랍니다.</p>'+
      '<p>사규 목록은 매주 금요일 업데이트 됩니다.</p>'+
      (EXC.length?'<p class="exc">본문 텍스트가 없어 검색에서 빠진 '+EXC.length+'건 — '+EXC.map(function(e){return esc(e.reg+' '+e.date);}).join(', ')+'</p>':'')+
    '</div>'+
    '<h2 class="home-h">사규 조문 검색</h2>'+
    '<p class="home-p">현행 규정 '+nReg+'건, 조문 '+nArt.toLocaleString('ko-KR')+'개를 조 단위로 찾습니다. '+
      '낱말을 넣으면 해당 조문이, <span class="kbd">인사규정 23조</span>처럼 넣으면 그 조문이 바로 나옵니다. '+
      '왼쪽 목록에서 규정 전문을 펼쳐 볼 수도 있습니다.</p>'+
    '<div class="tiles">'+topCats+'</div>'+
    '<p class="home-p" style="margin-bottom:9px;font-size:12.5px;color:var(--ink-3)">자주 찾는 것</p>'+
    '<div class="tools" style="margin:0 0 24px">'+
      QUICK.map(function(q){return '<button class="chip" data-q="'+esc(q)+'">'+esc(q)+'</button>';}).join('')+
    '</div>'+
    recentPanel()+
    '<p class="home-p" style="font-size:12.5px;color:var(--ink-3)">'+
      '검색창 단축키 <span class="kbd">/</span> · 초기화 <span class="kbd">Esc</span> · '+
      '개정으로 대체된 구버전은 기본적으로 숨겨집니다(위 <b>구버전 포함</b>으로 켜기).</p>'+
    '</div>';
}

function renderDoc(){
  var list=(byKey[state.reg]||[]).slice();
  if(!list.length){ state.reg=''; render(); return; }
  var r0=list[0];
  var terms=parseQ(state.q).terms;
  var h=['<div class="inner"><div class="doc-head"><h2>',esc(r0.reg),'</h2><div class="m">',
    esc(r0.date),' ',esc(r0.rev),' · ',esc(r0.cat),
    (r0.cur?'':' · <b style="color:#9a3412">개정으로 대체된 구버전입니다</b>'),
    ' · 조문 ',list.filter(function(u){return u.kind==='조문';}).length,'개</div></div>'];
  var lastChap='';
  list.forEach(function(u){
    if(u.chapter && u.chapter!==lastChap && u.kind==='조문'){
      lastChap=u.chapter; h.push('<div class="chap-h">',esc(u.chapter),'</div>');
    }
    h.push('<div class="art" id="a',u.id,'">',
      '<button class="mini art-cite" data-link="',u.id,'">링크 복사</button>',
      '<button class="mini art-cite" data-cite="',u.id,'">조항 복사</button>',
      '<h3>',hi(u.label,terms),'</h3>',
      '<pre>',linkify(liveTables(mdTable(hi(u.text,terms)))),'</pre>','</div>');
  });
  h.push('</div>');
  $('#body').innerHTML=h.join('');
  if(state.jump){ var el=document.getElementById('a'+state.jump); state.jump=null;
    if(el){ el.scrollIntoView(); return; } }
  $('#body').scrollTop=0;
}

function renderSide(){
  var h=[];
  CATS.forEach(function(c){
    var rs=REGS.filter(function(r){return r.cat===c;});
    if(state.cur) rs=rs.filter(function(r){return r.cur;});
    if(!rs.length) return;
    var open=rs.some(function(r){return r.rkey===state.reg;})||state.cat===c;
    h.push('<div class="cat',(open?' open':''),'"><button data-tog="',esc(c),'">',
      '<span class="car">▶</span><span>',esc(c),'</span><span class="tw">',rs.length,'</span></button><ul>');
    rs.forEach(function(r){
      h.push('<li><button data-reg="',esc(r.rkey),'" class="',(r.rkey===state.reg?'on':''),'">',
        esc(r.reg),(r.cur?'':'<span class="old">구</span>'),'</button></li>');
    });
    h.push('</ul></div>');
  });
  $('#side').innerHTML=h.join('');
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
  var t=e.target.closest('button, a[data-goreg]'); if(!t) return;
  var d=t.dataset;
  if(d.goreg!==undefined) e.preventDefault();
  if(d.tog!==undefined){ t.parentNode.classList.toggle('open'); return; }
  if(d.reg!==undefined){ state.reg=d.reg; state.cat=''; if(window.innerWidth<=780) setSide(false); render(); return; }
  if(d.cat!==undefined){ state.cat=d.cat; state.reg=''; render(); return; }
  if(d.open!==undefined){ var u=U[+d.open]; state.reg=u.rkey; state.jump=u.id; render(); return; }
  if(d.cite!==undefined){ copy(cite(U[+d.cite]),t,'조항 표기를 복사했습니다'); return; }
  if(d.link!==undefined){ var lu=U[+d.link];
    copy(shareUrl(lu), t, '이 조문으로 바로 가는 주소를 복사했습니다'); return; }
  if(d.q!==undefined){ state.q=d.q; $('#q').value=d.q; state.reg=''; render(); return; }
  if(d.goreg!==undefined){ state.reg=d.goreg; state.cat=''; render(); return; }
  if(d.theme!==undefined){ toggleTheme(); return; }
  if(d.full!==undefined){ var v=U[+d.full]; copy(cite(v)+'\n\n'+v.text,t,'조문 본문을 복사했습니다'); return; }
  if(d.kind!==undefined){ state.kind=(state.kind===d.kind?'':d.kind); state.reg=''; render(); return; }
  if(d.old!==undefined){ state.cur=!state.cur; render(); return; }
  if(d.home!==undefined){ state.q=''; $('#q').value=''; state.cat=''; state.kind=''; state.reg=''; render(); return; }
  if(d.side!==undefined){ setSide(!sideOpen); return; }
});
$('#q').addEventListener('input',function(e){
  state.q=e.target.value; state.reg=''; render();
});
$('#clr').addEventListener('click',function(){ state.q=''; $('#q').value=''; $('#q').focus(); state.reg=''; render(); });
document.addEventListener('keydown',function(e){
  if(e.key==='/'&&document.activeElement!==$('#q')){ e.preventDefault(); $('#q').focus(); }
  if(e.key==='Escape'){ state.q=''; $('#q').value=''; state.reg=''; state.cat=''; state.kind=''; render(); }
});
document.querySelectorAll('[data-kind]').forEach(function(b){
  b.addEventListener('click',function(){ document.querySelectorAll('[data-kind]').forEach(function(x){x.classList.toggle('on',x.dataset.kind===state.kind&&state.kind!=='');}); });
});
/* 규정 목록 열고 닫기 */
var sideOpen = window.innerWidth > 780;
try{ var sv=localStorage.getItem('사규검색.side');
     if(sv!==null && window.innerWidth>780) sideOpen = (sv==='1'); }catch(e){}
function setSide(v){
  sideOpen = !!v;
  document.querySelector('.wrap').classList.toggle('side-closed', !sideOpen);
  try{ localStorage.setItem('사규검색.side', sideOpen?'1':'0'); }catch(e){}
}
setSide(sideOpen);
/* 모바일에서 바깥을 누르면 닫힘 */
document.addEventListener('click', function(e){
  if(window.innerWidth>780 || !sideOpen) return;
  if(e.target.closest('.side') || e.target.closest('[data-side]')) return;
  setSide(false);
}, true);
document.addEventListener('keydown', function(e){
  if(e.key==='Escape' && window.innerWidth<=780 && sideOpen) setSide(false);
});

/* 다크모드 */
function applyTheme(dark){
  document.body.classList.toggle('dark', !!dark);
  var b=$('#themebtn'); if(b) b.textContent = dark ? '\u2600' : '\u263D';
  try{ localStorage.setItem('사규검색.dark', dark?'1':'0'); }catch(e){}
}
function toggleTheme(){ applyTheme(!document.body.classList.contains('dark')); }
try{ applyTheme(localStorage.getItem('사규검색.dark')==='1'); }catch(e){ applyTheme(false); }

/* 주소로 특정 조문 열기 */
function openFromHash(){
  var u=findByHash(location.hash);
  if(!u) return false;
  state.reg=u.rkey; state.jump=u.id; state.q=''; $('#q').value='';
  if(!u.cur) state.cur=false;
  render();
  return true;
}
window.addEventListener('hashchange', function(){ openFromHash(); });

if(!openFromHash()) render();
})();
"""

_HEAD = r"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>한국스포츠레저 사규</title>
<style>
"""
_MID  = r"""</style>
</head>
<body>
<div class="flag"><i></i><i></i><i></i><i></i></div>
<div class="wrap">
  <aside class="side" id="sidewrap">
    <div class="brand">
      <div class="bt">
        <h1>한국스포츠레저 사규</h1>
        <p>규정 조문 검색</p>
      </div>
      <button class="sideclose" data-side="1" title="목록 접기" aria-label="목록 접기">&#8249;</button>
    </div>
    <div class="side-scroll" id="side"></div>
  </aside>
  <div class="main">
    <div class="mhead">한국스포츠레저 사규</div>
    <div class="searchbar">
      <div class="sfield">
        <button class="menu-btn" data-side="1" title="규정 목록 열기/닫기" aria-label="규정 목록 열기/닫기">&#9776;</button>
        <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><circle cx="11" cy="11" r="7"/><path d="m20 20-3.5-3.5"/></svg>
        <input id="q" type="text" autocomplete="off" spellcheck="false"
               placeholder="낱말 또는 조문 번호로 찾기  (예: 경조사 휴가 / 인사규정 23조 / 법인카드)">
        <button class="clr" id="clr" title="지우기" aria-label="지우기">&times;</button>
      </div>
      <div class="tools">
        <button class="chip" data-home="1">처음으로</button>
        <button class="chip" data-kind="&#51312;&#48516;">조문만</button>
        <button class="chip" data-kind="&#48324;&#54364;">별표·서식만</button>
        <button class="chip" data-old="1" id="oldbtn">구버전 포함</button>
        <span class="sp"></span>
        <span class="right">
          <span class="cnt" id="cnt"></span>
          <button class="themebtn" id="themebtn" data-theme="1" title="밝기 전환" aria-label="밝기 전환">&#9790;</button>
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
            ext = os.path.splitext(fn)[1].lower()
            if ext in ('.hwpx', '.hwtx'):
                txt = hwpx_to_text(path)
            elif ext == '.hwp':
                txt = hwp_to_text(path)
            else:
                txt = pdf_to_text(path)
            os.makedirs(os.path.dirname(outp), exist_ok=True)
            open(outp, 'w', encoding='utf-8').write(txt)
            new_cache[key] = sig
            done += 1
            if verbose:
                print('  변환 %s (%,d자)'.replace(',', '') % (fn[:48], len(txt)))
        except Exception as e:
            failed.append((fn, str(e)[:90]))
            if os.path.exists(outp):      # 실패해도 이전 변환본은 살려 둔다
                new_cache[key] = cache.get(key, '')
    json.dump(new_cache, open(cachep, 'w', encoding='utf-8'), ensure_ascii=False)
    return mdroot, done, reused, failed


def rebuild_html(base, mdroot):
    idxp = os.path.join(base, '_자동화', 'index.json')
    data = build_index(mdroot)
    json.dump(data, open(idxp, 'w', encoding='utf-8'), ensure_ascii=False)
    html = assemble(data)
    outp = os.path.join(base, '사규검색.html')
    open(outp, 'w', encoding='utf-8').write(html)
    return outp, len(html), data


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
    try:
        alio = Alio(apba, rpt, insecure=insecure)
        rules = alio.list_rules()
    except Exception as e:
        msg = '알리오 조회 실패: %s' % (str(e)[:160],)
        print('[중단] %s' % msg)
        log(base, msg)
        return 3
    print('  공시 %d건 확인' % len(rules))

    have = {norm(r['규정명']): r for r in man.get('규정', [])}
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

    if not changed and not added and not force:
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
        for t in gone:
            print('   %s' % t)

    if check_only:
        print('\n--확인만 모드라 내려받지 않았습니다.')
        return 0

    # ---- 내려받기 ----
    targets = [(r, False) for r, _ in changed] + [(r, True) for r in added]
    got, dl_fail = [], []
    for r, is_new in targets:
        try:
            files = alio.files_of(r['idx'], r['bt'])
            if not files:
                dl_fail.append((r['규정명'], '첨부파일을 찾지 못함'))
                continue
            files.sort(key=lambda x: (date_in_name(x[1]), x[0]))
            no, nm = files[-1]
            blob = alio.download(no)
            if blob[:4] not in (b'PK\x03\x04', b'\xd0\xcf\x11\xe0') and blob[:5] != b'%PDF-':
                dl_fail.append((r['규정명'], '내려받은 파일 형식이 올바르지 않음'))
                continue
            cat = None
            for ent in man.get('규정', []):
                if norm(ent['규정명']) == norm(r['규정명']):
                    cat = ent.get('분류폴더')
                    break
            cat = cat or '07. 기타'   # manifest 에 기록이 없는 신규 규정만 기타로
            nm = re.sub(r'[\\/:*?"<>|]', '_', nm)
            dest = os.path.join(base, cat, nm)
            os.makedirs(os.path.dirname(dest), exist_ok=True)
            if os.path.exists(dest) and open(dest, 'rb').read() == blob:
                pass
            else:
                open(dest, 'wb').write(blob)
            got.append((r, cat, nm, len(blob), is_new))
            print('  받음 %s  (%s, %.0fKB)' % (nm[:52], cat, len(blob) / 1024))
            time.sleep(0.7)                   # 알리오에 부담 주지 않도록
        except Exception as e:
            dl_fail.append((r['규정명'], str(e)[:90]))

    if not got:
        log(base, '개정 감지했으나 내려받기 전부 실패 (%d건)' % len(targets))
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
        rel = '%s/%s' % (cat, nm)
        if rel not in ent.get('파일', []):
            ent.setdefault('파일', []).append(rel)
    man['기관'] = man.get('기관') or '한국스포츠레저(주)'
    man['apbaId'] = apba
    man['reportFormRootNo'] = rpt
    save_manifest(base, man)

    parts = ['%s(%s)' % (r['규정명'], r['시행일']) for r, _c, _n, _b, _i in got]
    log(base, '갱신 %d건: %s' % (len(got), ', '.join(parts)))
    if dl_fail:
        log(base, '실패 %d건: %s' % (len(dl_fail), '; '.join('%s-%s' % x for x in dl_fail)))
    if conv_fail:
        log(base, '변환실패 %d건: %s' % (len(conv_fail), '; '.join(x[0] for x in conv_fail)))

    print('\n완료. 갱신 %d건.' % len(got))
    for t, why in dl_fail:
        print('  [실패] %s — %s' % (t, why))
    for t, why in conv_fail:
        print('  [변환실패] %s — %s' % (t, why))
    if added:
        print('  신규 규정은 07. 기타 또는 기록된 분류에 넣었습니다. 분류 확인이 필요할 수 있습니다.')
    return 0


def main(argv):
    base = BASE_DIR
    check_only = force = insecure = False
    rest = []
    for a in argv[1:]:
        if a in ('--확인만', '--check'):
            check_only = True
        elif a in ('--전체재생성', '--force'):
            force = True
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
