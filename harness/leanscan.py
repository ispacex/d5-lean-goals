"""Shared scanner: find top-level theorem/lemma declarations in a Lean 4 source file.

A declaration starts at a column-0 line `[private|protected] (theorem|lemma) NAME`, optionally preceded by a
docstring (`/-- ... -/`) and attribute lines (`@[...]`) that begin at column 0. It ends right before the next
non-blank column-0 line that is not inside a block comment. The statement is the text from the keyword up to
the first `:=` at bracket depth 0 (outside comments and strings).
"""
import re

DECL_RE = re.compile(r'^(?:(private|protected|nonrec)\s+)*(theorem|lemma)\s+([^\s(\[{:]+)')


CHAR_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")


def mask_state(text):
    """(masked, unterminated): text with comments, string and char literals replaced by spaces (same length,
    newlines kept), and whether the text ends inside a comment or a string."""
    out = list(text)
    i, n = 0, len(text)
    depth = 0
    open_string = False
    while i < n:
        if depth == 0 and text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = ' '
            i = j
            continue
        if text.startswith('/-', i):
            depth += 1
            out[i] = out[i + 1] = ' '
            i += 2
            continue
        if depth > 0:
            if text.startswith('-/', i):
                depth -= 1
                out[i] = out[i + 1] = ' '
                i += 2
                continue
            if text[i] != '\n':
                out[i] = ' '
            i += 1
            continue
        if text[i] == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.!?")):
            m = CHAR_RE.match(text, i)
            if m:  # a char literal such as '"' or '\''
                for k in range(i, m.end()):
                    out[k] = ' '
                i = m.end()
                continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            if j >= n:
                open_string = True
            for k in range(i, min(j + 1, n)):
                if text[k] != '\n':
                    out[k] = ' '
            i = j + 1
            continue
        i += 1
    return ''.join(out), depth > 0 or open_string


def mask_comments(text):
    """Text with comments, string and char literals replaced by spaces (same length, newlines kept)."""
    return mask_state(text)[0]


def find_assign(masked, start):
    """Index of the first `:=` at bracket depth 0 at or after `start` in masked text."""
    depth = 0
    i = start
    while i < len(masked) - 1:
        c = masked[i]
        if c in '([{⦃⟨':
            depth += 1
        elif c in ')]}⦄⟩':
            depth -= 1
        elif c == ':' and masked[i + 1] == '=' and depth == 0:
            return i
        i += 1
    return -1


def declarations(text):
    """List of dicts: name, kind, start (char offset incl. docstring/attrs), kw (offset of keyword line),
    assign (offset of `:=`), end (char offset), line numbers (1-based)."""
    masked = mask_comments(text)
    lines = text.split('\n')
    mlines = masked.split('\n')
    offs = []
    o = 0
    for ln in lines:
        offs.append(o)
        o += len(ln) + 1
    res = []
    col0 = [i for i, ml in enumerate(mlines) if ml[:1] not in ('', ' ', '\t')]
    # col-0 lines that start something (in original text, comments count as starters for docstrings)
    starters = [i for i, ln in enumerate(lines) if ln[:1] not in ('', ' ', '\t')
                and not (mlines[i].strip() == '' and not ln.startswith('/--') and not ln.startswith('/-'))]
    for i, ln in enumerate(lines):
        m = DECL_RE.match(mlines[i])
        if not m:
            continue
        # walk back over attributes / docstring directly above
        s = i
        while s > 0:
            prev = lines[s - 1]
            if prev.startswith('@['):
                s -= 1
                continue
            if re.match(r'^(omit|include|variable|open)\b.*\bin\s*$', prev):
                s -= 1  # a `... in` modifier belongs to the declaration
                continue
            if prev.rstrip().endswith('-/') and not prev.startswith(' '):
                # find docstring start
                t = s - 1
                while t >= 0 and not lines[t].startswith('/-'):
                    t -= 1
                if t >= 0 and lines[t].startswith('/--'):
                    s = t
                    continue
            break
        a = find_assign(masked, offs[i] + m.start(2))
        # end: next col-0 code line after the assign
        aline = masked.count('\n', 0, a)
        e = len(lines)
        for j in range(aline + 1, len(lines)):
            if mlines[j][:1] not in ('', ' ', '\t') or lines[j].startswith('/-') or lines[j].startswith('@['):
                e = j
                break
        # trim trailing blank lines
        while e > i + 1 and lines[e - 1].strip() == '':
            e -= 1
        res.append(dict(name=m.group(3), kind=m.group(2), private=bool(m.group(1)),
                        start_line=s + 1, kw_line=i + 1, end_line=e,
                        start=offs[s], kw=offs[i], assign=a, end=offs[e - 1] + len(lines[e - 1])))
    return res

