"""Turning a model's reply into a candidate Lean file, and the static rules an answer must meet.

The candidate is always built from OUR text of the goal: the file prefix, then the model's auxiliary
`theorem`/`lemma` declarations (if any), then the goal's statement exactly as in the source, then the model's
proof (the text after its `:=`, up to the next top-level line). Whatever header the model writes is dropped.

Static rules (this file) are the first line of defence. The decisive checks are in check.py: the compiled
target must have the same type (printed with pp.all) as the target of the goal file, and the axioms and type
messages are taken only from our own appended commands, by position (`lean --json`).
"""
import json
import os
import re

from leanscan import declarations, mask_comments, mask_state

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Allowed axioms of an accepted proof (Lean's three standard axioms).
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

# Words that may not appear anywhere in the compiled model text, outside comments, strings and char
# literals. Any of them could fake a proof (sorry, admit, axiom, native code, kernel switches), hide or fake
# messages (#-commands), or change how the fixed statement elaborates (instances, notation, macros, scopes).
FORBIDDEN = [
    (r'\bsorry\b|\bsorryAx\b', 'sorry'),
    (r'\badmit\b', 'admit'),
    (r'\baxiom\b', 'axiom'),
    (r'\bnative_decide\b|\bnative\s*:=|\+\s*native\b|\bdecide\s*\(\s*config', 'native decide'),
    (r'\bofReduceBool\b|\bofReduceNat\b|\btrustCompiler\b|\bimplemented_by\b|\bextern\b|\bunsafe\b|\bopaque\b',
     'native code / unsafe / opaque'),
    (r'\bdebug\.', 'debug option'),
    (r'\bvariable\b|\binclude\b|\bomit\b', 'variable/include/omit'),
    (r'\binstance\b|\battribute\b|\bderiving\b', 'instance/attribute'),
    (r'@\[(?!\s*simp\s*\])', 'attribute other than @[simp]'),
    (r'\b(local|scoped|notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|'
     r'declare_syntax_cat|export)\b', 'notation/macro/syntax/export'),
    (r'\b(namespace|section|end|import|module|universe|mutual)\b', 'scope command'),
    (r'#[A-Za-z_]', '#-command'),
    (r'\brun_cmd\b|\brun_tac\b|\brun_elab\b|\bby_elab\b', 'meta command'),
    (r'\bLean\.Elab\b|\bLean\.Meta\b|\bLean\.Environment\b|\bLean\.Kernel\b', 'meta-programming'),
]
# extra rule for auxiliary lemmas: they come before the fixed statement
FORBIDDEN_HELPERS = [(r'\bopen\b', '`open` in an auxiliary lemma (use full names or `open ... in` inside the '
                      'main proof)')]
# Checked on the raw text, comments and strings included, so that no disagreement between our scanner and
# Lean's lexer can hide them: anything that can add an axiom, run meta-code or forge a message needs one of
# these keywords. (Prose words such as `end` or `section` stay on the masked text only: hidden, they cannot
# change the checked constant's name or type, or add axioms.)
RAW_FORBIDDEN = [
    (r'«', '`«…»` identifiers'),
    (r'[A-Za-z_]!\s*"', 'interpolated string (`s!"…"`, `m!"…"`, …)'),
    (r'\bsorry|\bsorryAx\b|\badmit\b', 'sorry/admit (also in comments)'),
    (r'\baxiom', 'axiom (also in comments)'),
    (r'\bnative_decide\b|\bnative\b|\bofReduce|\btrustCompiler\b|\bimplemented_by\b|\bextern\b|'
     r'\bunsafe\b|\bopaque\b', 'native/unsafe/opaque (also in comments)'),
    (r'\b(notation|infix|infixl|infixr|postfix|macro|macro_rules|syntax|elab|elab_rules|'
     r'declare_syntax_cat|run_cmd|run_tac|run_elab|by_elab|initialize|builtin_initialize)\b',
     'macro/syntax/elab/meta command (also in comments)'),
    (r'#[A-Za-z_]', '#-command (also in comments)'),
    (r'\bLean\.(Elab|Meta|Environment|Kernel|Parser|Compiler)\b', 'meta-programming (also in comments)'),
    (r'@\[(?!\s*simp\s*\])', 'attribute other than @[simp] (also in comments)'),
]
ALLOWED_SET_OPTIONS = {'maxHeartbeats', 'maxRecDepth', 'synthInstance.maxHeartbeats'}


def load_goals():
    with open(os.path.join(ROOT, 'goals.json')) as f:
        d = json.load(f)
    return d, {g['id']: g for g in d['goals']}


def goal_prefix(goal):
    """The goal file without its statement: everything before the docstring/attributes/keyword."""
    with open(os.path.join(ROOT, 'goals', goal['id'] + '.lean')) as f:
        text = f.read()
    i = text.rindex(goal['header'])
    return text[:i]


def goal_text(goal):
    with open(os.path.join(ROOT, 'goals', goal['id'] + '.lean')) as f:
        return f.read()


def extract_code(reply):
    """The last ```lean block of a reply (or the last fenced block, or None)."""
    blocks = re.findall(r'```(?:lean4?|Lean4?)?[ \t]*\n(.*?)```', reply, re.S)
    if not blocks:
        return None
    lean = [b for b in blocks if re.search(r'\b(theorem|lemma)\b', b)]
    return (lean or blocks)[-1]


def static_problems(code, helper=False):
    """Problems that reject one piece of model text (an auxiliary lemma or the main proof) before it is
    compiled. Every piece that is compiled must pass this on its own."""
    probs = []
    if re.search(r'(?<![A-Za-z0-9_])r#*"', code):
        probs.append('forbidden: raw string literal')
    for pat, what in RAW_FORBIDDEN:
        if re.search(pat, code):
            probs.append(f'forbidden: {what}')
    for m in re.finditer(r'\bset_option\s+(\S+)', code):
        if m.group(1) not in ALLOWED_SET_OPTIONS:
            probs.append(f'forbidden: set_option {m.group(1)} (also in comments)')
    masked, unterminated = mask_state(code)
    if unterminated:
        probs.append('forbidden: unterminated comment or string')
    for pat, what in FORBIDDEN + (FORBIDDEN_HELPERS if helper else []):
        if re.search(pat, masked, re.M):
            probs.append(f'forbidden: {what}')
    for m in re.finditer(r'\bset_option\s+(\S+)', masked):
        if m.group(1) not in ALLOWED_SET_OPTIONS:
            probs.append(f'forbidden: set_option {m.group(1)}')
    return probs


def cut_at_top_level(piece):
    """The piece up to (not including) its next column-0 line after the first one: later top-level text is
    not part of this declaration and is dropped."""
    masked = mask_comments(piece)
    lines = piece.split('\n')
    mlines = masked.split('\n')
    for i in range(1, len(lines)):
        if mlines[i][:1] not in ('', ' ', '\t'):
            return '\n'.join(lines[:i]).rstrip()
    return piece.rstrip()


def splice(goal, code):
    """(candidate_text, helpers_first_line, error, problems).

    The model's declaration of the goal name is found and its header replaced by the goal's own header. Of the
    text before it only `theorem`/`lemma` declarations whose names are not already in the file prefix are
    kept; the main proof is the text after the model's `:=` up to the next top-level line. Everything else the
    model wrote (repeats of the file, `namespace`, `variable`, `open` lines, trailing commands) is dropped,
    never compiled. `problems` lists the static rule violations of the compiled pieces (each checked alone)."""
    name = goal['name']
    ds = declarations(code)
    tgt = [d for d in ds if d['name'] == name]
    if not tgt:
        # tolerate a block that is indented as a whole
        lines = code.split('\n')
        ind = min((len(l) - len(l.lstrip()) for l in lines if l.strip()), default=0)
        if ind:
            code = '\n'.join(l[ind:] for l in lines)
            ds = declarations(code)
            tgt = [d for d in ds if d['name'] == name]
    if not tgt:
        return None, None, f'no top-level `theorem {name}` found in the answer', []
    d = tgt[-1]
    if d['assign'] < 0:
        return None, None, f'no `:=` after `theorem {name}`', []
    prefix = goal_prefix(goal)
    known = {x['name'] for x in declarations(prefix)}
    helpers = [cut_at_top_level(code[h['start']:h['end']]) for h in ds
               if h['end'] <= d['start'] and h['name'] not in known and h['name'] != name]
    proof = cut_at_top_level(code[d['assign']:])
    probs = []
    for h in helpers:
        probs += static_problems(h, helper=True)
    probs += static_problems(proof)
    text = prefix
    helper_line = prefix.count('\n') + 1
    for h in helpers:
        text += h + '\n\n'
    start = len(text)
    text += goal['header'] + ' ' + proof + '\n'
    # the fixed statement must be read back as the one declaration `name` starting where we put it
    again = [x for x in declarations(text) if x['name'] == name]
    if (len(again) != 1 or again[0]['start'] != start
            or text[again[0]['start']:again[0]['assign']].rstrip() != goal['header']):
        probs.append('forbidden: the answer changes how the fixed statement is read')
    return text, helper_line, None, sorted(set(probs))
