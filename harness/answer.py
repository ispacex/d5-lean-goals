"""Turning a model's reply into a candidate Lean file, and the static rules an answer must meet.

The candidate is always built from OUR text of the goal: the file prefix, then the model's auxiliary
declarations (if any), then the goal's statement exactly as in the source, then the model's proof (the text
after its `:=`). So the statement cannot be changed by the model; whatever it writes as the header is dropped.
"""
import json
import os
import re

from leanscan import declarations, mask_comments

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Allowed axioms of an accepted proof (Lean's three standard axioms).
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

# Words that may not appear in an answer outside comments and strings. Any of them could fake a proof
# (sorry, admit, axiom, native code, kernel switches) or change how the fixed statement elaborates
# (new instances, notation, macros, variables, scopes).
FORBIDDEN = [
    (r'\bsorry\b', 'sorry'),
    (r'\badmit\b', 'admit'),
    (r'\baxiom\b', 'axiom'),
    (r'\bnative_decide\b', 'native_decide'),
    (r'\bdecide\s*\+\s*native\b|\bdecide\s*\(\s*config', 'native decide'),
    (r'\bofReduceBool\b|\bimplemented_by\b|\bextern\b|\bunsafe\b', 'native code / unsafe'),
    (r'\bdebug\.', 'debug option'),
    (r'\bvariable\b|\binclude\b|\bomit\b', 'variable/include/omit'),
    (r'\binstance\b|\battribute\b', 'instance/attribute'),
    (r'^\s*(local\s+|scoped\s+)?(notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|'
     r'elab_rules|declare_syntax_cat)\b', 'notation/macro/syntax'),
    (r'^\s*(namespace|section|end|import|module|universe)\b', 'scope command'),
    (r'^open\b', 'top-level open (it would change how the fixed statement is read; use `open ... in` inside the proof)'),
    (r'\brun_cmd\b|\brun_tac\b|\brun_elab\b|#eval\b|#exit\b', 'meta command'),
    (r'\bLean\.Elab\b|\bLean\.Meta\b|\bLean\.Environment\b', 'meta-programming'),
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


def static_problems(code):
    """Problems that reject an answer before it is compiled."""
    masked = mask_comments(code)
    probs = []
    for pat, what in FORBIDDEN:
        if re.search(pat, masked, re.M):
            probs.append(f'forbidden: {what}')
    for m in re.finditer(r'\bset_option\s+(\S+)', masked):
        if m.group(1) not in ALLOWED_SET_OPTIONS:
            probs.append(f'forbidden: set_option {m.group(1)}')
    return probs


def splice(goal, code):
    """(candidate_text, helpers_first_line, error, model_part).

    The model's declaration of the goal name is found and its header replaced by the goal's own header. Of the
    text before it only `theorem`/`lemma` declarations whose names are not already in the file prefix are
    kept (models often repeat the file; repeated declarations, `namespace`, `variable`, `open` lines etc. are
    dropped, never compiled). `model_part` is all the model text that is compiled: check it with
    static_problems."""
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
        return None, None, f'no top-level `theorem {name}` found in the answer', None
    d = tgt[-1]
    if d['assign'] < 0:
        return None, None, f'no `:=` after `theorem {name}`', None
    prefix = goal_prefix(goal)
    known = {x['name'] for x in declarations(prefix)}
    helpers = [code[h['start']:h['end']] for h in ds
               if h['end'] <= d['start'] and h['name'] not in known and h['name'] != name]
    proof = code[d['assign']:].rstrip()
    text = prefix
    helper_line = prefix.count('\n') + 1
    for h in helpers:
        text += h.rstrip() + '\n\n'
    text += goal['header'] + ' ' + proof + '\n'
    return text, helper_line, None, '\n\n'.join(helpers + [proof])
