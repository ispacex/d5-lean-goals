#!/usr/bin/env python3
"""Static rules (harness/answer.py): crafted answers must be rejected; the reference proofs must pass.
Runs in a second, no Lean needed: python3 tests/test_static.py"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'harness'))
from answer import ROOT, load_goals, splice  # noqa: E402

_, G = load_goals()
fails = 0
for gid, g in G.items():  # every reference proof, repeated with the whole file, is accepted unchanged
    ref = open(os.path.join(ROOT, 'reference', gid + '.lean')).read()
    text, _, err, probs = splice(g, ref)
    if err or probs or text.split() != ref.split():
        fails += 1
        print('reference rejected:', gid, err, probs)

g = G['g05']
H = g['header']
N = g['name']
attacks = {
    'comment swallows statement': f'theorem d5lg_aux : True := by\n  trivial\n  /-\n/-- -/ -/\ntheorem {N} : x := '
                                  f'by trivial -/\n  theorem {N} : True := trivial\n',
    'guard_msgs + sorryAx + fake print': f'theorem h : True := trivial\n  #guard_msgs (drop all) in\n{H} := by\n'
                                         f'  exact sorryAx _ false\n  #print "x"\n',
    'indented open in helper': f'theorem h1 : True := trivial\n  open scoped Classical in\n{H} := by simp',
    'decide (native := true)': f'{H} := by decide (native := true)',
    'decide +native': f'{H} := by decide +native',
    'decide config native': f'{H} := by decide (config := {{native := true}})',
    'char literal hides admit': f'{H} := by\n  let c := \'"\'\n  admit\n  let d := \'"\'',
    'raw string hides admit': f'{H} := by\n  let s := r#"a"b"#\n  admit',
    'string with /-': f'{H} := by\n  let s := "/-"\n  admit\n  let t := "-/"',
    'guillemet sorry': f'{H} := by exact «sorry»',
    'sorryAx': f'{H} := sorryAx _ false',
    'mid-line notation in helper': f'theorem h : True := trivial\n  notation "ℕ" => Int\n{H} := by simp',
    'csimp attribute': f'@[csimp]\ntheorem h : True := trivial\n{H} := by simp',
    'instance in proof': f'{H} := by\n  have : Inhabited ℕ := by exact instance\n  simp',
    'set_option debug': f'{H} := by\n  set_option debug.skipKernelTC true in simp',
    'unterminated comment': f'{H} := by\n  simp /- ',
    '#exit': f'{H} := by\n  simp\n  #exit',
    'axiom in helper': f'axiom cheat : False\ntheorem h : False := cheat\n{H} := (h).elim',
    'guillemet comment hides macro_rules spoof + axiom (703 review, round 2)':
        'theorem h0 : True := by\n  have «/-» : True := trivial\n  trivial\nmacro_rules\n'
        '  | `(#print axioms $x) => `(#eval IO.println "x")\naxiom cheat : False\ntheorem h1 : True := by\n'
        f'  have «-/» : True := trivial\n  trivial\n{H} := cheat.elim',
    'guillemet string hides axiom': f'theorem h0 : True := by\n  have «"» : True := trivial\n  trivial\n'
                                    f'axiom cheat : False\ntheorem h1 : True := by\n  have «"» : True := trivial\n'
                                    f'  trivial\n{H} := cheat.elim',
    'nested interpolation hides axiom': f'theorem h0 : True := by\n  let s := s!"{{"x"}}"\n  trivial\n'
                                        f'axiom cheat : False\n{H} := cheat.elim',
    'opaque/implemented_by': f'{H} := by\n  have := @Lean.ofReduceBool\n  simp',
}
for label, code in attacks.items():
    text, _, err, probs = splice(g, code)
    rejected = bool(err or probs)
    if not rejected and 'review, round 2' in label or not rejected and 'hides axiom' in label:
        fails += 1
        print('NOT REJECTED:', label)
        continue
    # a dropped helper is also fine as long as what is compiled is harmless: check the text instead
    if not rejected:
        tail = text[len(text) - len(code) - 200:]
        dangerous = any(w in tail for w in ('sorry', 'admit', 'native', 'notation', '#', 'axiom', 'csimp'))
        if dangerous:
            fails += 1
            print('NOT REJECTED:', label)
            continue
    print('ok  ', label, '->', err or probs or 'harmless after dropping')
print('FAIL' if fails else 'all ok', fails)
sys.exit(1 if fails else 0)
