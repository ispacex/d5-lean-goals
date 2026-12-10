module

public import GroupDimension.Star.Defs
public import GroupDimension.Passi

@[expose] public section

/-!
# `(⋆)`, Lemma 1: the exact row identity (MATH-448)

Wiki page 891, §3, Lemma 1, in the form of `ExpThree.SetupB.rowB` (`G4Cube.lean`) but exact:
condition (E) is used with its true modulus `gcd(d(r), f(l))`, which kills `[x_{3l}, x_r]`
(its order divides `f(l)`, since `x_{3l}^{f(l)} ∈ γ₄`, and `d(r)`, since `[x_{3l}, x_r^{d(r)}] = 1`),
so no condition on the exponent of `γ₄` is needed.
-/

namespace GroupDimension

namespace Star

open Subgroup Tahara ClassFour ExpThree
open scoped commutatorElement

variable {G : Type*} [Group G] {N : Type*} [AddCommGroup N]

/-- (K4), the right-hand power rule for an element of `γ₃`: its commutators lie in the centre. -/
theorem tc_pow_right_L2 {c : G} (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries 2)
    (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥) (x : G) (n : ℕ) :
    tc c (x ^ n) = tc c x ^ n := by
  induction n with
  | zero => simp [tc]
  | succ n ih =>
    have hz : tc c (x ^ n) ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
      tc_mem (by omega) hc (mem_lcs_zero _)
    have hconj : x⁻¹ * tc c (x ^ n) * x = tc c (x ^ n) := by
      rw [mul_assoc, ← central_L3 h5 hz x]
      group
    rw [pow_succ, tc_mul_right, hconj, ih, ← pow_succ']

