module

public import GroupDimension.MinimalCounterexample
public import GroupDimension.MetabelianOdd
public import GroupDimension.Descendants
public import GroupDimension.D5Tag

@[expose] public section

/-!
# The minimal counterexample for `p = 3` (Lemma 6.2)

**Lemma 6.2 of the paper** (`minimal_three`): let `Q` be a `3`-group of least order with
`D₅(Q) ≠ γ₅(Q)`. Then `Q` has class `4`, `Q'' ≠ 1` and `d(Q) ≥ 3`; `Z(Q)` is cyclic and
`D₅(Q) = Ω₁(Z(Q)) = ⟨z⟩` has order `3`, with `z ∈ Q'' ∩ M₅(Q)`; the last nontrivial term `P_c(Q)`
of the lower exponent-`3` central series is `⟨z⟩`, so `Q` is an immediate descendant of step
size `1` of `Q/⟨z⟩` (`P_c(Q/⟨z⟩) = 1 ≠ P_{c-1}(Q/⟨z⟩)`).

Two classical results enter as explicit hypotheses: Passi's `D₄² ⊆ γ₄` (`PassiDFourSquare`),
which for a `3`-group gives `D₄ = γ₄` (`D_four_le_of_isPGroup_three`), and Gupta–Tahara
(`GuptaTaharaMetabelian`), through Lemma 6.1 (`MetabelianOdd.lean`). Passi's theorem is proved
(`passiDFourSquare`, `Passi.lean`); `minimal_three'` (`DThreeCorollaries.lean`) has Gupta–Tahara
as the only hypothesis. Both hypotheses are discharged at `p = 3` in `GuptaTaharaThree.lean`
(`minimal_three_three`, `minimal_three_of_quotients_three`); the forms `minimal_three_of`,
`minimal_three_of_quotients_of` take Lemma 6.1 for `Q` (`D₅(Q) ⊆ Q''`) as the hypothesis. Here `M₅(Q)` is
`Q ∩ (1 + Δ_{𝔽₃}(Q)^5)`.

The form with hypotheses on quotients by central subgroups of order `3`, as in Lemma 5.2, is
`minimal_three_of_quotients`. On the way: a finite abelian `p`-group with only one subgroup of
order `p` is cyclic (`isCyclic_of_unique_subgroup_prime`), and a nontrivial subgroup lying in
every central subgroup of order `p` of a finite `p`-group is `Ω₁` of a cyclic centre
(`eq_zpowers_of_le_central_prime`).
-/

namespace GroupDimension

open Subgroup MonoidAlgebra

/-! ## Abelian `p`-groups with one subgroup of order `p` -/

/-- A finite abelian `p`-group in which any two elements of order `p` generate the same subgroup
is cyclic. -/
theorem isCyclic_of_unique_subgroup_prime {p : ℕ} [hp : Fact p.Prime] {A : Type*} [Group A]
    [Finite A] (hA : IsPGroup p A) (hcomm : ∀ a b : A, a * b = b * a)
    (huniq : ∀ y z : A, orderOf y = p → orderOf z = p → y ∈ zpowers z) : IsCyclic A := by
  have hp1 := hp.out.one_lt
  obtain ⟨x, hx⟩ := Finite.exists_max (fun y : A => orderOf y)
  -- every order divides `|x|`
  have hdvd : ∀ y : A, orderOf y ∣ orderOf x := fun y => by
    obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp hA) y
    obtain ⟨b, hb⟩ := (IsPGroup.iff_orderOf.mp hA) x
    have hab : a ≤ b := by
      by_contra h
      have h1 : p ^ b < p ^ a := Nat.pow_lt_pow_right hp1 (by omega)
      have h2 := hx y
      rw [ha, hb] at h2
      omega
    rw [ha, hb]
    exact Nat.pow_dvd_pow p hab
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, eq_top_iff.mpr fun y _ => ?_⟩
  by_contra hy
  -- the first `y^(p^k)` in `⟨x⟩`
  have hex : ∃ k, y ^ p ^ k ∈ zpowers x := by
    obtain ⟨k, hk⟩ := hA y
    exact ⟨k, by rw [hk]; exact one_mem _⟩
  classical
  set k := Nat.find hex with hkdef
  have hk0 : k ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [← hkdef, h, pow_zero, pow_one] at this
    exact hy this
  set w := y ^ p ^ (k - 1) with hw
  have hwx : w ∉ zpowers x := Nat.find_min hex (by omega)
  have hwp : w ^ p ∈ zpowers x := by
    rw [hw, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
    exact Nat.find_spec hex
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hwp
  obtain ⟨e, he⟩ := (IsPGroup.iff_orderOf.mp hA) x
  have hw1 : w ≠ 1 := fun h => hwx (h ▸ one_mem _)
  have he0 : e ≠ 0 := by
    rintro rfl
    have := hdvd w
    rw [he, pow_zero, Nat.dvd_one, orderOf_eq_one_iff] at this
    exact hw1 this
  -- `p ∣ j`
  have hjp : (p : ℤ) ∣ j := by
    have h1 : w ^ p ^ e = 1 := by rw [← he]; exact orderOf_dvd_iff_pow_eq_one.mp (hdvd w)
    have h2 : x ^ (j * ((p ^ (e - 1) : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hj, zpow_natCast, ← pow_mul, ← pow_succ',
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he0), h1]
    have h3 := orderOf_dvd_iff_zpow_eq_one.mpr h2
    have h4 : ((p * p ^ (e - 1) : ℕ) : ℤ) ∣ j * ((p ^ (e - 1) : ℕ) : ℤ) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he0), ← he]; exact h3
    push_cast at h4
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))).mp h4
  obtain ⟨m, rfl⟩ := hjp
  -- `u = w x^{-m}` has order `p` and lies outside `⟨x⟩`
  set u := w * x ^ (-m) with hu
  have hup : u ^ p = 1 := by
    rw [hu, (show Commute w (x ^ (-m)) from hcomm _ _).mul_pow, ← hj,
      ← zpow_natCast (x ^ (-m)) p, ← zpow_mul, ← zpow_add,
      show (p : ℤ) * m + -m * (p : ℤ) = 0 by ring, zpow_zero]
  have hu1 : u ≠ 1 := by
    intro h
    apply hwx
    rw [hu, mul_eq_one_iff_eq_inv, ← zpow_neg, neg_neg] at h
    rw [h]; exact zpow_mem_zpowers x m
  have huord : orderOf u = p := orderOf_eq_prime hup hu1
  -- the subgroup of order `p` of `⟨x⟩`
  set v := x ^ p ^ (e - 1) with hv
  have hvord : orderOf v = p := by
    refine orderOf_eq_prime ?_ ?_
    · rw [hv, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he0), ← he,
        pow_orderOf_eq_one]
    · rw [hv]
      refine pow_ne_one_of_lt_orderOf (pow_ne_zero _ hp.out.ne_zero) ?_
      rw [he]
      exact Nat.pow_lt_pow_right hp1 (by omega)
  have huv : u ∈ zpowers v := huniq u v huord hvord
  apply hwx
  have hwu : w = u * x ^ m := by rw [hu, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [hwu]
  exact mul_mem (zpowers_le.mpr (pow_mem (mem_zpowers x) _) huv) (zpow_mem_zpowers x m)
