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
  sorry
