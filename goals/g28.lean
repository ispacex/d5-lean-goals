module

public import GroupDimension.ExpNine
public import GroupDimension.D5Tag

@[expose] public section

/-!
# `D₅ = γ₅` when `γ₄³ ⊆ γ₅` (Theorem 6.11 of the paper, `thm:g4cube`; Theorem B of MATH-444)

**Theorem B** (`D_five_eq_gamma_five_g4_cube`): if `G/γ₂(G)` is a finite `3`-group and
`γ₄(G)³ ⊆ γ₅(G)`, then `D₅(G) = γ₅(G)`. The finite form (`D_five_eq_bot_of_class_four_g4_cube`): a
finite group `Q` of class `≤ 4` with `Q/γ₂` a `3`-group and `c³ = 1` for `c ∈ γ₄` has `D₅(Q) = 1`.
It contains Theorem 6.10 (`ExpNine.lean`, which needs `γ₂⁹ ⊆ γ₄` in addition) and Theorem 6.9.
As there, Tahara's Theorem 6.1 (`TaharaFiveOne`) is an explicit hypothesis, discharged in
`TaharaTheorem.lean`.

The proof follows the wiki page of MATH-444, step 2 (MATH page 891, §2–§4):

* the expansion `[xⁿ, y] = cⁿ [c, x]^{n choose 2} [c, x, x]^{n choose 3}` in class `≤ 4`
  (`tc_pow_formula`) and the "defect of antisymmetry"
  `Δ = [xⁿ, y][yⁿ, x]` for `n = 3^{m+1}` (`delta_formula`), which lies in `γ₄`;
* the row identity (`SetupB.rowB`): conditions (B) and (E) of a row `r` (any order `d(r)`), paired
  with `x_r`, give `∑_k v_{rk} d(r) [x_{2k}, x_r] + ∑_h crow_{rh} [x_h^{d(h)}, x_r] = 0` exactly in
  the abelian group `γ₃` (for any map additive on `γ₃`);
* summing the row identities over all rows, `2 g(τ)` becomes `∑_{i<h} u_{ih} Δ_{ih}` plus
  `∑_r [R_r, Y_r] + 2 V`; the latter vanishes by condition (F), the former term by term
  (conditions (C) and (B) modulo `3` and the basis adapted to the kernel of the cube map,
  `SetupB.delta_pow_eq_one`); the `w`-part is trivial as in Theorem 6.10.

The route differs slightly from `(⋆)` of the wiki page: the `w`-part is shown trivial directly
(`genC_eq`, conditions (D) modulo `3`), and condition (E) is used modulo `3` inside the row identity
(`Erow`), so the terms `T₂`–`T₅` of `(⋆)` never appear; only `T₁` (`delta_pow_eq_one`) and the
`v`-part (`Vpart`, which also uses (F₁)) are evaluated.
-/

namespace GroupDimension

namespace ExpThree

open Subgroup Tahara ClassFour
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ## Identities in class `≤ 4` -/

section Expansion

variable (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
include h5

/-- (K2): `[xⁿ, y] = cⁿ fⁿᶜ² gⁿᶜ³` with `c = [x, y]`, `f = [c, x]`, `g = [f, x]`. -/
theorem tc_pow_formula (x y : G) (n : ℕ) :
    tc (x ^ n) y = tc x y ^ n * tc (tc x y) x ^ (n.choose 2) *
      tc (tc (tc x y) x) x ^ (n.choose 3) := by
  sorry
