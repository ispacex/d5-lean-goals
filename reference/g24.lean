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
  obtain ⟨c, hc⟩ : ∃ c, c = tc x y := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = tc c x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = tc f x := ⟨_, rfl⟩
  rw [← hc, ← hf, ← hg]
  have hc1 : c ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
    hc ▸ tc_mem (by omega) (mem_lcs_zero x) (mem_lcs_zero y)
  have hf2 : f ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
    hf ▸ tc_mem (by omega) hc1 (mem_lcs_zero x)
  have hg3 : g ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    hg ▸ tc_mem (by omega) hf2 (mem_lcs_zero x)
  have hgz : ∀ z : G, Commute z g := fun z => central_L3 h5 hg3 z
  have hcf : Commute c f :=
    commutatorElement_eq_one_iff_mul_comm.mp (comm_eq_one h5 (by norm_num) hc1 hf2)
  have hc' : x⁻¹ * c * x = c * f := by rw [hf, tc]; group
  have hf' : x⁻¹ * f * x = f * g := by rw [hg, tc]; group
  have hg' : x⁻¹ * g * x = g := by
    rw [mul_assoc, ← (hgz x).eq, ← mul_assoc, inv_mul_cancel, one_mul]
  have hconj : ∀ (b : G) (k : ℕ), x⁻¹ * b ^ k * x = (x⁻¹ * b * x) ^ k := fun b k => by
    simpa using (conj_pow (a := x⁻¹) (b := b) (i := k)).symm
  have hm : ∀ p q : G, x⁻¹ * (p * q) * x = (x⁻¹ * p * x) * (x⁻¹ * q * x) := fun p q => by group
  induction n with
  | zero => simp [tc]
  | succ n ih =>
    have e : tc (x ^ (n + 1)) y = x⁻¹ * tc (x ^ n) y * x * tc x y := by
      rw [pow_succ]; exact tc_mul_left _ _ _
    have e2 : (n + 1).choose 2 = n + n.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    have e3 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.choose_succ_succ']
    rw [e, ih, ← hc, hm, hm, hconj, hconj, hconj, hc', hf', hg', hcf.mul_pow, (hgz f).mul_pow,
      e2, e3, pow_succ, pow_add, pow_add]
    have hG : Commute (g ^ n.choose 2 * g ^ n.choose 3) c :=
      ((hgz c).symm.pow_left _).mul_left ((hgz c).symm.pow_left _)
    have hF : Commute (f ^ n * f ^ n.choose 2) c :=
      (hcf.symm.pow_left _).mul_left (hcf.symm.pow_left _)
    calc c ^ n * f ^ n * (f ^ n.choose 2 * g ^ n.choose 2) * g ^ n.choose 3 * c
        = c ^ n * (f ^ n * f ^ n.choose 2) * ((g ^ n.choose 2 * g ^ n.choose 3) * c) := by group
      _ = c ^ n * ((f ^ n * f ^ n.choose 2) * c) * (g ^ n.choose 2 * g ^ n.choose 3) := by
          rw [hG.eq]; group
      _ = c ^ n * (c * (f ^ n * f ^ n.choose 2)) * (g ^ n.choose 2 * g ^ n.choose 3) := by
          rw [hF.eq]
      _ = c ^ n * c * (f ^ n * f ^ n.choose 2) * (g ^ n.choose 2 * g ^ n.choose 3) := by group

/-- `[aⁿ, x] = [a, x]ⁿ` for `a ∈ γ₂`. -/
theorem tc_pow_left_L1 {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x : G) (n : ℕ) :
    tc (a ^ n) x = tc a x ^ n := by
  induction n with
  | zero => simp [tc]
  | succ n ih => rw [pow_succ, tc_mul_left_L1 h5 (pow_mem ha n) ha, ih, pow_succ]

/-- `[c, aⁿ] = [c, a]ⁿ` for `c, a ∈ γ₂`. -/
theorem tc_pow_right_L1 {c a : G} (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (n : ℕ) : tc c (a ^ n) = tc c a ^ n := by
  induction n with
  | zero => simp [tc]
  | succ n ih =>
    have hz : tc c (a ^ n) ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
      tc_mem (by omega) hc (pow_mem ha n)
    have hconj : a⁻¹ * tc c (a ^ n) * a = tc c (a ^ n) := by
      rw [mul_assoc, ← central_L3 h5 hz a]; group
    rw [pow_succ, tc_mul_right, hconj, ih, ← pow_succ']

variable (h4 : ∀ c ∈ (⊤ : Subgroup G).lowerCentralSeries 3, c ^ 3 = 1)
include h4

/-- `[Y, x^{3^m}] = [Y, x]^{3^m}` for `Y ∈ γ₂` when `γ₄³ = 1` (I4, iterated). -/
theorem tc_pow3_right {Y : G} (hY : Y ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x : G) (m : ℕ) :
    tc Y (x ^ (3 ^ m)) = tc Y x ^ (3 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, tc_pow_three_rightA h5 h4 hY, ih, ← pow_mul]

omit h5 h4 in
theorem choose2_eq (m : ℕ) : (3 ^ (m + 1)).choose 2 = 3 ^ (m + 1) * ((3 ^ (m + 1) - 1) / 2) := by
  rw [Nat.choose_two_right]
  have hodd : Odd (3 ^ (m + 1)) := Odd.pow (by decide)
  have h2 : 2 ∣ 3 ^ (m + 1) - 1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk]; omega
  exact Nat.mul_div_assoc _ h2

omit h5 h4 in
theorem three_dvd_choose3 (m : ℕ) : 3 ∣ (3 ^ (m + 1 + 1)).choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (3 ^ (m + 1 + 1)) 3
  have hd : (3 ^ (m + 1 + 1)).descFactorial 3 =
      (3 ^ (m + 1 + 1) - 2) * ((3 ^ (m + 1 + 1) - 1) * ((3 ^ (m + 1 + 1) - 0) * 1)) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
  have h9 : 9 ∣ (3 ^ (m + 1 + 1)).descFactorial 3 := by
    rw [hd]
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _) _
    rw [Nat.sub_zero]
    exact ⟨3 ^ m, by ring⟩
  rw [h] at h9
  have : (3 : ℕ).factorial = 6 := rfl
  rw [this] at h9
  omega
