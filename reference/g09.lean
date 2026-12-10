module

public import GroupDimension.Basic

@[expose] public section

/-!
# `γₙ(G) ⊆ Dₙ(G)` and functoriality

Mathlib's commutator is `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`
(`commutatorElement_def`). In `ℤ[G]`,

  `⁅a, b⁆ - 1 = ((a - 1)(b - 1) - (b - 1)(a - 1)) · a⁻¹ b⁻¹`,

because `ab - ba = (a - 1)(b - 1) - (b - 1)(a - 1)` and `ba · a⁻¹b⁻¹ = 1`.
For the other common convention `[a, b] = a⁻¹ b⁻¹ a b` the same computation gives
`[a, b] - 1 = a⁻¹ b⁻¹ ((a - 1)(b - 1) - (b - 1)(a - 1))`; both identities are proved below.

Consequently `⁅D_i, D_j⁆ ⊆ D_{i+j}`, and induction gives `γ_n ⊆ D_n`.
-/

namespace GroupDimension

open MonoidAlgebra
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- `ab - ba = (a - 1)(b - 1) - (b - 1)(a - 1)` in any ring. -/
theorem mul_sub_mul_eq_commutator_aug {R : Type*} [Ring R] (x y : R) :
    x * y - y * x = (x - 1) * (y - 1) - (y - 1) * (x - 1) := by
  noncomm_ring

/-- The commutator identity for Mathlib's convention `⁅a, b⁆ = a b a⁻¹ b⁻¹`. -/
theorem of_commutator_sub_one (a b : G) :
    of ℤ G ⁅a, b⁆ - 1 =
      ((of ℤ G a - 1) * (of ℤ G b - 1) - (of ℤ G b - 1) * (of ℤ G a - 1)) *
        (of ℤ G a⁻¹ * of ℤ G b⁻¹) := by
  rw [← mul_sub_mul_eq_commutator_aug, commutatorElement_def]
  have hb : of ℤ G b * of ℤ G b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, _root_.map_one]
  have ha : of ℤ G a * of ℤ G a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, _root_.map_one]
  have hba : of ℤ G b * of ℤ G a * (of ℤ G a⁻¹ * of ℤ G b⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (of ℤ G a), ha, one_mul, hb]
  rw [sub_mul, hba]
  simp only [map_mul, mul_assoc]

/-- The commutator identity for the convention `[a, b] = a⁻¹ b⁻¹ a b`. -/
theorem of_inv_mul_inv_mul_mul_sub_one (a b : G) :
    of ℤ G (a⁻¹ * b⁻¹ * a * b) - 1 =
      (of ℤ G a⁻¹ * of ℤ G b⁻¹) *
        ((of ℤ G a - 1) * (of ℤ G b - 1) - (of ℤ G b - 1) * (of ℤ G a - 1)) := by
  rw [← mul_sub_mul_eq_commutator_aug]
  have hb : of ℤ G b⁻¹ * of ℤ G b = 1 := by rw [← map_mul, inv_mul_cancel, _root_.map_one]
  have ha : of ℤ G a⁻¹ * of ℤ G a = 1 := by rw [← map_mul, inv_mul_cancel, _root_.map_one]
  have hab : of ℤ G a⁻¹ * of ℤ G b⁻¹ * (of ℤ G b * of ℤ G a) = 1 := by
    rw [mul_assoc, ← mul_assoc (of ℤ G b⁻¹), hb, one_mul, ha]
  rw [mul_sub, hab]
  simp only [map_mul, mul_assoc]

/-- If `p ∈ D_i` and `q ∈ D_j` then `⁅p, q⁆ ∈ D_{i+j}`. -/
theorem commutator_mem_D {i j : ℕ} {p q : G} (hp : p ∈ D i G) (hq : q ∈ D j G) :
    ⁅p, q⁆ ∈ D (i + j) G := by
  rw [mem_D] at *
  rw [of_commutator_sub_one]
  refine Ideal.mul_mem_right _ _ (Ideal.sub_mem _ (mul_mem_augIdeal_pow hp hq) ?_)
  rw [add_comm]
  exact mul_mem_augIdeal_pow hq hp
