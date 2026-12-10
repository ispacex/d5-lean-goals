module

public import GroupDimension.Star.Defs

@[expose] public section

/-!
# Auxiliary exact identities for Lemmas 2 and 3 of `(⋆)`

These are variants of the identities in `G4Cube.lean`, without any condition on the exponent of
`γ₄`. In particular, K5 is obtained from `ClassFour.jacobi4` (for maps into any abelian group),
not from a mod-3 argument.
-/

namespace GroupDimension

namespace Star

open Subgroup Tahara ClassFour ExpThree
open scoped commutatorElement

variable {G : Type*} [Group G] {N : Type*} [AddCommGroup N]

/-- For `u ∈ γ₃`, left inversion passes through Tahara's commutator in class `≤ 4`. -/
theorem tc_inv_left_L2_vw (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
    {u : G} (hu : u ∈ (⊤ : Subgroup G).lowerCentralSeries 2) (x : G) :
    tc (u⁻¹) x = (tc u x)⁻¹ := by
  have hmul : ∀ {a b : G}, a ∈ (⊤ : Subgroup G).lowerCentralSeries 2 →
      b ∈ (⊤ : Subgroup G).lowerCentralSeries 2 → tc (a * b) x = tc a x * tc b x := by
    intro a b ha hb
    have h1 : tc a x ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
      tc_mem (i := 2) (j := 0) (by omega) ha (mem_lcs_zero x)
    have hcom : b * tc a x = tc a x * b := central_L3 h5 h1 b
    rw [tc_mul_left a b x]
    calc
      b⁻¹ * tc a x * b * tc b x = b⁻¹ * (tc a x * b) * tc b x := by group
      _ = b⁻¹ * (b * tc a x) * tc b x := by rw [hcom]
      _ = tc a x * tc b x := by group
  have h := hmul hu (inv_mem hu)
  rw [mul_inv_cancel, show tc (1 : G) x = 1 by simp [tc]] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Conjugation as a commutator. -/
theorem conj_tc_vw (u y : G) : y⁻¹ * u * y = u * tc u y := by
  simp only [tc]
  group

/-- Right multiplicativity of `a ↦ [a, ·]` on `γ₂`, where its values are central. -/
theorem tc_mul_right_vw (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
    {a x y : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    tc a (x * y) = tc a x * tc a y := by
  have hx3 : tc a x ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    tc_mem (i := 1) (j := 1) (by omega) ha hx
  have hy3 : tc a y ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    tc_mem (i := 1) (j := 1) (by omega) ha hy
  rw [tc_mul_right]
  calc
    tc a y * (y⁻¹ * tc a x * y) = tc a y * tc a x := by
      rw [mul_assoc, ← central_L3 h5 hx3 y]
      group
    _ = tc a x * tc a y := central_L3 h5 hx3 (tc a y)

/-- The induced map to an additive target is right additive on `γ₂`. -/
theorem map_tc_right_add_vw (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
    {A : G → N}
    (hA : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries 2, ∀ b ∈ (⊤ : Subgroup G).lowerCentralSeries 2,
      A (a * b) = A a + A b)
    {a x y : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    A (tc a (x * y)) = A (tc a x) + A (tc a y) := by
  rw [tc_mul_right_vw h5 ha hx hy]
  have hx3 : tc a x ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    tc_mem (i := 1) (j := 1) (by omega) ha hx
  have hy3 : tc a y ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    tc_mem (i := 1) (j := 1) (by omega) ha hy
  exact hA _ (lcs_mem_of_le (by norm_num) hx3) _ (lcs_mem_of_le (by norm_num) hy3)

/-- Right additivity on ordered products in `γ₂`. -/
theorem map_tc_oprod_right_vw (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
    {A : G → N}
    (hA : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries 2, ∀ b ∈ (⊤ : Subgroup G).lowerCentralSeries 2,
      A (a * b) = A a + A b)
    {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) {n : ℕ}
    {x : Fin n → G} (hx : ∀ i, x i ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (b : Fin n → ℤ) :
    A (tc a (oprod x b)) = ∑ i, b i • A (tc a (x i)) := by
  exact addMapG_oprod (A := fun b => A (tc a b))
    (fun u hu v hv => map_tc_right_add_vw h5 hA ha hu hv) hx b

/-- Left additivity on ordered products in `γ₂`. -/
theorem map_tc_oprod_left_vw (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
    {A : G → N}
    (hA : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries 2, ∀ b ∈ (⊤ : Subgroup G).lowerCentralSeries 2,
      A (a * b) = A a + A b)
    {n : ℕ} {x : Fin n → G} (hx : ∀ i, x i ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (y : G) (b : Fin n → ℤ) :
    A (tc (oprod x b) y) = ∑ i, b i • A (tc (x i) y) := by
  apply addMapG_oprod (A := fun a => A (tc a y)) ?_ hx b
  intro a ha c hc
  rw [tc_mul_left_L1 h5 ha hc]
  exact hA _ (tc_mem (by omega) ha (mem_lcs_zero y)) _
    (tc_mem (by omega) hc (mem_lcs_zero y))

/-- Expansion of `Yᵢ` along the second-layer basis, after applying `A [·, y]`. -/
theorem map_Y_expand_vw (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
    {T : Data G} (hv : T.Valid) {A : G → N}
    (hA : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries 2, ∀ b ∈ (⊤ : Subgroup G).lowerCentralSeries 2,
      A (a * b) = A a + A b)
    (i : Fin T.s) {y : G} (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries 1) :
    A (tc (T.x₁ i ^ T.d i) y) = ∑ k, T.b i k • A (tc (T.x₂ k) y) := by
  have hm := hv.hb i
  have hb1 : oprod T.x₂ (T.b i) ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
    oprod_mem hv.basis₂.mem _
  have hc2 : oprod T.x₃ (T.c i) ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
    oprod_mem hv.basis₃.mem _
  have hc1 : oprod T.x₃ (T.c i) ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
    lcs_mem_of_le (by norm_num) hc2
  have hm1 : (oprod T.x₂ (T.b i) * oprod T.x₃ (T.c i))⁻¹ *
      (T.x₁ i ^ T.d i) ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
    lcs_mem_of_le (by norm_num) hm
  rw [← mul_inv_cancel_left (oprod T.x₂ (T.b i) * oprod T.x₃ (T.c i)) (T.x₁ i ^ T.d i),
    tc_mul_left_L1 h5 (mul_mem hb1 hc1) hm1, tc_L3 h5 hm y, mul_one,
    tc_mul_left_L1 h5 hb1 hc1, tc_L2_L1 h5 hc2 hy, mul_one]
  exact map_tc_oprod_left_vw h5 hA hv.basis₂.mem y (T.b i)

/-- **K3**, exact: `[a,xⁿ] = `[a,x]ⁿ [a,x,x]^{C(n,2)}` for `a ∈ γ₂`. -/
theorem tc_pow_right_K3 {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥) (x : G) (n : ℕ) :
    tc a (x ^ n) = tc a x ^ n * tc (tc a x) x ^ n.choose 2 := by
  have hc1 : tc a x ∈ (⊤ : Subgroup G).lowerCentralSeries 2 :=
    tc_mem (by omega) ha (mem_lcs_zero x)
  have ht3 : tc (tc a x) x ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    tc_mem (by omega) hc1 (mem_lcs_zero x)
  have ht : ∀ z : G, Commute z (tc (tc a x) x) := fun z => central_L3 h5 ht3 z
  induction n with
  | zero => simp [tc]
  | succ n ih =>
    have he : tc a (x ^ (n + 1)) = tc a x * (x⁻¹ * tc a (x ^ n) * x) := by
      rw [pow_succ, tc_mul_right]
    have hpow : ∀ k : ℕ, x⁻¹ * tc a x ^ k * x = (tc a x * tc (tc a x) x) ^ k := by
      intro k
      calc
        x⁻¹ * tc a x ^ k * x = (x⁻¹ * tc a x * x) ^ k := by
          simpa using (conj_pow (a := x⁻¹) (b := tc a x) (i := k)).symm
        _ = (tc a x * tc (tc a x) x) ^ k := by rw [conj_tc_vw]
    have hcpow : ∀ k : ℕ, x⁻¹ * tc (tc a x) x ^ k * x = tc (tc a x) x ^ k := by
      intro k
      rw [mul_assoc, ← central_L3 h5 (pow_mem ht3 k) x]
      group
    have hC : (n + 1).choose 2 = n + n.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [he, ih]
    calc
      tc a x * (x⁻¹ * (tc a x ^ n * tc (tc a x) x ^ n.choose 2) * x) =
          tc a x * ((x⁻¹ * tc a x ^ n * x) *
            (x⁻¹ * tc (tc a x) x ^ n.choose 2 * x)) := by group
      _ = tc a x * ((tc a x * tc (tc a x) x) ^ n * tc (tc a x) x ^ n.choose 2) := by
        rw [hpow, hcpow]
      _ = tc a x ^ (n + 1) * tc (tc a x) x ^ (n + 1).choose 2 := by
        rw [hC, pow_add, (ht (tc a x)).mul_pow, pow_succ']
        group
