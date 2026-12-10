module

public import GroupDimension.TaharaProof.DFour
public import GroupDimension.Gruenberg
public import GroupDimension.D5Tag

@[expose] public section

/-!
# Passi's theorem `D₄(G)² ⊆ γ₄(G)` [Pas68]

`passiDFourSquare : PassiDFourSquare` proves the statement that `Statements.lean` records, and
which was an explicit hypothesis of Proposition 2.1, Remark 2.3 and Lemma 6.2.

**Finite groups of class `≤ 3` with Tahara's data.** By `exists_gen_of_D_four` (`DFour.lean`) an
element `g ∈ D₄` is `gen τ` for a family `τ` satisfying Tahara's conditions (A₂), (A₃), (B). With
`γ₄ = 1` the `v`- and `w`-parts of `gen τ` are trivial, so `g = ∏_{i<j} κ_{ij}^{u_{ij} q_{ij}}`,
`κ_{ij} = [x_i^{d(i)}, x_j]`, `q_{ij} = d(j)/d(i)` (`gen_eq_genA`). In the abelian group `γ₃`
(written additively through `cl`):
* `[x^n, y] = [x, y]^n [[x, y], x]^{C(n,2)}` gives `q_{ij} κ_{ij} + κ_{ji} = q_{ij} C(d(i),2) t_i -
  C(d(j),2) t_j` with `t_i, t_j` killed by `d(i)`; by (A₂), (A₃), `u_{ij} q_{ij} κ_{ij} =
  -u_{ij} κ_{ji}` (`swap`);
* `κ_{hi} = ∑_k b_{hk} [x_{2k}, x_i]`, and `[x_{2k}, x_i]` is killed by `d(i)` and by `e(k)`; so
  (B), multiplied by `[x_{2k}, x_i]` and summed, says `∑_{i<j} u_{ij} κ_{ji} =
  ∑_{i<j} u_{ij} q_{ij} κ_{ij}`.
Together, `g = -g` in `γ₃`, so `g² = 1` (`genA_sq`, `sq_eq_one_of_pGroup`).

**Tahara's data exist** for every finite `p`-group (`exists_valid_data`): uniqueness bases of the
layers with `p`-power orders, sorted so that they form divisibility chains
(`exists_isLayerBasis`), and normal forms with reduced exponents (`IsLayerBasis.exists_nf`).

**All groups.** A finite nilpotent group reduces to its Sylow subgroups (`exists_sylow_proj`,
`sq_eq_one_of_finite`); a group of class `≤ 3` to a finitely generated subgroup and then to a
finite quotient by `Gruenberg.residuallyFinite` (`sq_eq_one_of_class_three`); an arbitrary group
to `G/γ₄(G)` (`passiDFourSquare`).
-/

namespace GroupDimension

namespace Passi

open Subgroup Tahara ExpThree TaharaProof

variable {G : Type*} [Group G]

/-! ## Commutator calculus in class `≤ 3` -/

section ClassThree

variable (h3 : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥)
include h3

theorem central_lcs_two {z : G} (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 2) (g : G) :
    g * z = z * g := by
  have h : tc z g ∈ (⊤ : Subgroup G).lowerCentralSeries 3 :=
    tc_mem (i := 2) (j := 0) (by norm_num) hz (mem_lcs_zero g)
  rw [h3, mem_bot] at h
  calc g * z = z * g * (z⁻¹ * g⁻¹ * z * g)⁻¹ := by group
    _ = z * g := by rw [show z⁻¹ * g⁻¹ * z * g = tc z g from rfl, h, inv_one, mul_one]

theorem tc_eq_one_of_lcs_two {z : G} (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 2) (x : G) :
    tc z x = 1 :=
  tc_of_central (central_lcs_two h3 hz) x

theorem tc_eq_one_of_lcs_one {a b : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries 1) : tc a b = 1 := by
  have h := tc_mem (i := 1) (j := 1) (n := 3) (by norm_num) ha hb
  rwa [h3, mem_bot] at h

omit h3 in
theorem tc_mul_left' (a b x : G) : tc (a * b) x = b⁻¹ * tc a x * b * tc b x := by
  simp only [tc]; group

theorem tc_mul_left2 {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (b x : G) :
    tc (a * b) x = tc a x * tc b x := by
  have hc := central_lcs_two h3 (tc_mem (i := 1) (j := 0) (by norm_num) ha (mem_lcs_zero x))
  rw [tc_mul_left', mul_assoc b⁻¹, ← hc b, inv_mul_cancel_left]

theorem tc_mul_right2 {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x y : G) :
    tc a (x * y) = tc a x * tc a y := by
  have hc := central_lcs_two h3 (tc_mem (i := 1) (j := 0) (by norm_num) ha (mem_lcs_zero x))
  rw [tc_mul_right, mul_assoc y⁻¹, ← hc y, inv_mul_cancel_left, ← hc]

/-- `a ↦ [a, x]` on `γ₂`. -/
def tcHom (x : G) : ↥((⊤ : Subgroup G).lowerCentralSeries 1) →* G where
  toFun a := tc a x
  map_one' := by simp [tc]
  map_mul' a b := tc_mul_left2 h3 a.2 b x

theorem tc_zpow_left {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x : G) (n : ℤ) :
    tc (a ^ n) x = tc a x ^ n :=
  map_zpow (tcHom h3 x) ⟨a, ha⟩ n

theorem tc_pow_left {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x : G) (n : ℕ) :
    tc (a ^ n) x = tc a x ^ n :=
  map_pow (tcHom h3 x) ⟨a, ha⟩ n

theorem tc_inv_left {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x : G) :
    tc a⁻¹ x = (tc a x)⁻¹ := by
  simpa using tc_zpow_left h3 ha x (-1)

theorem tc_pow_right {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x : G) (n : ℕ) :
    tc a (x ^ n) = tc a x ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    simp [tc]
  | succ k ih =>
    calc
      tc a (x ^ (k + 1)) = tc a (x ^ k * x) := by simp [pow_succ]
      _ = tc a (x ^ k) * tc a x := by rw [tc_mul_right2 h3 ha]
      _ = (tc a x) ^ k * tc a x := by rw [ih]
      _ = (tc a x) ^ (k + 1) := by simp [pow_succ]
