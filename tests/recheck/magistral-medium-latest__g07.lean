module

public import GroupDimension.Jennings.Lazard
public import GroupDimension.ClassFour

@[expose] public section

/-!
# `S₅ ≤ Q⁸ γ₂⁴ γ₃²` for groups of class `≤ 3` (`p = 2`)

For a group `G` with `γ₄(G) = 1` the Lazard series for `p = 2` satisfies
`S₂ ≤ F₂ = γ₂ G²`, `S₃ ≤ F₃ = G⁴ γ₂² γ₃`, `S₄ ≤ F₄ = G⁴ γ₂² γ₃²` and
`S₅ ≤ F₅ = G⁸ γ₂⁴ γ₃²` (`lazard_five_le`), and `F₅` is the Jennings product
`∏_{i 2^j ≥ 5} γ_i^{2^j}` of `Candidate.lean` (`F₅_le_jennings`). Here `F_k` is the Jennings product
`∏_{i 2^j ≥ k} γ_i^{2^j}` in class `≤ 3`.

The proof checks the generators of each piece. Everything rests on `γ₃` being central:
`[g^n, h] = [g, h]^n [g, [g, h]]^{n(n-1)/2}` (`commutator_pow_left`), and `[c^n, g] = [c, g]^n` for
`c ∈ γ₂`. Products and squares are handled modulo a normal subgroup `N`: `Cent N B` is the subgroup
of the `a` with `[a, B] ≤ N`, and `Sq N A m` the subgroup of the `a ∈ A` with `a^m ∈ N` (when
`[A, A] ≤ N`).
-/

namespace GroupDimension

namespace ClassThree

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ## Commutators modulo a normal subgroup -/

section Modulo

variable (N : Subgroup G) [N.Normal]

theorem mem_iff_mk'_eq_one (x : G) : x ∈ N ↔ QuotientGroup.mk' N x = 1 :=
  (QuotientGroup.eq_one_iff x).symm

theorem commutator_mem_iff (a b : G) :
    ⁅a, b⁆ ∈ N ↔ QuotientGroup.mk' N a * QuotientGroup.mk' N b =
      QuotientGroup.mk' N b * QuotientGroup.mk' N a := by
  rw [mem_iff_mk'_eq_one, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]

/-- The `a` with `[a, b] ∈ N` for all `b ∈ B`. -/
def Cent (B : Subgroup G) : Subgroup G :=
  (Subgroup.centralizer ((B.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N))).comap
    (QuotientGroup.mk' N)

theorem mem_Cent {B : Subgroup G} {a : G} : a ∈ Cent N B ↔ ∀ b ∈ B, ⁅a, b⁆ ∈ N := by
  simp only [Cent, mem_comap, mem_centralizer_iff, SetLike.mem_coe, mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, commutator_mem_iff]
  exact forall₂_congr fun b _ => eq_comm

theorem commutator_le_iff {A B : Subgroup G} : ⁅A, B⁆ ≤ N ↔ A ≤ Cent N B := by
  rw [commutator_le]
  exact ⟨fun h a ha => (mem_Cent N).mpr fun b hb => h a ha b hb,
    fun h a ha b hb => (mem_Cent N).mp (h ha) b hb⟩

/-- The `b` with `[b, x] ∈ N`. -/
def Cx (x : G) : Subgroup G :=
  (Subgroup.centralizer ({QuotientGroup.mk' N x} : Set (G ⧸ N))).comap (QuotientGroup.mk' N)

theorem mem_Cx {x b : G} : b ∈ Cx N x ↔ ⁅b, x⁆ ∈ N := by
  simp only [Cx, mem_comap, mem_centralizer_iff, Set.mem_singleton_iff, forall_eq,
    commutator_mem_iff]
  exact eq_comm

theorem mem_Cent_iff_le {B : Subgroup G} {x : G} : x ∈ Cent N B ↔ B ≤ Cx N x := by
  rw [mem_Cent]
  refine ⟨fun h b hb => (mem_Cx N).mpr ?_, fun h b hb => ?_⟩
  · rw [← commutatorElement_inv]; exact inv_mem (h b hb)
  · have := (mem_Cx N).mp (h hb)
    rw [← commutatorElement_inv] at this
    simpa using inv_mem this

/-- The `a ∈ A` with `a^m ∈ N`, a subgroup when `[A, A] ≤ N`. -/
def Sq (A : Subgroup G) (hA : ⁅A, A⁆ ≤ N) (m : ℕ) : Subgroup G where
  carrier := {a | a ∈ A ∧ a ^ m ∈ N}
  one_mem' := ⟨one_mem _, by simp [one_mem]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have hc : Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) :=
      (commutator_mem_iff N a b).mp (hA (commutator_mem_commutator ha hb))
    rw [mem_iff_mk'_eq_one] at ha' hb' ⊢
    rw [map_pow, map_mul, hc.mul_pow, ← map_pow, ← map_pow, ha', hb', one_mul]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨inv_mem ha, by rw [inv_pow]; exact inv_mem ha'⟩

theorem powSubgroup_le_of {A : Subgroup G} (hA : ⁅A, A⁆ ≤ N) {m : ℕ} (h : A ≤ Sq N A hA m) :
    powSubgroup A m ≤ N :=
  (closure_le N).mpr fun _ ⟨_, ha, hg⟩ => hg ▸ (h ha).2

end Modulo

/-! ## Commutator identities -/

theorem commutator_central_left {z : G} (hz : z ∈ center G) (g : G) : ⁅z, g⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hz g).symm

theorem commutator_central_right {z : G} (hz : z ∈ center G) (g : G) : ⁅g, z⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp hz g)

/-- `[g^n, h] = [g, h]^n [g, [g, h]]^{n(n-1)/2}` when `[g, [g, h]]` is central. -/
theorem commutator_pow_left {g h : G} (hd : ⁅g, ⁅g, h⁆⁆ ∈ center G) :
    ∀ n : ℕ, ⁅g ^ n, h⁆ = ⁅g, h⁆ ^ n * ⁅g, ⁅g, h⁆⁆ ^ n.choose 2
  | 0 => by simp
  | n + 1 => by
    set c := ⁅g, h⁆ with hc
    set d := ⁅g, c⁆ with hdd
    have hcent : ∀ x : G, Commute d x := fun x => (mem_center_iff.mp hd x).symm
    have h1 : ⁅g ^ (n + 1), h⁆ = g * ⁅g ^ n, h⁆ * g⁻¹ * c := by
      rw [pow_succ', hc]; simp only [commutatorElement_def]; group
    have hdc : g * c * g⁻¹ = d * c := by rw [hdd, commutatorElement_def]; group
    have h2 : g * c ^ n * g⁻¹ = d ^ n * c ^ n := by
      rw [← conj_pow, hdc, (hcent c).mul_pow]
    have h3 : ∀ k : ℕ, g * d ^ k * g⁻¹ = d ^ k := fun k => by
      rw [← ((hcent g).pow_left k).eq]; group
    rw [h1, commutator_pow_left hd n, Nat.choose_succ_succ, Nat.choose_one_right]
    calc g * (c ^ n * d ^ n.choose 2) * g⁻¹ * c
        = (g * c ^ n * g⁻¹) * (g * d ^ n.choose 2 * g⁻¹) * c := by group
      _ = d ^ n * c ^ n * d ^ n.choose 2 * c := by rw [h2, h3]
      _ = c ^ n * (d ^ n * d ^ n.choose 2) * c := by
          rw [((hcent (c ^ n)).pow_left n).eq]; simp only [mul_assoc]
      _ = c ^ n * (c * (d ^ n * d ^ n.choose 2)) := by
          rw [mul_assoc, (((hcent c).pow_left n).mul_left ((hcent c).pow_left _)).eq]
      _ = c ^ (n + 1) * d ^ (n + n.choose 2) := by rw [pow_succ c n, pow_add d n]; simp only [mul_assoc]

/-- `[g, x⁻¹] = [g, x]⁻¹` when `[g, x]` is central. -/
theorem commutator_inv_right {g x : G} (h : ⁅g, x⁆ ∈ center G) : ⁅g, x⁻¹⁆ = ⁅g, x⁆⁻¹ := by
  have : ⁅g, x⁻¹⁆ = x⁻¹ * ⁅g, x⁆⁻¹ * x := by simp only [commutatorElement_def]; group
  rw [this, mem_center_iff.mp (inv_mem h) x⁻¹]
  group

/-- `[g, x e] = [g, x]` when `e` is central. -/
theorem commutator_mul_central {g x e : G} (he : e ∈ center G) : ⁅g, x * e⁆ = ⁅g, x⁆ := by
  simp only [commutatorElement_def]
  have hcomm : ∀ a : G, Commute e a := fun a => (mem_center_iff.mp he a).symm
  calc
    g * (x * e) * g⁻¹ * (x * e)⁻¹
        = g * x * e * g⁻¹ * (e⁻¹ * x⁻¹) := by group
    _ = g * x * (e * g⁻¹ * e⁻¹) * x⁻¹ := by group
    _ = g * x * (g⁻¹ * e * e⁻¹) * x⁻¹ := by rw [(hcomm g⁻¹).eq]
    _ = g * x * g⁻¹ * x⁻¹ := by group
