module

public import GroupDimension.Tahara
public import GroupDimension.ClassFour
public import GroupDimension.D5Tag

@[expose] public section

/-!
# `D₅ = γ₅` when `G/γ₂(G)` has exponent `3` (Theorem 6.6), given Tahara's Theorem 6.1

**Theorem 6.6** of the paper: if `G/γ₂(G)` is finite of exponent `3`, then `D₅(G) = γ₅(G)`
(`D_five_eq_gamma_five`). The proof takes Tahara's Theorem 6.1 (`TaharaFiveOne`,
`Tahara.lean`) as an explicit hypothesis, discharged in `TaharaTheorem.lean`
(`D_five_eq_gamma_five_of_exp_three`), and follows the wiki page 690 (MATH-127) and the paper:

* reduction to a finite group `Q = G/γ₅(G)` of class `≤ 4` (`finite_quotient_lcs`,
  `D_five_eq_bot_of_class_four`);
* the identities of Lemma 2 there in Tahara's convention `[y, x] = y⁻¹x⁻¹yx`:
  `[Y, x³] = [Y, x]³`, `[a³, x] = [a, x]³` and `[x³, a] = 1` when `a³ ∈ γ₄`
  (`tc_pow_three_right`, `tc_pow_three_left`, `tc_cube_eq_one`);
* a uniqueness basis adapted to the cube map `Q/γ₂ → γ₂/γ₃`, built from bases of
  `𝔽₃`-spaces adapted to a linear map (`exists_adapted_bases`, `cubeMap`,
  `isLayerBasis_of_basis`);
* the computation: for this basis every generator of Tahara's theorem is trivial
  (`Setup.gen_eq_one`, steps 1–6 of the paper). Elements of `γ₃` and `γ₄` are compared through
  `𝔽₃`-valued maps additive on a layer (`exists_F_mod`, `mem_of_forall_F`), so the
  bookkeeping becomes arithmetic in `ZMod 3`.

Indexing: Mathlib's `(⊤ : Subgroup G).lowerCentralSeries k` is `γ_{k+1}(G)`; Tahara's `H_i` is `γ_i`.
-/

namespace GroupDimension

namespace ExpThree

open Subgroup Tahara ClassFour
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ## Tahara's commutator -/

theorem tc_eq (y x : G) : tc y x = ⁅y⁻¹, x⁻¹⁆ := by
  simp only [tc, commutatorElement_def, inv_inv]

theorem tc_mem {i j n : ℕ} (h : i + j + 1 = n) {y x : G} (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries j) : tc y x ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  rw [tc_eq]; exact commutator_mem_lcs h (inv_mem hy) (inv_mem hx)

theorem tc_inv (y x : G) : (tc y x)⁻¹ = tc x y := by simp only [tc]; group

theorem tc_of_central {z : G} (hz : ∀ g : G, g * z = z * g) (x : G) : tc z x = 1 := by
  calc z⁻¹ * x⁻¹ * z * x = z⁻¹ * (x⁻¹ * z) * x := by group
    _ = z⁻¹ * (z * x⁻¹) * x := by rw [hz x⁻¹]
    _ = 1 := by group

theorem tc_central {z : G} (hz : ∀ g : G, g * z = z * g) (x : G) : tc x z = 1 := by
  rw [← tc_inv, tc_of_central hz, inv_one]

/-- `tc y (a b) = tc y b · b⁻¹ (tc y a) b`. -/
theorem tc_mul_right (y a b : G) : tc y (a * b) = tc y b * (b⁻¹ * tc y a * b) := by
  simp only [tc]; group

/-! ## Ordered products -/

theorem oprod_mem {n : ℕ} {H : Subgroup G} {x : Fin n → G} (hx : ∀ i, x i ∈ H) (a : Fin n → ℤ) :
    oprod x a ∈ H := by
  unfold oprod
  refine list_prod_mem ?_
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact zpow_mem (hx i) _

/-! ## Maps additive on a subgroup -/

section AddMap

variable {p : ℕ} {S : Subgroup G} {A : G → ZMod p}

theorem addMap_list (hA : ∀ a ∈ S, ∀ b ∈ S, A (a * b) = A a + A b) (l : List G)
    (hl : ∀ y ∈ l, y ∈ S) : A l.prod = (l.map A).sum := by
  induction l with
  | nil => simp [addMap_one hA]
  | cons y l ih =>
    rw [List.prod_cons, hA _ (hl y List.mem_cons_self) _
      (list_prod_mem fun z hz => hl z (List.mem_cons_of_mem _ hz)),
      ih fun z hz => hl z (List.mem_cons_of_mem _ hz), List.map_cons, List.sum_cons]

theorem addMap_ofFn (hA : ∀ a ∈ S, ∀ b ∈ S, A (a * b) = A a + A b) {n : ℕ} (f : Fin n → G)
    (hf : ∀ i, f i ∈ S) : A (List.ofFn f).prod = ∑ i, A (f i) := by
  rw [addMap_list hA _ (fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; exact hf i),
    List.map_ofFn, List.sum_ofFn]
  rfl

theorem addMap_oprod (hA : ∀ a ∈ S, ∀ b ∈ S, A (a * b) = A a + A b) {n : ℕ} {x : Fin n → G}
    (hx : ∀ i, x i ∈ S) (a : Fin n → ℤ) : A (oprod x a) = ∑ i, (a i : ZMod p) * A (x i) := by
  unfold oprod
  rw [addMap_ofFn hA _ fun i => zpow_mem (hx i) _]
  exact Finset.sum_congr rfl fun i _ => addMap_zpow hA (hx i) _

/-- A map additive on `S` and zero on `N ≤ S` takes the same value on `a` and `a n`. -/
theorem addMap_mul_mem {N : Subgroup G} (hNS : N ≤ S)
    (hA : ∀ a ∈ S, ∀ b ∈ S, A (a * b) = A a + A b) (hN : ∀ a ∈ N, A a = 0) {a n : G}
    (ha : a ∈ S) (hn : n ∈ N) : A (a * n) = A a := by
  rw [hA _ ha _ (hNS hn), hN _ hn, add_zero]

end AddMap

/-- On an elementary abelian section `K/N`, an element of `K \ N` is detected by an additive
`𝔽_p`-valued map on `K` vanishing on `N`. -/
theorem exists_F_mod {p : ℕ} [Fact p.Prime] (K N : Subgroup G) [N.Normal] (hNK : N ≤ K)
    (hcomm : ∀ a ∈ K, ∀ b ∈ K, ⁅a, b⁆ ∈ N) (hexp : ∀ a ∈ K, a ^ p ∈ N) {w : G} (hw : w ∈ K)
    (hwN : w ∉ N) :
    ∃ F : G → ZMod p, (∀ a ∈ K, ∀ b ∈ K, F (a * b) = F a + F b) ∧ (∀ a ∈ N, F a = 0) ∧
      F w ≠ 0 := by
  classical
  let M : Subgroup K := N.subgroupOf K
  have hc : ∀ x y : K ⧸ M, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    rw [Subgroup.mem_subgroupOf]
    have h1 := hcomm _ (inv_mem b.2) _ (inv_mem a.2)
    have h2 : (((a * b)⁻¹ * (b * a) : K) : G) = ⁅(b : G)⁻¹, (a : G)⁻¹⁆ := by
      simp only [commutatorElement_def, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [h2]; exact h1
  letI : CommGroup (K ⧸ M) := { (inferInstance : Group (K ⧸ M)) with mul_comm := hc }
  have hp' : ∀ y : K ⧸ M, y ^ p = 1 := by
    intro y
    induction y using QuotientGroup.induction_on with | H a =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    simpa using hexp _ a.2
  have hp : ∀ x : Additive (K ⧸ M), p • x = 0 := fun x => by
    show p • Additive.ofMul (Additive.toMul x) = 0
    rw [← ofMul_pow, hp', ofMul_one]
  have hne : Additive.ofMul ((⟨w, hw⟩ : K) : K ⧸ M) ≠ 0 := by
    intro h
    apply hwN
    have h' : ((⟨w, hw⟩ : K) : K ⧸ M) = 1 := congrArg Additive.toMul h
    rw [QuotientGroup.eq_one_iff] at h'
    exact h'
  obtain ⟨f, hf⟩ := exists_addHom_ne_zero hp hne
  refine ⟨fun g => if hg : g ∈ K then f (Additive.ofMul ((⟨g, hg⟩ : K) : K ⧸ M)) else 0,
    ?_, ?_, ?_⟩
  · intro a ha b hb
    simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    rw [← map_add]
    rfl
  · intro a ha
    simp only [dif_pos (hNK ha)]
    have : ((⟨a, hNK ha⟩ : K) : K ⧸ M) = 1 := by
      rw [QuotientGroup.eq_one_iff]; exact ha
    rw [this]
    exact map_zero f
  · simpa [dif_pos hw] using hf

theorem mem_of_forall_F {p : ℕ} [Fact p.Prime] (K N : Subgroup G) [N.Normal] (hNK : N ≤ K)
    (hcomm : ∀ a ∈ K, ∀ b ∈ K, ⁅a, b⁆ ∈ N) (hexp : ∀ a ∈ K, a ^ p ∈ N) {w : G} (hw : w ∈ K)
    (hF : ∀ F : G → ZMod p, (∀ a ∈ K, ∀ b ∈ K, F (a * b) = F a + F b) → (∀ a ∈ N, F a = 0) →
      F w = 0) : w ∈ N := by
  by_contra hwN
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_F_mod K N hNK hcomm hexp hw hwN
  exact hF3 (hF F hF1 hF2)

/-! ## Powers modulo a normal subgroup -/

theorem mk_commute {N : Subgroup G} [N.Normal] {a b : G} (h : ⁅a, b⁆ ∈ N) :
    Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := by
  have h1 : QuotientGroup.mk' N ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
  exact h1

/-- If `⁅a, b⁆ ∈ N`, then `(ab)^n ≡ aⁿbⁿ` modulo `N`. -/
theorem pow_mul_mod {N : Subgroup G} [N.Normal] {a b : G} (h : ⁅a, b⁆ ∈ N) (n : ℕ) :
    (a ^ n * b ^ n)⁻¹ * (a * b) ^ n ∈ N := by
  rw [← QuotientGroup.eq]
  have := (mk_commute h).mul_pow n
  simpa [QuotientGroup.mk'_apply] using this.symm

/-- `⁅cⁿ, g⁆ ≡ ⁅c, g⁆ⁿ` modulo `γ_{k+2}`, for `c ∈ γ_{k+1}` (Mathlib index `k`). -/
theorem comm_pow_left_mod {k : ℕ} {c : G} (hc : c ∈ (⊤ : Subgroup G).lowerCentralSeries k) (g : G) (n : ℕ) :
    (⁅c, g⁆ ^ n)⁻¹ * ⁅c ^ n, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  rw [← QuotientGroup.eq]
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
  have hz : ∀ y : G, Commute (π y) (π ⁅c, g⁆) := fun y =>
    mk_commute (commutator_mem_lcs (i := 0) (j := k + 1) (by omega) (mem_lcs_zero y)
      (commutator_mem_lcs (i := k) (j := 0) (by omega) hc (mem_lcs_zero g)))
  show π (⁅c, g⁆ ^ n) = π ⁅c ^ n, g⁆
  induction n with
  | zero => simp
  | succ n ih =>
    rw [map_pow] at ih ⊢
    rw [pow_succ' c n, comm_mul_left, map_mul, map_mul, map_mul, map_inv, ← ih,
      ((hz c).pow_right n).eq, mul_inv_cancel_right, pow_succ]

/-- If `γ_{k+1}/γ_{k+2}` has exponent dividing `n`, so has `γ_{k+2}/γ_{k+3}` (Mathlib index). -/
theorem pow_succ_mem {k n : ℕ}
    (hk : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries k, a ^ n ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1), a ^ n ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
  let S : Subgroup G :=
    { carrier := {a | a ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) ∧ a ^ n ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2)}
      one_mem' := ⟨one_mem _, by rw [one_pow]; exact one_mem _⟩
      mul_mem' := by
        rintro a b ⟨ha, ha3⟩ ⟨hb, hb3⟩
        refine ⟨mul_mem ha hb, ?_⟩
        have h := pow_mul_mod (N := (⊤ : Subgroup G).lowerCentralSeries (k + 2))
          (commutator_mem_lcs (i := k + 1) (j := 0) (by omega) ha (mem_lcs_zero b)) n
        have := mul_mem (mul_mem ha3 hb3) h
        rwa [mul_inv_cancel_left] at this
      inv_mem' := by
        rintro a ⟨ha, ha3⟩
        exact ⟨inv_mem ha, by rw [inv_pow]; exact inv_mem ha3⟩ }
  have hle : (⊤ : Subgroup G).lowerCentralSeries (k + 1) ≤ S := by
    show ⁅(⊤ : Subgroup G).lowerCentralSeries k, ⊤⁆ ≤ S
    rw [commutator_le]
    intro c hc g _
    refine ⟨commutator_mem_lcs (by omega) hc (mem_lcs_zero g), ?_⟩
    have h := comm_pow_left_mod hc g n
    have h3 : ⁅c ^ n, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) :=
      commutator_mem_lcs (by omega) (hk c hc) (mem_lcs_zero g)
    have := mul_mem h3 (inv_mem h)
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  exact fun a ha => (hle ha).2

theorem cube_succ {k : ℕ}
    (hk : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries k, a ^ 3 ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) :
    ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1), a ^ 3 ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) :=
  pow_succ_mem hk

/-! ## Groups of class `≤ 4` whose layers have exponent `3` -/

section Cubes

variable (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥)
  (h2 : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries 1, a ^ 3 ∈ (⊤ : Subgroup G).lowerCentralSeries 2)

include h2 in
theorem cube_L2 : ∀ c ∈ (⊤ : Subgroup G).lowerCentralSeries 2, c ^ 3 ∈ (⊤ : Subgroup G).lowerCentralSeries 3 := cube_succ h2

include h5 h2 in
theorem cube_L3 : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries 3, z ^ 3 = 1 := fun z hz => by
  have := cube_succ (cube_L2 h2) z hz
  rwa [h5, mem_bot] at this

include h5 in
theorem central_L3 {z : G} (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 3) (g : G) : g * z = z * g :=
  central3 h5 hz g

include h5 h2 in
/-- `[Y, x³] = [Y, x]³` for `Y ∈ γ₂` (Tahara's commutator). -/
theorem tc_pow_three_right {Y : G} (hY : Y ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (x : G) :
    tc Y (x ^ 3) = tc Y x ^ 3 := by
  obtain ⟨c, hc⟩ : ∃ c, c = tc Y x := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = tc c x := ⟨_, rfl⟩
  have hc2 : c ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := hc ▸ tc_mem (by omega) hY (mem_lcs_zero x)
  have he3 : e ∈ (⊤ : Subgroup G).lowerCentralSeries 3 := he ▸ tc_mem (by omega) hc2 (mem_lcs_zero x)
  have hez : ∀ g : G, g * e = e * g := fun g => central_L3 h5 he3 g
  have hY' : x⁻¹ * Y * x = Y * c := by rw [hc, tc]; group
  have hc' : x⁻¹ * c * x = c * e := by rw [he, tc]; group
  have he' : x⁻¹ * e * x = e := by rw [hez x⁻¹]; group
  have hmul : ∀ p q : G, x⁻¹ * (p * q) * x = (x⁻¹ * p * x) * (x⁻¹ * q * x) := fun p q => by group
  have key : (x ^ 3)⁻¹ * Y * x ^ 3 = x⁻¹ * (x⁻¹ * (x⁻¹ * Y * x) * x) * x := by
    simp only [pow_three]; group
  rw [← hc]
  calc tc Y (x ^ 3) = Y⁻¹ * ((x ^ 3)⁻¹ * Y * x ^ 3) := by simp only [tc]; group
    _ = Y⁻¹ * (Y * c * (c * e) * (c * e * e)) := by
      rw [key, hY', hmul Y c, hY', hc', hmul (Y * c) (c * e), hmul Y c, hY', hc', hmul c e, hc',
        he']
    _ = c * c * (e * c) * (e * e) := by group
    _ = c * c * (c * e) * (e * e) := by rw [← hez c]
    _ = c ^ 3 * e ^ 3 := by simp only [pow_three, mul_assoc]
    _ = c ^ 3 := by rw [cube_L3 h5 h2 e he3, mul_one]
