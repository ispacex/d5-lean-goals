module

public import GroupDimension.PCover
public import GroupDimension.D5Tag

@[expose] public section

/-!
# Theorem 6.17, necessity: a nonterminal group of type `(d, 2, 1)` satisfies (N1)–(N4)

Let `p` be an odd prime and `P` a group of type `(d, 2, 1)` with `P/γ₂(P)` elementary abelian:
`γ₄(P) = 1`, `|γ₂(P)/γ₃(P)| = p²`, `|γ₃(P)| = p` and `x^p ∈ γ₂(P)` for all `x`. By Lemma C.1 of
the paper, `P` is nonterminal if and only if there is a group `Q` with a central subgroup `⟨z⟩` of
order `p`, `Q/⟨z⟩ ≅ P` and `γ₄(Q) ≠ 1`. This existence is what "nonterminal" means here: we take
`π : Q →* P` onto with `ker π = ⟨z⟩`, `z` central of order `p`, and `γ₄(Q) ≠ 1`. (That it is
equivalent to a nontrivial nucleus is O'Brien's theory and is not formalized.)

**Theorem 6.17, "⇒"** (`nonterminal_necessary`; Appendix, Steps 2 and 4) concludes
* (N1) `|Z(P) ∩ γ₂(P)| = p²`;
* (N2) `γ₂(P)` is elementary abelian;
* (N3) `P^p ≤ Z(P)`;
* (N4) for every choice of `u, v, w, x_1, …, x_d` as in the theorem and of exponents
  `ω_r(i,j), α_i, β_i, f_i ∈ 𝔽_p` with `[x_i,x_j] = u^{ω₁(i,j)} v^{ω₂(i,j)} w^{ω₃(i,j)}`,
  `x_i^p = v^{α_i} w^{β_i}` and `[u,x_i] = w^{f_i}`, the linear system (E)+(J) (`SystemEJ`) has a
  solution with `c = 1`. The `x_i` need not generate `P`.

The proof is the paper's. `Q'' = 1` (the paper cites Lemma 6.3; here via Theorem 6.15,
`metabelian_of_central_ext_card`),
`γ₄(Q) = ⟨z⟩`, and `γ₃(Q)` has exponent `p` (`pow_p_lcs2`). For `ℓ ∈ γ₂(Q)`,
`[[ℓ,x],y] = [[ℓ,y],x]` (`pc_pc_symm`, the Jacobi identity with `[ℓ,[x,y]] = 1`), which gives
`ψ = c f` with `c ≠ 0`, where `[w,x] = z^{ψ(x)}`. The Hall–Witt identity becomes
`[x,y,t][y,t,x][t,x,y] = 1` (`pc_jacobi`), whose `z`-component is (J). Finally
`(x^p)^y = (x[x,y])^p = x^p [x,y]^p [x,y,x]^{\binom p2} [x,y,x,x]^{\binom p3}`
(`mul_pow_formula`) gives (E); `\binom p3 ≡ ε_p (mod p)`.

Commutators are the paper's, `[a,b] = a⁻¹b⁻¹ab` (`pc`); Mathlib's `⁅a,b⁆` is `aba⁻¹b⁻¹`. Powers
with exponents in `𝔽_p = ZMod p` are written `g ^ k.val`. Indexing as in `ClassFour`:
`(⊤ : Subgroup G).lowerCentralSeries k` is `γ_{k+1}(G)`.
-/

namespace GroupDimension

open Subgroup
open scoped commutatorElement

/-- The linear system (E)+(J) of Theorem 6.17 over `𝔽_p`, in the unknowns `c, μ_u, μ_v, η, σ`,
for the exponents `ω_r(i,j)`, `α_i`, `β_i`, `f_i` of a normal form of `P`; `ε_3 = 1` and
`ε_p = 0` for `p ≥ 5`. (J) is required for `i < j < k`, as in the paper. -/
def SystemEJ {p d : ℕ} (ω₁ ω₂ ω₃ : Fin d → Fin d → ZMod p) (α β f : Fin d → ZMod p)
    (c μu μv : ZMod p) (η σ : Fin d → ZMod p) : Prop :=
  (∀ i j, α j * η i + c * β j * f i + μu * ω₁ i j + μv * ω₂ i j +
      (if p = 3 then 1 else 0) * c * f j ^ 2 * ω₁ i j = 0) ∧
  (∀ i j k, i < j → j < k →
      (ω₁ i j * σ k + ω₂ i j * η k + c * ω₃ i j * f k) +
      (ω₁ j k * σ i + ω₂ j k * η i + c * ω₃ j k * f i) +
      (ω₁ k i * σ j + ω₂ k i * η j + c * ω₃ k i * f j) = 0)

namespace Nonterminal

section General

variable {G : Type*} [Group G]

/-- The paper's commutator `[a, b] = a⁻¹ b⁻¹ a b`. -/
def pc (a b : G) : G := a⁻¹ * b⁻¹ * a * b

theorem pc_eq_comm (a b : G) : pc a b = ⁅a⁻¹, b⁻¹⁆ := by
  simp only [pc, commutatorElement_def, inv_inv]

theorem comm_eq_pc (a b : G) : ⁅a, b⁆ = pc a⁻¹ b⁻¹ := by
  simp only [pc, commutatorElement_def, inv_inv]

theorem pc_mem {i j n : ℕ} (h : i + j + 1 = n) {x y : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries i) (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries j) :
    pc x y ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  rw [pc_eq_comm]; exact commutator_mem_lcs h (inv_mem hx) (inv_mem hy)

theorem pc_mem_one (x y : G) : pc x y ∈ (⊤ : Subgroup G).lowerCentralSeries 1 :=
  pc_mem (by norm_num) (mem_lcs_zero x) (mem_lcs_zero y)

theorem conj_eq_mul_pc (a x : G) : x⁻¹ * a * x = a * pc a x := by
  simp only [pc]; group

theorem pc_eq_one_iff {a x : G} : pc a x = 1 ↔ a * x = x * a := by
  simp only [pc]
  constructor
  · intro h
    calc a * x = x * a * (a⁻¹ * x⁻¹ * a * x) := by group
      _ = x * a := by rw [h, mul_one]
  · intro h
    rw [mul_assoc (a⁻¹ * x⁻¹), h]; group

theorem pc_of_mem_center {a : G} (ha : a ∈ center G) (x : G) : pc a x = 1 :=
  pc_eq_one_iff.mpr (mem_center_iff.mp ha x).symm

theorem mem_center_of_pc {a : G} (h : ∀ x, pc a x = 1) : a ∈ center G :=
  mem_center_iff.mpr fun x => (pc_eq_one_iff.mp (h x)).symm

theorem pc_mul_central {g c : G} (hc : c ∈ center G) (x : G) : pc (g * c) x = pc g x := by
  have h1 : pc (g * c) x = c⁻¹ * pc g x * (x⁻¹ * c * x) := by simp only [pc]; group
  rw [h1, conj_eq_mul_pc, pc_of_mem_center hc, mul_one, mul_assoc,
    mem_center_iff.mp hc (pc g x), inv_mul_cancel_left]

theorem pc_mul {g h x : G} (hc : Commute h (pc g x)) : pc (g * h) x = pc g x * pc h x := by
  have h1 : pc (g * h) x = h⁻¹ * pc g x * h * pc h x := by simp only [pc]; group
  rw [h1, mul_assoc h⁻¹, ← hc.eq, inv_mul_cancel_left]

theorem pc_pow {g x : G} (hc : Commute g (pc g x)) (n : ℕ) : pc (g ^ n) x = pc g x ^ n := by
  induction n with
  | zero => simp [pc]
  | succ n ih =>
    rw [pow_succ, pc_mul (g := g ^ n) (h := g) (x := x) (by rw [ih]; exact hc.pow_right n), ih,
      pow_succ]

theorem conj_mul' (x a b : G) : x⁻¹ * (a * b) * x = x⁻¹ * a * x * (x⁻¹ * b * x) := by group

theorem conj_pow' (x a : G) (n : ℕ) : (x⁻¹ * a * x) ^ n = x⁻¹ * a ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, pow_succ]; group

theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]

theorem choose_three_succ (n : ℕ) : (n + 1).choose 3 = n.choose 2 + n.choose 3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.choose_succ_succ']

/-- `x^{-n} a x^n = a b^n c^{\binom n2}` for `b = [a,x]` and `c = [b,x]`, when `c` commutes with `x`
and with `b`. -/
theorem conj_pow_formula {a b c x : G} (hb : pc a x = b) (hc : pc b x = c) (hcx : pc c x = 1)
    (hbc : Commute b c) (n : ℕ) : (x ^ n)⁻¹ * a * x ^ n = a * b ^ n * c ^ n.choose 2 := by
  have ha' : x⁻¹ * a * x = a * b := by rw [conj_eq_mul_pc, hb]
  have hb' : x⁻¹ * b * x = b * c := by rw [conj_eq_mul_pc, hc]
  have hc' : x⁻¹ * c * x = c := by rw [conj_eq_mul_pc, hcx, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (x ^ (n + 1))⁻¹ * a * x ^ (n + 1) = x⁻¹ * ((x ^ n)⁻¹ * a * x ^ n) * x := by
      rw [pow_succ]; group
    rw [e, ih, choose_two_succ, conj_mul' x (a * b ^ n) (c ^ n.choose 2), conj_mul' x a (b ^ n),
      ← conj_pow' x b n, ← conj_pow' x c (n.choose 2), ha', hb', hc', hbc.mul_pow, pow_succ' b n,
      pow_add c n]
    simp only [mul_assoc]

/-- `(x a)^n = x^n a^n b^{\binom n2} c^{\binom n3}` for `b = [a,x]` and `c = [b,x]` commuting with
`x`, when `a, b, c` commute. -/
theorem mul_pow_formula {a b c x : G} (hb : pc a x = b) (hc : pc b x = c) (hcx : pc c x = 1)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c) (n : ℕ) :
    (x * a) ^ n = x ^ n * (a ^ n * b ^ n.choose 2 * c ^ n.choose 3) := by
  have ha' : x⁻¹ * a * x = a * b := by rw [conj_eq_mul_pc, hb]
  have hb' : x⁻¹ * b * x = b * c := by rw [conj_eq_mul_pc, hc]
  have hc' : x⁻¹ * c * x = c := by rw [conj_eq_mul_pc, hcx, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (x * a) ^ (n + 1) = x ^ (n + 1) *
        (x⁻¹ * (a ^ n * b ^ n.choose 2 * c ^ n.choose 3) * x * a) := by
      rw [pow_succ, ih, pow_succ]; simp only [mul_assoc, mul_inv_cancel_left]
    rw [e, choose_two_succ, choose_three_succ, conj_mul' x (a ^ n * b ^ n.choose 2) (c ^ n.choose 3),
      conj_mul' x (a ^ n) (b ^ n.choose 2), ← conj_pow' x a n, ← conj_pow' x b (n.choose 2),
      ← conj_pow' x c (n.choose 3), ha', hb', hc', hab.mul_pow, hbc.mul_pow]
    congr 1
    have hX : Commute a (b ^ n * (b ^ n.choose 2 * c ^ n.choose 2) * c ^ n.choose 3) :=
      ((hab.pow_right _).mul_right ((hab.pow_right _).mul_right (hac.pow_right _))).mul_right
        (hac.pow_right _)
    calc a ^ n * b ^ n * (b ^ n.choose 2 * c ^ n.choose 2) * c ^ n.choose 3 * a
        = a ^ n * ((b ^ n * (b ^ n.choose 2 * c ^ n.choose 2) * c ^ n.choose 3) * a) := by
          simp only [mul_assoc]
      _ = a ^ n * (a * (b ^ n * (b ^ n.choose 2 * c ^ n.choose 2) * c ^ n.choose 3)) := by
          rw [hX.eq]
      _ = a ^ (n + 1) * b ^ (n + n.choose 2) * c ^ (n.choose 2 + n.choose 3) := by
          rw [pow_succ a n, pow_add b, pow_add c]; simp only [mul_assoc]

/-- **Jacobi identity with `[ℓ,[x,y]] = 1`**: if `A` is an abelian normal subgroup containing all
commutators, then `[[ℓ,x],y] = [[ℓ,y],x]` for `ℓ ∈ A`. -/
theorem pc_pc_symm {A : Subgroup G} [hAn : A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hpc : ∀ x y : G, pc x y ∈ A) {ℓ : G} (hℓ : ℓ ∈ A) (x y : G) :
    pc (pc ℓ x) y = pc (pc ℓ y) x := by
  have e1 : (x * y)⁻¹ * ℓ * (x * y) = ℓ * pc ℓ y * (pc ℓ x * pc (pc ℓ x) y) := by
    simp only [pc]; group
  have e2 : (y * x)⁻¹ * ℓ * (y * x) = ℓ * pc ℓ x * (pc ℓ y * pc (pc ℓ y) x) := by
    simp only [pc]; group
  have e3 : (x * y)⁻¹ * ℓ * (x * y) = (pc x y)⁻¹ * ((y * x)⁻¹ * ℓ * (y * x)) * pc x y := by
    simp only [pc]; group
  have hm : (y * x)⁻¹ * ℓ * (y * x) ∈ A := by
    simpa only [inv_inv] using hAn.conj_mem ℓ hℓ (y * x)⁻¹
  rw [mul_assoc _ _ (pc x y), hA _ hm _ (hpc x y), inv_mul_cancel_left, e2, e1] at e3
  have key : ℓ * (pc ℓ x * pc ℓ y) * pc (pc ℓ x) y = ℓ * (pc ℓ x * pc ℓ y) * pc (pc ℓ y) x := by
    calc ℓ * (pc ℓ x * pc ℓ y) * pc (pc ℓ x) y = ℓ * pc ℓ y * (pc ℓ x * pc (pc ℓ x) y) := by
          rw [hA _ (hpc ℓ x) _ (hpc ℓ y)]; simp only [mul_assoc]
      _ = ℓ * pc ℓ x * (pc ℓ y * pc (pc ℓ y) x) := e3
      _ = ℓ * (pc ℓ x * pc ℓ y) * pc (pc ℓ y) x := by simp only [mul_assoc]
  exact mul_left_cancel key

theorem inv_mul_mul_of_comm {a b : G} (h : b * a = a * b) : a⁻¹ * b * a = b := by
  rw [mul_assoc, h, inv_mul_cancel_left]

/-- **The Hall–Witt identity as a Jacobi identity**: if `A` is an abelian normal subgroup
containing all commutators, then `[x,y,t][y,t,x][t,x,y] = 1`. -/
theorem pc_jacobi {A : Subgroup G} [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hpc : ∀ x y : G, pc x y ∈ A) (x y t : G) :
    pc (pc x y) t * pc (pc y t) x * pc (pc t x) y = 1 := by
  have key : ∀ x y t : G, y⁻¹ * pc (pc x y⁻¹) t * y = (pc (pc x y) t)⁻¹ := by
    intro x y t
    have ha : (pc x y)⁻¹ ∈ A := inv_mem (hpc x y)
    have e1 : y⁻¹ * pc (pc x y⁻¹) t * y = pc (pc x y)⁻¹ (t * pc t y) := by simp only [pc]; group
    have e2 : pc (pc x y)⁻¹ (t * pc t y) =
        pc (pc x y)⁻¹ (pc t y) * ((pc t y)⁻¹ * pc (pc x y)⁻¹ t * pc t y) := by
      simp only [pc]; group
    have e3 : pc (pc x y)⁻¹ t = pc x y * (pc (pc x y) t)⁻¹ * (pc x y)⁻¹ := by
      simp only [pc]; group
    rw [e1, e2, pc_eq_one_iff.mpr (hA _ ha _ (hpc t y)), one_mul,
      inv_mul_mul_of_comm (hA _ (hpc _ t) _ (hpc t y)), e3,
      hA _ (hpc x y) _ (inv_mem (hpc _ t)), mul_inv_cancel_right]
  have hw : y⁻¹ * pc (pc x y⁻¹) t * y * (t⁻¹ * pc (pc y t⁻¹) x * t) *
      (x⁻¹ * pc (pc t x⁻¹) y * x) = 1 := by
    simp only [pc]; group
  rw [key x y t, key y t x, key t x y] at hw
  have hX := hpc (pc x y) t
  have hY := hpc (pc y t) x
  have hZ := hpc (pc t x) y
  have h' : (pc (pc t x) y * pc (pc y t) x * pc (pc x y) t)⁻¹ = 1 := by
    rw [mul_inv_rev, mul_inv_rev, ← mul_assoc]; exact hw
  have h2 := inv_eq_one.mp h'
  calc pc (pc x y) t * pc (pc y t) x * pc (pc t x) y
      = pc (pc y t) x * pc (pc x y) t * pc (pc t x) y := by rw [hA _ hX _ hY]
    _ = pc (pc t x) y * (pc (pc y t) x * pc (pc x y) t) := hA _ (mul_mem hY hX) _ hZ
    _ = 1 := by rw [← mul_assoc]; exact h2

theorem mul_central_rearrange {a₁ a₂ c₁ c₂ : G} (hc : c₁ ∈ center G) :
    a₁ * c₁ * (a₂ * c₂) = a₁ * a₂ * (c₁ * c₂) := by
  rw [mul_assoc a₁, ← mul_assoc c₁, ← mem_center_iff.mp hc a₂]; simp only [mul_assoc]

/-! ### Exponents in `𝔽_p` -/

/-- The exponent of `y` with respect to `g` in `𝔽_p` (meaningful for `y ∈ ⟨g⟩`, `g^p = 1`). -/
noncomputable def coef (q : ℕ) (g y : G) : ZMod q := by
  classical exact if h : ∃ k : ZMod q, g ^ k.val = y then h.choose else 0

variable {p : ℕ} [Fact p.Prime] {g : G}

omit [Fact p.Prime] in
theorem pow_mod_of_pow_eq_one (hg : g ^ p = 1) (n : ℕ) : g ^ (n % p) = g ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n p, pow_add, pow_mul, hg, one_pow, mul_one]

theorem pow_natCast_val (hg : g ^ p = 1) (n : ℕ) : g ^ ((n : ZMod p).val) = g ^ n := by
  rw [ZMod.val_natCast, pow_mod_of_pow_eq_one hg]

theorem pow_val_add (hg : g ^ p = 1) (a b : ZMod p) : g ^ a.val * g ^ b.val = g ^ (a + b).val := by
  rw [← pow_add, ZMod.val_add, pow_mod_of_pow_eq_one hg]

theorem pow_val_pow (hg : g ^ p = 1) (a : ZMod p) (n : ℕ) : (g ^ a.val) ^ n = g ^ (a * n).val := by
  have e : ((a.val * n : ℕ) : ZMod p) = a * n := by simp
  rw [← pow_mul, ← pow_natCast_val hg (a.val * n), e]

theorem pow_val_inj (hg : orderOf g = p) {a b : ZMod p} (h : g ^ a.val = g ^ b.val) : a = b := by
  rw [pow_eq_pow_iff_modEq, hg] at h
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem pow_val_eq_one (hg : orderOf g = p) {a : ZMod p} (h : g ^ a.val = 1) : a = 0 :=
  pow_val_inj hg (by rw [h, ZMod.val_zero, pow_zero])

theorem exists_pow_val (hg : g ^ p = 1) {y : G} (hy : y ∈ zpowers g) : ∃ k : ZMod p, g ^ k.val = y := by
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨p, (Fact.out : p.Prime).pos, hg⟩
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y g).mp (hfin.mem_powers_iff_mem_zpowers.mpr hy)
  exact ⟨n, pow_natCast_val hg n⟩

theorem pow_coef (hg : g ^ p = 1) {y : G} (hy : y ∈ zpowers g) : g ^ (coef p g y).val = y := by
  have h := exists_pow_val hg hy
  unfold coef
  split_ifs
  exact h.choose_spec

theorem coef_pow (hg : orderOf g = p) (k : ZMod p) : coef p g (g ^ k.val) = k :=
  pow_val_inj hg (pow_coef (hg ▸ pow_orderOf_eq_one g) (pow_mem (mem_zpowers g) _))

theorem coef_one (hg : orderOf g = p) : coef p g 1 = 0 := by
  simpa using coef_pow hg 0

theorem orderOf_eq_of_card {H : Subgroup G} (hH : Nat.card H = p) {w : G} (hw : w ∈ H)
    (hw1 : w ≠ 1) : orderOf w = p ∧ zpowers w = H := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact (Fact.out : p.Prime).ne_zero)
  have hdvd : orderOf w ∣ p := by
    rw [← hH, ← Subgroup.orderOf_mk w hw]; exact orderOf_dvd_natCard _
  have ho : orderOf w = p := by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hw1
    · exact h
  refine ⟨ho, Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hw) ?_⟩
  rw [hH, Nat.card_zpowers, ho]

theorem mul3_pow_val {g h k : G} (hg : g ^ p = 1) (hh : h ^ p = 1) (hk : k ^ p = 1)
    (hgh : Commute g h) (hgk : Commute g k) (hhk : Commute h k) (a b c a' b' c' : ZMod p) :
    g ^ a.val * h ^ b.val * k ^ c.val * (g ^ a'.val * h ^ b'.val * k ^ c'.val) =
      g ^ (a + a').val * h ^ (b + b').val * k ^ (c + c').val := by
  have h1 : Commute (h ^ b.val * k ^ c.val) (g ^ a'.val) :=
    (hgh.symm.pow_pow _ _).mul_left (hgk.symm.pow_pow _ _)
  have h2 : Commute (k ^ c.val) (h ^ b'.val) := hhk.symm.pow_pow _ _
  calc g ^ a.val * h ^ b.val * k ^ c.val * (g ^ a'.val * h ^ b'.val * k ^ c'.val)
      = g ^ a.val * ((h ^ b.val * k ^ c.val) * g ^ a'.val) * h ^ b'.val * k ^ c'.val := by
        simp only [mul_assoc]
    _ = g ^ a.val * (g ^ a'.val * (h ^ b.val * k ^ c.val)) * h ^ b'.val * k ^ c'.val := by
        rw [h1.eq]
    _ = g ^ a.val * g ^ a'.val * h ^ b.val * (k ^ c.val * h ^ b'.val) * k ^ c'.val := by
        simp only [mul_assoc]
    _ = g ^ a.val * g ^ a'.val * h ^ b.val * (h ^ b'.val * k ^ c.val) * k ^ c'.val := by
        rw [h2.eq]
    _ = g ^ (a + a').val * h ^ (b + b').val * k ^ (c + c').val := by
        rw [← pow_val_add hg, ← pow_val_add hh, ← pow_val_add hk]; simp only [mul_assoc]

/-- `u, v, w` are independent: `u^a v^b w^c = 1` forces `a = b = c = 0`, when `u` is not central,
`v` is central and not in `K`, and `w ∈ K` is central of order `p`. -/
theorem indep {u v w : G} {K : Subgroup G} (hu : u ^ p = 1) (huc : u ∉ center G)
    (hvc : v ∈ center G) (hvK : v ∉ K) (hwK : w ∈ K) (hwc : w ∈ center G) (hwo : orderOf w = p)
    (hv : v ^ p = 1) {a b c : ZMod p} (h : u ^ a.val * v ^ b.val * w ^ c.val = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have root : ∀ {g : G}, g ^ p = 1 → ∀ {a : ZMod p}, a ≠ 0 → (g ^ a.val) ^ (a⁻¹).val = g := by
    intro g hg a ha
    rw [pow_val_pow hg, ZMod.natCast_zmod_val, mul_inv_cancel₀ ha, ZMod.val_one, pow_one]
  have ha : a = 0 := by
    by_contra ha
    apply huc
    have e : u ^ a.val = (v ^ b.val * w ^ c.val)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact h)
    rw [← root hu ha, e]
    exact pow_mem (inv_mem (mul_mem (pow_mem hvc _) (pow_mem hwc _))) _
  subst ha
  rw [ZMod.val_zero, pow_zero, one_mul] at h
  have hb : b = 0 := by
    by_contra hb
    apply hvK
    rw [← root hv hb, eq_inv_of_mul_eq_one_left h]
    exact pow_mem (inv_mem (pow_mem hwK _)) _
  subst hb
  rw [ZMod.val_zero, pow_zero, one_mul] at h
  exact ⟨rfl, rfl, pow_val_eq_one hwo h⟩

end General

/-- The standing hypotheses: `P` of type `(·, 2, 1)` with `P/γ₂(P)` elementary abelian, and
`π : Q → P` onto with kernel `⟨z⟩` central of order `p`, and `γ₄(Q) ≠ 1`. -/
structure Setup {Q P : Type*} [Group Q] [Group P] (p : ℕ) (π : Q →* P) (z : Q) : Prop where
  hp2 : p ≠ 2
  surj : Function.Surjective π
  ker : π.ker = zpowers z
  central : z ∈ center Q
  order : orderOf z = p
  h4 : (⊤ : Subgroup P).lowerCentralSeries 3 = ⊥
  h2 : ((⊤ : Subgroup P).lowerCentralSeries 2).relIndex ((⊤ : Subgroup P).lowerCentralSeries 1) = p ^ 2
  h3 : Nat.card ((⊤ : Subgroup P).lowerCentralSeries 2) = p
  hel : ∀ x : P, x ^ p ∈ (⊤ : Subgroup P).lowerCentralSeries 1
  hQ : (⊤ : Subgroup Q).lowerCentralSeries 3 ≠ ⊥

namespace Setup

variable {Q P : Type*} [Group Q] [Group P] {p : ℕ} [Fact p.Prime] {π : Q →* P} {z : Q}
  (S : Setup p π z)
include S

theorem two_lt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm S.hp2)

theorem pow_choose_two {G : Type*} [Group G] {g : G} (hg : g ^ p = 1) : g ^ p.choose 2 = 1 := by
  obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (by norm_num : (2 : ℕ) ≠ 0) S.two_lt
  rw [hm, pow_mul, hg, one_pow]

theorem choose_three_cast : ((p.choose 3 : ℕ) : ZMod p) = if p = 3 then 1 else 0 := by
  by_cases hp3 : p = 3
  · subst hp3; simp
  · simp [hp3]
    have hp_prime : p.Prime := Fact.out
    have h : p ∣ p.choose 3 := by
      by_cases h3lt : 3 < p
      · exact Nat.Prime.dvd_choose_self hp_prime (by norm_num) h3lt
      · push_neg at h3lt
        have : p = 2 := by
          have : p ≥ 2 := Nat.Prime.two_le hp_prime
          omega
        subst this
        norm_num
    rw [ZMod.natCast_eq_zero_iff]
    exact h
