module

public import GroupDimension.Kernel.Decomposition

@[expose] public section

/-!
# The carrier identity: Lemma 13, Theorem 14, Lemma 15, Proposition 16
(fast-core paper, §6.12; MATH-312)

`cflint-fast-core`, `docs/analysis.md`, §6.12, as stated before MR !52 (which adds the corrections
listed below). Notation of §6.11: `d_l = [t, x_l] ∈ γ_k`, `X_i = x_i − 1`,
`E_i = 2^{e_i}` with `P_i = x_i^{E_i} ∈ γ_k`; `[a, b] = a⁻¹b⁻¹ab` (`pc`).

> **Lemma 13** (quadratic pairing). Let `k ∈ {3, 4}`, `G` of class `≤ k + 1`, `x^E = P = ∏_l d_l^{e_l}` with
> `d_l ∈ γ_k`, `E = 2^e ≥ 4`, `s ∈ {0, 1}`, `2 + s ≤ k`. Suppose that for every `l` either `E ∣ 8e_l`, or
> `d_l^{2^{s+3}e_l} ∈ γ_{k+1+s}`. Then `2^{s+3} E X² ∈ Δ^{k+2+s}`.
>
> **Theorem 14.** Let `G` have class `≤ 4`, `t ∈ γ₂`, `d_l = [t, x_l]`, and `x₁⁸ = d₂⁻¹d₃⁻⁴`,
> `x₂⁶⁴ = d₁d₃¹⁶d₅⁻¹⁶`, `x₅¹⁰²⁴ = d₂⁻¹⁶`. Then `128 X₂² X₁ ∈ Δ⁶`. As an identity,
> `128X₂²X₁ ≡ X₂²(x₅¹⁰²⁴ − 1) − 64X₂²D₃ − Σ_{m≥2} C(128, m) X₂²X₁^m (mod Δ⁶)`.
>
> Where the second case comes from: if `t ∈ γ_{k−1}`, `d₁ = [t, x₁]` and `x₁^{E₁} ∈ γ_k`, then
> `1 = [t, x₁^{E₁}] = d₁^{E₁}[d₁, x₁]^{C(E₁, 2)}`, so `d₁^{E₁} ∈ γ_{k+1}` and `d₁^{2E₁} = 1`.
>
> **Lemma 15** (where `w` lives). Let `G` have class `c = k + 1`, `x_i^{E_i} = P_i ∈ γ_k`, `E_j ∣ A_ij`,
> and `g₁ ∈ (γ_k)^{E₁}γ_c`, `g₂ ∈ (γ_k)^{E₂}γ_c`. Then
> `w = [x₂, x₁^{A₁₂}] = ∏_l [x₂, d_l]^{−a_l A₁₂/E₁}` (`P₁ = ∏_l d_l^{−a_l}`). Since `[x₂, d_l]^{E₂} = 1`, a
> part with `E₂ ∣ a_l A₁₂/E₁` contributes nothing.
>
> **Proposition 16.** Let `k ∈ {3, 4}`, `G` of class `k + 1`, `P₁ = ∏_l d_l^{−a_l}`, `N = A₁₂/2 = 2^ν`.
> Suppose (i) Lemma 13 holds for `x₂` with `s = k − 3`; (ii) `(N/2) X₁² ∈ Δ^{2k−2}` (for `k = 3`:
> `N ≥ 2E₁²`; for `k = 4`: Lemma 13 for `x₁` with `s = 0` and `N ≥ 16E₁`); (iii) for every `l` either
> (pairing) `v₂(a_l N/E₁) ≥ e₂ + k − 3`, or (carrier) `d_l^{−a_l N/E₁} = x_κ^F` for a generator `x_κ`
> and `2^k E₂ ∣ F`. Then `N X₂² X₁ ∈ Δ^{2k}`.

Here (paper's indices `1, 2, 3` are `0, 1, 2` of `Fin 3` in Lemma 15) `D_k` replaces `γ_k` wherever only
`γ_k ⊆ D_k` is used; then no class hypothesis is needed for Lemma 13 and Proposition 16.

## What is proved

* **Lemma 13** (`lemma13`, from `lemma13_zero` for `s = 0` and `lemma13_one` for `s = 1`;
  `lemma13_gamma` with the paper's `γ`-hypotheses): for any group, `2 ≤ 2 + s ≤ k ≤ 4`, `s ≤ 1`,
  `x^{2^e} = ∏_l d_l^{e_l}` (a list, any order), `d_l ∈ D_k`, and for every `l` either `2^e ∣ 8e_l` or
  `d_l^{8e_l} ∈ D_{k+1}` and `d_l^{2^{s+3}e_l} ∈ D_{k+1+s}`: `2^{s+3}2^e X² ∈ Δ^{k+2+s}`. No class
  hypothesis; `E ≥ 4` is not needed.
* **Where the second case comes from** (`second_case`): if `[d, x]` is central (`d = [t, x] ∈ γ_k`, class
  `≤ k + 1`) and `t` commutes with `x^E`, then `d^E ∈ γ_{k+1}` and `d^{2E} = 1`; the identity behind it is
  `pc_pow_eq` (`[t, x^n] = d^n [d, x]^{C(n, 2)}`). `second_case_three`: for class `≤ 4` and `t ∈ γ₂`,
  `x^E ∈ γ₃` the commutation is automatic (`[γ₂, γ₃] = 1`, `comm_lcs_one`, from the three subgroup lemma).
* **Theorem 14** (`theorem14`), exactly as stated, for any `x₃` and any `t ∈ γ₂`; it is Proposition 16
  with `k = 3`, `(e₁, e₂, ν) = (3, 6, 7)` and Lemma 13 for `x₂` (`d₁⁸ ∈ γ₄` by `second_case_three`).
  The identity of the proof, `theorem14_identity`: in any group with `x₁⁸ = d₂⁻¹d₃⁻⁴`,
  `x₅¹⁰²⁴ = d₂⁻¹⁶`, `d_l ∈ γ₃` and `γ₃` abelian,
  `128X₂²X₁ − (X₂²(x₅¹⁰²⁴ − 1) − 64X₂²D₃ − Σ_{m=2}^{5} C(128, m) X₂²X₁^m) ∈ Δ⁸`.
* **§6.12(b), the paper part** (`theorem14_mod7`): in the setting of Theorem 14,
  `128X₂²X₁ + 64X₂²D₃ ∈ Δ⁷` — the binomials of `x₁` and the carried part lie in `Δ⁷` (Lemma 13 for `x₁`,
  `s = 0`, and for `x₂`, `s = 1`, with `d₁⁸ ∈ γ₄`, `d₁¹⁶ = 1`), so the uncarried `d₃`-part is the only
  possible obstruction at `Δ⁷`.
* **Lemma 15** (`lemma15`: `w = [x₂, x₁^{A₁₂}]`; `lemma15_prod`: `[x₂, x₁^{A₁₂}] =
  ∏_l [x₂, d_l]^{−a_l A₁₂/E₁}`; `lemma15_w`: both; `part_trivial`: `[x₂, d]^m = 1` when `E₂ ∣ m`),
  for `k ≥ 2`, class `≤ k + 1`. The paper's `(γ_k)^{E_i}γ_c` is read as `{y^{E_i} z : y ∈ γ_k, z ∈ γ_c}`.
* **Proposition 16** (`prop16`), for any group: `3 ≤ k ≤ 4`, `x₁^{2^{e₁}} = ∏_l d_l^{−a_l}`, `d_l ∈ D_k`,
  `x₂^{2^{e₂}} ∈ D_k`, (i) as the two conclusions `8E₂X₂² ∈ Δ^{k+2}` and `2^kE₂X₂² ∈ Δ^{2k−1}` of
  Lemma 13 for `x₂` (`s = 0` and `s = k − 3`), (ii) `2^{ν−1}X₁² ∈ Δ^{2k−2}` and, for `k = 4`,
  `e₁ + 3 ≤ ν` (a sufficient condition), with `e₁ ≤ ν` (`E₁ ∣ N`, implicit in the paper), (iii) for every `l` pairing (`2^{k−3}E₂ ∣ a_l 2^{ν−e₁}`) or carrier
  (`d_l^{−a_l 2^{ν−e₁}} = y^F` for some `y ∈ G`, `2^kE₂ ∣ F`): `2^ν X₂²X₁ ∈ Δ^{2k}`. The carrier need not
  be a generator. `prop16_ii_three`, `prop16_ii_four`: the paper's sufficient forms of (ii). The pieces:
  `carrier_mem` (a carried part), `pairing_part_mem` (a pairing part), `tail_mem` (the binomials of
  `x₁`), `pow_list_mem`.

## Corrections to the paper

* Lemma 13 for `s = 1`: the proof bounds the term `m = 2` by the case `s = 0`, so for every `l` of the
  second kind it needs `d_l^{8e_l} ∈ γ_{k+1}` as well as `d_l^{16e_l} ∈ γ_{k+2}` (the second does not
  imply the first). Both hold in c4a (`d₁⁸ ∈ γ₄`, `d₁¹⁶ = 1`).
* Proposition 16 (i) is used in its proof through both conclusions of Lemma 13 for `x₂`, `s = 0` and
  `s = k − 3`: for `k = 4` the second binomial term of a carried part needs `8E₂X₂² ∈ Δ⁶`, which
  `16E₂X₂² ∈ Δ⁷` does not give. With the corrected Lemma 13 both come together.
* Proposition 16 (ii): for `k = 4` the paper's proof does not bound the binomial term `m = 4` of `x₁^N`
  (degree 6 < 8); `N ≥ 8E₁` suffices for it and is assumed here; the paper's concrete form
  (`N ≥ 16E₁`) has it.

## Not formalized

* The computer part of §6.12(b) (`64X₂²D₃ ∉ Δ⁷` in c4a), the tables, the presentations of (d),
  conjecture H and its refinement, and all computation (measured memberships, non-memberships, the
  explicit `n = 5` form of Lemma 13 over `ℤ`).
* That the carried part is "forced" (`w ≠ 1` needs a carried part): only its ingredients are stated —
  `lemma15_w` and `part_trivial`.
-/

namespace GroupDimension.Kernel.Carrier

noncomputable section

open MonoidAlgebra
open GroupDimension.Kernel.Decomposition (δ δ_mem δ_mem_pow_one δ_one δ_mul pow_mono pc
  pc_zpow_right pc_pow_left binom_trunc binomSum lvl lvl_sound two_mul_choose_two choose_two_succ
  w_three)
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ## Levels -/

theorem mm {a b : MonoidAlgebra ℤ G} {i j n : ℕ} (ha : a ∈ augIdeal G ^ i)
    (hb : b ∈ augIdeal G ^ j) (h : n ≤ i + j) : a * b ∈ augIdeal G ^ n :=
  pow_mono h (mul_mem_augIdeal_pow ha hb)

theorem δpow_mem (x : G) (n : ℕ) : δ x ^ n ∈ augIdeal G ^ n := Ideal.pow_mem_pow (δ_mem x) n

theorem δ_mem_of_D {k : ℕ} {d : G} (h : d ∈ D k G) : δ d ∈ augIdeal G ^ k := h

/-- The pairing lemma as used here: `x^{2^e} ∈ D_k`, `k ≤ 4` `⟹ 2^j 2^e (x − 1) ∈ Δ^{min(2+j, k)}`. -/
theorem pw {x : G} {e k : ℕ} (hk : k ≤ 4) (hx : x ^ 2 ^ e ∈ D k G) (j : ℕ) :
    ((2 : ℤ) ^ j * 2 ^ e) • δ x ∈ augIdeal G ^ min (2 + j) k := by
  have h := lvl_sound hk hx (e + j)
  have hl : lvl k e (e + j) = min (2 + j) k := by
    unfold lvl
    simp only [show ¬ e + j < e by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rwa [hl, pow_add, mul_comm ((2 : ℤ) ^ e)] at h

theorem pw_le {x : G} {e k j m : ℕ} (hk : k ≤ 4) (hx : x ^ 2 ^ e ∈ D k G) (hj : m ≤ 2 + j)
    (hmk : m ≤ k) : ((2 : ℤ) ^ j * 2 ^ e) • δ x ∈ augIdeal G ^ m :=
  pow_mono (le_min hj hmk) (pw hk hx j)

theorem pw0 {x : G} {e k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 4) (hx : x ^ 2 ^ e ∈ D k G) :
    ((2 : ℤ) ^ e) • δ x ∈ augIdeal G ^ 2 := by
  have h := pw_le (j := 0) (m := 2) hk hx (by omega) hk2
  rwa [pow_zero, one_mul] at h

/-! ## Binomial coefficients -/

theorem mul_choose_eq (F m : ℕ) : (m + 1) * F.choose (m + 1) = F * (F - 1).choose m := by
  rcases F with _ | n
  · simp
  · rw [Nat.add_sub_cancel, Nat.add_one_mul_choose_eq n m, mul_comm]

theorem two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := mul_choose_eq n 1
  rwa [Nat.choose_one_right] at h

/-- `2^a ∣ F` and `m + 1` odd `⟹ 2^a ∣ C(F, m + 1)` (from `(m+1) C(F, m+1) = F C(F−1, m)`). -/
theorem two_pow_dvd_choose {a F m : ℕ} (hF : 2 ^ a ∣ F) (hm : Nat.Coprime 2 (m + 1)) :
    2 ^ a ∣ F.choose (m + 1) := by
  have h1 : (m + 1) * F.choose (m + 1) = F * ((F - 1).choose m) := by
    rw [mul_choose_eq]
  have h2 : 2 ^ a ∣ (m + 1) * F.choose (m + 1) := by
    have h3 : 2 ^ a ∣ F := hF
    have h4 : 2 ^ a ∣ F * ((F - 1).choose m) := by
      exact dvd_mul_of_dvd_left h3 ((F - 1).choose m)
    rw [h1] at *
    exact h4
  have h3 : Nat.Coprime (2 ^ a) (m + 1) := by
    have h4 : Nat.Coprime 2 (m + 1) := hm
    have h5 : Nat.Coprime (2 ^ a) (m + 1) := by
      apply Nat.Coprime.pow_left
      exact h4
    exact h5
  have h6 : 2 ^ a ∣ F.choose (m + 1) := by
    have h7 : 2 ^ a ∣ (m + 1) * F.choose (m + 1) := h2
    have h8 : Nat.Coprime (2 ^ a) (m + 1) := h3
    have h9 : 2 ^ a ∣ F.choose (m + 1) := by
      apply Nat.Coprime.dvd_of_dvd_mul_left h8 h7
    exact h9
  exact h6
