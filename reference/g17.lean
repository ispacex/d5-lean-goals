module

public import GroupDimension.Candidate

@[expose] public section

/-!
# The smallest restricted N-series (Lazard)

For a prime `p` and a group `G`, `lazard p G n` is defined by strong recursion:
`S₀ = S₁ = G` and, for `n ≥ 2`,

  `S_n = ∏_{1 ≤ a, b < n ≤ a + b} [S_a, S_b] · ∏_{1 ≤ a < n ≤ p a} S_a^p`.

By construction it is a restricted N-series: `S` is normal and decreasing,
`[S_a, S_b] ≤ S_{a+b}` (`lazard_comm`) and `S_a^p ≤ S_{pa}` (`lazard_pow`); every restricted
N-series contains it (`lazard_le_of_restrictedSeries`, `Theorem.lean`). The general facts on
`powSubgroup` and `iSup` proved here (`normal_iSup`, `powSubgroup_mono`, `map_powSubgroup`) are
used only for this series. For a finite `p`-group it reaches `1` (`lazard_eventually_bot`): `S_n` lies
in the term `P_{m+1}` of the lower exponent-`p` central series when `p^m ≤ n`, and `P` reaches `1`.

This is the series used for Jennings' theorem (D5-32): the Jennings basis of `𝔽_p[G]` gives
`G ∩ (1 + Δ_{𝔽_p}^n) ≤ S_n`. That `S_n = ∏_{i p^j ≥ n} γ_i^{p^j}` is Lazard's theorem and is not
formalized here; the case needed for candidates (`p = 2`, `n = 5`, class `≤ 3`) is
`ClassThree.lean`.
-/

namespace GroupDimension

open Subgroup
open scoped commutatorElement

variable (p : ℕ) (G : Type*) [Group G]

/-- The smallest restricted N-series of `G` (see the file header). -/
def lazard (n : ℕ) : Subgroup G :=
  if n ≤ 1 then ⊤ else
    (⨆ (a : Fin n) (b : Fin n) (_ : 1 ≤ (a : ℕ) ∧ 1 ≤ (b : ℕ) ∧ n ≤ a + b),
        ⁅lazard a, lazard b⁆) ⊔
      ⨆ (a : Fin n) (_ : 1 ≤ (a : ℕ) ∧ n ≤ p * a), powSubgroup (lazard a) p
termination_by n
decreasing_by all_goals exact Fin.isLt _

variable {p G}

theorem lazard_of_le_one {n : ℕ} (h : n ≤ 1) : lazard p G n = ⊤ := by
  rw [lazard, if_pos h]

theorem lazard_one : lazard p G 1 = ⊤ := lazard_of_le_one le_rfl

theorem lazard_eq {n : ℕ} (h : 2 ≤ n) : lazard p G n =
    (⨆ (a : Fin n) (b : Fin n) (_ : 1 ≤ (a : ℕ) ∧ 1 ≤ (b : ℕ) ∧ n ≤ a + b),
        ⁅lazard p G a, lazard p G b⁆) ⊔
      ⨆ (a : Fin n) (_ : 1 ≤ (a : ℕ) ∧ n ≤ p * a), powSubgroup (lazard p G a) p := by
  rw [lazard, if_neg (by omega)]

theorem commutator_lazard_le {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (han : a < n) (hbn : b < n)
    (h : n ≤ a + b) : ⁅lazard p G a, lazard p G b⁆ ≤ lazard p G n := by
  rw [lazard_eq (n := n) (by omega)]
  refine le_sup_of_le_left ?_
  refine le_iSup_of_le (⟨a, han⟩ : Fin n) ?_
  refine le_iSup_of_le (⟨b, hbn⟩ : Fin n) ?_
  exact le_iSup_of_le (⟨ha, hb, h⟩ : 1 ≤ a ∧ 1 ≤ b ∧ n ≤ a + b) le_rfl

theorem powSubgroup_lazard_le {a n : ℕ} (ha : 1 ≤ a) (han : a < n) (h : n ≤ p * a) :
    powSubgroup (lazard p G a) p ≤ lazard p G n := by
  rw [lazard_eq (n := n) (by omega)]
  refine le_sup_of_le_right ?_
  refine le_iSup_of_le (⟨a, han⟩ : Fin n) ?_
  exact le_iSup_of_le (⟨ha, h⟩ : 1 ≤ a ∧ n ≤ p * a) le_rfl

/-- To bound `S_n` (`n ≥ 2`) it suffices to bound its generating pieces. -/
theorem lazard_le {n : ℕ} (hn : 2 ≤ n) {K : Subgroup G}
    (hc : ∀ a b, 1 ≤ a → 1 ≤ b → a < n → b < n → n ≤ a + b → ⁅lazard p G a, lazard p G b⁆ ≤ K)
    (hp : ∀ a, 1 ≤ a → a < n → n ≤ p * a → powSubgroup (lazard p G a) p ≤ K) :
    lazard p G n ≤ K := by
  rw [lazard_eq hn]
  exact sup_le (iSup_le fun a => iSup_le fun b => iSup_le fun h =>
      hc a b h.1 h.2.1 a.isLt b.isLt h.2.2)
    (iSup_le fun a => iSup_le fun h => hp a h.1 a.isLt h.2)

/-! ## Normality -/

theorem normal_iSup {ι : Sort*} (f : ι → Subgroup G) (hf : ∀ i, (f i).Normal) :
    (⨆ i, f i).Normal := by
  refine ⟨fun x hx g => ?_⟩
  have hle : (⨆ i, f i).map (MulAut.conj g).toMonoidHom ≤ ⨆ i, f i := by
    rw [Subgroup.map_iSup]
    refine iSup_le fun i => le_iSup_of_le i ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa using (hf i).conj_mem y hy g
  simpa using hle (mem_map_of_mem _ hx)

theorem lazard_normal (n : ℕ) : (lazard p G n).Normal := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 1
    · rw [lazard_of_le_one hn]; infer_instance
    · rw [lazard_eq (by omega)]
      refine @Subgroup.sup_normal G _ _ _ ?_ ?_
      · exact normal_iSup _ fun a => normal_iSup _ fun b => normal_iSup _ fun _ => by
          haveI := ih a a.isLt
          haveI := ih b b.isLt
          infer_instance
      · exact normal_iSup _ fun a => normal_iSup _ fun _ => by
          haveI := ih a a.isLt
          exact powSubgroup_normal _ _
