module

public import GroupDimension.Star.VWAux

@[expose] public section

/-!
# `(⋆)`, Lemmas 2 and 3: exact identities (MATH-448)

Wiki page 891, §3, with no condition on the exponent of `γ₄`.
-/

namespace GroupDimension

namespace Star

open Subgroup Tahara ClassFour ExpThree
open scoped commutatorElement

variable {G : Type*} [Group G] {N : Type*} [AddCommGroup N]

/-- **Lemma 2, exact.** K3 followed by `(F₂)` with its true moduli. -/
theorem v_exact {T : Data G} (h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥) (hv : T.Valid)
    {τ : Coeffs T.s T.t} (hτ : T.Admissible τ) {A : G → N}
    (hA : ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries 2, ∀ b ∈ (⊤ : Subgroup G).lowerCentralSeries 2,
      A (a * b) = A a + A b) :
    ∑ r, ∑ k, (τ.v r k * (T.d r : ℤ)) • A (tc (T.x₂ k) (T.x₁ r)) + (2 : ℤ) • A (T.genB τ) =
      T5 T τ A := by
  sorry
