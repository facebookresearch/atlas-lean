/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.VectorExpectedUtility

/-!
# Axiomatization of vector expected utility

A preference on the simple acts of a countably generated state space satisfies Axioms 1–8 if and
only if it has a sharp vector expected utility (VEU) representation, if and only if it has a VEU
representation. The baseline prior and the utility of a sharp representation are then unique in the
sense of the second statement. The number of adjustment factors of a sharp representation is at
most `|Ω| - 1` on a finite state space.

## References

* [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Theorem
  1)][siniscalchi2009veu]
-/

@[expose] public section

namespace Domains.Economics.VectorExpectedUtility

universe u v

variable {V : Type v} [AddCommGroup V] [Module ℝ V] {X : ConsequenceSet V}
  {Ω : Type u} [MeasurableSpace Ω]

/-- **Axiomatization of vector expected utility.** For a preference `R` on the simple acts of a
countably generated measurable space, the following are equivalent: `R` satisfies Axioms 1–8; `R`
has a sharp VEU representation; `R` has a VEU representation.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Theorem 1,
statements 1–3)][siniscalchi2009veu]. -/
public theorem_wanted satisfiesAxioms_tfae [MeasurableSpace.CountablyGenerated Ω]
    (R : SimpleAct Ω X → SimpleAct Ω X → Prop) :
    List.TFAE [SatisfiesAxioms R, HasSharpVEURepresentation R, HasVEURepresentation R]

/-- **Uniqueness of the baseline prior and the utility.** Let the measurable space `Ω` be countably
generated. If `(u, p, n, ζ, A)` is a sharp VEU representation of `R` and `(u', p', n', ζ', A')` is
any VEU representation of `R`, then `p' = p` and `u' = α u + β` for some `α > 0` and `β`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Theorem 1,
uniqueness clause)][siniscalchi2009veu]. The source also gives a linear surjection `T` between the
sets of adjustment vectors, which is not stated here. -/
public theorem_wanted prior_eq_and_utility_affine_of_isSharp
    [MeasurableSpace.CountablyGenerated Ω]
    (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (u : X → ℝ) (p : MeasureTheory.ProbabilityMeasure Ω)
    (n : ℕ∞) (ζ : ℕ → Ω → ℝ) (A : (ℕ → ℝ) → ℝ) (hv : IsVEURepresentation R u p n ζ A)
    (hs : IsSharp R u p n ζ) (u' : X → ℝ) (p' : MeasureTheory.ProbabilityMeasure Ω) (n' : ℕ∞)
    (ζ' : ℕ → Ω → ℝ) (A' : (ℕ → ℝ) → ℝ) (hv' : IsVEURepresentation R u' p' n' ζ' A') :
    p' = p ∧ ∃ α β : ℝ, 0 < α ∧ ∀ x, u' x = α * u x + β

/-- **The number of adjustment factors on a finite state space.** If `Ω` is finite and
`(u, p, n, ζ, A)` is a sharp VEU representation of `R`, then `n ≤ |Ω| - 1`.

Source: [M. Siniscalchi, *Vector Expected Utility and Attitudes Toward Variation* (Theorem 1, last
sentence)][siniscalchi2009veu]. -/
public theorem_wanted adjustment_count_le_card_sub_one_of_isSharp [Fintype Ω]
    (R : SimpleAct Ω X → SimpleAct Ω X → Prop) (u : X → ℝ) (p : MeasureTheory.ProbabilityMeasure Ω)
    (n : ℕ∞) (ζ : ℕ → Ω → ℝ) (A : (ℕ → ℝ) → ℝ) (hv : IsVEURepresentation R u p n ζ A)
    (hs : IsSharp R u p n ζ) : n ≤ ((Fintype.card Ω - 1 : ℕ) : ℕ∞)

end Domains.Economics.VectorExpectedUtility
