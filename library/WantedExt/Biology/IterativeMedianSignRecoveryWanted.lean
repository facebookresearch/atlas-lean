/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ReferenceBasedDifferentialAbundance
public import Mathlib.Basic.Sign.Defs
public import MathlibExt.Probability.Statistics.MidpointMedian
import Batteries.Util.ProofWanted

/-!
# Iterative median-sign recovery of differential components

The inputs to Wang's noiseless procedure are two known compositions, not sample estimates.
The empirical test and its family-wise error bound are separate results.

Under the hypotheses of `noiseless_median_sign_recovery`, every survivor set contains the
nonempty reference set `I₀`. Both compositions are positive on `I₀`, so both renormalizing
sums are positive along this trajectory.

## References

- [S. Wang, *Robust Differential Abundance Test in Compositional Data*
  (§3.1, Theorem 1; proof in §6.8)][wang2022robust].
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.IterativeMedianSignRecovery

open Domains.Biology.Omics.ReferenceBasedDifferentialAbundance

variable {d : ℕ}

/-- **Renormalized difference.** For two real vectors and a finite set `V`, the value at `i` is
`Q₁ i / (∑ j ∈ V, Q₁ j) − Q₂ i / (∑ j ∈ V, Q₂ j)`, with division by zero giving zero.

Source: [S. Wang, *Robust Differential Abundance Test in Compositional Data*
(§§3.1 and 6.8)][wang2022robust]. -/
def renormalizedDifference (Q₁ Q₂ : Fin d → ℝ) (V : Finset (Fin d)) (i : Fin d) : ℝ :=
  Q₁ i / (∑ j ∈ V, Q₁ j) - Q₂ i / (∑ j ∈ V, Q₂ j)

/-- **Discard set.** Discard the indices in `V` whose renormalized differences have a sign
other than the median's sign, treating zero as a distinct sign. Each index contributes one
value, so ties count with multiplicity. Wang specifies a median; this formalization takes the
mean of the two middle values for nonempty even inputs and sets the median of the empty input
to zero.

Source: [S. Wang, *Robust Differential Abundance Test in Compositional Data*
(§3.1, steps (a)–(b))][wang2022robust]. -/
def discarded (Q₁ Q₂ : Fin d → ℝ) (V : Finset (Fin d)) : Finset (Fin d) :=
  let m := (V.val.map (renormalizedDifference Q₁ Q₂ V)).midpointMedian
  V.filter fun i ↦ SignType.sign (renormalizedDifference Q₁ Q₂ V i) ≠ SignType.sign m

/-- **State after `t` updates.** The initial pair of discarded and surviving indices is
`(∅, univ)`. Each update replaces `(U, V)` by `(U ∪ W, V ∖ W)`, where `W` is the discard set
computed on `V` for `Q₁` and `Q₂`. An empty discard leaves the pair unchanged.

Source: [S. Wang, *Robust Differential Abundance Test in Compositional Data*
(§3.1, initialization and step (c))][wang2022robust]. -/
def recoveryState (Q₁ Q₂ : Fin d → ℝ) : ℕ → Finset (Fin d) × Finset (Fin d)
  | 0 => (∅, Finset.univ)
  | t + 1 =>
    let (U, V) := recoveryState Q₁ Q₂ t
    let W := discarded Q₁ Q₂ V
    (U ∪ W, V \ W)

/-- **Noiseless median-sign recovery.** Let `Q₁` and `Q₂` be nonnegative real vectors of
length `d`, each summing to one, with `0 < Q₁ i + Q₂ i` at every index. Suppose `I₀` is a
reference set (some `b > 0` satisfies `Q₁ i = b * Q₂ i` throughout `I₀`) of maximum cardinality
among all reference sets, and `d < 2 * I₀.card`. Write `I₁` for its complement. There is a first
round `t` with empty discard: every earlier discard is nonempty, `t + 1 ≤ I₁.card + 1`, and at
`t` the surviving set is `I₀` and the accumulated discard set is `I₁`. The bound counts the
final empty check.

Source: [S. Wang, *Robust Differential Abundance Test in Compositional Data*
(§3.1, Theorem 1; proof in §6.8)][wang2022robust]. -/
theorem_wanted noiseless_median_sign_recovery (Q₁ Q₂ : Fin d → ℝ) (I₀ : Finset (Fin d))
    (h₁ : ∀ i, 0 ≤ Q₁ i) (h₂ : ∀ i, 0 ≤ Q₂ i) (hs₁ : ∑ i, Q₁ i = 1) (hs₂ : ∑ i, Q₂ i = 1)
    (hpos : ∀ i, 0 < Q₁ i + Q₂ i) (href : IsReferenceSet Q₁ Q₂ I₀)
    (hmax : ∀ J, IsReferenceSet Q₁ Q₂ J → J.card ≤ I₀.card) (hmajority : d < 2 * I₀.card) :
    let I₁ := Finset.univ \ I₀
    ∃ t : ℕ, (∀ s < t, (discarded Q₁ Q₂ (recoveryState Q₁ Q₂ s).2).Nonempty) ∧
      discarded Q₁ Q₂ (recoveryState Q₁ Q₂ t).2 = ∅ ∧ t + 1 ≤ I₁.card + 1 ∧
      (recoveryState Q₁ Q₂ t).2 = I₀ ∧ (recoveryState Q₁ Q₂ t).1 = I₁

end WantedExt.Biology.IterativeMedianSignRecovery

end
