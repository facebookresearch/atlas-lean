/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShortEgyptianFractions.LeastMissingDenominator

/-!
# Computing exact expansion denominators

To check whether a natural number at least two occurs in a strictly increasing tuple whose
rational reciprocal sum is one, it suffices to check positivity at the first coordinate, if
there is one. To compute the first missing denominator, it suffices to rule out a candidate
at least two and show that every eligible denominator below it occurs.
-/

public section

open scoped BigOperators

namespace EgyptianFraction

/-- **Denominator membership via the first coordinate.** A natural number $m$ belongs to
$D(k)$ exactly when $m \ge 2$ and it occurs in a strictly increasing natural $k$-tuple whose
rational reciprocal sum is $1$ and whose first coordinate is at least $1$ if $k>0$. When $k=0$
there is no coordinate that could witness occurrence. -/
theorem mem_exactExpansionDenominators_iff {k m : ℕ} :
    m ∈ exactExpansionDenominators k ↔
      2 ≤ m ∧ ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ h : 0 < k, 1 ≤ a ⟨0, h⟩) ∧
        (∑ i, (1 : ℚ) / a i) = 1 ∧ ∃ i, a i = m := by
  constructor
  · rintro ⟨hm, a, hmono, hpos, hsum, i, hi⟩
    exact ⟨hm, a, hmono, fun h ↦ hpos ⟨0, h⟩, hsum, i, hi⟩
  · rintro ⟨hm, a, hmono, hfirst, hsum, i, hi⟩
    refine ⟨hm, a, hmono, ?_, hsum, i, hi⟩
    intro j
    exact (hfirst (Nat.zero_lt_of_lt j.isLt)).trans (hmono.monotone (Nat.zero_le j.val))

/-- **Compute the least missing denominator from a gap.** For a natural length $k$, if
$m \ge 2$ is absent from $D(k)$ and every denominator in $[2,m)$ belongs to $D(k)$, then
$v(k)=m$. -/
theorem leastMissingDenominator_eq_of_gap {k m : ℕ} (hm : 2 ≤ m)
    (hmissing : m ∉ exactExpansionDenominators k)
    (hcovered : Set.Ico 2 m ⊆ exactExpansionDenominators k) : leastMissingDenominator k = m := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hm, hmissing⟩, ?_⟩
  rintro n ⟨hn, hnot⟩
  exact le_of_not_gt fun hlt ↦ hnot (hcovered ⟨hn, hlt⟩)

end EgyptianFraction
