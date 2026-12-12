/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/EgyptianFractions.lean` (OpenAI, openai/math at
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source file and the applicable license files name no copyright holder or authors.
Authors: OpenAI (project attribution in lean/formalization.yaml).
Adapted portions: the definitions `exactExpansionDenominators` and `leastMissingDenominator`
and the statement of `least_missing_denominator_spec`. No proof was adapted.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
import MathlibExt.NumberTheory.ShortEgyptianFractions

/-!
# The least denominator missing from exact-length expansions

For every natural length `k`, consider strictly increasing `k`-tuples of positive integer
denominators whose reciprocal sum in `ℚ` is `1`. The set of integers at least `2` that occur
in such a tuple is finite, and the least integer at least `2` that does not occur is at most
`1 + k ^ (2 ^ (k - 1))` for `k ≥ 1`. At length zero every integer at least `2` is missing.

## References

* OpenAI, [`OAI.Problem337.missing_denominator_semantics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L98-L104),
  with its sets and infimum on lines 35–43.
* OpenAI, [*Short Egyptian fractions*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Short-Egyptian-fractions-September-25-2026/Short-Egyptian-fractions-September-25-2026.pdf),
  preprint, September 25, 2026, §6, p. 24, the pointwise bound in the proof of Corollary 1.2.
-/

@[expose] public section

open scoped BigOperators

namespace EgyptianFraction

/-- **Denominators occurring at exact length.** The set $D(k)$ of natural numbers $m \ge 2$
occurring in a strictly increasing $k$-tuple of positive integer denominators whose reciprocal
sum in $\mathbb Q$ is $1$. A tuple may use denominator $1$, but $D(k)$ does not record it. -/
def exactExpansionDenominators (k : ℕ) : Set ℕ :=
  Set.Ici 2 ∩ {m | ∃ a : Fin k → ℕ,
    StrictMono a ∧ (∀ i, 1 ≤ a i) ∧ (∑ i, (1 : ℚ) / a i) = 1 ∧ m ∈ Set.range a}

/-- **Least missing denominator.** The natural infimum $v(k)$ of the integers $m \ge 2$ that
are not in `exactExpansionDenominators k`. -/
noncomputable def leastMissingDenominator (k : ℕ) : ℕ :=
  sInf (Set.Ici 2 \ exactExpansionDenominators k)

/-- **The least denominator missing from exact-length expansions.** For every natural $k$,
let $D(k)$ be the set of integers at least $2$ occurring in strictly increasing $k$-tuples of
positive integer denominators with rational reciprocal sum $1$. Denominator $1$ is allowed in
a tuple but is not recorded in $D(k)$. Then $D(k)$ is finite, an integer $m \ge 2$ outside it
exists, and the natural infimum $v(k)$ of such integers is itself at least $2$ and outside
$D(k)$. Every $m$ with $2 \le m < v(k)$ belongs to $D(k)$. The empty length $k=0$ is included;
for $k \ge 1$ the bound is $v(k) \le 1 + k^{2^{k-1}}$.

Source: OpenAI, [`OAI.Problem337.missing_denominator_semantics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L98-L104). -/
theorem least_missing_denominator_spec (k : ℕ) :
    (exactExpansionDenominators k).Finite ∧
    (Set.Ici 2 \ exactExpansionDenominators k).Nonempty ∧
    2 ≤ leastMissingDenominator k ∧ leastMissingDenominator k ∉ exactExpansionDenominators k ∧
    (∀ m : ℕ, 2 ≤ m → m < leastMissingDenominator k → m ∈ exactExpansionDenominators k) ∧
    (1 ≤ k → leastMissingDenominator k ≤ 1 + k ^ (2 ^ (k - 1))) := by
  let B := k ^ (2 ^ (k - 1))
  have hsubset (hk : 1 ≤ k) : exactExpansionDenominators k ⊆ Set.Icc 2 B := by
    rintro m ⟨hm, a, hmono, hpos, hsum, i, rfl⟩
    have hi : i.val ≤ k - 1 := by
      have := i.isLt
      omega
    exact ⟨hm, (denominator_le_pow_in_expansion_one hpos hmono hsum i).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hi))⟩
  have hnext (hk : 1 ≤ k) : 1 + B ∈ Set.Ici 2 \ exactExpansionDenominators k := by
    have hB : 0 < B := Nat.pow_pos (by omega)
    refine ⟨Set.mem_Ici.mpr (by omega), fun hm ↦ ?_⟩
    have := (hsubset hk hm).2
    omega
  have ⟨hfinite, hmissing⟩ : (exactExpansionDenominators k).Finite ∧
      (Set.Ici 2 \ exactExpansionDenominators k).Nonempty := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hzero : exactExpansionDenominators 0 = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro m ⟨_, _, _, _, _, i, _⟩
        exact i.elim0
      rw [hzero]
      exact ⟨Set.finite_empty, ⟨2, by simp⟩⟩
    · exact ⟨(Set.finite_Icc 2 B).subset (hsubset hk), ⟨1 + B, hnext hk⟩⟩
  have hv : leastMissingDenominator k ∈ Set.Ici 2 \ exactExpansionDenominators k :=
    Nat.sInf_mem hmissing
  refine ⟨hfinite, hmissing, hv.1, hv.2, ?_, fun hk ↦ Nat.sInf_le (hnext hk)⟩
  intro m hm hlt
  by_contra hnot
  have hmem : m ∈ Set.Ici 2 \ exactExpansionDenominators k := ⟨hm, hnot⟩
  exact (not_le_of_gt hlt) (Nat.sInf_le hmem)

end EgyptianFraction
