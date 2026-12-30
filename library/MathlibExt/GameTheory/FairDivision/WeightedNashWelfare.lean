/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareSource

/-!
# Maximum weighted Nash welfare allocations

Agents with weights `w i` value indivisible goods additively. The weighted Nash welfare of an
allocation on a set `S` of agents is the product, over the agents `i` of `S`, of the value of
`i`'s bundle raised to the power `w i`. A maximum weighted Nash welfare allocation fixes a largest
set of agents that can simultaneously receive bundles of positive value (`IsLargestPositiveSet`)
and maximizes the weighted Nash welfare on that set among the allocations that give each of its
agents a bundle of positive value.

## Main definitions

* `weightedNashWelfare v w S A`: the weighted Nash welfare of `A` on `S`.
* `IsMWNWAllocation v w S A`: `A` is a maximum weighted Nash welfare allocation for the largest
  set `S`.

## References

* [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in Indivisible
  Item Allocation* (§2)][chakraborty2021weighted]
-/

public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*} [Fintype γ] [DecidableEq ι]

/-- **Weighted Nash welfare on a set of agents.** For valuations `v` and weights `w`, the weighted
Nash welfare of the allocation `A` on the set `S` of agents is
$\prod_{i \in S} v_i(A_i)^{w_i}$, where $v_i(A_i)$ is the value of `i`'s bundle under `A` and the
power is the real power (`Real.rpow`).

Source: [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in
Indivisible Item Allocation* (§2, the weighted Nash welfare WNW)][chakraborty2021weighted]. -/
noncomputable def weightedNashWelfare (v : ι → γ → ℝ) (w : ι → ℝ) (S : Finset ι)
    (A : γ → ι) : ℝ :=
  ∏ i ∈ S, value v A i ^ w i

/-- **Maximum weighted Nash welfare allocation.** For valuations `v`, weights `w` and a largest
set `S` of agents that can simultaneously receive bundles of positive value
(`IsLargestPositiveSet v S`; several such sets may exist), the allocation `A` is a maximum
weighted Nash welfare (MWNW) allocation for `S` when it gives every agent of `S` a bundle of
positive value and its weighted Nash welfare on `S` is at least that of every allocation that
gives every agent of `S` a bundle of positive value.

Source: [M. Chakraborty, A. Igarashi, W. Suksompong and Y. Zick, *Weighted Envy-Freeness in
Indivisible Item Allocation* (§2, the definition of MWNW allocations, and footnote
3)][chakraborty2021weighted]. -/
def IsMWNWAllocation (v : ι → γ → ℝ) (w : ι → ℝ) (S : Finset ι) (A : γ → ι) : Prop :=
  IsLargestPositiveSet v S ∧ (∀ i ∈ S, 0 < value v A i) ∧
    ∀ B : γ → ι, (∀ i ∈ S, 0 < value v B i) →
      weightedNashWelfare v w S B ≤ weightedNashWelfare v w S A

/-- The weighted Nash welfare of `A` on `S` is the product over `S` of the values of the bundles
raised to the weights.

Source: derived here. -/
theorem weightedNashWelfare_def (v : ι → γ → ℝ) (w : ι → ℝ) (S : Finset ι) (A : γ → ι) :
    weightedNashWelfare v w S A = ∏ i ∈ S, value v A i ^ w i := by
  rw [weightedNashWelfare]

/-- `A` is a maximum weighted Nash welfare allocation for `S` exactly when `S` is a largest set of
agents with bundles of positive value, `A` gives every agent of `S` a bundle of positive value,
and no allocation that does the same has a larger weighted Nash welfare on `S`.

Source: derived here. -/
theorem isMWNWAllocation_iff (v : ι → γ → ℝ) (w : ι → ℝ) (S : Finset ι) (A : γ → ι) :
    IsMWNWAllocation v w S A ↔
      IsLargestPositiveSet v S ∧ (∀ i ∈ S, 0 < value v A i) ∧
        ∀ B : γ → ι, (∀ i ∈ S, 0 < value v B i) →
          weightedNashWelfare v w S B ≤ weightedNashWelfare v w S A := by
  rw [IsMWNWAllocation]

end MathlibExt.GameTheory.FairDivision.Indivisible
