/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.CoalescingBrownian
public import MathlibExt.Probability.CoalescingBrownianSpectrumTotalLengthWeakLaw
public import MathlibExt.Probability.CoalescingBrownianSpectrumEdgeBranchMean
public import MathlibExt.Probability.CoalescingBrownianSpectrumEdgeLengthNegligible

/-!
# A weak law for lengths of coalescing Brownian paths

The geometry acts on the independent paths *before* coalescence. The two infinite means
belong only to the ends of the line. In either geometry the weak law concerns a fixed
positive size class and elapsed time, not the expectation of the total or an observed count.

Source: Y. Shuai, “The site frequency spectrum for coalescing Brownian motion”,
*Stochastic Processes and their Applications* 180 (2025), 104521,
[doi:10.1016/j.spa.2024.104521](https://doi.org/10.1016/j.spa.2024.104521).
Numbering below is that of [arXiv:2308.07533v1](https://arxiv.org/abs/2308.07533v1).

Proved targets (`totalLength_weakLaw`) are re-exported via the module header above.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace ProbabilityTheory.CoalescingBrownian

/-- For `0 < m < n`, each proper run length agrees almost everywhere with a measurable
function. The total length of the size class is finite almost surely. These are regularity
properties of the lengths in §1.3, not assertions about the finiteness of their means. -/
theorem_wanted properLength_regular {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (D : Drivers n P) (g : Geometry)
    (hm : 0 < m) (hmn : m < n) :
    (∀ i : ℕ, AEMeasurable (D.branchLength g i m) P) ∧
      ∀ᵐ ω ∂P, D.totalLength g m ω ≠ ⊤

end ProbabilityTheory.CoalescingBrownian
