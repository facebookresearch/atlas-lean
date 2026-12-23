/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.DriftDiffusion

/-!
# In a drift-diffusion model, accuracy moves with the boundary

The definitions are in `Domains.Economics.DriftDiffusion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Economics.DriftDiffusion

/-- **In a drift-diffusion model, accuracy moves with the boundary.** Let `B` be a standard
Brownian motion, `α > 0`, `δ ≠ 0` (the correct choice is `l` if `δ > 0` and `r` if `δ < 0`), and
`b` a continuous boundary whose hitting time `τ = inf {t ≥ 0 : |δ t + α √2 B_t| ≥ b(t)}` is finite
almost surely. Suppose the choice process `P(δ, α, b)` of the DDM has full support and
decision-time densities `gL` and `gR` as in `HasDecisionTimeDensities`. Then `P(δ, α, b)` displays
increasing, decreasing or constant accuracy if and only if `b` is increasing, decreasing or
constant, respectively.

The densities and full support are assumed, as on the page; the source's proof takes the density
of the decision time as given, and its standing assumptions include full support and finiteness of
`τ` almost surely (footnote 13). Lean does not need the finiteness hypothesis `_hτ`: it follows
from `hsupp` and `hg`, because an infinite `τ` is read as time `0` and `P(δ, α, b)` puts no mass
at time `0`. Monotonicity of the continuous `b` on `[0, ∞)` is the same as on `(0, ∞)`, where the
accuracy is defined.

Source: [D. Fudenberg, P. Strack and T. Strzalecki, *Speed, accuracy, and the optimal timing of
choices* (Section I.B, p. 3656, Theorem 1, and the Appendix, proof of Theorem
1)][fudenberg2018speed]. -/
public theorem_wanted ddm_accuracy_iff_boundary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {δ α : ℝ} (hδ : δ ≠ 0) (hα : 0 < α) {b : ℝ≥0 → ℝ} (hb : Continuous b)
    (_hτ : ∀ᵐ ω ∂P, ddmHittingTime B δ α b ω ≠ ⊤)
    (hsupp : (ddmChoiceProcess P B δ α b).IsOpenPosMeasure) {gL gR : ℝ≥0 → ℝ}
    (hg : HasDecisionTimeDensities (ddmChoiceProcess P B δ α b) gL gR) :
    (HasIncreasingAccuracy (accuracy (decide (0 < δ)) gL gR) ↔ Monotone b) ∧
      (HasDecreasingAccuracy (accuracy (decide (0 < δ)) gL gR) ↔ Antitone b) ∧
      (HasConstantAccuracy (accuracy (decide (0 < δ)) gL gR) ↔ ∃ c : ℝ, ∀ t, b t = c)

end Domains.Economics.DriftDiffusion
