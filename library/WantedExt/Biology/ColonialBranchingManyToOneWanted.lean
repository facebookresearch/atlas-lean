/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.ColonialBranchingManyToOne
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Path-space change of measure for a colonial branching diffusion

These are continuous-time targets for two explicitly generated dynamics. Tests take nonnegative
extended-real values so that expectations need not be finite. The entire finite-horizon
population history is observable; the second result also observes the ancestral resource path.
-/

@[expose] public section

namespace Domains.Biology.ColonialBranching

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- From a nonempty finite population of positive masses, fix a time `t ≥ 0`, positive model
parameters `a, μ, λ, σ, δ`, an interior split-fraction law, and a continuous-path law `W` whose
evaluation process is standard Brownian motion. For every nonnegative measurable test `F` of
the terminal trait and population trajectory through `t`, its uniform-colony expectation (zero
after extinction) equals `R₀ exp((a−μ)t)` times the single-spine expectation of `F/(Ŷₜ N̂ₜ)`.
The uniform conditional average is written explicitly as the sum of `F/Nₜ`. Under the spinal
law the founder and successor are resource-biased, the spine does not die and the two drift
corrections are those of (2.1)–(2.2).
Sources: Billiard, Medous & Smadi, “Spinal study of a population model for colonial species with
interactions and environmental noise”, doi:10.1016/j.spa.2026.104923, Theorem 2.1, (2.5). -/
theorem_wanted uniform_colony_path_formula (p : Dynamics) (W : Measure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t (b : C(ℝ≥0, ℝ)) => b t) W) (t : ℝ≥0)
    (x : Set.Ioi (0 : ℝ)) (others : List (Set.Ioi (0 : ℝ)))
    (F : ℝ × (Set.Iic t → Measure ℝ) → ℝ≥0∞) (hF : Measurable F) :
    let xs := x :: others
    pathPayoff p W t xs false (fun y ν n => F (y t, fun s => ν s.val) / n) =
      ENNReal.ofReal ((xs.map Subtype.val).sum * Real.exp ((p.growth.val - p.death.val) * t)) *
        pathPayoff p W t xs true (fun y ν n =>
          F (y t, fun s => ν s.val) / (ENNReal.ofReal (y t) * n))

/-- With nonempty finite positive initial masses, `t ≥ 0`, positive `a, μ, λ, σ, δ`, an
interior split-fraction law and a continuous Wiener path law `W`, let `f` be any nonnegative
measurable test of the ancestral resource and population paths through `t`. Its expected sum
over living colonies (zero at extinction) equals `R₀ exp((a−μ)t)` times the spinal expectation
of `f/Ŷₜ`. Both laws use the same split rates, share law and noise covariance; only the marked
law protects a colony from death, biases its succession, and adds the spinal drifts.
Sources: Billiard, Medous & Smadi, “Spinal study of a population model for colonial species with
interactions and environmental noise”, doi:10.1016/j.spa.2026.104923, Corollary 2.2, (2.6). -/
theorem_wanted many_to_one_path_formula (p : Dynamics) (W : Measure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t (b : C(ℝ≥0, ℝ)) => b t) W) (t : ℝ≥0)
    (x : Set.Ioi (0 : ℝ)) (others : List (Set.Ioi (0 : ℝ)))
    (f : (Set.Iic t → ℝ) × (Set.Iic t → Measure ℝ) → ℝ≥0∞) (hf : Measurable f) :
    let xs := x :: others
    pathPayoff p W t xs false (fun y ν _ => f (fun s => y s.val, fun s => ν s.val)) =
      ENNReal.ofReal ((xs.map Subtype.val).sum * Real.exp ((p.growth.val - p.death.val) * t)) *
        pathPayoff p W t xs true (fun y ν _ =>
          f (fun s => y s.val, fun s => ν s.val) / ENNReal.ofReal (y t))

end Domains.Biology.ColonialBranching
