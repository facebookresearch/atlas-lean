/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # Dominant singularities of a Taylor series -/

@[expose] public section

namespace FormalMultilinearSeries

/-- A dominant singularity of the Taylor series `p` at the origin is a point `ζ` on its
circle of convergence that admits no holomorphic continuation. The radius of convergence
must be positive and finite: zero and infinity both have real image zero under `toReal`.
A continuation is a holomorphic `g` on some open disc of positive radius about `ζ` agreeing
with the sum `p.sum` at every point of that disc inside the convergence disc. No agreement
is required at points outside the convergence disc.

Sources: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press, 2009, §IV.3.1, Definition IV.4, p. 239, and p. 242,
https://ac.cs.princeton.edu/home/AC.pdf; Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition, §3.2, Definition 3.3,
p. 79, https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
noncomputable def IsDominantSingularity (p : FormalMultilinearSeries ℂ ℂ ℂ) (ζ : ℂ) : Prop :=
  let r := p.radius.toReal
  0 < r ∧ ‖ζ‖ = r ∧
    ¬ ∃ (ε : ℝ) (g : ℂ → ℂ), 0 < ε ∧ AnalyticOnNhd ℂ g (Metric.ball ζ ε) ∧
      Set.EqOn g p.sum (Metric.ball ζ ε ∩ Metric.ball 0 r)

end FormalMultilinearSeries
