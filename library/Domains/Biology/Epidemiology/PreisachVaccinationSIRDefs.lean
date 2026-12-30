/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PreisachVaccinationSIR

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted

open Set Filter MeasureTheory Metric
open scoped Topology
open Domains.Biology.Epidemiology.PreisachVaccinationSIR

/-- **Relative width of the hysteresis loops.** For a simple periodic input oscillating between `I₁`
and `I₂`, the gap between the descending and ascending branches of the Preisach operator at the
input value `x` is `∬ q` over `{I₁ < α₁ < x < α₂ < I₂}`. The loop width is the supremum, over
`0 ≤ I₁ < I₂ ≤ 1`, of the largest gap divided by `I₂ - I₁`.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, eqs. (21)–(22). -/
noncomputable def loopWidth (q : ℝ × ℝ → ℝ) : ℝ :=
  ⨆ p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1},
    (⨆ x : Icc p.1.1 p.1.2,
      ∫ α in {α : ℝ × ℝ | p.1.1 < α.1 ∧ α.1 < (x : ℝ) ∧ (x : ℝ) < α.2 ∧ α.2 < p.1.2}, q α) /
      (p.1.2 - p.1.1)

/-- **Convex hysteresis loops.** For every `0 ≤ I₁ < I₂ ≤ 1`, the part of the ascending branch that
varies with the input, `x ↦ ∬ q` over `{I₁ < α₁ < α₂ < x}`, is convex on `[I₁, I₂]`, and the varying
part of the descending branch, `x ↦ ∬ q` over `{I₁ < α₁ < x, α₁ < α₂ < I₂}`, is concave on
`[I₁, I₂]`. This is assumption (A): the input-output loop of the Preisach operator for a simple
periodic input between `I₁` and `I₂` has a convex ascending and a concave descending branch.

Source: J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with
vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*,
J. Math. Biol. 83 (2021), article 11, assumption (A) and eq. (17). -/
def HasConvexLoops (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ I₁ I₂ : ℝ, 0 ≤ I₁ → I₁ < I₂ → I₂ ≤ 1 →
    ConvexOn ℝ (Icc I₁ I₂)
        (fun x => ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < α.2 ∧ α.2 < x}, q α) ∧
      ConcaveOn ℝ (Icc I₁ I₂)
        (fun x => ∫ α in {α : ℝ × ℝ | I₁ < α.1 ∧ α.1 < x ∧ α.1 < α.2 ∧ α.2 < I₂}, q α)

end WantedExt.Biology.Epidemiology.PreisachVaccinationSIRWanted
