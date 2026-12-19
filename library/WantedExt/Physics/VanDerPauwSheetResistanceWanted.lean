/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Unique sheet resistance from two van der Pauw resistances -/

open Filter Topology Set

namespace WantedExt.Physics

open Real

/-- Let `R_A, R_B > 0` be the two four-probe resistances of the van der Pauw method for a thin
sample with four contacts in cyclic order, and let `F x = exp (-π * R_A / x) + exp (-π * R_B / x)`
for `x > 0`. Then:

1. `F` is continuous and strictly increasing on `(0, ∞)`, `F x → 0` as `x → 0⁺` and `F x → 2` as
   `x → ∞`, and there is exactly one `R_s > 0` with `F R_s = 1`, the sheet resistance of the van
   der Pauw equation;
2. every such `R_s` satisfies `R_s ≤ π * (R_A + R_B) / (2 * log 2)`, with equality if and only if
   `R_A = R_B`, and then `R_s = π * R_A / log 2`;
3. `R_s ≥ π * min R_A R_B / log 2`, with equality if and only if `R_A = R_B`.

Source: K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, *Determination of topological
properties of thin samples by the van der Pauw method*, arXiv:1905.09775v1 (2019), Eq. (2) and the
definition of sheet resistance beside it. -/
public theorem_wanted vanDerPauw_sheetResistance {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) :
    let F : ℝ → ℝ := fun x => exp (-π * R_A / x) + exp (-π * R_B / x)
    (ContinuousOn F (Ioi 0) ∧ StrictMonoOn F (Ioi 0) ∧ Tendsto F (𝓝[>] 0) (𝓝 0) ∧
      Tendsto F atTop (𝓝 2) ∧ ∃! Rs : ℝ, 0 < Rs ∧ F Rs = 1) ∧
    (∀ Rs : ℝ, 0 < Rs → F Rs = 1 →
      Rs ≤ π * (R_A + R_B) / (2 * log 2) ∧ (Rs = π * (R_A + R_B) / (2 * log 2) ↔ R_A = R_B) ∧
        (R_A = R_B → Rs = π * R_A / log 2)) ∧
    ∀ Rs : ℝ, 0 < Rs → F Rs = 1 →
      π * min R_A R_B / log 2 ≤ Rs ∧ (Rs = π * min R_A R_B / log 2 ↔ R_A = R_B)

end WantedExt.Physics
