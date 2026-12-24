/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.QuadrantGoursat
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set MathlibExt.Analysis.Goursat
open MathlibExt.Probability.FokkerPlanck (pderiv)

-- Linear traces with the same nonzero corner value give a solution in the interior.
example (p : Fin 2 → ℝ) (hx : 0 < p 0) (hy : 0 < p 1) :
    pderiv 1 (pderiv 0 (fun q : Fin 2 → ℝ => q 0 + 1 + (q 1 + 1) - 1)) p = 0 := by
  have h := (quadrant_goursat (fun x => x + 1) (fun y => y + 1)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).2 rfl
  simpa only [zero_add] using h.2.2.1 p ⟨hx, hy⟩

-- Even without imposing any trace at the origin, incompatible constants are impossible.
example (W : (Fin 2 → ℝ) → ℝ)
    (hc : ContinuousOn W {p | 0 ≤ p 0 ∧ 0 ≤ p 1})
    (hd : ContDiffOn ℝ 2 W {p | 0 < p 0 ∧ 0 < p 1})
    (hm : ∀ p : Fin 2 → ℝ, 0 < p 0 ∧ 0 < p 1 → pderiv 1 (pderiv 0 W) p = 0)
    (hx : ∀ x : ℝ, 0 < x → W ![x, 0] = 0) (hy : ∀ y : ℝ, 0 < y → W ![0, y] = 1) : False := by
  have h := quadrant_goursat (fun _ => 0) (fun _ => 1) continuousOn_const continuousOn_const
    contDiffOn_const contDiffOn_const
  exact zero_ne_one (h.1 W ⟨hc, hd, hm, hx, hy⟩).1
