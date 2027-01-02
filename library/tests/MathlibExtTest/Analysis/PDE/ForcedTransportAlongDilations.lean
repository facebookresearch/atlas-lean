/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.PDE.ForcedTransportAlongDilations

namespace ForcedTransportAlongDilationsTest

open MetaMathlibExt Real MathlibExt.Analysis.PDE

/-- For example, the point $x=6$ at time $t=\log 2$ lies on the characteristic with label $3$. -/
example : (3 : ℝ) = 6 * exp (-log 2) := by
  rw [← (forced_transport_along_dilation_characteristics.2.1 3 (log 2) 6).mp]
  rw [exp_log (by norm_num)]
  norm_num

/-- For example, $u(x,t)=x(t-1+e^{-t})$ is a $C^1$ solution with $u(x,0)=0$. -/
example : let u : (Fin 2 → ℝ) → ℝ := fun p => p 0 * (p 1 - 1 + exp (-(p 1)))
    ContDiffOn ℝ 1 u Set.univ ∧ (∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = p 0 * p 1) ∧
      ∀ x : ℝ, u ![x, 0] = 0 :=
  (forced_transport_along_dilation_characteristics.2.2.2 _).mpr fun x t => by simp

/-- For example, the curve $x=3e^t$ is the characteristic with label $3$. -/
example :
    IsIntegralCurve (fun t : ℝ => 3 * exp t) (fun _ x => x) ∧ (fun t : ℝ => 3 * exp t) 0 = 3 :=
  (forced_transport_along_dilation_characteristics.1 (fun t => 3 * exp t) 3).mpr fun _ => rfl

end ForcedTransportAlongDilationsTest
