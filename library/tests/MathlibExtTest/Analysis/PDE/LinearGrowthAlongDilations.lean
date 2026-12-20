/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.PDE.LinearGrowthAlongDilations

namespace LinearGrowthAlongDilationsTest

open MetaMathlibExt Real MathlibExt.Analysis.PDE

/-- For example, the curve $x=2e^t$, the characteristic through $(2,0)$, satisfies $x'=x$. -/
example : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * exp t) (2 * exp t) t :=
  (linear_growth_along_dilation_characteristics.1 (fun t => 2 * exp t)).mpr ⟨2, fun _ => rfl⟩

/-- For example, the formula with $F(s)=s$ gives the $C^1$ solution $u(x,t)=x$. -/
example : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ => p 0) Set.univ ∧
    ∀ p : Fin 2 → ℝ, partialDeriv (fun p : Fin 2 → ℝ => p 0) 1 p +
      p 0 * partialDeriv (fun p : Fin 2 → ℝ => p 0) 0 p = p 0 := by
  refine (linear_growth_along_dilation_characteristics.2.1 _).mpr
    ⟨fun s => s, contDiffOn_id, fun x t => ?_⟩
  have h : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [Matrix.cons_val_zero]
  linear_combination (-x) * h

/-- For example, the $C^1$ solution with initial values $x^2$ takes the value $9/2$ at
$(x,t)=(3,\log 2)$. -/
example (u : (Fin 2 → ℝ) → ℝ) (hu : ContDiffOn ℝ 1 u Set.univ)
    (hpde : ∀ p, partialDeriv u 1 p + p 0 * partialDeriv u 0 p = u p)
    (hinit : ∀ x : ℝ, u ![x, 0] = x ^ 2) : u ![3, log 2] = 9 / 2 := by
  rw [(linear_growth_along_dilation_characteristics.2.2 u).mp ⟨hu, hpde, hinit⟩ 3 (log 2),
    exp_neg, exp_log (by norm_num)]
  norm_num

end LinearGrowthAlongDilationsTest
