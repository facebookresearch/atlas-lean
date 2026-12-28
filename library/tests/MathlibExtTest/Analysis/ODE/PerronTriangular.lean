/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.PerronTriangular
import Mathlib.Tactic.NormNum

/-! # Time and state derivatives in Perron's example -/

open MathlibExt.Analysis.ODE

namespace MathlibExtTest.Analysis.ODE.PerronTriangular

-- At any state the entire remainder lies in the second component.
example (α : ℝ) (t : Set.Ioi (0 : ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    perronTriangularField α t x - fderiv ℝ (perronTriangularField α t) 0 x =
      !₂[0, x 0 ^ 2] := by
  rw [(perronTriangularField_linearization α t).2.2 x, PiLp.ext_iff, Fin.forall_fin_two]
  simp [perronTriangularField]

-- The diagonal entry equals the constant term plus the time derivative of the phase.
example (α : ℝ) (t : Set.Ioi (0 : ℝ)) :
    fderiv ℝ (perronTriangularField α t) 0 !₂[0, 1] 1 =
      -2 * α + deriv perronPhase (t : ℝ) := by
  obtain ⟨hh, _, hL⟩ := perronTriangularField_linearization α t
  rw [hL, hh.deriv]
  simp [add_assoc]

-- A negative parameter, a negative first coordinate and nonzero quadratic forcing.
example :
    let t : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
    perronTriangularField (-1) t !₂[-2, 3] = !₂[-2, 13] ∧
      fderiv ℝ (perronTriangularField (-1) t) 0 !₂[-2, 3] = !₂[-2, 9] := by
  intro t
  rw [(perronTriangularField_linearization (-1) t).2.2]
  norm_num [t, perronTriangularField, PiLp.ext_iff, Fin.forall_fin_two]

-- At a positive time below one the sine term contributes with a negative sign.
example :
    HasDerivAt perronPhase (-1) (Real.exp (-(Real.pi / 2))) ∧
      perronPhase (Real.exp (-(Real.pi / 2))) = -Real.exp (-(Real.pi / 2)) := by
  let t : Set.Ioi (0 : ℝ) := ⟨Real.exp (-(Real.pi / 2)), Real.exp_pos _⟩
  constructor
  · simpa [t] using (perronTriangularField_linearization 0 t).1
  · simp [perronPhase]

end MathlibExtTest.Analysis.ODE.PerronTriangular
