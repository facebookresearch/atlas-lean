/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.CliffordAlgebra.HyperbolicPlaneMatrix
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

open scoped Matrix
open CliffordAlgebra

namespace MathlibExtTest.LinearAlgebra.CliffordAlgebra.HyperbolicPlaneMatrix

-- The same isomorphism distinguishes the positive and negative directions of the plane.
example {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) :
    let S := Q.prod ((QuadraticMap.sq (R := ℝ)).prod (-QuadraticMap.sq (R := ℝ)))
    ∃ e : CliffordAlgebra S ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q),
      e (ι S (0, 1, 0)) = !![0, 1; 1, 0] ∧ e (ι S (0, 0, 1)) = !![0, 1; -1, 0] := by
  obtain ⟨e, h⟩ := exists_equiv_matrix_of_hyperbolic_plane Q
  exact ⟨e, by simpa using h 0 1 0, by simpa using h 0 0 1⟩

-- Degenerate case: an original null generator still survives as a nonzero square-zero matrix.
example :
    let Q : QuadraticForm ℝ ℝ := 0
    let S := Q.prod ((QuadraticMap.sq (R := ℝ)).prod (-QuadraticMap.sq (R := ℝ)))
    ∃ e : CliffordAlgebra S ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q),
      e (ι S (1, 0, 0)) ≠ 0 ∧ (e (ι S (1, 0, 0))) ^ 2 = 0 := by
  intro Q S
  obtain ⟨e, h⟩ := exists_equiv_matrix_of_hyperbolic_plane Q
  refine ⟨e, ?_, ?_⟩
  · intro hz
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q) => M 0 0)
      ((h 1 0 0).symm.trans hz)
    change ExteriorAlgebra.ι ℝ (1 : ℝ) = 0 at h00
    exact one_ne_zero ((ExteriorAlgebra.ι_eq_zero_iff (R := ℝ) (1 : ℝ)).mp h00)
  · rw [← map_pow, pow_two, ι_sq_scalar]
    simp [S, Q, QuadraticMap.prod_apply, QuadraticMap.sq_apply]

end MathlibExtTest.LinearAlgebra.CliffordAlgebra.HyperbolicPlaneMatrix
