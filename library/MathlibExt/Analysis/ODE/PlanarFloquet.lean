/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The two planar Floquet multipliers

A returning nonzero solution of a planar variational equation supplies the unit multiplier.
Liouville's formula then identifies the other root, counted with multiplicity.
-/

@[expose] public section

open Matrix Polynomial
open MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted

namespace PlanarFloquet

/-- The characteristic polynomial of the principal fundamental matrix `Φ` at `T` factors as
`(X - 1) (X - exp (∫₀ᵀ tr A))`. The two roots need not be distinct.

* `A(t)` is a continuous real two-by-two matrix on the whole real line.
* `v' = A v` at every real time.
* `v(0) ≠ 0`.
* `v(T) = v(0)`.

The principal matrix satisfies `Φ(0) = I` and `Φ' = A Φ`.

Sources: C. Kuehn and T. Gross, *Nonlocal Generalized Models of Predator-Prey Systems*,
arXiv:1105.3662, §2.2, (13)–(15). Only return of the solution, not global periodicity, is needed. -/
theorem exists_fundamental_charpoly {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Continuous A) {v : ℝ → Fin 2 → ℝ} {T : ℝ} (hn : v 0 ≠ 0) (hr : v T = v 0)
    (hv : ∀ t, HasDerivAt v ((A t).mulVec (v t)) t) :
    ∃ Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Φ 0 = 1 ∧
      (∀ t, HasDerivAt Φ (A t * Φ t) t) ∧
      (Φ T).charpoly = (X - 1) * (X - C (Real.exp (∫ t in 0..T, (A t).trace))) := by
  obtain ⟨Φ, h0, hΦ, _, hsol⟩ := fundamental_matrix_linear_system A 0 hA
  obtain ⟨x, _, _, hx, hu⟩ := hsol (v 0)
  have hfix : (Φ T).mulVec (v 0) = v 0 :=
    (hx T).symm.trans ((congrFun (hu v rfl hv) T).symm.trans hr)
  have hroot : (Φ T).charpoly.eval 1 = 0 := by
    rw [Matrix.eval_charpoly, map_one, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨v 0, hn, by simp [Matrix.sub_mulVec, hfix]⟩
  rw [Matrix.charpoly_fin_two] at hroot
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, one_pow, mul_one] at hroot
  have htr : (Φ T).trace = 1 + (Φ T).det := by linarith
  have hdet := fundamental_matrix_liouville_det A 0 hA Φ h0 hΦ T
  rw [h0, Matrix.det_one, one_mul] at hdet
  refine ⟨Φ, h0, hΦ, ?_⟩
  rw [Matrix.charpoly_fin_two, htr, hdet, map_add, map_one]
  ring

end PlanarFloquet
