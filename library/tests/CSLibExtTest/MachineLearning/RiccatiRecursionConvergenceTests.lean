/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.RiccatiRecursionConvergence
import Mathlib.Algebra.Order.Star.Real

open Matrix Filter Topology

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

-- The scalar matrix `c` as a `1 × 1` matrix.
private abbrev sc (c : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := c • 1

-- The zero `1 × 1` matrix is convergent: its only eigenvalue is `0`.
private theorem isConvergent_zero : IsConvergent (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := hv.apply_eq_smul
  simp only [Matrix.map_zero, map_zero, LinearMap.zero_apply] at h
  rcases smul_eq_zero.1 h.symm with h0 | h0
  · simp [h0]
  · exact absurd h0 hv.2

-- The scalar plant `x ↦ 2 x + u` with `C = 1`: stabilizable (`F = -2`) and detectable (`L = -2`).
private theorem stab : IsStabilizable (sc 2) (sc 1) :=
  ⟨sc (-2), by convert isConvergent_zero using 1; ext i j; fin_cases i; fin_cases j; simp⟩

private theorem det : IsDetectable (sc 1) (sc 2) :=
  ⟨sc (-2), by convert isConvergent_zero using 1; ext i j; fin_cases i; fin_cases j; simp⟩

-- With `Q = R = 1`, `p = 2 + √5` solves the algebraic Riccati equation `p = (1 + 5 p) / (1 + p)`.
private theorem fixed :
    riccatiMap (sc 2) (sc 1) ((sc 1)ᵀ * sc 1) (sc 1) (sc (2 + √5)) = sc (2 + √5) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1 + (2 + √5) := by positivity
  ext i j
  fin_cases i; fin_cases j
  simp [riccatiMap]
  field_simp
  nlinarith [h5]

private theorem fixed_psd : (sc (2 + √5)).PosSemidef :=
  PosSemidef.one.smul (by positivity)

-- The theorem for this plant: from every positive semidefinite `M₀` the recursion converges to
-- `2 + √5`, the closed loop at `2 + √5` is convergent, and `2 + √5` is the only positive
-- semidefinite solution.
example (M₀ : Matrix (Fin 1) (Fin 1) ℝ) (hM₀ : M₀.PosSemidef) :
    Tendsto (riccatiCostToGo (sc 2) (sc 1) ((sc 1)ᵀ * sc 1) (sc 1) M₀) atTop (𝓝 (sc (2 + √5))) :=
  ((riccatiCostToGo_tendsto_stabilizing (sc 2) (sc 1) (sc 1) (R := sc 1)
    (by simpa using PosDef.one)).2.1 stab det _ fixed_psd fixed).1 M₀ hM₀

example : IsConvergent (sc 2 - sc 1 * riccatiGain (sc 2) (sc 1) (sc 1) (sc (2 + √5))) :=
  ((riccatiCostToGo_tendsto_stabilizing (sc 2) (sc 1) (sc 1) (R := sc 1)
    (by simpa using PosDef.one)).2.1 stab det _ fixed_psd fixed).2.1

example (P : Matrix (Fin 1) (Fin 1) ℝ) (hP : P.PosSemidef)
    (hfix : riccatiMap (sc 2) (sc 1) ((sc 1)ᵀ * sc 1) (sc 1) P = P) : P = sc (2 + √5) :=
  ((riccatiCostToGo_tendsto_stabilizing (sc 2) (sc 1) (sc 1) (R := sc 1)
    (by simpa using PosDef.one)).2.1 stab det _ fixed_psd fixed).2.2.1 P hP hfix

-- A control: with `C = 0` the pair `(C, A)` is not detectable, and both `0` and `3` are positive
-- semidefinite solutions; the closed loop at `0` is `2`, which is not convergent.
example : riccatiMap (sc 2) (sc 1) ((sc 0)ᵀ * sc 0) (sc 1) (sc 0) = sc 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [riccatiMap]

example : riccatiMap (sc 2) (sc 1) ((sc 0)ᵀ * sc 0) (sc 1) (sc 3) = sc 3 := by
  ext i j
  fin_cases i; fin_cases j
  simp [riccatiMap]
  norm_num

example : ¬ IsConvergent (sc 2 - sc 1 * riccatiGain (sc 2) (sc 1) (sc 1) (sc 0)) := by
  intro h
  have hev : Module.End.HasEigenvalue
      (Matrix.toLin' ((sc 2 - sc 1 * riccatiGain (sc 2) (sc 1) (sc 1) (sc 0)).map
        (RCLike.map ℝ ℂ))) 2 := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => 1)
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩)
    · ext i
      fin_cases i
      simp [riccatiGain, Matrix.mulVec, dotProduct]
    · exact fun h1 => one_ne_zero (congrFun h1 0)
  have := h 2 hev
  norm_num at this

end CSLibExt.MachineLearning.LinearQuadraticRegulator
