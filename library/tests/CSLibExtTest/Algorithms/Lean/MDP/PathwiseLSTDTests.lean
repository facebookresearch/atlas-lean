/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.PathwiseLSTD

/-!
# Tests for pathwise LSTD

* The shift on a path of three states: `(1, 2, 3) ↦ (2, 3, 0)`.
* Features spanning the whole space: the pathwise LSTD solution is the fixed point of
  `v ↦ r + γ P̂ v`, the discounted return along the path.
* The normal equations are solvable for any features, even zero features.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PathwiseLSTD

open Cslib.Algorithms.Lean.PathwiseLSTD

example : pathShift 2 (WithLp.toLp 2 ![1, 2, 3]) = WithLp.toLp 2 ![2, 3, 0] := by
  ext t
  fin_cases t <;> simp [pathShift_apply]

-- With `F` the whole space, the projection is the identity.
example {n : ℕ} (r : EuclideanSpace ℝ (Fin (n + 1))) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ u : EuclideanSpace ℝ (Fin (n + 1)), r + γ • pathShift n u = u := by
  obtain ⟨-, u, -, hfix, -⟩ := pathwiseLSTD_fixedPoint (d := 0) ⊤ r hγ0 hγ1
  exact ⟨u, by simpa [Submodule.starProjection_top] using hfix⟩

-- With the zero feature matrix, `α = 0` solves the normal equations.
example {n d : ℕ} (r : EuclideanSpace ℝ (Fin (n + 1))) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ α : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin (0 : Matrix (Fin (n + 1)) (Fin d) ℝ).transpose
        (Matrix.toEuclideanLin 0 α - r - γ • pathShift n (Matrix.toEuclideanLin 0 α)) = 0 := by
  obtain ⟨-, u, -, -, -, -, h⟩ :=
    pathwiseLSTD_fixedPoint (d := d) (LinearMap.range (Matrix.toEuclideanLin
      (0 : Matrix (Fin (n + 1)) (Fin d) ℝ))) r hγ0 hγ1
  obtain ⟨⟨α, hα⟩, hnormal⟩ := h 0 rfl
  exact ⟨α, (hnormal α).2 hα⟩

end CSLibExtTest.Algorithms.Lean.MDP.PathwiseLSTD
