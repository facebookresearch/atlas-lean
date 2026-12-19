/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.OrthotropicActiveStrain
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the orthotropic active strain with sheetlet thickening

With the standard basis as fibre, sheetlet and sheetlet-normal directions, $\kappa = 4$ (the
source's value) and a shortening $\xi_f = -1/10$, every hypothesis of `orthotropicActiveStrain`
holds: the coefficients are $\gamma_f = -1/10$, $\gamma_n = -2/5$ and $\gamma_s = 23/27$, and the
active deformation gradient is the diagonal matrix with entries $9/10$, $50/27$ and $3/5$, of
determinant $1$. The general `ActiveStrain.orthotropic` also takes data the realized definition
excludes: with $\xi_f = -1$ and $\kappa = 1$, the product $(1 + \xi_f)(1 + \kappa \xi_f)$ is $0$, so
$\gamma_s = -1$ by the convention for division by zero.
-/

@[expose] public noncomputable section

open Matrix WantedExt.Biology.OrthotropicActiveStrainWanted

namespace DomainsTest.Biology.Physiology.OrthotropicActiveStrain

-- The standard basis of `ℝ³`.
private def e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

private theorem e_orthonormal :
    dotProduct (e 0) (e 0) = 1 ∧ dotProduct (e 1) (e 1) = 1 ∧ dotProduct (e 2) (e 2) = 1 ∧
      dotProduct (e 0) (e 1) = 0 ∧ dotProduct (e 0) (e 2) = 0 ∧ dotProduct (e 1) (e 2) = 0 := by
  simp [e, dotProduct, Fin.sum_univ_three]

-- The active strain at `κ = 4` and `ξf = -1/10`, which meets every hypothesis.
private def strain :=
  orthotropicActiveStrain (e 0) (e 1) (e 2) e_orthonormal (-1 / 10) 4 (by norm_num) (by norm_num)

example : strain.1.γs = 23 / 27 := by
  rw [strain.2.2.2.1, strain.2.1, strain.2.2.1]
  norm_num

-- The active part has determinant `1`, as the source's volume-conservation condition requires.
example : strain.1.FA.det = 1 := by
  rw [strain.2.2.2.2, strain.2.2.2.1, strain.2.1, strain.2.2.1]
  simp [Matrix.det_fin_three, e, vecMulVec, Pi.single_apply]
  norm_num

-- Outside the hypotheses of `orthotropicActiveStrain`: with `ξf = -1` and `κ = 1` the product
-- `(1 + ξf) * (1 + κ * ξf)` is `0`, and `γs = 1 / 0 - 1 = -1`.
example : (ActiveStrain.orthotropic (e 0) (e 1) (e 2) (-1) 1).γs = -1 := by
  simp [ActiveStrain.orthotropic]

end DomainsTest.Biology.Physiology.OrthotropicActiveStrain
