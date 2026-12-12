/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.IsotropicSchmidtNumber

open Matrix PhyslibExt.QuantumInfo.IsotropicSchmidt
open scoped Matrix

namespace PhyslibExtTest.QuantumInfo.IsotropicSchmidtNumber

/-- The first overlap where Schmidt number two reaches its upper endpoint for qutrits. -/
private noncomputable abbrev boundary : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by constructor <;> norm_num⟩
/-- An overlap on the rank-three side of that boundary. -/
private noncomputable abbrev above : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by constructor <;> norm_num⟩

-- A qutrit pair needs Schmidt rank exactly two at F=2/3. Just above that threshold, it
-- needs rank three, rather than merely a different ensemble of rank-two kets.
example : HasSchmidtNumberLE (isotropic 3 (by decide) boundary) 2 ∧
    ¬HasSchmidtNumberLE (isotropic 3 (by decide) boundary) 1 ∧
    ¬HasSchmidtNumberLE (isotropic 3 (by decide) above) 2 ∧
    HasSchmidtNumberLE (isotropic 3 (by decide) above) 3 := by
  norm_num [hasSchmidtNumberLE_isotropic_iff, boundary, above]

-- At F=0 the state still has a finite product-state decomposition. At F=1 it is exactly
-- the normalized maximally entangled density state, not its unnormalized outer product.
example : HasSchmidtNumberLE (isotropic 3 (by decide) 0) 1 ∧
    isotropic 3 (by decide) 1 = MState.pure (Ket.MES (Fin 3)) := by
  constructor
  · exact (hasSchmidtNumberLE_isotropic_iff (by decide) (by decide) (by decide) _).mpr (by norm_num)
  · apply MState.ext_m; rw [isotropic_matrix]; norm_num

-- At F=2/3 every mismatched basis pair has population 1/24, less than the population of a
-- matched pair. This checks the actual matrix formula as well as the decomposition predicate.
example : (isotropic 3 (by decide) boundary).m (0, 1) (0, 1) = (1 / 24 : ℂ) := by
  rw [isotropic_matrix]
  norm_num [boundary, Matrix.smul_apply, Complex.real_smul, MState.pure_apply,
    Ket.MES, Ket.apply, Matrix.one_apply]

end PhyslibExtTest.QuantumInfo.IsotropicSchmidtNumber
