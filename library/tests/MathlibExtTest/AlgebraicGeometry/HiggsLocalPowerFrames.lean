/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HiggsLocalPowerFrames

open AlgebraicGeometry CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (moduleTensor)

universe u

variable {X : Scheme.{u}} {M L : X.Modules} {U : X.Opens} {t : Γ(L, U)}

-- On any smaller open the same generator still untwists every section uniquely.
example (ht : Scheme.Modules.IsFrameOn t U) {V : X.Opens} (j : V ⟶ U)
    (y : Γ(moduleTensor X M L, V)) :
    ∃! m : Γ(M, V), localTensor M L V m (L.presheaf.map j.op t) = y :=
  (Function.bijective_iff_existsUnique _).mp (tensorWith_bijective M ((ht.map j).mono j.le)) y

-- The tensor square sees the square of a scalar, including nonunits.
example (c : Γ(X, U)) (hc : c ^ 2 = 0) : localPower L U (c • t) 2 = 0 := by
  rw [localPower_smul, hc, zero_smul]

-- A rank-zero bundle also admits normalized affine frames.
example (E : TwistedBundle X L 0) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ Nonempty (AffineTwistedFrame E V) := by
  obtain ⟨V, hx, F, -⟩ := E.exists_affine_frame x
  exact ⟨V, hx, ⟨F⟩⟩
