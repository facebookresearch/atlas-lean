/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricResidueLength

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Module.Finite k L]
  [IsFinite (Spec.algebraMap k L)] [IsAlgClosed Ω]
  (p : Spec (.of Ω) ⟶ Spec (.of k)) (s : Lifts (Spec.algebraMap k L) p)

example [Algebra.IsSeparable k L] : fibreMultiplicity (Spec.algebraMap k L) p s = 1 := by
  rw [fieldFibreMultiplicity]
  exact (isSeparable_iff_finInsepDegree_eq_one k L).mp inferInstance

example [IsPurelyInseparable k L] :
    fibreMultiplicity (Spec.algebraMap k L) p s = Module.finrank k L := by
  rw [fieldFibreMultiplicity, IsPurelyInseparable.finInsepDegree_eq]
