/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Continuous
import MathlibExt.RepresentationTheory.AdmissibleRepresentation.Tensor

/-! Tests for the full subcategory of continuous admissible representations. -/

open Representation

variable {F G B : Type} [Field F] [Group G] [CommRing B] [Algebra F B] [IsDomain B]
  [TopologicalSpace G] [TopologicalSpace F] (act : G →* (B →ₐ[F] B))

-- The trivial action on the line belongs to the domain for any topologies on the group and field.
example : Nonempty (continuousAdmissible.{0} act).FullSubcategory := by
  have h : (trivial F G F).IsAdmissible act ⊤ := HasFixedBasis.isAdmissible
    ⟨_, Algebra.TensorProduct.basis B (Module.finBasis F F), fun i g _ => by
      rw [Algebra.TensorProduct.basis_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        map_one, trivial_apply]⟩
  exact ⟨⟨Rep.of (trivial F G F), h, fun v l => continuous_const (y := l v)⟩⟩

variable [IsTopologicalRing F] (X Y : (continuousAdmissible.{0} act).FullSubcategory)

-- The algebraic tensor theorem and continuity of coefficients give an object of the same domain.
example (hr : IsRegularPeriodRing act ⊤) :
    continuousAdmissible act (Rep.of (X.obj.ρ.tprod Y.obj.ρ)) := by
  have := X.property.1.1
  exact ⟨hr.isAdmissible_tprod X.property.1 Y.property.1, X.property.2.tprod Y.property.2⟩

-- The dual action is jointly continuous for the module topology.
example [ContinuousInv G] [TopologicalSpace (Module.Dual F X.obj)]
    [IsModuleTopology F (Module.Dual F X.obj)] :
    Continuous fun p : G × Module.Dual F X.obj => X.obj.ρ.dual p.1 p.2 := by
  have := X.property.1.1
  exact HasContinuousCoefficients.iff_continuous.mp X.property.2.dual
