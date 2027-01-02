/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.FieldGeometricStalkConservativity

/-!
# Faithfulness of the prescribed geometric and Galois stalk

A geometric point valued in any separably closed k-field forms a conservative singleton family
at the common height. The native joint faithfulness theorem therefore gives a faithful
common-height additive stalk; a prescribed separable closure of k is a special case. The Galois
stalk, built from a prescribed separable closure, is faithful as well because forgetting its
action is that same stalk functor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory
universe u w
namespace AlgebraicGeometry.Scheme.DerivedSections
attribute [local instance] IsSepClosure.sep_closed
variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

/-- For a separably closed field Ω with a k-algebra structure, the common-height geometric stalk
distinguishes additive sheaf morphisms. A prescribed separable closure of k is a special case. -/
instance fieldPrescribedCommonStalk_faithful [IsSepClosed Ω] :
    (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).Faithful := by
  constructor
  intro Q Q' f g hfg
  have hj := (fieldPrescribedCommonPointFamily_conservative.{u, w} k Ω).jointlyFaithful
    AddCommGrpCat.{max u w}
  apply hj.map_injective
  rintro ⟨Φ, hΦ⟩
  obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).mp hΦ
  exact hfg

variable [IsSepClosure k Ω]

/-- Keeping the continuous Galois action on the stalk does not lose morphism faithfulness. -/
instance fieldGeometricStalkGaloisFunctor_faithful :
    (fieldGeometricStalkGaloisFunctor.{u, w} k Ω).Faithful := by
  constructor
  intro Q Q' f g hfg
  apply (smallEtaleCommonGeometricStalk.{u, w} (Spec.algebraMap k Ω)).map_injective
  exact congrArg (DiscreteAbelianAction.forget Gal(Ω/k)).map hfg

end AlgebraicGeometry.Scheme.DerivedSections
