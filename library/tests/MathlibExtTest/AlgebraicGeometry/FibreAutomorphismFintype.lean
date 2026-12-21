/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FibreAutomorphismFintype

/-! # Tests for automorphisms of a functor to finite sets -/

noncomputable section

open CategoryTheory MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

universe u v w

attribute [local instance] fibreAutomorphismTopology

variable {C : Type v} [Category.{w} C] (F : C ⥤ FintypeCat.{u})

-- The isomorphism acts on each element of each fibre as the original automorphism does.
example (σ : Aut F) (Y : C) (a : FintypeCat.incl.obj (F.obj Y)) :
    (autContinuousMulEquivIncl F σ).asIso.hom.app Y a = σ.asIso.hom.app Y a := by
  rw [autContinuousMulEquivIncl_apply_asIso_hom_app]
  rfl

-- It is multiplicative and a homeomorphism.
example (σ τ : Aut F) :
    autContinuousMulEquivIncl F (σ * τ) =
      autContinuousMulEquivIncl F σ * autContinuousMulEquivIncl F τ :=
  map_mul _ σ τ

example : Continuous (autContinuousMulEquivIncl F).symm :=
  (autContinuousMulEquivIncl F).symm.continuous

-- Its inverse recovers the original automorphism.
example (σ : Aut F) : (autContinuousMulEquivIncl F).symm (autContinuousMulEquivIncl F σ) = σ :=
  (autContinuousMulEquivIncl F).symm_apply_apply σ
