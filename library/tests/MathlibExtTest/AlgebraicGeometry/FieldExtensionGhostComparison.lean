/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldExtensionGhostComparison
import Batteries.Tactic.Lint

/-! # Tests for change of geometric field in a characteristic stalk -/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open EtaleLogSchemes EtaleLogDiagrams GeometricLogGhosts BasicLogGeometricGhosts LogStructures
open WantedExt.AlgebraicGeometry.BasicLogGhostNormalizations

noncomputable section

variable [InverseImageTheory.{0}] (Y : LogScheme.{0}) (K L : Type)
  [Field K] [IsSepClosed K] [Field L] [IsSepClosed L]

-- The inverse recovers the original germ from its extended lift.
example (f : K →+* L) (x : Spec (.of K) ⟶ Y.scheme) (y : Spec (.of L) ⟶ Y.scheme)
    (h : Spec.map (CommRingCat.ofHom f) ≫ x = y) (U : Y.scheme.Etale)
    (a : (point x).fiber.obj U) (m : (monoid _ Y.log).obj.obj (op U)) :
    (fieldExtensionGhostComparison Y K L f x y h).iso.inv.hom
        (((point y).toPresheafFiber U (fieldLift f x y h U a) (characteristic _ Y.log).obj).hom
          ((characteristicMap _ Y.log).hom.app (op U) m)) =
      ((point x).toPresheafFiber U a (characteristic _ Y.log).obj).hom
        ((characteristicMap _ Y.log).hom.app (op U) m) := by
  let c := fieldExtensionGhostComparison Y K L f x y h
  rw [← c.normalized U a m]
  exact ConcreteCategory.congr_hom c.iso.hom_inv_id _

-- Extending along the identity fixes generators without changing their chosen lift.
example (x : Spec (.of K) ⟶ Y.scheme) (U : Y.scheme.Etale) (a : (point x).fiber.obj U)
    (m : (monoid _ Y.log).obj.obj (op U)) :
    let h : Spec.map (CommRingCat.ofHom (RingHom.id K)) ≫ x = x := by
      rw [show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id, Category.id_comp]
    let c := fieldExtensionGhostComparison Y K K (RingHom.id K) x x h
    let z := ((point x).toPresheafFiber U a (characteristic _ Y.log).obj).hom
      ((characteristicMap _ Y.log).hom.app (op U) m)
    c.iso.hom.hom z = z := by
  intro h c z
  have ha : fieldLift (RingHom.id K) x x h U a = a := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id K)) ≫ a.left = a.left
    rw [show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id, Category.id_comp]
  simpa only [z, ha] using c.normalized U a m

#print axioms WantedExt.AlgebraicGeometry.BasicLogGhostNormalizations.fieldExtensionGhostComparison
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.FieldExtensionGhostComparison
