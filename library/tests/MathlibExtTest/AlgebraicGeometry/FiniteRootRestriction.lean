/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.FiniteRootRestriction
import Batteries.Tactic.Lint

/-! # Coefficient tests for restriction of finite roots -/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves
open MathlibExt.AlgebraicGeometry.DenominatorRootStacks
open MathlibExt.AlgebraicGeometry.FiniteRootTowers
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage

universe u

variable [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  (I : NativeDFImages.{u}) (X : Scheme.{u}) (A : DeligneFaltingsSheaves.MonoidSheaf X)
  (D : Structure A) (T : Over X)

-- Restricting a sixth root to a square root evaluates its sections at the cube map.
example (E : FiniteRoots I D T ⟨6, by decide⟩) (V : T.left.Etale)
    (b : (pulledMonoids T A).obj.obj (op V)) :
    let R := finiteRootRestriction I X A D T ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
    ((R.functor.obj E).of.extended.chart V).sectionMap b ≍ (E.of.extended.chart V).sectionMap
      (((monoidPullback T.hom).map (powerMap A 3)).hom.app (op V) b) := by
  change (E.of.extended.chart V).sectionMap
    (((monoidPullback T.hom).map (powerMap A (6 / 2))).hom.app (op V) b) ≍ _
  rw [show 6 / 2 = 3 by decide]

-- The restriction of an arrow uses the same quotient on its component isomorphism.
example (n m : Exponent) (h : n.val ∣ m.val) {E F : FiniteRoots I D T m} (f : E ⟶ F)
    (V : T.left.Etale) (b : (pulledMonoids T A).obj.obj (op V)) :
    let R := finiteRootRestriction I X A D T n m h
    (R.functor.map f).iso.hom.hom.comparison V b = f.iso.hom.hom.comparison V
      (((monoidPullback T.hom).map (powerMap A (m.val / n.val))).hom.app (op V) b) := rfl

#print axioms finiteRootRestriction
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.FiniteRootRestriction
