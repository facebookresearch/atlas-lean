/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.InfiniteRootStack

/-!
# Tests for the infinite-root stack

The two coordinate descriptions agree on objects, arrows, and links, not just on isomorphism
classes. The descent equivalence also applies to an arbitrary covering family in the slice.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open DeligneFaltingsSheaves DenominatorRootStacks FiniteRootTowers InfiniteDenominatorRoots
open EtaleMonoidInverseImage

universe u v
variable [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  (I : NativeDFImages.{u}) (X : Scheme.{u}) (A : DeligneFaltingsSheaves.MonoidSheaf X)
  (D : Structure A) (hA : IsFineSaturated A) (R : FiniteModels I D) (K : GlobalTower I D R)

local notation "M" => infiniteRootStack I X A D hA R K

example (T : Over X) (P : (M).stack.Fibre T) (n : Exponent) :
    (((M).fibre T).functor.obj P).of.root n = ((R n).fibre T).functor.obj (P.obj n) := rfl

example (T : Over X) {P Q : (M).stack.Fibre T} (l : P ⟶ Q) (n : Exponent) :
    (((M).fibre T).functor.map l).iso.hom.component n = ((R n).fibre T).functor.map (l.app n) := rfl

example (T : Over X) (P : (M).stack.Fibre T) (n m : Exponent) (h : n.val ∣ m.val) :
    (componentIso ((M).projectionCompatibility n m h) T).hom.app P = P.link h := rfl

example {T V : Over X} (f : V ⟶ T) (P : (M).stack.Fibre T) (n : Exponent) :
    (component ((M).projection n) V).obj
        (((M).stack.toPseudofunctor.map f.op.toLoc).toFunctor.obj P) =
      ((R n).stack.toPseudofunctor.map f.op.toLoc).toFunctor.obj (P.obj n) := rfl

example {T : Over X} {ι : Type v} {V : ι → Over X} (f : ∀ i, V i ⟶ T)
    (hf : Sieve.ofArrows V f ∈ (Scheme.fppfTopology.over X) T) :
    ((M).stack.toPseudofunctor.toDescentData f).IsEquivalence :=
  (M).stack.toPseudofunctor.isEquivalence_toDescentData f hf
