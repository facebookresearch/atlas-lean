/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
public import MathlibExt.AlgebraicGeometry.InfiniteRootStack.Families

/-!
# Stack coordinates and root coordinates

The normalization of the given tower identifies the transition on finite stack fibres with the
actual finite-root transition. Its unit and composition equations allow us to apply this change
of coordinates to a whole compatible family at once.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open DenominatorRootStacks DeligneFaltingsSheaves FiniteRootTowers EtaleMonoidInverseImage
open scoped Pseudofunctor.StrongTrans

universe u

variable {X : Scheme.{u}} [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  {I : NativeDFImages.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} {D : Structure A}
  {R : FiniteModels I D} (K : GlobalTower I D R) (T : Over X)

/-- The tower evaluated on native stack fibres. -/
abbrev stackDiagram : FamilyDiagram where
  cat n := (R n).stack.toPseudofunctor.obj (.mk (op T))
  res h := component (K.transition _ _ h) T
  unit n := componentIso (K.identity n) T
  comp h j := componentIso (K.composition _ _ _ h j) T

/-- The diagram of actual finite-root groupoids over a parameter scheme. -/
abbrev rootDiagram : FamilyDiagram where
  cat n := Cat.of (FiniteRoots I D (fibreBase T) n)
  res h := ((K.tower T).transition _ _ h).functor
  unit n := (K.tower T).identity n
  comp h j := (K.tower T).composition _ _ _ h j

/-- The given fibre equivalences identify the two towers, including their unit and compositor. -/
def coordinateChange : (stackDiagram K T).Change (rootDiagram K T) where
  app n := ((R n).fibre T).functor
  square h := K.normalization _ _ h T
  unit n x := K.identity_normalization n T x
  comp {n m k} h j x := by
    let e := ((R n).fibre T).functor.mapIso ((componentIso (K.composition n m k h j) T).app x)
    exact e.eq_inv_comp.mp (K.composition_normalization n m k h j T x) |>.symm

end MathlibExt.AlgebraicGeometry.InfiniteDenominatorRoots
