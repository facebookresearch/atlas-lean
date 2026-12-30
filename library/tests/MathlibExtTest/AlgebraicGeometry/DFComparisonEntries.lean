/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFComparisonEntries

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry DFComparison DeligneFaltingsCategories
open DeligneFaltingsSheaves DenominatorRootFamilies

universe u

variable {X : Scheme.{u}} {A B : CommMonCat.{u}}
  {D : DeligneFaltingsChart X A} {E : DeligneFaltingsChart X B}

example (x y : Entry D E) : (x * y).fst = x.fst * y.fst ∧ (x * y).snd = x.snd * y.snd :=
  ⟨rfl, rfl⟩

example (x : Entry D E) : (D.multiplication x.fst x.fst).hom ≫ (x * x).iso.hom =
    LineBundleTaskContracts.tensorMap x.iso.hom x.iso.hom ≫ (E.multiplication x.snd x.snd).hom :=
  Entry.mul_iso x x

variable {M N : MonoidSheaf X} (P : Structure M) (Q : Structure N) {U V : X.Etale}

example (f : V ⟶ U) (x : At P Q U) :
    (DFComparison.fst P Q).hom.app (op V) ((DFComparison.sheaf P Q).obj.map f.op x) =
      M.obj.map f.op x.fst := rfl

example (f : V ⟶ U) (x : At P Q U) :
    (DFComparison.snd P Q).hom.app (op V) ((DFComparison.sheaf P Q).obj.map f.op x) =
      N.obj.map f.op x.snd := rfl

example (k : M ⟶ N) (h : ComparisonAlong k P Q) :
    graph h ≫ DFComparison.fst P Q = 𝟙 M ∧ graph h ≫ DFComparison.snd P Q = k := by
  constructor <;> apply Sheaf.hom_ext <;> apply NatTrans.ext <;> funext U <;>
    apply ConcreteCategory.hom_ext <;> intro a <;> rfl
