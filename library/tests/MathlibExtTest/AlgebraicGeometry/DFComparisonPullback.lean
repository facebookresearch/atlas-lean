/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFComparisonPullback

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry DeligneFaltingsSheaves DenominatorRootFamilies
open DenominatorRootStacks EtaleMonoidInverseImage

universe u

noncomputable section

variable [∀ (T Z : Scheme.{u}) (f : T ⟶ Z), HasInverseImage f]
  (I : NativeDFImages.{u}) (Y Z : Scheme.{u}) (f : Y ⟶ Z)
  (M N : DeligneFaltingsSheaves.MonoidSheaf Z) (k : M ⟶ N)
  (P : Structure M) (Q : Structure N) (h : ComparisonAlong k P Q)

example : PullbackComparison I f k P Q h := dfComparisonPullback I Y Z f M N k P Q h

example (U : Z.Etale) (a : M.obj.obj (op U)) :
    let t := dfComparisonPullback I Y Z f M N k P Q h
    (t.comparison.comparison ((etaleBaseChange f).obj U) (generator f M U a)).hom ≫
        eqToHom (congrArg (((I Y Z f N).object Q).pulled.chart
          ((etaleBaseChange f).obj U)).module (t.generator_map U a)) =
      (((I Y Z f M).object P).comparison U a).inv ≫
        (Scheme.Modules.pullback (projection f U)).map (h.comparison U a).hom ≫
          (((I Y Z f N).object Q).comparison U (k.hom.app (op U) a)).hom := by
  let t := dfComparisonPullback I Y Z f M N k P Q h
  rw [t.normalization, Iso.inv_hom_id_assoc]
