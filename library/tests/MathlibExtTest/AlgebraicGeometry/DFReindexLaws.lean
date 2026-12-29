/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DFReindexLaws

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.EtaleMonoidInverseImage
open MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves (Structure)

universe u

open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

example {X T : Scheme.{u}} {A : MonoidSheaf X} (D : Structure A)
    (f : T ⟶ X) [HasInverseImage f] (V : T.Etale)
    (b : Label ((monoidPullback f).obj A) V) :
    pullbackSection (𝟙 V.left) (D.inverseSection f b) ≫
      (pullbackId V.left).hom.app (D.inverseLine f b) = D.inverseSection f b := by
  rw [← D.inverse_identity f V b]
  erw [← Category.assoc]
  have he := D.inverse_reindex_section f (𝟙 V) b
  erw [he]
  exact eqToHom_naturality (g := D.inverseLine f (V := V))
    (fun a => D.inverseSection f a)
    (ConcreteCategory.congr_hom (((monoidPullback f).obj A).obj.map_id (op V)) b) |>.trans
      (Category.id_comp _)
