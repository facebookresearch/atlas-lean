/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.PairingExtension

open CategoryTheory SSet
open SSet.Subcomplex.PairingCore
open scoped Simplicial

-- A condition at all simplex degrees gives a section on the given base.
example {X Y : SSet} {A : X.Subcomplex} (p : A.PairingCore) [p.IsRegular]
    (f : Y ⟶ X) (a : A.toSSet ⟶ Y) (ha : a ≫ f = A.ι)
    (step : ∀ s : p.ι, CanFill (X := X) (Y := Y) (fun _ x y => f.app _ y = x)
      (p.index s) (SSet.yonedaEquiv.symm (p.simplex s))) :
    ∃ b : X ⟶ Y, A.ι ≫ b = a ∧ b ≫ f = 𝟙 X := by
  obtain ⟨b, h, hb⟩ := p.extend (R := fun _ x y => f.app _ y = x) a
    (fun _ x => ConcreteCategory.congr_hom (congr_app ha _) x) (fun s _ => step s)
  refine ⟨b, h, ?_⟩
  ext m x
  exact hb _ x
