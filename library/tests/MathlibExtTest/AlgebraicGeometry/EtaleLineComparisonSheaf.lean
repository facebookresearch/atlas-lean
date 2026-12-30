/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EtaleLineComparisonSheaf

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries

universe u

variable {X : Scheme.{u}} {U : X.Etale} {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U)

include hS in
example (L : U.left.Modules) (hL : IsLineBundle L) :
    ∃! b : L ⟶ L, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → (pullback f.left).map b = 𝟙 _ := by
  apply EtaleLineComparison.existsUnique_hom (L := L) hS hL (fun _ _ _ => 𝟙 _)
  intro V W f g hf
  rw [CategoryTheory.Functor.map_id]
  exact (Category.id_comp ((pullbackComp g.left f.left).inv.app L)).trans (Category.comp_id _).symm

include hS in
example {L N : U.left.Modules} (hN : IsLineBundle N) (a : L ⟶ N)
    (h : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → (pullback f.left).map a = 0) : a = 0 := by
  apply EtaleLineComparison.hom_ext hS hN
  intro V f hf
  rw [h f hf, Functor.map_zero]
