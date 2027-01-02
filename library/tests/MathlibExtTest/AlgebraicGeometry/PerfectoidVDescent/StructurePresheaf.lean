/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.StructurePresheaf

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open WantedExt.AlgebraicGeometry.PerfectoidVDescent

/-- Ring maps into the structure ring agree if they agree on a v-cover. -/
example {p : ℕ} [Fact p.Prime] {X : Affine p} {ι : Type 1} {U : ι → Affine p}
    (f : ∀ i, U i ⟶ X) (hf : IsVCover p X U f) {A : CommRingCat.{1}}
    (a b : A ⟶ (structurePresheaf p).obj (op X))
    (h : ∀ i, a ≫ (structurePresheaf p).map (f i).op = b ≫ (structurePresheaf p).map (f i).op) :
    a = b :=
  (structurePresheafIsVSheaf p).hom_ext_ofArrows f (cover_mem p X U f hf) h
