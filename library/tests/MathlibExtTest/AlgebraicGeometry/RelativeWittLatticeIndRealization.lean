/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittLatticeIndRealization

/-!
# The inverse comparison on bounded Witt lattices

At every bound, the inverse comparison sends the lattice inclusion to the corresponding
stage insertion via the given point isomorphism.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittSpaceStages
open MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations
open WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {B : Type} [CommRing B]
  [Algebra (WittVector p k) B] {pi : B} {n : ℕ} {D : ScalarExtension p k B pi n}

example (S : IndLatticeStages p k B pi n D) (N : ℕ) :
    (boundedSheafCocone D).ι.app N ≫ (latticeIndRealization p k B pi n D S).comparison.inv =
      (sheafification p k).map (S.stage N).points.hom ≫ colimit.ι (spaceSheafDiagram S) N := by
  erw [Iso.comp_inv_eq, Category.assoc, (latticeIndRealization p k B pi n D S).normalized]
  exact ((sheafification p k).mapIso (S.stage N).points).hom_inv_id_assoc _ |>.symm

#print axioms latticeIndRealization
