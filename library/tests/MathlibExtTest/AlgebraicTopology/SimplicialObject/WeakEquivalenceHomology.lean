/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SimplicialObject.WeakEquivalenceHomology

/-!
# Tests for trivial fibrations of simplicial abelian groups

The hypotheses hold for isomorphisms, and the conclusion compares the homology of the alternating
face map complexes.
-/

open CategoryTheory Limits Simplicial AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open AlgebraicTopology.SimplicialAbelianGroup

universe u

namespace MathlibExtTest.WeakEquivalenceHomology

variable {A B : SimplicialObject AddCommGrpCat.{u}}

example (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) : (toSSet A) _⦋n⦌ = A _⦋n⦌ := rfl

private theorem weakEquivalence_id (X : SSet.{u}) : WeakEquivalence (𝟙 X) := by
  rw [WeakEquivalence, SSet.toTop.map_id]
  exact ⟨fun y => ⟨y, .refl y⟩, fun _ _ h => h, fun _ _ _ => ⟨fun a => ⟨a, rfl⟩, fun _ _ h => h⟩⟩

/-- The identity satisfies the hypotheses. -/
example : QuasiIso ((alternatingFaceMapComplex _).map (𝟙 A)) :=
  quasiIso_alternatingFaceMapComplex_map (𝟙 A)
    (SSet.modelCategoryQuillen.J.rlp.id_mem (toSSet A)) (weakEquivalence_id (toSSet A))

/-- A trivial fibration identifies the homology of the alternating face map complexes. -/
noncomputable example (f : A ⟶ B) (hf : SSet.modelCategoryQuillen.J.rlp (toSSetMap f))
    (hw : WeakEquivalence (toSSetMap f)) (n : ℕ) :
    ((alternatingFaceMapComplex _).obj A).homology n ≅
      ((alternatingFaceMapComplex _).obj B).homology n :=
  have := quasiIso_alternatingFaceMapComplex_map f hf hw
  isoOfQuasiIsoAt ((alternatingFaceMapComplex _).map f) n

end MathlibExtTest.WeakEquivalenceHomology
