/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.LefschetzDecompositionDeligneLefschetzDecomposition

/-!
# A pair of complementary degrees in the Lefschetz decomposition

For a nonzero positive-degree cohomology object, the corresponding positive
and negative summands occur together as a retract.
-/

namespace MathlibExtTest.CategoryTheory.LefschetzDecompositionDeligneLefschetzDecomposition

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Triangulated
open _root_.MathlibExt.CategoryTheory.LefschetzDecomposition
open _root_.MathlibExt.CategoryTheory.LefschetzDecompositionWanted

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ j : ℤ, (shiftFunctor C j).Additive] [Pretriangulated C] [IsTriangulated C]

example (t : TStructure C) (K : C) (η : K ⟶ K⟦(2 : ℤ)⟧)
    (hK : t.bounded K) (hη : HasHardLefschetz t η) (i : ℕ) (hi : 0 < i)
    (hnz : ¬ IsZero ((cohomologyFunctor t (i : ℤ)).obj K)) :
    let F (j : ℤ) := (cohomologyFunctor t j).obj K⟦-j⟧
    ∃ (s : F (-(i : ℤ)) ⊞ F (i : ℤ) ⟶ K) (p : K ⟶ F (-(i : ℤ)) ⊞ F (i : ℤ)),
      s ≫ p = 𝟙 _ := by
  dsimp only
  obtain ⟨degrees, hz, ⟨e⟩⟩ := deligne_lefschetz_decomposition t K η hK hη
  have hpos : (i : ℤ) ∈ degrees := by
    by_contra h
    exact hnz (hz _ h)
  have hneg : -(i : ℤ) ∈ degrees := by
    by_contra h
    have := hη i
    exact hnz ((hz _ h).of_iso (asIso (lefschetzMorphism t η i)).symm)
  let a : degrees := ⟨-(i : ℤ), hneg⟩
  let b : degrees := ⟨(i : ℤ), hpos⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Subtype.val h
    change -(i : ℤ) = (i : ℤ) at this
    omega
  let f (j : degrees) := (cohomologyFunctor t (j : ℤ)).obj K⟦-(j : ℤ)⟧
  change ∃ (s : f a ⊞ f b ⟶ K) (p : K ⟶ f a ⊞ f b), s ≫ p = 𝟙 _
  refine ⟨biprod.desc (biproduct.ι f a) (biproduct.ι f b) ≫ e.inv,
    e.hom ≫ biprod.lift (biproduct.π f a) (biproduct.π f b), ?_⟩
  apply biprod.hom_ext'
  · apply biprod.hom_ext <;> simp [hab]
  · apply biprod.hom_ext <;> simp [Ne.symm hab]

end MathlibExtTest.CategoryTheory.LefschetzDecompositionDeligneLefschetzDecomposition
