/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.EulerCharacteristic

/-! # Tests for singular Euler characteristics -/

open AlgebraicTopology CategoryTheory Limits ZeroObject ContinuousMap

private abbrev F₂ : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

-- A graded group concentrated in degree three, of length one there, has characteristic `-1`.
example (H : ℕ → AddCommGrpCat.{0}) (e : ∀ i, H i ≅ (if i = 3 then F₂ else 0)) :
    GradedFiniteLength H ∧ gradedEulerChar H = -1 := by
  obtain ⟨h₁, h₂⟩ := gradedFiniteLength_of_iso_ite e (by rw [length_zmod_two]; decide)
  exact ⟨h₁, by rw [h₂, length_zmod_two]; rfl⟩

-- The empty space, in every coefficient group and universe.
example (G : AddCommGrpCat.{1}) :
    HasFiniteSingularHomology G (TopCat.of PEmpty.{2}) ∧
      singularEulerChar G (TopCat.of PEmpty.{2}) = 0 :=
  hasFiniteSingularHomology_of_isEmpty G _

/-- Singular homology of a contractible space is `F₂` in degree zero and zero above. -/
private noncomputable def contractibleHomologyIso (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (i : ℕ) :
    ((singularHomologyFunctor AddCommGrpCat.{0} i).obj F₂).obj (TopCat.of X) ≅
      (if i = 0 then F₂ else 0) := by
  by_cases hi : i = 0
  · subst hi
    exact singularHomologyZeroIso_of_contractible _ F₂ X ≪≫ eqToIso (by simp)
  · exact (isZero_singularHomology_of_contractible _ F₂ i hi X).isoZero ≪≫
      eqToIso (by simp [hi])

/-- A contractible space has mod-two Euler characteristic one. -/
private theorem contractible_eulerChar (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    HasFiniteSingularHomology F₂ (TopCat.of X) ∧ singularEulerChar F₂ (TopCat.of X) = 1 := by
  obtain ⟨h₁, h₂⟩ := gradedFiniteLength_of_iso_ite (contractibleHomologyIso X)
    (by rw [length_zmod_two]; decide)
  exact ⟨h₁, by rw [singularEulerChar, h₂, length_zmod_two]; rfl⟩

-- The one-point space.
example : singularEulerChar F₂ (TopCat.of Unit) = 1 := (contractible_eulerChar Unit).2

-- Homotopy invariance: a contractible space has the characteristic of a point.
example (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    singularEulerChar F₂ (TopCat.of X) = singularEulerChar F₂ (TopCat.of Unit) :=
  singularEulerChar_eq_of_homotopyEquiv F₂ (ContractibleSpace.hequiv_unit X).some

-- Topological invariance, stated for bundled spaces.
example (X Y : TopCat.{0}) (e : X ≃ₜ Y) :
    singularEulerChar F₂ X = singularEulerChar F₂ Y :=
  singularEulerChar_eq_of_homeomorph F₂ e

-- A pair with empty subspace has the characteristic of the ambient space.
example (X : TopCat.{0}) :
    relativeSingularEulerChar F₂ (TopPair.ofSubset (∅ : Set X)) = singularEulerChar F₂ X :=
  have : IsEmpty (TopPair.ofSubset (∅ : Set X)).snd := inferInstanceAs (IsEmpty (∅ : Set X))
  (relativeSingularEulerChar_of_isEmpty_snd F₂ _).2

-- Additivity for the pair `(X, A)` with `X` contractible: `χ(X, A) = 1 - χ(A)`.
example (X : Type) [TopologicalSpace X] [ContractibleSpace X] (A : Set X)
    (hA : HasFiniteSingularHomology F₂ (TopCat.of A)) :
    HasFiniteRelativeSingularHomology F₂ (TopPair.ofSubset (X := TopCat.of X) A) ∧
      relativeSingularEulerChar F₂ (TopPair.ofSubset (X := TopCat.of X) A) =
        1 - singularEulerChar F₂ (TopCat.of A) := by
  obtain ⟨hX, hχ⟩ := contractible_eulerChar X
  obtain ⟨hP, h⟩ :=
    hasFiniteRelativeSingularHomology_of_subset_and_eq_add F₂ (X := TopCat.of X) A hX hA
  exact ⟨hP, by omega⟩
