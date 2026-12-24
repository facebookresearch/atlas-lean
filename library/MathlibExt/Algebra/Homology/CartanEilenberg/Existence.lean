/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import MathlibExt.Algebra.Homology.CartanEilenberg.Basic

/-!
# Existence of Cartan--Eilenberg resolution data

In an abelian category with chosen projective resolutions, every
nonnegatively graded chain complex has the explicit resolution data packaged
by `CartanEilenbergResolution`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe v u

open CategoryTheory

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CartanEilenbergResolution

/-- Chosen Cartan--Eilenberg resolution data from globally available
projective resolutions. -/
noncomputable def of [HasProjectiveResolutions C]
    (L : ChainComplex C ℕ) : CartanEilenbergResolution L :=
  ofResolutions L
    (fun j : ℕ =>
      (CategoryTheory.projectiveResolution (L.boundaryFrom j) :
        ProjectiveResolution (L.boundaryFrom j)))
    (fun j : ℕ =>
      (CategoryTheory.projectiveResolution (L.homology j) :
        ProjectiveResolution (L.homology j)))

@[simp]
theorem of_boundaryResolution [HasProjectiveResolutions C]
    (L : ChainComplex C ℕ) (j : ℕ) :
    (of L).boundaryResolution j =
      CategoryTheory.projectiveResolution (L.boundaryFrom j) := by
  simp [of]

@[simp]
theorem of_homologyResolution [HasProjectiveResolutions C]
    (L : ChainComplex C ℕ) (j : ℕ) :
    (of L).homologyResolution j =
      CategoryTheory.projectiveResolution (L.homology j) := by
  simp [of]

/-- Cartan--Eilenberg resolution data exists whenever the ambient category
has projective resolutions. -/
theorem nonempty [HasProjectiveResolutions C]
    (L : ChainComplex C ℕ) :
    Nonempty (CartanEilenbergResolution L) :=
  ⟨of L⟩

end CartanEilenbergResolution

end HomologicalComplex

end
