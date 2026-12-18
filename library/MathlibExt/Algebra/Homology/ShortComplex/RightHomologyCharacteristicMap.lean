/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-! # Right homology maps from original opcycle and homology characteristics -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
  (h₁ : S₁.RightHomologyData) (h₂ : S₂.RightHomologyData)

/-- The original projection and inclusion characteristics determine a right homology
map. The differential characteristic follows from the native opcycle epimorphism. -/
def RightHomologyMapData.ofCharacteristics
    (q : h₁.Q ⟶ h₂.Q) (h : h₁.H ⟶ h₂.H)
    (wp : h₁.p ≫ q = φ.τ₂ ≫ h₂.p) (wi : h ≫ h₂.ι = h₁.ι ≫ q) :
    RightHomologyMapData φ h₁ h₂ where
  φQ := q
  φH := h
  commp := wp
  commg' := by
    apply (cancel_epi h₁.p).1
    calc
      h₁.p ≫ (q ≫ h₂.g') = (h₁.p ≫ q) ≫ h₂.g' := (Category.assoc _ _ _).symm
      _ = (φ.τ₂ ≫ h₂.p) ≫ h₂.g' := congrArg (fun f => f ≫ h₂.g') wp
      _ = φ.τ₂ ≫ S₂.g := by rw [Category.assoc, RightHomologyData.p_g']
      _ = S₁.g ≫ φ.τ₃ := φ.comm₂₃
      _ = h₁.p ≫ (h₁.g' ≫ φ.τ₃) := by rw [← Category.assoc, RightHomologyData.p_g']
  commι := wi

/-- The native homology map has the prescribed original right homology characteristic. -/
theorem rightHomologyMapData_ofCharacteristics_comm
    [S₁.HasHomology] [S₂.HasHomology]
    (q : h₁.Q ⟶ h₂.Q) (h : h₁.H ⟶ h₂.H)
    (wp : h₁.p ≫ q = φ.τ₂ ≫ h₂.p) (wi : h ≫ h₂.ι = h₁.ι ≫ q) :
    homologyMap φ ≫ h₂.homologyIso.hom = h₁.homologyIso.hom ≫ h :=
  (RightHomologyMapData.ofCharacteristics φ h₁ h₂ q h wp wi).homologyMap_comm

end CategoryTheory.ShortComplex
