/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.MixMultilinear

/-!
# Tests for the symmetry and multilinearity of the mixed difference

Two sheaves can be exchanged, the inverse of a line bundle has the opposite intersection number, and
on supports of dimension at most two the self-intersection of `A ⊗ A` is four times the one of `A`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

-- Two sheaves can be exchanged.
example (A B F : X.Modules) : mix f 2 ![A, B] F = mix f 2 ![B, A] F := by
  rw [← mix_comp_perm f ![A, B] (Equiv.swap 0 1)]
  congr 1
  funext j
  fin_cases j <;> rfl

variable [IsProper f] {A M F : X.Modules} (hA : IsLineBundle A) (hF : IsCoh F) {T : Set X}
  (hT : IsClosed T) (hFT : SuppIn F T)

include hA hF hT hFT

-- The inverse of a line bundle has the opposite intersection number.
example {d : ℕ} (L : Fin (d + 1) → X.Modules) (hL : ∀ j, IsLineBundle (L j)) (i : Fin (d + 1))
    (hM : IsLineBundle M) (e : A ⊗ M ≅ 𝟙_ X.Modules)
    (hdim : topologicalKrullDim T ≤ (d + 1 : ℕ)) :
    mix f (d + 1) (Function.update L i M) F = -mix f (d + 1) (Function.update L i A) F := by
  have h := mix_update_tensor f L hL i hA hM hF hT hFT hdim
  obtain ⟨N, -, hN⟩ := Internal.exists_mix_update f L i
  rw [hN (A ⊗ M), mix_congr f d N (whiskerRightIso e F ≪≫ λ_ F), sub_self] at h
  linarith

-- The self-intersection of `A ⊗ A` on a support of dimension at most two.
example (hA₂ : IsLineBundle (A ⊗ A)) (hdim : topologicalKrullDim T ≤ (2 : ℕ)) :
    mix f 2 ![A ⊗ A, A ⊗ A] F = 4 * mix f 2 ![A, A] F := by
  have h₁ (C D : X.Modules) : Function.update ![C, A] 1 D = ![C, D] := by
    funext j
    fin_cases j <;> rfl
  have h₂ (C : X.Modules) : Function.update ![A, A] 0 C = ![C, A] := by
    funext j
    fin_cases j <;> rfl
  have h₃ := mix_update_tensor f ![A ⊗ A, A] (Fin.forall_fin_two.2 ⟨hA₂, hA⟩) 1 hA hA hF hT hFT hdim
  have h₄ := mix_update_tensor f ![A, A] (Fin.forall_fin_two.2 ⟨hA, hA⟩) 0 hA hA hF hT hFT hdim
  rw [h₁, h₁] at h₃
  rw [h₂, h₂] at h₄
  rw [h₃, h₄]
  ring

end MathlibExt.AlgebraicGeometry.ModulesCohomology
