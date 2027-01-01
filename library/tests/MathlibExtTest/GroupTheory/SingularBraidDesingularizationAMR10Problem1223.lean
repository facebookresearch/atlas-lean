/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.MonoidAlgebra.Basic
import MathlibExt.GroupTheory.SingularBraidDesingularizationAMR10Problem1223

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open MathlibExt.GroupTheory.SingularBraidDesingularizationAMR10Problem1223Wanted
open CoxeterMatrix.ArtinGroup (of)

-- The values on the generators pin the map down, so every homomorphism with these values is
-- injective.
example (n : ℕ) (Ψ : SingularBraidMonoid n →* MonoidAlgebra ℤ (BraidGroup n))
    (h₁ : ∀ i, Ψ (.of _ (.sig i)) = MonoidAlgebra.of ℤ _ (of _ i))
    (h₂ : ∀ i, Ψ (.of _ (.sigInv i)) = MonoidAlgebra.of ℤ _ (of _ i)⁻¹)
    (h₃ : ∀ i, Ψ (.of _ (.tau i)) =
      MonoidAlgebra.of ℤ _ (of _ i) - MonoidAlgebra.of ℤ _ (of _ i)⁻¹) :
    Function.Injective Ψ := by
  obtain ⟨Φ, e₁, e₂, e₃, hΦ⟩ := desingularizationInjective_holds n
  have : Ψ = Φ := by
    refine PresentedMonoid.ext _ ?_
    rintro (i | i | i)
    exacts [(h₁ i).trans (e₁ i).symm, (h₂ i).trans (e₂ i).symm, (h₃ i).trans (e₃ i).symm]
  exact this ▸ hΦ

-- Two singular braids with the same image are equal: here a singular crossing and an inverse
-- crossing of the same two strands commute.
example (n : ℕ) (i : Fin (n - 1)) :
    PresentedMonoid.of (singularBraidRels (n - 1)) (.tau i) * .of _ (.sigInv i) =
      .of _ (.sigInv i) * .of _ (.tau i) := by
  obtain ⟨Φ, -, e₂, e₃, hΦ⟩ := desingularizationInjective_holds n
  apply hΦ
  rw [map_mul, map_mul, e₂, e₃, sub_mul, mul_sub, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel, inv_mul_cancel]

-- The monoid is not degenerate: a singular crossing is neither a crossing nor its inverse.
example : PresentedMonoid.of (singularBraidRels 1) (.tau 0) ≠ .of _ (.sig 0) ∧
    PresentedMonoid.of (singularBraidRels 1) (.tau 0) ≠ .of _ (.sigInv 0) := by
  obtain ⟨Φ, e₁, e₂, e₃, -⟩ := desingularizationInjective_holds 2
  let ε : MonoidAlgebra ℤ (BraidGroup 2) →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ _ 1
  have hε (g : BraidGroup 2) : ε (MonoidAlgebra.of ℤ _ g) = 1 := MonoidAlgebra.lift_of _ _
  constructor <;> intro h <;> have := congrArg (fun a => ε (Φ a)) h
  · have h₁ := e₁ 0
    have h₃ := e₃ 0
    simp only [Nat.reduceSub] at h₁ h₃
    simp [h₁, h₃, hε, -MonoidAlgebra.of_apply] at this
  · have h₂ := e₂ 0
    have h₃ := e₃ 0
    simp only [Nat.reduceSub] at h₂ h₃
    simp [h₂, h₃, hε, -MonoidAlgebra.of_apply] at this
