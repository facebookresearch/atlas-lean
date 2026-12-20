/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Scalar multiplication as a native snake input

For a short exact short complex R in an abelian category and n ∈ ℤ, multiplication
by n on its three objects gives an endomorphism of R. Its kernel and cokernel in
the category of short complexes provide the upper and lower rows of the native
snake input. The middle two rows are the original R, so the native snake lemma
gives the six-term scalar-torsion/mod-scalar sequence. Every arrow is inherited
from scalar multiplication, the original row or native kernel/cokernel maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : ShortComplex C) (hR : R.ShortExact) (n : ℤ)

/-- The scalar endomorphism has exactly n·1 in each of the three original slots. -/
def scalarHom : R ⟶ R where
  τ₁ := n • 𝟙 R.X₁
  τ₂ := n • 𝟙 R.X₂
  τ₃ := n • 𝟙 R.X₃
  comm₁₂ := by simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]
  comm₂₃ := by simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- Slot 1 of scalarHom is the scalar endomorphism of R.X₁. -/
@[simp]
theorem scalarHom_τ₁ : (scalarHom R n).τ₁ = n • 𝟙 R.X₁ := by rfl

/-- Slot 2 of scalarHom is the scalar endomorphism of R.X₂. -/
@[simp]
theorem scalarHom_τ₂ : (scalarHom R n).τ₂ = n • 𝟙 R.X₂ := by rfl

/-- Slot 3 of scalarHom is the scalar endomorphism of R.X₃. -/
@[simp]
theorem scalarHom_τ₃ : (scalarHom R n).τ₃ = n • 𝟙 R.X₃ := by rfl

/-- The scalar torsion row is the native kernel of the scalar row endomorphism. -/
abbrev torsionRow : ShortComplex C := kernel (scalarHom R n)

/-- The mod-scalar row is the native cokernel of the same actual endomorphism. -/
abbrev quotientRow : ShortComplex C := cokernel (scalarHom R n)

/-- The native scalar snake input uses the original exact R as both middle rows. -/
def snakeInput : ShortComplex.SnakeInput C where
  L₀ := torsionRow R n
  L₁ := R
  L₂ := R
  L₃ := quotientRow R n
  v₀₁ := kernel.ι (scalarHom R n)
  v₁₂ := scalarHom R n
  v₂₃ := cokernel.π (scalarHom R n)
  w₀₂ := kernel.condition _
  w₁₃ := cokernel.condition _
  h₀ := kernelIsKernel _
  h₃ := cokernelIsCokernel _
  L₁_exact := hR.exact
  epi_L₁_g := hR.epi_g
  L₂_exact := hR.exact
  mono_L₂_f := hR.mono_f

/-- The scalar boundary is the native snake connecting map, not a supplied class. -/
def boundary : (torsionRow R n).X₃ ⟶ (quotientRow R n).X₁ :=
  (snakeInput R hR n).δ

/-- The native six-term scalar sequence is exact for this original short exact R. -/
theorem scalar_sequence_exact : (snakeInput R hR n).composableArrows.Exact :=
  (snakeInput R hR n).snake_lemma

/-- If x₂ lifts a torsion source x₃ and n·x₂ comes from x₁, the boundary
of x₃ is the mod-scalar class of x₁. -/
theorem boundary_primitive {A : C}
    (x₃ : A ⟶ (torsionRow R n).X₃) (x₂ : A ⟶ R.X₂) (x₁ : A ⟶ R.X₁)
    (hx₃ : x₂ ≫ R.g = x₃ ≫ (kernel.ι (scalarHom R n)).τ₃)
    (hx₁ : x₁ ≫ R.f = x₂ ≫ n • 𝟙 R.X₂) :
    x₃ ≫ boundary R hR n = x₁ ≫ (cokernel.π (scalarHom R n)).τ₁ := by
  exact (snakeInput R hR n).δ_eq x₃ x₂ x₁ hx₃ hx₁

end CategoryTheory.ShortComplex.ScalarTorsion
