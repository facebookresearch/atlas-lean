/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionComponentCharts
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionNaturality

/-!
# The scalar Bockstein on actual component kernels and cokernels

For a short exact row R and integer n, the native scalar snake boundary transports
through the constructed component charts to ker(n·1 on R.X₃) → coker(n·1 on R.X₁).
An original middle lift computes this map: divide its scalar image by the original
first inclusion and project the resulting primitive modulo n. The construction
and its characteristic equation use the kernel and cokernel projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : ShortComplex C) (hR : R.ShortExact) (n : ℤ)

/-- The scalar Bockstein uses the native snake boundary and its component charts. -/
def bockstein : kernel (n • 𝟙 R.X₃) ⟶ cokernel (n • 𝟙 R.X₁) :=
  (torsionX₃Iso R n).inv ≫ boundary R hR n ≫ (quotientX₁Iso R n).hom

/-- Original primitives compute the Bockstein: if x₂ lifts x₃ and n·x₂ is the
first inclusion of x₁, then β(x₃) is the cokernel class of x₁. -/
theorem bockstein_primitive {A : C}
    (x₃ : A ⟶ kernel (n • 𝟙 R.X₃)) (x₂ : A ⟶ R.X₂) (x₁ : A ⟶ R.X₁)
    (h₂ : x₂ ≫ R.g = x₃ ≫ kernel.ι (n • 𝟙 R.X₃))
    (h₁ : x₁ ≫ R.f = x₂ ≫ n • 𝟙 R.X₂) :
    x₃ ≫ bockstein R hR n = x₁ ≫ cokernel.π (n • 𝟙 R.X₁) := by
  have h := boundary_primitive R hR n
    (x₃ ≫ (torsionX₃Iso R n).inv) x₂ x₁
    (by rw [Category.assoc, torsionX₃Iso_inv_ι]; exact h₂) h₁
  have hc := congrArg (fun f => f ≫ (quotientX₁Iso R n).hom) h
  simpa only [bockstein, Category.assoc, quotientX₁Iso_π] using hc

/-- A nonzero mod-scalar primitive gives a nonzero Bockstein value on its torsion lift. -/
theorem bockstein_value_ne_zero_of_primitive {A : C}
    (x₃ : A ⟶ kernel (n • 𝟙 R.X₃)) (x₂ : A ⟶ R.X₂) (x₁ : A ⟶ R.X₁)
    (h₂ : x₂ ≫ R.g = x₃ ≫ kernel.ι (n • 𝟙 R.X₃))
    (h₁ : x₁ ≫ R.f = x₂ ≫ n • 𝟙 R.X₂)
    (hx : x₁ ≫ cokernel.π (n • 𝟙 R.X₁) ≠ 0) :
    x₃ ≫ bockstein R hR n ≠ 0 := by
  rw [bockstein_primitive R hR n x₃ x₂ x₁ h₂ h₁]
  exact hx

/-- If the Bockstein is zero, every such original primitive projects to zero modulo n. -/
theorem primitive_mod_scalar_zero_of_bockstein_zero (hβ : bockstein R hR n = 0)
    {A : C} (x₃ : A ⟶ kernel (n • 𝟙 R.X₃)) (x₂ : A ⟶ R.X₂) (x₁ : A ⟶ R.X₁)
    (h₂ : x₂ ≫ R.g = x₃ ≫ kernel.ι (n • 𝟙 R.X₃))
    (h₁ : x₁ ≫ R.f = x₂ ≫ n • 𝟙 R.X₂) :
    x₁ ≫ cokernel.π (n • 𝟙 R.X₁) = 0 := by
  rw [← bockstein_primitive R hR n x₃ x₂ x₁ h₂ h₁, hβ, Limits.comp_zero]

end CategoryTheory.ShortComplex.ScalarTorsion
