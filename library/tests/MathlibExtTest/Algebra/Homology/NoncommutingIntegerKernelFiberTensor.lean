/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelFiberCommutators
public import MathlibExtTest.Algebra.Homology.SplittingHomQuotientTensorControls
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public meta import Lean.Elab.Tactic.Omega

/-!
# Noncommuting integer row maps and tensor images of their kernel displacement

Use the published split row S:ℤ→ℤ⊞ℤ→ℤ, splitting s and H=-⊗ℤ/2. The unit shear
has middle matrix [[1,1],[0,1]]. The even and odd dilations have middle matrices
diag(3,1) and diag(4,1). Their commutators on the unit-endpoint fiber are respectively
2 and 3 in the first-endpoint coordinate. The first vanishes under H; the second survives.

The same tensor functor sends the injective integer doubling map to zero on a nonzero
object. Thus coefficient commutativity does not reflect source commutativity, even though
the mapped row retains its splitting. All morphisms below are the displayed integer maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace NoncommutingIntegerKernelFiberTensor

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex MonoidalCategory
open CategoryTheory.ShortComplex.Splitting SplittingHomQuotientTensorControls

/-- The integer scalar three is the identity plus the published doubling morphism.

On Z=ℤ, \(\operatorname{three}(n)=3n\).

Source: derived here using the additive Hom group. -/
def three : Z ⟶ Z := 𝟙 Z + twice

/-- The unit shear has endpoint identities and section defect the integer identity.

On S₂=ℤ⊞ℤ, \(A(a,b)=(a+b,b)\).

Source: the published homMk constructor. -/
def shear : S ⟶ S := homMk splitting splitting (𝟙 Z) (𝟙 Z) (𝟙 Z)

/-- The even-displacement dilation multiplies the first coordinate by three.

On S₂=ℤ⊞ℤ, \(B_2(a,b)=(3a,b)\).

Source: the published homMk constructor with first endpoint 1+twice. -/
def evenDilation : S ⟶ S := homMk splitting splitting (𝟙 Z + twice) (𝟙 Z) 0

/-- The odd-displacement dilation multiplies the first coordinate by four.

On S₂=ℤ⊞ℤ, \(B_3(a,b)=(4a,b)\).

Source: the published homMk constructor with first endpoint 1+three. -/
def oddDilation : S ⟶ S := homMk splitting splitting (𝟙 Z + three) (𝟙 Z) 0

/-- The split section lifts the identity endpoint.

For y=1_Z, \(b(n)=(0,n)\) lies in the fiber of y.

Source: the published splitting fiberBase. -/
def base : S.endpointFiber (𝟙 Z) := splitting.fiberBase (𝟙 Z)

/-- The shear followed by the even dilation acts on the section lift.

For the common endpoint \(1\star1\star1=1\), \(x_2(n)=(3n,n)\).

Source: the published endpointFiberRowMap. -/
def evenLeft : S.endpointFiber ((𝟙 Z) ≫ (shear ≫ evenDilation).τ₃) :=
  endpointFiberRowMap (shear ≫ evenDilation) base

/-- The reverse order has the same endpoint and a different first coordinate.

For the common endpoint \(1\star1\star1=1\), \(z_2(n)=(n,n)\).

Source: the published endpointFiberRowMap. -/
def evenRight : S.endpointFiber ((𝟙 Z) ≫ (shear ≫ evenDilation).τ₃) :=
  endpointFiberRowMap (evenDilation ≫ shear) base

/-- The shear followed by the odd dilation has first coordinate four.

For the common identity endpoint, \(x_3(n)=(4n,n)\).

Source: the published endpointFiberRowMap. -/
def oddLeft : S.endpointFiber ((𝟙 Z) ≫ (shear ≫ oddDilation).τ₃) :=
  endpointFiberRowMap (shear ≫ oddDilation) base

/-- The reverse odd order has first coordinate one.

For the common identity endpoint, \(z_3(n)=(n,n)\).

Source: the published endpointFiberRowMap. -/
def oddRight : S.endpointFiber ((𝟙 Z) ≫ (shear ≫ oddDilation).τ₃) :=
  endpointFiberRowMap (oddDilation ≫ shear) base

/-- The even square has the doubling first-map kernel displacement.

For the displayed integer routes, \(d_K(x_2,z_2)=\operatorname{twice}\star L_f\).

Source: the shear-dilation factorization with u=1 and p=1+twice. -/
theorem even_kernel_difference :
    kernelFiberDifference evenLeft evenRight = twice ≫ kernel.lift S.g S.f S.zero := by
  change kernelFiberDifference
      (endpointFiberRowMap
        (homMk splitting splitting (𝟙 Z) (𝟙 Z) (𝟙 Z) ≫
          homMk splitting splitting (𝟙 Z + twice) (𝟙 Z) 0) base)
      (endpointFiberRowMap
        (homMk splitting splitting (𝟙 Z + twice) (𝟙 Z) 0 ≫
          homMk splitting splitting (𝟙 Z) (𝟙 Z) (𝟙 Z)) base) = _
  rw [kernelFiber_shear_dilation_difference_eq_lift]
  simp only [Category.id_comp, add_sub_cancel_left]

/-- The even kernel displacement is nonzero before applying the coefficient functor.

For the integer routes, \(d_K(x_2,z_2)\ne0\).

Source: derived here by recovering twice with the split first retraction. -/
theorem even_kernel_difference_ne_zero : kernelFiberDifference evenLeft evenRight ≠ 0 := by
  intro h
  apply twice_ne_zero
  have hi := congrArg (fun k : Z ⟶ kernel S.g => k ≫ kernel.ι S.g ≫ splitting.r) h
  simpa only [even_kernel_difference, Category.assoc, kernel.lift_ι_assoc,
    splitting.f_r, Category.comp_id, Limits.zero_comp] using hi

/-- The two even routes are distinct lifts of the same endpoint.

For the displayed S and identity endpoint, \(x_2\ne z_2\).

Source: the kernel difference zero criterion. -/
theorem even_routes_ne : evenLeft ≠ evenRight := by
  intro h
  exact even_kernel_difference_ne_zero ((kernelFiberDifference_eq_zero_iff _ _).2 h)

/-- The integer shear and dilation3 fail to commute as row morphisms.

For the displayed A and B₂, \(A\star B_2\ne B_2\star A\).

Source: derived here by evaluating both middle routes on the section lift. -/
theorem shear_evenDilation_noncommuting : shear ≫ evenDilation ≠ evenDilation ≫ shear := by
  intro h
  apply even_routes_ne
  apply Subtype.ext
  exact congrArg (fun f : S ⟶ S => base.val ≫ f.τ₂) h

/-- The mapped even displacement is annihilated after the kernel comparison.

For H=-⊗ℤ/2, \(H(d_K(x_2,z_2))\star\kappa_H=0\).

Source: the published tensor_twice_zero and the first-map factorization. -/
theorem tensor_even_compared_difference_zero :
    H.map (kernelFiberDifference evenLeft evenRight) ≫ kernelComparison S.g H = 0 := by
  simp only [even_kernel_difference, H.map_comp, tensor_twice_zero, Limits.zero_comp]

/-- Tensoring makes the two noncommuting even routes agree on the endpoint fiber.

For H=-⊗ℤ/2, \(H_*(x_2)=H_*(z_2)\), while \(x_2\ne z_2\).

Source: the kernel comparison equality criterion. -/
theorem tensor_even_routes_eq : endpointFiberMap H evenLeft = endpointFiberMap H evenRight :=
  (kernelFiberMap_eq_iff_comparison_zero H _ _).2 tensor_even_compared_difference_zero

/-- Scalar three is mapped to the identity on the tensor-unit image.

For H=-⊗ℤ/2, \(H(\operatorname{three})=1_{H(Z)}\).

Source: additive functoriality and the published annihilation of twice. -/
theorem tensor_three_id : H.map three = 𝟙 (H.obj Z) := by
  simp only [three, H.map_add, H.map_id, tensor_twice_zero, add_zero]

/-- The tensor-unit image is nonzero, witnessed through its unit isomorphism.

For H=-⊗ℤ/2, \(1_{H(Z)}\ne0\).

Source: derived here from λ_{ℤ/2} and the nonzero unit in ℤ/2. -/
theorem tensor_identity_ne_zero : (𝟙 (H.obj Z) : H.obj Z ⟶ H.obj Z) ≠ 0 := by
  intro h
  have ht := congrArg (fun k : H.obj Z ⟶ H.obj Z => (λ_ T).inv ≫ k ≫ (λ_ T).hom) h
  have he : (𝟙 T : T ⟶ T) = 0 := by
    simpa only [Category.id_comp, Iso.inv_hom_id, Limits.comp_zero,
      Limits.zero_comp] using ht
  have hv := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 2)) he
  norm_num at hv

/-- The odd square has the scalar-three first-map kernel displacement.

For the displayed integer routes, \(d_K(x_3,z_3)=\operatorname{three}\star L_f\).

Source: the shear-dilation factorization with u=1 and p=1+three. -/
theorem odd_kernel_difference :
    kernelFiberDifference oddLeft oddRight = three ≫ kernel.lift S.g S.f S.zero := by
  change kernelFiberDifference
      (endpointFiberRowMap
        (homMk splitting splitting (𝟙 Z) (𝟙 Z) (𝟙 Z) ≫
          homMk splitting splitting (𝟙 Z + three) (𝟙 Z) 0) base)
      (endpointFiberRowMap
        (homMk splitting splitting (𝟙 Z + three) (𝟙 Z) 0 ≫
          homMk splitting splitting (𝟙 Z) (𝟙 Z) (𝟙 Z)) base) = _
  rw [kernelFiber_shear_dilation_difference_eq_lift]
  simp only [Category.id_comp, add_sub_cancel_left]

/-- The odd route difference survives the same coefficient functor.

For H=-⊗ℤ/2, \(H_*(x_3)\ne H_*(z_3)\).

Source: the coefficient commutator criterion and H(three)=1 on a nonzero object. -/
theorem tensor_odd_routes_ne : endpointFiberMap H oddLeft ≠ endpointFiberMap H oddRight := by
  intro h
  change endpointFiberMap H
      (endpointFiberRowMap
        (homMk splitting splitting (𝟙 Z) (𝟙 Z) (𝟙 Z) ≫
          homMk splitting splitting (𝟙 Z + three) (𝟙 Z) 0) base) =
    endpointFiberMap H
      (endpointFiberRowMap
        (homMk splitting splitting (𝟙 Z + three) (𝟙 Z) 0 ≫
          homMk splitting splitting (𝟙 Z) (𝟙 Z) (𝟙 Z)) base) at h
  have hz := (kernelFiber_shear_dilation_map_eq_iff splitting H
    (𝟙 Z) (𝟙 Z + three) base).1 h
  have ht : H.map three = 0 := by
    simpa only [Category.id_comp, add_sub_cancel_left] using hz
  rw [tensor_three_id] at ht
  exact tensor_identity_ne_zero ht

/-- Integer doubling is a monomorphism of modules.

On Z=ℤ, \(\operatorname{twice}(a)=\operatorname{twice}(b)\implies a=b\).

Source: derived here from the concrete monomorphism criterion. -/
theorem mono_twice : Mono twice := by
  apply (ModuleCat.mono_iff_injective twice).2
  intro a b h
  change a + a = b + b at h
  omega

/-- Tensoring fails to preserve this monomorphism, giving a nonflat coefficient witness.

For H=-⊗ℤ/2, \(\operatorname{Mono}(\operatorname{twice})\) but
\(\neg\operatorname{Mono}(H(\operatorname{twice}))\).

Source: derived here from tensor_twice_zero and the nonzero tensor-unit image. -/
theorem tensor_twice_not_mono : ¬ Mono (H.map twice) := by
  intro h
  letI : Mono (H.map twice) := h
  apply tensor_identity_ne_zero
  apply (cancel_mono (H.map twice)).1
  simp only [tensor_twice_zero, Limits.comp_zero]

/-- The first endpoint of dilation3 has no left inverse over the integers.

For the displayed B₂, \(\neg\exists r:\mathbb Z\to\mathbb Z,\ r\star(B_2)_1=1\).

Source: derived here by evaluating a putative inverse on the integer unit. -/
theorem evenDilation_first_no_left_inverse :
    ¬ ∃ r : Z ⟶ Z, r ≫ evenDilation.τ₁ = 𝟙 Z := by
  rintro ⟨r, h⟩
  have hv := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h
  change r.hom (1 : ℤ) + (r.hom (1 : ℤ) + r.hom (1 : ℤ)) = 1 at hv
  omega

end NoncommutingIntegerKernelFiberTensor
