/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalHigherContractedCupCoefficientNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Original higher cups give actual maps into coefficient kernels

The native coefficient kernel inclusions retain their original cohomology
classes. Cup naturality makes their tensor cup map land in the kernel of the
actual output coefficient. The existing native kernel lift supplies the map
and its inclusion equation, without a new kernel factory or exact tensor claim.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k G : Type u} [CommRing k] [Group G]

/-- **The original tensor cup of actual coefficient kernels is killed by the output map.**
Fix \(k,G,A,B,A',B',f,g,p,q\), with actual coefficient maps
\(f:A\to A'\), \(g:B\to B'\). Let \(K_f=\ker H^p(f)\), \(K_g=\ker H^q(g)\)
and \(\iota_f,\iota_g\) be their original native inclusions. Then
\[(\iota_f\otimes\iota_g)\smile\,H^{p+q}(f\otimes g)=0.\]
This is equality of actual morphisms; tensor-kernel preservation is not asserted.

Source: derived here.
-/
theorem originalHigherCup_kernel_tensor_output_zero
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ) :
    (kernel.ι (groupCohomology.map (MonoidHom.id G) f p) ⊗ₘ
        kernel.ι (groupCohomology.map (MonoidHom.id G) g q)) ≫
      groupCohomology.cup G k A B p q ≫
        groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q) = 0 := by
  rw [Category.assoc, groupCohomology.cup_naturality]
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  simp only [kernel.condition]
  have hz : (0 : kernel (groupCohomology.map (MonoidHom.id G) f p) ⟶
      groupCohomology A' p) ⊗ₘ
      (0 : kernel (groupCohomology.map (MonoidHom.id G) g q) ⟶
        groupCohomology B' q) = 0 := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro x y
    simp only [ModuleCat.MonoidalCategory.hom_tensorHom, TensorProduct.map_tmul,
      LinearMap.zero_apply, TensorProduct.zero_tmul]
  rw [hz, Limits.zero_comp]

/-- **The original kernel cup has an actual native lift into the output coefficient kernel.**
For the original maps and kernel data above, let
\(K_{f\otimes g}=\ker H^{p+q}(f\otimes g)\). The native kernel universal
property gives the actual morphism
\[K_f\otimes K_g\longrightarrow K_{f\otimes g}.\]
Its composite with the original output kernel inclusion is the cup of the two
original input inclusions. No kernel/tensor interchange is assumed.

Source: derived here.
-/
def originalHigherCupCoefficientKernelLift
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ) :
    kernel (groupCohomology.map (MonoidHom.id G) f p) ⊗
        kernel (groupCohomology.map (MonoidHom.id G) g q) ⟶
      kernel (groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)) :=
  kernel.lift (groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q))
    ((kernel.ι (groupCohomology.map (MonoidHom.id G) f p) ⊗ₘ
        kernel.ι (groupCohomology.map (MonoidHom.id G) g q)) ≫
      groupCohomology.cup G k A B p q)
    (originalHigherCup_kernel_tensor_output_zero f g p q)

/-- **The native higher cup kernel lift retains the actual original cup inclusions.**
With the same original data, the native lift \(L_{f,g}\) satisfies
\[L_{f,g}\iota_{f\otimes g}=(\iota_f\otimes\iota_g)\smile.\]
The kernel objects and inclusion maps are the original native ones.

Source: derived here.
-/
theorem originalHigherCupCoefficientKernelLift_inclusion
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ) :
    originalHigherCupCoefficientKernelLift f g p q ≫
        kernel.ι (groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)) =
      (kernel.ι (groupCohomology.map (MonoidHom.id G) f p) ⊗ₘ
          kernel.ι (groupCohomology.map (MonoidHom.id G) g q)) ≫
        groupCohomology.cup G k A B p q := by
  exact kernel.lift_ι _ _ _

/-- **The actual higher cup kernel lift is uniquely determined by its original inclusion.**
For the original \(K_f,K_g,K_{f\otimes g}\), any actual morphism whose inclusion
composite is \((\iota_f\otimes\iota_g)\smile\) equals the native lift:
\[z\iota_{f\otimes g}=(\iota_f\otimes\iota_g)\smile\ \Longrightarrow\ z=L_{f,g}.\]
Uniqueness comes from the original native kernel inclusion being monic.

Source: derived here.
-/
theorem originalHigherCupCoefficientKernelLift_unique
    {A B A' B' : Rep k G} (f : A ⟶ A') (g : B ⟶ B') (p q : ℕ)
    (z : kernel (groupCohomology.map (MonoidHom.id G) f p) ⊗
        kernel (groupCohomology.map (MonoidHom.id G) g q) ⟶
      kernel (groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)))
    (hz : z ≫ kernel.ι (groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)) =
      (kernel.ι (groupCohomology.map (MonoidHom.id G) f p) ⊗ₘ
        kernel.ι (groupCohomology.map (MonoidHom.id G) g q)) ≫
        groupCohomology.cup G k A B p q) : z = originalHigherCupCoefficientKernelLift f g p q := by
  apply (cancel_mono (kernel.ι
    (groupCohomology.map (MonoidHom.id G) (f ⊗ₘ g) (p + q)))).mp
  rw [hz, originalHigherCupCoefficientKernelLift_inclusion]

end MathlibExt.OriginalHigherCupCoefficients
