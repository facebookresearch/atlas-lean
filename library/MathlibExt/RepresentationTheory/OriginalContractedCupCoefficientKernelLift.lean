/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalHigherCupCoefficientKernelLift

/-!
# Original contracted cup maps lift into actual output coefficient kernels

The original coefficient-product square combines with cup naturality. The tensor
of original input kernel inclusions therefore has its contracted cup image in
the kernel of the actual output coefficient. The native kernel universal
property gives that map and its original inclusion equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace MathlibExt.OriginalHigherCupCoefficients

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k G : Type u} [CommRing k] [Group G]

/-- **Original input coefficient kernels kill the contracted-cup output coefficient.**
Fix representations \(A,B,C,A',B',C'\), actual products \(\mu,\mu'\), and
coefficient maps \(f,g,h\) with original square \(\mu h=(f\otimes g)\mu'\).
Let \(\iota_f,\iota_g\) be the native kernel inclusions of \(H^p(f),H^q(g)\).
Then
\[(\iota_f\otimes\iota_g)\smile_\mu H^{p+q}(h)=0.\]
The original output coefficient map and product are retained, with no tensor
kernel interchange or flatness assumption.

Source: derived here.
-/
theorem originalContractedCup_kernel_tensor_output_zero
    {A B C A' B' C' : Rep k G} (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (w : μ ≫ h = (f ⊗ₘ g) ≫ μ')
    (p q : ℕ) :
    (kernel.ι (groupCohomology.map (MonoidHom.id G) f p) ⊗ₘ
        kernel.ι (groupCohomology.map (MonoidHom.id G) g q)) ≫
      originalContractedHigherCup μ p q ≫
        groupCohomology.map (MonoidHom.id G) h (p + q) = 0 := by
  dsimp only [originalContractedHigherCup]
  rw [Category.assoc, ← groupCohomology.map_id_comp, w,
    groupCohomology.map_id_comp]
  have hz := originalHigherCup_kernel_tensor_output_zero f g p q
  simpa only [Category.assoc, Limits.zero_comp] using
    congrArg (fun a => a ≫ groupCohomology.map (MonoidHom.id G) μ' (p + q)) hz

/-- **The actual contracted cup gives a native map into the output coefficient kernel.**
For the same original data, put \(K_f=\ker H^p(f)\), \(K_g=\ker H^q(g)\),
and \(K_h=\ker H^{p+q}(h)\). The native kernel universal property gives
\[L_{\mu,f,g,h}:K_f\otimes K_g\longrightarrow K_h.\]
Its defining source map is the original contracted cup of the two kernel inclusions.

Source: derived here.
-/
def originalContractedCupCoefficientKernelLift
    {A B C A' B' C' : Rep k G} (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (w : μ ≫ h = (f ⊗ₘ g) ≫ μ')
    (p q : ℕ) :
    kernel (groupCohomology.map (MonoidHom.id G) f p) ⊗
        kernel (groupCohomology.map (MonoidHom.id G) g q) ⟶
      kernel (groupCohomology.map (MonoidHom.id G) h (p + q)) :=
  kernel.lift (groupCohomology.map (MonoidHom.id G) h (p + q))
    ((kernel.ι (groupCohomology.map (MonoidHom.id G) f p) ⊗ₘ
        kernel.ι (groupCohomology.map (MonoidHom.id G) g q)) ≫
      originalContractedHigherCup μ p q)
    (originalContractedCup_kernel_tensor_output_zero μ μ' f g h w p q)

/-- **The actual contracted-cup kernel lift retains the original inclusion equation.**
For \(L_{\mu,f,g,h}\), original input inclusions and output inclusion \(\iota_h\),
\[L_{\mu,f,g,h}\iota_h=(\iota_f\otimes\iota_g)\smile_\mu.\]
Every kernel object, inclusion and contracted cup is the original native map.

Source: derived here.
-/
theorem originalContractedCupCoefficientKernelLift_inclusion
    {A B C A' B' C' : Rep k G} (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C')
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (w : μ ≫ h = (f ⊗ₘ g) ≫ μ')
    (p q : ℕ) :
    originalContractedCupCoefficientKernelLift μ μ' f g h w p q ≫
        kernel.ι (groupCohomology.map (MonoidHom.id G) h (p + q)) =
      (kernel.ι (groupCohomology.map (MonoidHom.id G) f p) ⊗ₘ
          kernel.ι (groupCohomology.map (MonoidHom.id G) g q)) ≫
        originalContractedHigherCup μ p q :=
  kernel.lift_ι _ _ _

end MathlibExt.OriginalHigherCupCoefficients
