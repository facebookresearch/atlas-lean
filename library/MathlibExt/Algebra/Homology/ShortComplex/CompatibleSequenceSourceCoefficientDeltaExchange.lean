/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientConnectingMaps

/-!
# Joint original source and coefficient transport of native connecting maps

For actual original sequence functors L,L', compatible submodules K,K', a
source map u and a coefficient transformation α, the two native restricted or
quotient row routes agree. Their genuine composite row map gives the native
singleδ square directly. This packages the source/coefficient exchange without
an expected connecting map, quotient isomorphism or objectwise exactness field.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uR v t

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (K' : CompatibleSequenceSubmodules L')
  (hL : ∀ X, (L.obj X).ShortExact) (hL' : ∀ X, (L'.obj X).ShortExact)
  (hp : ∀ X, (K.K₂ X).comap (L.obj X).f.hom = K.K₁ X)
  (hi : ∀ X, (K.K₂ X).map (L.obj X).g.hom = K.K₃ X)
  (hp' : ∀ X, (K'.K₂ X).comap (L'.obj X).f.hom = K'.K₁ X)
  (hi' : ∀ X, (K'.K₂ X).map (L'.obj X).g.hom = K'.K₃ X)
  (α : L ⟶ L')
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (α.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (α.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (α.app X).τ₃.hom)

/-- **The native quotient boundary intertwines the actual composite source/coefficient map.**
For u:X→Y, let φ be the original quotient row map for u followed by the
coefficient row map α(Y). Genuine original exactness and the structural
preimage/image equalities earn both quotient SES values. Their native singleδ
maps obey δX;single(φ₁)[1]=single(φ₃);δ'Y with the original quotient carriers.

Source: derived here.
-/
theorem compatibleQuotientCoefficient_joint_singleDelta {X Y : C} (u : X ⟶ Y) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (K.quotientRowFunctor.map u ≫
            compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ Y).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (K.quotientRowFunctor.map u ≫
            compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ Y).τ₃ ≫
        (K'.quotientRowFunctor_shortExact hL' hp' hi' Y).singleδ :=
  ((K.quotientRowFunctor_shortExact hL hp hi X).singleTriangle.map
    (K'.quotientRowFunctor_shortExact hL' hp' hi' Y)
    (K.quotientRowFunctor.map u ≫
      compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ Y)).comm₃.symm

/-- **The actual alternate coefficient/source quotient route has the same boundary square.**
For the same original u and α, coefficient α(X) followed by the target
quotient source map equals the preceding actual composite route. Substitute
that earned naturality equality into the native square, preserving both
original endpoint maps and the positive shift without a new boundary factory.

Source: derived here.
-/
theorem compatibleQuotientCoefficient_joint_singleDelta_other_route
    {X Y : C} (u : X ⟶ Y) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X ≫
            K'.quotientRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleQuotientCoefficientApp K K' α h₁ h₂ h₃ X ≫
            K'.quotientRowFunctor.map u).τ₃ ≫
        (K'.quotientRowFunctor_shortExact hL' hp' hi' Y).singleδ := by
  rw [← compatibleQuotientCoefficient_source_interchange K K' α h₁ h₂ h₃ u]
  exact compatibleQuotientCoefficient_joint_singleDelta
    K K' hL hL' hp hi hp' hi' α h₁ h₂ h₃ u

/-- **The native kernel boundary intertwines the actual composite source/coefficient map.**
For u:X→Y, restrict the original source map and then α(Y) to the actual
compatible kernels. Genuine original SES and the two structural equalities
earn the kernel rows' exactness. Native single-triangle naturality gives the
composite first/third boundary square on these original kernel objects.

Source: derived here.
-/
theorem compatibleKernelCoefficient_joint_singleDelta {X Y : C} (u : X ⟶ Y) :
    (K.kernelRowFunctor_shortExact hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (K.kernelRowFunctor.map u ≫
            compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ Y).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (K.kernelRowFunctor.map u ≫
            compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ Y).τ₃ ≫
        (K'.kernelRowFunctor_shortExact hL' hp' hi' Y).singleδ :=
  ((K.kernelRowFunctor_shortExact hL hp hi X).singleTriangle.map
    (K'.kernelRowFunctor_shortExact hL' hp' hi' Y)
    (K.kernelRowFunctor.map u ≫
      compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ Y)).comm₃.symm

/-- **The actual alternate coefficient/source kernel route has the same boundary square.**
For the original u and α, the earned kernel coefficient natural transformation
identifies both restricted row routes. Replacing the source-first route by
the coefficient-first route retains the native boundary and all original
kernel carriers, with no expected kernel-map or connecting-map premise.

Source: derived here.
-/
theorem compatibleKernelCoefficient_joint_singleDelta_other_route
    {X Y : C} (u : X ⟶ Y) :
    (K.kernelRowFunctor_shortExact hL hp hi X).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ X ≫
            K'.kernelRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (compatibleKernelCoefficientApp K K' α h₁ h₂ h₃ X ≫
            K'.kernelRowFunctor.map u).τ₃ ≫
        (K'.kernelRowFunctor_shortExact hL' hp' hi' Y).singleδ := by
  rw [← compatibleKernelCoefficient_source_interchange K K' α h₁ h₂ h₃ u]
  exact compatibleKernelCoefficient_joint_singleDelta
    K K' hL hL' hp hi hp' hi' α h₁ h₂ h₃ u

end CategoryTheory.ShortComplex
