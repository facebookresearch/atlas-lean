/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductPrefixTails
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Homology images of product-prefix tails

The image of a tail's homology in total homology is the kernel of the homology
readout on the corresponding prefix. Nested tail inclusions induce monomorphisms
between these images.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {D : Type*} [Category* D] [Abelian D]
  {I₁ I₁₂ : Type*} {c₁ : ComplexShape I₁}
  (K : HomologicalComplex₂ Dᵒᵖ c₁ (ComplexShape.down ℤ))
  (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ (ComplexShape.down ℤ) c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

/-- The homology map from the actual tail to the product total. -/
def productPrefixTailHomologyToTotal (N : ℤ) (n : I₁₂) :
    (K.productPrefixTail c₁₂ N).homology n ⟶ (K.productTotalComplex c₁₂).homology n :=
  homologyMap (K.productPrefixTailInclusion c₁₂ N) n

/-- The actual prefix projection on homology. -/
def productPrefixHomologyProjection (N : ℤ) (n : I₁₂) :
    (K.productTotalComplex c₁₂).homology n ⟶ (K.productPrefixComplex c₁₂ N).homology n :=
  homologyMap (K.productPrefixProjection c₁₂ N) n

/-- The tail, product total, and prefix form the kernel row of the prefix projection. -/
def productPrefixProjectionShortComplex (N : ℤ) :
    ShortComplex (HomologicalComplex D c₁₂.symm) :=
  ShortComplex.mk (K.productPrefixTailInclusion c₁₂ N) (K.productPrefixProjection c₁₂ N)
    (kernel.condition (K.productPrefixProjection c₁₂ N))

theorem productPrefixProjectionShortComplex_shortExact (N : ℤ) :
    (K.productPrefixProjectionShortComplex c₁₂ N).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_kernel (K.productPrefixProjection c₁₂ N))
    (inferInstanceAs (Mono (kernel.ι (K.productPrefixProjection c₁₂ N))))
    (K.productPrefixProjection_epi c₁₂ N)

/-- Apply homology to the actual short exact tail, total, and prefix row. -/
def productPrefixHomologyRow (N : ℤ) (n : I₁₂) : ShortComplex D :=
  (K.productPrefixProjectionShortComplex c₁₂ N).map (homologyFunctor D c₁₂.symm n)

theorem productPrefixHomologyRow_exact (N : ℤ) (n : I₁₂) :
    (K.productPrefixHomologyRow c₁₂ N n).Exact :=
  (K.productPrefixProjectionShortComplex_shortExact c₁₂ N).homology_exact₂ n

/-- The native exactness comparison from the image of tail homology to the prefix kernel. -/
def productPrefixTailHomologyImageIsoKernel (N : ℤ) (n : I₁₂) :
    image (K.productPrefixTailHomologyToTotal c₁₂ N n) ≅
      kernel (K.productPrefixHomologyProjection c₁₂ N n) := by
  let S := K.productPrefixHomologyRow c₁₂ N n
  have hS : S.Exact := K.productPrefixHomologyRow_exact c₁₂ N n
  exact @asIso D _ (image S.f) (kernel S.g)
    (imageToKernel' S.f S.g S.zero) hS.isIso_imageToKernel'

@[reassoc]
lemma productPrefixTailHomologyImageIsoKernel_hom_ι (N : ℤ) (n : I₁₂) :
    (K.productPrefixTailHomologyImageIsoKernel c₁₂ N n).hom ≫
        kernel.ι (K.productPrefixHomologyProjection c₁₂ N n) =
      image.ι (K.productPrefixTailHomologyToTotal c₁₂ N n) := by
  let S := K.productPrefixHomologyRow c₁₂ N n
  exact kernel.lift_ι S.g (image.ι S.f) (image_ι_comp_eq_zero S.zero)

/-- The homology square for nested tails has the identity on total homology. -/
def productPrefixTailHomologySquare (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    Arrow.mk (K.productPrefixTailHomologyToTotal c₁₂ M n) ⟶
      Arrow.mk (K.productPrefixTailHomologyToTotal c₁₂ N n) :=
  Arrow.homMk' (homologyMap (K.productPrefixTailMap c₁₂ N M hNM) n) (𝟙 _) (by
    simp only [Category.comp_id, productPrefixTailHomologyToTotal, ← homologyMap_comp,
      K.productPrefixTailMap_inclusion c₁₂ N M hNM])

/-- Nested tails induce the transition map on their images in total homology. -/
def productPrefixTailHomologyImageMap (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    image (K.productPrefixTailHomologyToTotal c₁₂ M n) ⟶
      image (K.productPrefixTailHomologyToTotal c₁₂ N n) :=
  image.map (K.productPrefixTailHomologySquare c₁₂ N M hNM n)

@[reassoc]
lemma productPrefixTailHomologyImageMap_ι (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    K.productPrefixTailHomologyImageMap c₁₂ N M hNM n ≫
        image.ι (K.productPrefixTailHomologyToTotal c₁₂ N n) =
      image.ι (K.productPrefixTailHomologyToTotal c₁₂ M n) := by
  let sq := K.productPrefixTailHomologySquare c₁₂ N M hNM n
  calc
    _ = image.ι (K.productPrefixTailHomologyToTotal c₁₂ M n) ≫ 𝟙 _ :=
      image.map_ι sq
    _ = _ := Category.comp_id _

theorem productPrefixTailHomologyImageMap_mono (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    Mono (K.productPrefixTailHomologyImageMap c₁₂ N M hNM n) :=
  mono_of_mono_fac (K.productPrefixTailHomologyImageMap_ι c₁₂ N M hNM n)

/-- Read the image of tail-N homology on prefix M. -/
def productPrefixTailHomologyImageReadout (N M : ℤ) (n : I₁₂) :
    image (K.productPrefixTailHomologyToTotal c₁₂ N n) ⟶
      (K.productPrefixComplex c₁₂ M).homology n :=
  image.ι (K.productPrefixTailHomologyToTotal c₁₂ N n) ≫
    K.productPrefixHomologyProjection c₁₂ M n

lemma productPrefixTailHomologyImageMap_readout (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    K.productPrefixTailHomologyImageMap c₁₂ N M hNM n ≫
      K.productPrefixTailHomologyImageReadout c₁₂ N M n = 0 := by
  rw [productPrefixTailHomologyImageReadout, ← Category.assoc,
    K.productPrefixTailHomologyImageMap_ι,
    ← K.productPrefixTailHomologyImageIsoKernel_hom_ι c₁₂ M n, Category.assoc,
    kernel.condition, comp_zero]

/-- The smaller tail image is the kernel of the larger tail image's restriction. -/
def productPrefixTailHomologyImageMap_isKernel (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    IsLimit (KernelFork.ofι (K.productPrefixTailHomologyImageMap c₁₂ N M hNM n)
      (K.productPrefixTailHomologyImageMap_readout c₁₂ N M hNM n)) := by
  let e := K.productPrefixTailHomologyImageIsoKernel c₁₂ M n
  let π := K.productPrefixHomologyProjection c₁₂ M n
  let i := image.ι (K.productPrefixTailHomologyToTotal c₁₂ N n)
  have he : e.hom ≫ kernel.ι π = image.ι (K.productPrefixTailHomologyToTotal c₁₂ M n) :=
    K.productPrefixTailHomologyImageIsoKernel_hom_ι c₁₂ M n
  have he' : e.inv ≫ image.ι (K.productPrefixTailHomologyToTotal c₁₂ M n) =
      kernel.ι π := by
    rw [← he, Iso.inv_hom_id_assoc]
  letI := K.productPrefixTailHomologyImageMap_mono c₁₂ N M hNM n
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro T x hx
  change x ≫ i ≫ π = 0 at hx
  let f := kernel.lift π (x ≫ i) (by simpa only [Category.assoc] using hx)
  refine ⟨f ≫ e.inv, ?_⟩
  apply (cancel_mono i).1
  rw [Category.assoc, K.productPrefixTailHomologyImageMap_ι, Category.assoc, he']
  exact kernel.lift_ι _ _ _

/-- The quotient of the two tail images is the image of the prefix restriction. -/
def productPrefixTailHomologyImageCokernelIso (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    cokernel (K.productPrefixTailHomologyImageMap c₁₂ N M hNM n) ≅
      image (K.productPrefixTailHomologyImageReadout c₁₂ N M n) := by
  let S := ShortComplex.mk (K.productPrefixTailHomologyImageMap c₁₂ N M hNM n)
    (K.productPrefixTailHomologyImageReadout c₁₂ N M n)
    (K.productPrefixTailHomologyImageMap_readout c₁₂ N M hNM n)
  have hS : S.Exact :=
    S.exact_of_f_is_kernel (K.productPrefixTailHomologyImageMap_isKernel c₁₂ N M hNM n)
  exact IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel S.f) hS.isColimitImage

end HomologicalComplex₂
