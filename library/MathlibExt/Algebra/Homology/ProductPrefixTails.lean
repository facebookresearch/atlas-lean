/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalPrefixLaws
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual product-prefix readouts and their tail kernels

Unop of the genuine prefix inclusion gives the product-total readout.
The nested prefix chain maps give compatible drop maps. The tail and layer
objects are native kernels in the category of complexes; no expected total
or spectral-sequence comparison is an input.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

private lemma epi_unop_of_mono {D : Type*} [Category* D]
    {X Y : Dᵒᵖ} (f : X ⟶ Y) [Mono f] : Epi f.unop := by
  constructor
  intro Z g h hgh
  have hop : g.op ≫ f = h.op ≫ f :=
    congrArg (fun a : Opposite.unop Y ⟶ Z => a.op) hgh
  exact Quiver.Hom.op_inj ((cancel_mono f).mp hop)

variable {D : Type*} [Category* D] [Abelian D]
  {I₁ I₁₂ : Type*} {c₁ : ComplexShape I₁}
  (K : HomologicalComplex₂ Dᵒᵖ c₁ (ComplexShape.down ℤ))
  (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ (ComplexShape.down ℤ) c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

noncomputable def productTotalComplex : HomologicalComplex D c₁₂.symm :=
  (K.total c₁₂).unop

noncomputable def productPrefixComplex (N : ℤ) : HomologicalComplex D c₁₂.symm :=
  (K.totalPrefixComplex c₁₂ N).unop

noncomputable def productPrefixProjection (N : ℤ) :
    K.productTotalComplex c₁₂ ⟶ K.productPrefixComplex c₁₂ N :=
  (HomologicalComplex.unopFunctor D c₁₂).map ((K.totalPrefixInclusion c₁₂ N).op)

noncomputable def productPrefixDrop (N M : ℤ) (hNM : N ≤ M) :
    K.productPrefixComplex c₁₂ M ⟶ K.productPrefixComplex c₁₂ N :=
  (HomologicalComplex.unopFunctor D c₁₂).map ((K.totalPrefixMap c₁₂ N M hNM).op)

@[simp]
lemma productPrefixProjection_f (N : ℤ) (n : I₁₂) :
    (K.productPrefixProjection c₁₂ N).f n = ((K.totalPrefixInclusion c₁₂ N).f n).unop := rfl

lemma productPrefixProjection_epi (N : ℤ) : Epi (K.productPrefixProjection c₁₂ N) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  letI : Mono ((K.totalPrefixInclusion c₁₂ N).f n) := by
    change Mono (image.ι (K.totalTermProjector c₁₂ (fun j : ℤ => j ≤ N) n))
    infer_instance
  change Epi (((K.totalPrefixInclusion c₁₂ N).f n).unop)
  exact epi_unop_of_mono ((K.totalPrefixInclusion c₁₂ N).f n)

lemma productPrefixDrop_epi (N M : ℤ) (hNM : N ≤ M) :
    Epi (K.productPrefixDrop c₁₂ N M hNM) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  letI : Mono ((K.totalPrefixMap c₁₂ N M hNM).f n) := by
    change Mono (K.totalPrefixTermMap c₁₂ N M n)
    exact K.totalPrefixTermMap_mono c₁₂ N M hNM n
  change Epi (((K.totalPrefixMap c₁₂ N M hNM).f n).unop)
  exact epi_unop_of_mono ((K.totalPrefixMap c₁₂ N M hNM).f n)

lemma productPrefixProjection_drop (N M : ℤ) (hNM : N ≤ M) :
    K.productPrefixProjection c₁₂ M ≫ K.productPrefixDrop c₁₂ N M hNM =
      K.productPrefixProjection c₁₂ N := by
  let U := HomologicalComplex.unopFunctor D c₁₂
  let u : K.totalPrefixComplex c₁₂ N ⟶ K.totalPrefixComplex c₁₂ M :=
    K.totalPrefixMap c₁₂ N M hNM
  let s : K.totalPrefixComplex c₁₂ M ⟶ K.total c₁₂ := K.totalPrefixInclusion c₁₂ M
  let t : K.totalPrefixComplex c₁₂ N ⟶ K.total c₁₂ := K.totalPrefixInclusion c₁₂ N
  change U.map s.op ≫ U.map u.op = U.map t.op
  have h : u ≫ s = t := K.totalPrefixMap_inclusion c₁₂ N M hNM
  calc
    _ = U.map ((u ≫ s).op) := (U.map_comp s.op u.op).symm
    _ = U.map t.op :=
      congrArg (fun a : K.totalPrefixComplex c₁₂ N ⟶ K.total c₁₂ => U.map a.op) h

/-- Prefix tail N is the actual kernel of the total-to-prefix-N readout. -/
noncomputable def productPrefixTail (N : ℤ) : HomologicalComplex D c₁₂.symm :=
  kernel (K.productPrefixProjection c₁₂ N)

noncomputable def productPrefixTailInclusion (N : ℤ) :
    K.productPrefixTail c₁₂ N ⟶ K.productTotalComplex c₁₂ :=
  kernel.ι (K.productPrefixProjection c₁₂ N)

noncomputable def productPrefixTailMap (N M : ℤ) (hNM : N ≤ M) :
    K.productPrefixTail c₁₂ M ⟶ K.productPrefixTail c₁₂ N :=
  kernel.lift (K.productPrefixProjection c₁₂ N)
    (K.productPrefixTailInclusion c₁₂ M) (by
      have hM : K.productPrefixTailInclusion c₁₂ M ≫ K.productPrefixProjection c₁₂ M = 0 :=
        kernel.condition (K.productPrefixProjection c₁₂ M)
      rw [← K.productPrefixProjection_drop c₁₂ N M hNM,
        ← Category.assoc, hM, Limits.zero_comp])

lemma productPrefixTailMap_inclusion (N M : ℤ) (hNM : N ≤ M) :
    K.productPrefixTailMap c₁₂ N M hNM ≫ K.productPrefixTailInclusion c₁₂ N =
      K.productPrefixTailInclusion c₁₂ M :=
  kernel.lift_ι _ _ _

noncomputable def productPrefixLayer (N M : ℤ) (hNM : N ≤ M) :
    HomologicalComplex D c₁₂.symm :=
  kernel (K.productPrefixDrop c₁₂ N M hNM)

noncomputable def productPrefixTailToLayer (N M : ℤ) (hNM : N ≤ M) :
    K.productPrefixTail c₁₂ N ⟶ K.productPrefixLayer c₁₂ N M hNM :=
  kernel.lift (K.productPrefixDrop c₁₂ N M hNM)
    (K.productPrefixTailInclusion c₁₂ N ≫ K.productPrefixProjection c₁₂ M) (by
      have hN : K.productPrefixTailInclusion c₁₂ N ≫ K.productPrefixProjection c₁₂ N = 0 :=
        kernel.condition (K.productPrefixProjection c₁₂ N)
      rw [Category.assoc, K.productPrefixProjection_drop c₁₂ N M hNM, hN])

lemma productPrefixTailToLayer_inclusion (N M : ℤ) (hNM : N ≤ M) :
    K.productPrefixTailToLayer c₁₂ N M hNM ≫ kernel.ι (K.productPrefixDrop c₁₂ N M hNM) =
      K.productPrefixTailInclusion c₁₂ N ≫ K.productPrefixProjection c₁₂ M :=
  kernel.lift_ι _ _ _

lemma productPrefixTailMap_layer_zero (N M : ℤ) (hNM : N ≤ M) :
    K.productPrefixTailMap c₁₂ N M hNM ≫ K.productPrefixTailToLayer c₁₂ N M hNM = 0 := by
  let i : K.productPrefixLayer c₁₂ N M hNM ⟶ K.productPrefixComplex c₁₂ M :=
    kernel.ι (K.productPrefixDrop c₁₂ N M hNM)
  letI : Mono i := by
    change Mono (kernel.ι (K.productPrefixDrop c₁₂ N M hNM))
    infer_instance
  apply (cancel_mono i).mp
  change (K.productPrefixTailMap c₁₂ N M hNM ≫ K.productPrefixTailToLayer c₁₂ N M hNM) ≫ i =
    0 ≫ i
  have hi : K.productPrefixTailToLayer c₁₂ N M hNM ≫ i =
      K.productPrefixTailInclusion c₁₂ N ≫ K.productPrefixProjection c₁₂ M :=
    K.productPrefixTailToLayer_inclusion c₁₂ N M hNM
  have hM : K.productPrefixTailInclusion c₁₂ M ≫ K.productPrefixProjection c₁₂ M = 0 :=
    kernel.condition (K.productPrefixProjection c₁₂ M)
  rw [Category.assoc, hi, ← Category.assoc,
    K.productPrefixTailMap_inclusion c₁₂ N M hNM, hM, Limits.zero_comp]

end HomologicalComplex₂
