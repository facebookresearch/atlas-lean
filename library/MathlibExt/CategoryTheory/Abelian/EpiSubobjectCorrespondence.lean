/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Subobjects along an epimorphism

The image of the pullback of a subobject along an epimorphism is that subobject.
Conversely, a subobject containing the kernel is the pullback of its image.
These identities give image preservation of intersections of subobjects containing
the same kernel.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Subobject

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C} (p : X ⟶ Y) [Epi p]

/-- Pulling back a target subobject and taking its image through the original
epimorphism returns that same target subobject. -/
theorem exists_pullback_eq_of_epi (A : Subobject Y) :
    (Subobject.«exists» p).obj ((Subobject.pullback p).obj A) = A := by
  let P := (Subobject.pullback p).obj A
  letI : Epi (Subobject.pullbackπ p A) :=
    Abelian.epi_fst_of_isLimit A.arrow p (Subobject.isPullback p A).isLimit
  letI : StrongEpi (Subobject.pullbackπ p A) := strongEpi_of_epi _
  change (Subobject.«exists» p).obj P = A
  rw [← Subobject.mk_arrow P, Subobject.exists_mk_eq_imageSubobject]
  have h : P.arrow ≫ p = Subobject.pullbackπ p A ≫ A.arrow :=
    (Subobject.isPullback p A).w.symm
  rw [h, imageSubobject_comp_of_strongEpi, imageSubobject_mono, Subobject.mk_arrow]

/-- The pullback on target subobjects is injective for a fixed epimorphism. -/
theorem pullback_obj_injective_of_epi : Function.Injective (Subobject.pullback p).obj := by
  intro A B h
  have h' := congrArg (Subobject.«exists» p).obj h
  simpa only [exists_pullback_eq_of_epi] using h'

/-- A subobject containing the fixed epimorphism's kernel is recovered from
its image by pullback. -/
theorem pullback_exists_eq_of_kernel_le (A : Subobject X) (hA : kernelSubobject p ≤ A) :
    (Subobject.pullback p).obj ((Subobject.«exists» p).obj A) = A := by
  apply le_antisymm
  · let q := cokernel.π A.arrow
    let t : kernel p ⟶ (A : C) :=
      (kernelSubobjectIso p).inv ≫ Subobject.ofLE _ _ hA
    have ht : t ≫ A.arrow = kernel.ι p := by
      simp only [t, Category.assoc, Subobject.ofLE_arrow, kernelSubobject_arrow']
    have hq : kernel.ι p ≫ q = 0 := by
      rw [← ht, Category.assoc, cokernel.condition, comp_zero]
    let e := asIso (Abelian.factorThruCoimage p)
    let d : Y ⟶ cokernel A.arrow :=
      e.inv ≫ cokernel.desc (kernel.ι p) q hq
    have hp : p ≫ d = q := by
      rw [← Abelian.coimage.fac p]
      change (Abelian.coimage.π p ≫ e.hom) ≫
        (e.inv ≫ cokernel.desc (kernel.ι p) q hq) = q
      simp only [Category.assoc, Iso.hom_inv_id_assoc, cokernel.π_desc]
    have hzero : A.arrow ≫ (p ≫ d) = 0 := by
      rw [hp, cokernel.condition]
    have hak : (A.arrow ≫ p) ≫ d = 0 :=
      (Category.assoc A.arrow p d).trans hzero
    have him : (Subobject.«exists» p).obj A ≤ kernelSubobject d :=
      Subobject.exists_le_of_comm p (factorThruKernelSubobject d (A.arrow ≫ p) hak)
        (factorThruKernelSubobject_comp_arrow d (A.arrow ≫ p) hak)
    have hk : kernelSubobject q = A := by
      let S : ShortComplex C := ShortComplex.cokernelSequence A.arrow
      have hseq : kernelSubobject S.g = imageSubobject S.f :=
        ((ShortComplex.exact_iff_image_eq_kernel S).1
          (ShortComplex.cokernelSequence_exact A.arrow)).symm
      have hqImage : kernelSubobject q = imageSubobject A.arrow := by
        change kernelSubobject S.g = imageSubobject S.f
        exact hseq
      exact hqImage.trans ((imageSubobject_mono A.arrow).trans (Subobject.mk_arrow A))
    have hpb := (Subobject.existsPullbackAdj p).gc.monotone_u him
    simpa only [Subobject.pullback_kernelSubobject, hp, hk] using hpb
  · exact Subobject.le_pullback_exists p A

section Complete

variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {ι : Type w}

omit [Epi p] in
/-- Pullback through a fixed map preserves arbitrary subobject intersections. -/
theorem pullback_iInf (A : ι → Subobject Y) :
    (Subobject.pullback p).obj (⨅ i, A i) = ⨅ i, (Subobject.pullback p).obj (A i) := by
  let gc := (Subobject.existsPullbackAdj p).gc
  apply le_antisymm
  · apply le_iInf
    intro i
    exact gc.monotone_u (iInf_le A i)
  · apply (gc _ _).1
    apply le_iInf
    intro i
    exact (gc _ _).2 (iInf_le (fun i => (Subobject.pullback p).obj (A i)) i)

omit [Epi p] in
/-- Images through a fixed map preserve arbitrary subobject unions. -/
theorem exists_iSup (A : ι → Subobject X) :
    (Subobject.«exists» p).obj (⨆ i, A i) = ⨆ i, (Subobject.«exists» p).obj (A i) := by
  let gc := (Subobject.existsPullbackAdj p).gc
  apply le_antisymm
  · apply (gc _ _).2
    apply iSup_le
    intro i
    exact (gc _ _).1 (le_iSup (fun i => (Subobject.«exists» p).obj (A i)) i)
  · apply iSup_le
    intro i
    exact gc.monotone_l (le_iSup A i)

/-- Image/intersection exchange is earned here because every subobject
contains the kernel of this same fixed epimorphism. -/
theorem exists_iInf_of_kernel_le (A : ι → Subobject X)
    (hA : ∀ i, kernelSubobject p ≤ A i) :
    (Subobject.«exists» p).obj (⨅ i, A i) = ⨅ i, (Subobject.«exists» p).obj (A i) := by
  apply pullback_obj_injective_of_epi p
  rw [pullback_exists_eq_of_kernel_le p _ (le_iInf hA), pullback_iInf]
  exact iInf_congr (fun i => (pullback_exists_eq_of_kernel_le p (A i) (hA i)).symm)

end Complete

end CategoryTheory.Subobject
