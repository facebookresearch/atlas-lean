/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DownPrefixProjectorRowDecomposition
public import MathlibExt.Algebra.Homology.ProductPrefixTails
public import MathlibExt.CategoryTheory.Limits.ProjectorImageRowSplitting
public import MathlibExt.CategoryTheory.Limits.KernelSplitDecomposition
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public meta import Lean.Elab.Tactic.Omega

/-!
# The actual product-prefix layer term

The actual retained-row split decomposition identifies the kernel of the
component drop. Native kernel preservation by evaluation then identifies
the term of the actual layer complex. Differential compatibility is a
separate proof obligation.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {D : Type*} [Category* D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

noncomputable def productPrefixLayerComponentKernelIso (p n : ℤ) :
    kernel ((K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega)).f n) ≅
      (K.productIntegerRowComplex p).X n := by
  let P := K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p) n
  let Q := K.totalTermProjector (ComplexShape.down ℤ) (fun j => j ≤ p - 1) n
  let rowProj := K.downTotalRowProjection p n
  let rowIncl := K.downTotalRowInclusion p n
  have hs := projectorImageRow_split P Q rowProj rowIncl
    (K.totalTermProjector_idempotent (ComplexShape.down ℤ) (fun j => j ≤ p) n)
    (K.totalTermProjector_idempotent (ComplexShape.down ℤ) (fun j => j ≤ p - 1) n)
    (K.downIntegerPrefixProjector_row_decomposition p n)
    (K.downLowerPrefixProjector_rowProjection_zero p n)
    (K.downTotalRowInclusion_projection p n) (K.downTotalRowInclusion_prefix p n)
  let f : (K.productPrefixComplex (ComplexShape.down ℤ) p).X n ⟶
      (K.productPrefixComplex (ComplexShape.down ℤ) (p - 1)).X n :=
    (K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega)).f n
  let e : (K.productIntegerRowComplex p).X n ⟶
      (K.productPrefixComplex (ComplexShape.down ℤ) p).X n :=
    (K.downPrefixRowProjection p n).unop
  let t : (K.productPrefixComplex (ComplexShape.down ℤ) p).X n ⟶
      (K.productIntegerRowComplex p).X n :=
    (K.downPrefixRowSection p n).unop
  let r : (K.productPrefixComplex (ComplexShape.down ℤ) (p - 1)).X n ⟶
      (K.productPrefixComplex (ComplexShape.down ℤ) p).X n :=
    ((K.totalPrefixInclusion (ComplexShape.down ℤ) p).f n ≫
      K.totalPrefixTermRetraction (ComplexShape.down ℤ) (p - 1) n).unop
  have hef : e ≫ f = 0 := by
    have h := congrArg (fun m => m.unop) hs.1
    change e ≫ f = 0 at h
    exact h
  have het : e ≫ t = 𝟙 ((K.productIntegerRowComplex p).X n) := by
    have h := congrArg (fun m => m.unop) hs.2.1
    change e ≫ t = 𝟙 ((K.productIntegerRowComplex p).X n) at h
    exact h
  have hds : (f ≫ r) + (t ≫ e) =
      𝟙 ((K.productPrefixComplex (ComplexShape.down ℤ) p).X n) := by
    have h := congrArg (fun m => m.unop) hs.2.2
    change (f ≫ r) + (t ≫ e) =
      𝟙 ((K.productPrefixComplex (ComplexShape.down ℤ) p).X n) at h
    exact h
  exact kernelIsoOfSplitDecomposition f e t r hef het hds

noncomputable def productPrefixLayerTermIso (p n : ℤ) :
    (K.productPrefixLayer (ComplexShape.down ℤ) (p - 1) p (by omega)).X n ≅
      (K.productIntegerRowComplex p).X n := by
  let f := K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega)
  let G := HomologicalComplex.eval D (ComplexShape.down ℤ).symm n
  letI : ∀ i : ℤ, HasKernel (f.f i) := fun i => inferInstance
  letI : PreservesLimit (parallelPair f 0) G := by infer_instance
  exact PreservesKernel.iso G f ≪≫ K.productPrefixLayerComponentKernelIso p n

lemma productPrefixLayerComponentKernelIso_inv_ι (p n : ℤ) :
    (K.productPrefixLayerComponentKernelIso p n).inv ≫
        kernel.ι ((K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega)).f n) =
      (K.downPrefixRowProjection p n).unop := by
  dsimp only [productPrefixLayerComponentKernelIso, kernelIsoOfSplitDecomposition]
  exact kernel.lift_ι _ _ _

lemma productPrefixLayerTermIso_inv_inclusion (p n : ℤ) :
    (K.productPrefixLayerTermIso p n).inv ≫
        (kernel.ι (K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega))).f n =
      (K.downPrefixRowProjection p n).unop := by
  let f := K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega)
  let G := HomologicalComplex.eval D (ComplexShape.down ℤ).symm n
  letI : ∀ i : ℤ, HasKernel (f.f i) := fun i => inferInstance
  letI : PreservesLimit (parallelPair f 0) G := by infer_instance
  change ((K.productPrefixLayerComponentKernelIso p n).inv ≫
      (PreservesKernel.iso G f).inv) ≫ G.map (kernel.ι f) =
    (K.downPrefixRowProjection p n).unop
  rw [Category.assoc, PreservesKernel.iso_inv_ι]
  change (K.productPrefixLayerComponentKernelIso p n).inv ≫ kernel.ι (f.f n) =
    (K.downPrefixRowProjection p n).unop
  exact K.productPrefixLayerComponentKernelIso_inv_ι p n

end HomologicalComplex₂
