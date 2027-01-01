/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductPrefixLayerTermChart
public import MathlibExt.Algebra.Homology.DownPrefixRowMap
public meta import Lean.Elab.Tactic.Omega

/-!
# The actual product-prefix layer is the constructed horizontal row complex

The genuine product-row chain map is killed by the actual drop. Native
kernel.lift gives the row-to-layer map. Its components are the earned
layer-term inverses, so native isoOfComponents gives the complex chart.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {D : Type*} [Category* D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

lemma productRowPrefixInclusion_drop_zero (p : ℤ) :
    K.productRowPrefixInclusion p ≫
      K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  let f : (K.productPrefixComplex (ComplexShape.down ℤ) p).X n ⟶
      (K.productPrefixComplex (ComplexShape.down ℤ) (p - 1)).X n :=
    (K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega)).f n
  let e : (K.productIntegerRowComplex p).X n ⟶
      (K.productPrefixComplex (ComplexShape.down ℤ) p).X n :=
    (K.downPrefixRowProjection p n).unop
  let s : (K.productIntegerRowComplex p).X n ⟶ kernel f :=
    (K.productPrefixLayerComponentKernelIso p n).inv
  change e ≫ f = 0
  have hs : s ≫ kernel.ι f = e := K.productPrefixLayerComponentKernelIso_inv_ι p n
  calc
    _ = (s ≫ kernel.ι f) ≫ f := congrArg (fun a => a ≫ f) hs.symm
    _ = s ≫ (kernel.ι f ≫ f) := Category.assoc _ _ _
    _ = s ≫ 0 := congrArg (fun a => s ≫ a) (kernel.condition f)
    _ = 0 := Limits.comp_zero

noncomputable def productRowLayerMap (p : ℤ) :
    K.productIntegerRowComplex p ⟶
      K.productPrefixLayer (ComplexShape.down ℤ) (p - 1) p (by omega) :=
  kernel.lift (K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega))
    (K.productRowPrefixInclusion p) (K.productRowPrefixInclusion_drop_zero p)

lemma productRowLayerMap_f_inclusion (p n : ℤ) :
    (K.productRowLayerMap p).f n ≫
        (kernel.ι (K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega))).f n =
      (K.downPrefixRowProjection p n).unop := by
  have h := kernel.lift_ι
    (K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega))
    (K.productRowPrefixInclusion p) (K.productRowPrefixInclusion_drop_zero p)
  have hn := congrArg (fun φ => φ.f n) h
  change (K.productRowLayerMap p).f n ≫
      (kernel.ι (K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega))).f n =
    (K.productRowPrefixInclusion p).f n at hn
  exact hn.trans (K.productRowPrefixInclusion_f p n)

lemma productRowLayerMap_f (p n : ℤ) :
    (K.productRowLayerMap p).f n = (K.productPrefixLayerTermIso p n).inv := by
  let f := K.productPrefixDrop (ComplexShape.down ℤ) (p - 1) p (by omega)
  let G := HomologicalComplex.eval D (ComplexShape.down ℤ).symm n
  letI : ∀ i : ℤ, HasKernel (f.f i) := fun i => inferInstance
  letI : PreservesLimit (parallelPair f 0) G := by infer_instance
  let i : (K.productPrefixLayer (ComplexShape.down ℤ) (p - 1) p (by omega)).X n ⟶
      (K.productPrefixComplex (ComplexShape.down ℤ) p).X n := (kernel.ι f).f n
  letI : Mono i := by
    change Mono (G.map (kernel.ι f))
    rw [← kernelComparison_comp_ι f G, ← PreservesKernel.iso_hom]
    infer_instance
  have hl : (K.productRowLayerMap p).f n ≫ i = (K.downPrefixRowProjection p n).unop :=
    K.productRowLayerMap_f_inclusion p n
  have hr : (K.productPrefixLayerTermIso p n).inv ≫ i = (K.downPrefixRowProjection p n).unop :=
    K.productPrefixLayerTermIso_inv_inclusion p n
  exact (cancel_mono i).1 (hl.trans hr.symm)

noncomputable def productPrefixLayerComplexIso (p : ℤ) :
    K.productPrefixLayer (ComplexShape.down ℤ) (p - 1) p (by omega) ≅
      K.productIntegerRowComplex p :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n => (K.productPrefixLayerTermIso p n).symm) (by
      intro n m _
      let dLayer := (K.productPrefixLayer (ComplexShape.down ℤ) (p - 1) p (by omega)).d n m
      let dRow := (K.productIntegerRowComplex p).d n m
      change (K.productPrefixLayerTermIso p n).inv ≫ dLayer =
        dRow ≫ (K.productPrefixLayerTermIso p m).inv
      calc
        _ = (K.productRowLayerMap p).f n ≫ dLayer :=
          congrArg (fun f => f ≫ dLayer) (K.productRowLayerMap_f p n).symm
        _ = dRow ≫ (K.productRowLayerMap p).f m := (K.productRowLayerMap p).comm n m
        _ = _ := congrArg (fun f => dRow ≫ f) (K.productRowLayerMap_f p m))).symm

lemma productPrefixLayerComplexIso_inv (p : ℤ) :
    (K.productPrefixLayerComplexIso p).inv = K.productRowLayerMap p := by
  apply HomologicalComplex.hom_ext
  intro n
  change (K.productPrefixLayerTermIso p n).inv = (K.productRowLayerMap p).f n
  exact (K.productRowLayerMap_f p n).symm

noncomputable def productPrefixLayerHomologyIso (p n : ℤ) :
    (K.productPrefixLayer (ComplexShape.down ℤ) (p - 1) p (by omega)).homology n ≅
      (K.productIntegerRowComplex p).homology n :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.down ℤ).symm n).mapIso
    (K.productPrefixLayerComplexIso p)

end HomologicalComplex₂
