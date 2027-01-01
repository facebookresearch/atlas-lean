/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelBoundaryImageQuotient
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageQuotientNaturality

/-!
# Naturality of connecting-kernel quotients and image grades

A commuting diagram of the exact rows induces maps on the
connecting kernels, their common-boundary cokernels and the two ordered
images. The canonical kernel-boundary/image-grade isomorphism is natural
for those maps. Its projection square retains the middle
object of each exact diagram. No exactness of the vertical maps is needed.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace CategoryTheory.KernelBoundaryImageQuotient

variable {C : Type u} [Category.{v} C] [Abelian C]

section ConnectingMaps

variable {A L T X A' L' T' X' : C}
  (r : A ⟶ L) (δ : L ⟶ T) (hr : r ≫ δ = 0) (x : X ⟶ A)
  (r' : A' ⟶ L') (δ' : L' ⟶ T') (hr' : r' ≫ δ' = 0) (x' : X' ⟶ A')
  (p : A ⟶ A') (l : L ⟶ L') (t : T ⟶ T') (w : X ⟶ X')
  (hR : r ≫ l = p ≫ r') (hδ : δ ≫ t = l ≫ δ') (hX : x ≫ p = w ≫ x')

def connectingKernelMap : kernel δ ⟶ kernel δ' := kernel.map δ δ' l t hδ

include hR in
@[reassoc] theorem cycleProjection_naturality :
    cycleProjection r δ hr ≫ connectingKernelMap δ δ' l t hδ =
      p ≫ cycleProjection r' δ' hr' := by
  apply (cancel_mono (kernel.ι δ')).1
  simp only [Category.assoc, connectingKernelMap, kernel.map, kernel.lift_ι,
    kernel.lift_ι_assoc, cycleProjection_ι, cycleProjection_ι_assoc]
  exact hR

include hR hX in
theorem boundary_naturality :
    (x ≫ cycleProjection r δ hr) ≫ connectingKernelMap δ δ' l t hδ =
      w ≫ (x' ≫ cycleProjection r' δ' hr') := by
  rw [Category.assoc, cycleProjection_naturality r δ hr r' δ' hr' p l t hR hδ,
    ← Category.assoc, hX, Category.assoc]

def commonBoundaryMap : cokernel (x ≫ cycleProjection r δ hr) ⟶
    cokernel (x' ≫ cycleProjection r' δ' hr') :=
  cokernel.map (x ≫ cycleProjection r δ hr) (x' ≫ cycleProjection r' δ' hr')
    w (connectingKernelMap δ δ' l t hδ)
    (by exact boundary_naturality r δ hr x r' δ' hr' x' p l t w hR hδ hX)

@[reassoc] theorem commonBoundaryMap_π :
    cokernel.π (x ≫ cycleProjection r δ hr) ≫
        commonBoundaryMap r δ hr x r' δ' hr' x' p l t w hR hδ hX =
      connectingKernelMap δ δ' l t hδ ≫ cokernel.π (x' ≫ cycleProjection r' δ' hr') :=
  cokernel.π_desc _ _ _

@[reassoc] theorem projection_commonBoundaryMap :
    projection r δ hr x ≫ commonBoundaryMap r δ hr x r' δ' hr' x' p l t w hR hδ hX =
      p ≫ projection r' δ' hr' x' := by
  unfold projection
  rw [Category.assoc, commonBoundaryMap_π, ← Category.assoc,
    cycleProjection_naturality r δ hr r' δ' hr' p l t hR hδ, Category.assoc]

end ConnectingMaps

section ImageMaps

variable {A₀ A H A₀' A' H' : C}
  (a : A₀ ⟶ A) (b : A ⟶ H) (a' : A₀' ⟶ A') (b' : A' ⟶ H')
  (s : A₀ ⟶ A₀') (p : A ⟶ A') (q : H ⟶ H')
  (hA : a ≫ p = s ≫ a') (hB : b ≫ q = p ≫ b')

def targetImageSquare : Arrow.mk b ⟶ Arrow.mk b' := Arrow.homMk' p q hB.symm
def compositeImageSquare : Arrow.mk (a ≫ b) ⟶ Arrow.mk (a' ≫ b') :=
  Arrow.homMk' s q (by
    have h : (a ≫ b) ≫ q = s ≫ (a' ≫ b') := by
      rw [Category.assoc, hB, ← Category.assoc, hA, Category.assoc]
    exact h.symm)
def targetImageMap : image b ⟶ image b' := image.map (targetImageSquare b b' p q hB)
def compositeImageMap : image (a ≫ b) ⟶ image (a' ≫ b') :=
  image.map (compositeImageSquare a b a' b' s p q hA hB)

@[reassoc] theorem targetImageMap_ι :
    targetImageMap b b' p q hB ≫ image.ι b' = image.ι b ≫ q := by
  simpa [targetImageMap, targetImageSquare] using image.map_ι (targetImageSquare b b' p q hB)
@[reassoc] theorem compositeImageMap_ι :
    compositeImageMap a b a' b' s p q hA hB ≫ image.ι (a' ≫ b') = image.ι (a ≫ b) ≫ q := by
  simpa [compositeImageMap, compositeImageSquare] using
    image.map_ι (compositeImageSquare a b a' b' s p q hA hB)
@[reassoc] theorem imageCompMap_naturality :
    imageCompMap a b ≫ targetImageMap b b' p q hB =
      compositeImageMap a b a' b' s p q hA hB ≫ imageCompMap a' b' := by
  simpa only [targetImageMap, compositeImageMap] using
    CategoryTheory.imageCompMap_naturality a b a' b'
      (compositeImageSquare a b a' b' s p q hA hB) (targetImageSquare b b' p q hB) (by rfl)

def imageGradeMap : cokernel (imageCompMap a b) ⟶ cokernel (imageCompMap a' b') :=
  CategoryTheory.imageQuotientMap a b a' b' s p q hA hB
@[reassoc] theorem imageGradeMap_π :
    cokernel.π (imageCompMap a b) ≫ imageGradeMap a b a' b' s p q hA hB =
      targetImageMap b b' p q hB ≫ cokernel.π (imageCompMap a' b') := by
  simpa only [imageGradeMap, targetImageMap, targetImageSquare] using
    CategoryTheory.cokernel_π_imageQuotientMap a b a' b' s p q hA hB
@[reassoc] theorem imageGradeMap_fromOriginal :
    (factorThruImage b ≫ cokernel.π (imageCompMap a b)) ≫ imageGradeMap a b a' b' s p q hA hB =
      p ≫ (factorThruImage b' ≫ cokernel.π (imageCompMap a' b')) := by
  have h : factorThruImage b ≫ targetImageMap b b' p q hB = p ≫ factorThruImage b' := by
    simpa [targetImageMap, targetImageSquare] using image.factor_map (targetImageSquare b b' p q hB)
  rw [Category.assoc, imageGradeMap_π, ← Category.assoc, h, Category.assoc]

end ImageMaps

section Naturality

variable {A₀ A L T X H A₀' A' L' T' X' H' : C}
  (a : A₀ ⟶ A) (r : A ⟶ L) (δ : L ⟶ T) (ha : a ≫ r = 0) (hr : r ≫ δ = 0)
  (x : X ⟶ A) (hAR : (ShortComplex.mk a r ha).Exact) (hRD : (ShortComplex.mk r δ hr).Exact)
  (b : A ⟶ H) (hxb : x ≫ b = 0) (hXB : (ShortComplex.mk x b hxb).Exact)
  (a' : A₀' ⟶ A') (r' : A' ⟶ L') (δ' : L' ⟶ T') (ha' : a' ≫ r' = 0) (hr' : r' ≫ δ' = 0)
  (x' : X' ⟶ A') (hAR' : (ShortComplex.mk a' r' ha').Exact) (hRD' : (ShortComplex.mk r' δ' hr').Exact)
  (b' : A' ⟶ H') (hxb' : x' ≫ b' = 0) (hXB' : (ShortComplex.mk x' b' hxb').Exact)
  (s : A₀ ⟶ A₀') (p : A ⟶ A') (l : L ⟶ L') (t : T ⟶ T') (w : X ⟶ X') (q : H ⟶ H')
  (hA : a ≫ p = s ≫ a') (hR : r ≫ l = p ≫ r') (hδ : δ ≫ t = l ≫ δ')
  (hX : x ≫ p = w ≫ x') (hB : b ≫ q = p ≫ b')

/-- The grade comparison is natural for arbitrary maps of the exact diagrams. -/
@[reassoc] theorem imageIso_naturality :
    commonBoundaryMap r δ hr x r' δ' hr' x' p l t w hR hδ hX ≫
        (imageIso a' r' δ' ha' hr' x' hAR' hRD' b' hxb' hXB').hom =
      (imageIso a r δ ha hr x hAR hRD b hxb hXB).hom ≫
        imageGradeMap a b a' b' s p q hA hB := by
  letI : Epi (cycleProjection r δ hr) := cycleProjection_epi r δ hr hRD
  letI : Epi (projection r δ hr x) := by dsimp only [projection]; infer_instance
  apply (cancel_epi (projection r δ hr x)).1
  let m := commonBoundaryMap r δ hr x r' δ' hr' x' p l t w hR hδ hX
  let v := imageGradeMap a b a' b' s p q hA hB
  let e := imageIso a r δ ha hr x hAR hRD b hxb hXB
  let e' := imageIso a' r' δ' ha' hr' x' hAR' hRD' b' hxb' hXB'
  change projection r δ hr x ≫ (m ≫ e'.hom) = projection r δ hr x ≫ (e.hom ≫ v)
  calc
    projection r δ hr x ≫ (m ≫ e'.hom) =
        (p ≫ projection r' δ' hr' x') ≫ e'.hom := by
      rw [← Category.assoc, projection_commonBoundaryMap]
    _ = p ≫ (projection r' δ' hr' x' ≫ e'.hom) := Category.assoc _ _ _
    _ = p ≫ (factorThruImage b' ≫ cokernel.π (imageCompMap a' b')) :=
      congrArg (fun k => p ≫ k) (projection_imageIso_hom a' r' δ' ha' hr' x' hAR' hRD' b' hxb' hXB')
    _ = (factorThruImage b ≫ cokernel.π (imageCompMap a b)) ≫ v :=
      (imageGradeMap_fromOriginal a b a' b' s p q hA hB).symm
    _ = (projection r δ hr x ≫ e.hom) ≫ v :=
      congrArg (fun k => k ≫ v) (projection_imageIso_hom a r δ ha hr x hAR hRD b hxb hXB).symm
    _ = projection r δ hr x ≫ (e.hom ≫ v) := Category.assoc _ _ _

end Naturality

private theorem image_map_scalar {A H : C} (b : A ⟶ H) (n : ℤ)
    (h : (n • 𝟙 A) ≫ b = b ≫ (n • 𝟙 H)) :
    image.map (Arrow.homMk' (n • 𝟙 A) (n • 𝟙 H) h) = n • 𝟙 (image b) := by
  let sq : Arrow.mk b ⟶ Arrow.mk b := Arrow.homMk' (n • 𝟙 A) (n • 𝟙 H) h
  have hι : image.map sq ≫ image.ι b = image.ι b ≫ (n • 𝟙 H) := by
    simpa only [sq, Arrow.mk_hom, Arrow.homMk'_right] using image.map_ι sq
  apply (cancel_mono (image.ι b)).1
  calc
    image.map sq ≫ image.ι b = image.ι b ≫ (n • 𝟙 H) := hι
    _ = (n • 𝟙 (image b)) ≫ image.ι b := by
      simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]

/-- Uniform scalar diagrams give the scalar endomorphism of the image grade. -/
theorem imageGradeMap_scalar {A₀ A H : C} (a : A₀ ⟶ A) (b : A ⟶ H) (n : ℤ) :
    imageGradeMap a b a b (n • 𝟙 A₀) (n • 𝟙 A) (n • 𝟙 H)
      (by simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp])
      (by simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]) =
        n • 𝟙 (cokernel (imageCompMap a b)) := by
  have ha : a ≫ (n • 𝟙 A) = (n • 𝟙 A₀) ≫ a := by
    simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]
  have hb : b ≫ (n • 𝟙 H) = (n • 𝟙 A) ≫ b := by
    simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]
  have hmap : targetImageMap b b (n • 𝟙 A) (n • 𝟙 H) hb = n • 𝟙 (image b) := by
    change image.map (Arrow.homMk' (n • 𝟙 A) (n • 𝟙 H) hb.symm) = n • 𝟙 (image b)
    exact image_map_scalar b n hb.symm
  apply (cancel_epi (cokernel.π (imageCompMap a b))).1
  calc
    _ = targetImageMap b b (n • 𝟙 A) (n • 𝟙 H) hb ≫ cokernel.π (imageCompMap a b) :=
      imageGradeMap_π a b a b (n • 𝟙 A₀) (n • 𝟙 A) (n • 𝟙 H) ha hb
    _ = (n • 𝟙 (image b)) ≫ cokernel.π (imageCompMap a b) :=
      congrArg (fun f : image b ⟶ image b => f ≫ cokernel.π (imageCompMap a b)) hmap
    _ = _ := by
      simp only [comp_zsmul, zsmul_comp, Category.comp_id, Category.id_comp]

end CategoryTheory.KernelBoundaryImageQuotient
