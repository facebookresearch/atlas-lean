/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCompositeBoundaryQuotient
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelBoundaryImageQuotientNaturality

/-!
# Naturality of common-boundary kernel-composition sequences

A commuting diagram of composable arrows, together with a map of their
common boundaries, induces a morphism of the three native cokernel terms.
Its projection equations retain the original kernel maps. The canonical
identification of the last cokernel with the restricted connecting image
is natural, giving the same sequence morphism with an image as last term.

All categories are abelian. No monomorphism or epimorphism condition is
imposed on the vertical maps.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.KernelCompositeBoundaryQuotient

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z X' Y' Z' : C}
  (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z')
  (hf : f ≫ y = x ≫ f') (hg : g ≫ z = y ≫ g')

def firstKernelMap : kernel f ⟶ kernel f' :=
  KernelBoundaryImageQuotient.connectingKernelMap f f' x y hf
def middleKernelMap : kernel (f ≫ g) ⟶ kernel (f' ≫ g') :=
  KernelBoundaryImageQuotient.connectingKernelMap (f ≫ g) (f' ≫ g') x z
    (by rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc])
def lastKernelMap : kernel g ⟶ kernel g' :=
  KernelBoundaryImageQuotient.connectingKernelMap g g' y z hg

@[reassoc] theorem firstKernelMap_ι : firstKernelMap f f' x y hf ≫ kernel.ι f' =
    kernel.ι f ≫ x := by
  simp only [firstKernelMap, KernelBoundaryImageQuotient.connectingKernelMap,
    kernel.map, kernel.lift_ι]
@[reassoc] theorem lastKernelMap_ι : lastKernelMap g g' y z hg ≫ kernel.ι g' =
    kernel.ι g ≫ y := by
  simp only [lastKernelMap, KernelBoundaryImageQuotient.connectingKernelMap,
    kernel.map, kernel.lift_ι]

def inclusionQuotientMap : cokernel (inclusion f g) ⟶ cokernel (inclusion f' g') :=
  cokernel.map (inclusion f g) (inclusion f' g') (firstKernelMap f f' x y hf)
    (middleKernelMap f g f' g' x y z hf hg) (by
      exact inclusion_naturality f g f' g' x y z hf hg)
@[reassoc] theorem inclusionQuotientMap_π :
    cokernel.π (inclusion f g) ≫ inclusionQuotientMap f g f' g' x y z hf hg =
      middleKernelMap f g f' g' x y z hf hg ≫ cokernel.π (inclusion f' g') :=
  cokernel.π_desc _ _ _

@[reassoc] theorem inclusionQuotientMap_obstructionInclusion :
    inclusionQuotientMap f g f' g' x y z hf hg ≫ obstructionInclusion f' g' =
      obstructionInclusion f g ≫ lastKernelMap g g' y z hg :=
  obstructionInclusion_naturality f g f' g' x y z hf hg

/-- The actual image map of the restricted connecting square. -/
def restrictedImageMap : image (connecting f g) ⟶ image (connecting f' g') :=
  KernelBoundaryImageQuotient.targetImageMap (connecting f g) (connecting f' g')
    (middleKernelMap f g f' g' x y z hf hg) (lastKernelMap g g' y z hg)
    (by exact connecting_naturality f g f' g' x y z hf hg)
@[reassoc] theorem restrictedImageMap_ι :
    restrictedImageMap f g f' g' x y z hf hg ≫ image.ι (connecting f' g') =
      image.ι (connecting f g) ≫ lastKernelMap g g' y z hg :=
  KernelBoundaryImageQuotient.targetImageMap_ι _ _ _ _ _

/-- The original cokernel-to-image isomorphisms commute with the native maps. -/
@[reassoc] theorem obstructionImageIso_naturality :
    inclusionQuotientMap f g f' g' x y z hf hg ≫ (obstructionImageIso f' g').hom =
      (obstructionImageIso f g).hom ≫ restrictedImageMap f g f' g' x y z hf hg := by
  apply (cancel_mono (image.ι (connecting f' g'))).1
  simp only [Category.assoc, obstructionImageIso_hom_ι, obstructionImageIso_hom_ι_assoc,
    restrictedImageMap_ι, restrictedImageMap_ι_assoc]
  exact inclusionQuotientMap_obstructionInclusion f g f' g' x y z hf hg

section Boundaries

variable {W W' : C} (b : W ⟶ kernel f) (b' : W' ⟶ kernel f') (w : W ⟶ W')
  (hb : b ≫ firstKernelMap f f' x y hf = w ≫ b')

def boundaryQuotientMap : cokernel b ⟶ cokernel b' :=
  cokernel.map b b' w (firstKernelMap f f' x y hf) hb

include hb in
theorem composedBoundary_naturality :
    (b ≫ inclusion f g) ≫ middleKernelMap f g f' g' x y z hf hg =
      w ≫ (b' ≫ inclusion f' g') := by
  have hi : inclusion f g ≫ middleKernelMap f g f' g' x y z hf hg =
      firstKernelMap f f' x y hf ≫ inclusion f' g' :=
    inclusion_naturality f g f' g' x y z hf hg
  rw [Category.assoc, hi, ← Category.assoc, hb, Category.assoc]

def middleQuotientMap : cokernel (b ≫ inclusion f g) ⟶ cokernel (b' ≫ inclusion f' g') :=
  cokernel.map (b ≫ inclusion f g) (b' ≫ inclusion f' g') w
    (middleKernelMap f g f' g' x y z hf hg)
    (by exact composedBoundary_naturality f g f' g' x y z hf hg b b' w hb)

@[reassoc] theorem boundaryQuotientMap_π :
    cokernel.π b ≫ boundaryQuotientMap f f' x y hf b b' w hb =
      firstKernelMap f f' x y hf ≫ cokernel.π b' := cokernel.π_desc _ _ _
@[reassoc] theorem middleQuotientMap_π :
    cokernel.π (b ≫ inclusion f g) ≫ middleQuotientMap f g f' g' x y z hf hg b b' w hb =
      middleKernelMap f g f' g' x y z hf hg ≫ cokernel.π (b' ≫ inclusion f' g') :=
  cokernel.π_desc _ _ _

/-- The common-boundary short exact sequences form an actual short-complex morphism. -/
def sequenceMap : sequence f g b ⟶ sequence f' g' b' where
  τ₁ := boundaryQuotientMap f f' x y hf b b' w hb
  τ₂ := middleQuotientMap f g f' g' x y z hf hg b b' w hb
  τ₃ := inclusionQuotientMap f g f' g' x y z hf hg
  comm₁₂ := by
    let q₁ := boundaryQuotientMap f f' x y hf b b' w hb
    let q₂ := middleQuotientMap f g f' g' x y z hf hg b b' w hb
    let k := firstKernelMap f f' x y hf
    let m := middleKernelMap f g f' g' x y z hf hg
    let π' := cokernel.π (b' ≫ inclusion f' g')
    have hi : inclusion f g ≫ m = k ≫ inclusion f' g' :=
      inclusion_naturality f g f' g' x y z hf hg
    apply (cancel_epi (cokernel.π b)).1
    calc
      cokernel.π b ≫ (q₁ ≫ (sequence f' g' b').f) =
          k ≫ (cokernel.π b' ≫ (sequence f' g' b').f) :=
        boundaryQuotientMap_π_assoc f f' x y hf b b' w hb (sequence f' g' b').f
      _ = k ≫ (inclusion f' g' ≫ π') :=
        congrArg (fun t : kernel f' ⟶ cokernel (b' ≫ inclusion f' g') => k ≫ t)
          (sequence_π_f f' g' b')
      _ = (k ≫ inclusion f' g') ≫ π' := (Category.assoc _ _ _).symm
      _ = (inclusion f g ≫ m) ≫ π' :=
        congrArg (fun t : kernel f ⟶ kernel (f' ≫ g') => t ≫ π') hi.symm
      _ = inclusion f g ≫ (m ≫ π') := Category.assoc _ _ _
      _ = inclusion f g ≫ (cokernel.π (b ≫ inclusion f g) ≫ q₂) :=
        congrArg (fun t : kernel (f ≫ g) ⟶ cokernel (b' ≫ inclusion f' g') => inclusion f g ≫ t)
          (middleQuotientMap_π f g f' g' x y z hf hg b b' w hb).symm
      _ = cokernel.π b ≫ ((sequence f g b).f ≫ q₂) :=
        (sequence_π_f_assoc f g b q₂).symm
  comm₂₃ := by
    let q₂ := middleQuotientMap f g f' g' x y z hf hg b b' w hb
    let q₃ := inclusionQuotientMap f g f' g' x y z hf hg
    let m := middleKernelMap f g f' g' x y z hf hg
    apply (cancel_epi (cokernel.π (b ≫ inclusion f g))).1
    calc
      cokernel.π (b ≫ inclusion f g) ≫ (q₂ ≫ (sequence f' g' b').g) =
          m ≫ (cokernel.π (b' ≫ inclusion f' g') ≫ (sequence f' g' b').g) :=
        middleQuotientMap_π_assoc f g f' g' x y z hf hg b b' w hb (sequence f' g' b').g
      _ = m ≫ cokernel.π (inclusion f' g') :=
        congrArg (fun t : kernel (f' ≫ g') ⟶ cokernel (inclusion f' g') => m ≫ t)
          (sequence_π_g f' g' b')
      _ = cokernel.π (inclusion f g) ≫ q₃ :=
        (inclusionQuotientMap_π f g f' g' x y z hf hg).symm
      _ = cokernel.π (b ≫ inclusion f g) ≫ ((sequence f g b).g ≫ q₃) :=
        (sequence_π_g_assoc f g b q₃).symm

@[reassoc] theorem sequenceMap_π_τ₁ :
    cokernel.π b ≫ (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₁ =
      firstKernelMap f f' x y hf ≫ cokernel.π b' :=
  boundaryQuotientMap_π f f' x y hf b b' w hb
@[reassoc] theorem sequenceMap_π_τ₂ :
    cokernel.π (b ≫ inclusion f g) ≫ (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₂ =
      middleKernelMap f g f' g' x y z hf hg ≫ cokernel.π (b' ≫ inclusion f' g') :=
  middleQuotientMap_π f g f' g' x y z hf hg b b' w hb
@[reassoc] theorem sequenceMap_π_τ₃ :
    cokernel.π (inclusion f g) ≫ (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₃ =
      middleKernelMap f g f' g' x y z hf hg ≫ cokernel.π (inclusion f' g') :=
  inclusionQuotientMap_π f g f' g' x y z hf hg

@[reassoc] theorem sequenceMap_obstructionInclusion :
    (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₃ ≫ obstructionInclusion f' g' =
      obstructionInclusion f g ≫ lastKernelMap g g' y z hg :=
  inclusionQuotientMap_obstructionInclusion f g f' g' x y z hf hg

/-- The same sequence morphism commutes with the actual restricted-image quotients. -/
@[reassoc] theorem sequenceMap_restrictedImage :
    (sequence f g b).g ≫ (obstructionImageIso f g).hom ≫
        restrictedImageMap f g f' g' x y z hf hg =
      (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₂ ≫ (sequence f' g' b').g ≫
        (obstructionImageIso f' g').hom := by
  have h := obstructionImageIso_naturality f g f' g' x y z hf hg
  have hc : (sequence f g b).g ≫ inclusionQuotientMap f g f' g' x y z hf hg =
      (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₂ ≫ (sequence f' g' b').g :=
    (sequenceMap f g f' g' x y z hf hg b b' w hb).comm₂₃.symm
  rw [← h, ← Category.assoc, hc, Category.assoc]

/-- The original sequence with its last term written as the restricted connecting image. -/
def imageSequence : ShortComplex C :=
  ShortComplex.mk (sequence f g b).f
    ((sequence f g b).g ≫ (obstructionImageIso f g).hom)
    (by
      simpa only [zero_comp] using
        (sequence f g b).zero_assoc (obstructionImageIso f g).hom)

theorem imageSequence_shortExact : (imageSequence f g b).ShortExact := by
  let e : sequence f g b ≅ imageSequence f g b :=
    ShortComplex.isoMk (S₁ := sequence f g b) (S₂ := imageSequence f g b)
      (Iso.refl ((sequence f g b).X₁)) (Iso.refl ((sequence f g b).X₂))
      (obstructionImageIso f g)
      (by
        change 𝟙 ((sequence f g b).X₁) ≫ (sequence f g b).f =
          (sequence f g b).f ≫ 𝟙 ((sequence f g b).X₂)
        rw [Category.id_comp, Category.comp_id])
      (by
        change 𝟙 ((sequence f g b).X₂) ≫
            ((sequence f g b).g ≫ (obstructionImageIso f g).hom) =
          (sequence f g b).g ≫ (obstructionImageIso f g).hom
        exact Category.id_comp _)
  exact ShortComplex.shortExact_of_iso e (sequence_shortExact f g b)

/-- The same native maps form a morphism of the image-valued short exact sequences. -/
def imageSequenceMap : imageSequence f g b ⟶ imageSequence f' g' b' where
  τ₁ := (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₁
  τ₂ := (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₂
  τ₃ := restrictedImageMap f g f' g' x y z hf hg
  comm₁₂ := (sequenceMap f g f' g' x y z hf hg b b' w hb).comm₁₂
  comm₂₃ := by
    change (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₂ ≫
        ((sequence f' g' b').g ≫ (obstructionImageIso f' g').hom) =
      ((sequence f g b).g ≫ (obstructionImageIso f g).hom) ≫
        restrictedImageMap f g f' g' x y z hf hg
    rw [Category.assoc]
    exact (sequenceMap_restrictedImage f g f' g' x y z hf hg b b' w hb).symm

/-- The quotient projection retains the original restricted connecting map after transport. -/
@[reassoc] theorem sequenceMap_π_restrictedImage :
    cokernel.π (b ≫ inclusion f g) ≫
        (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₂ ≫ (sequence f' g' b').g ≫
        (obstructionImageIso f' g').hom ≫ image.ι (connecting f' g') =
      connecting f g ≫ lastKernelMap g g' y z hg := by
  have hπ := sequenceMap_π_τ₂_assoc f g f' g' x y z hf hg b b' w hb
    ((sequence f' g' b').g ≫ (obstructionImageIso f' g').hom ≫ image.ι (connecting f' g'))
  have htarget :
      cokernel.π (b' ≫ inclusion f' g') ≫ (sequence f' g' b').g ≫
          (obstructionImageIso f' g').hom ≫ image.ι (connecting f' g') =
        connecting f' g' := by
    rw [obstructionImageIso_hom_ι f' g']
    exact sequence_π_g_obstructionInclusion f' g' b'
  have hnatural :
      middleKernelMap f g f' g' x y z hf hg ≫ connecting f' g' =
        connecting f g ≫ lastKernelMap g g' y z hg := by
    simpa only [middleKernelMap, lastKernelMap, KernelBoundaryImageQuotient.connectingKernelMap]
      using (connecting_naturality f g f' g' x y z hf hg).symm
  exact hπ.trans <|
    (congrArg (fun q : kernel (f' ≫ g') ⟶ kernel g' =>
      middleKernelMap f g f' g' x y z hf hg ≫ q) htarget).trans hnatural

@[reassoc] theorem sequenceMap_π_originalConnecting :
    cokernel.π (b ≫ inclusion f g) ≫
        (sequenceMap f g f' g' x y z hf hg b b' w hb).τ₂ ≫ (sequence f' g' b').g ≫
        (obstructionImageIso f' g').hom ≫ image.ι (connecting f' g') ≫ kernel.ι g' =
      kernel.ι (f ≫ g) ≫ f ≫ y := by
  rw [sequenceMap_π_restrictedImage_assoc]
  simp only [lastKernelMap_ι, connecting_ι_assoc]

end Boundaries

end CategoryTheory.KernelCompositeBoundaryQuotient
