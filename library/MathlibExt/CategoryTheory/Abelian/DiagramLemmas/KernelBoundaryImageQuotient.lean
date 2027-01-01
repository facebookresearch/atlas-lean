/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.ImageQuotient

/-!
# Common boundaries in a connecting kernel and an image grade

Let A₀ --a→ A₁ --r→ L --δ→ T be exact at A₁ and L in an abelian category.
The map u:A₁→kernel δ induced by r is epi, and A₀ --a→ A₁ --u→ kernel δ is exact.
For x:X→A₁, the quotient cokernel(x≫u) is canonically cokernel[a,x].

If X --x→ A₁ --b→ H is exact, the existing image-quotient comparison therefore
identifies this connecting-kernel quotient with image b / image(a≫b). The
comparison retains the projection from A₁ and the boundary x.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.KernelBoundaryImageQuotient

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A₀ A₁ L T X H : C}
  (a : A₀ ⟶ A₁) (r : A₁ ⟶ L) (δ : L ⟶ T)
  (ha : a ≫ r = 0) (hr : r ≫ δ = 0)

/-- The projection to the kernel of the connecting map. -/
def cycleProjection : A₁ ⟶ kernel δ := kernel.lift δ r hr

@[reassoc (attr := simp)]
theorem cycleProjection_ι : cycleProjection r δ hr ≫ kernel.ι δ = r :=
  kernel.lift_ι _ _ _

theorem cycleProjection_epi (hRD : (ShortComplex.mk r δ hr).Exact) :
    Epi (cycleProjection r δ hr) := hRD.epi_kernelLift

include ha in
theorem a_cycleProjection_zero : a ≫ cycleProjection r δ hr = 0 := by
  apply (cancel_mono (kernel.ι δ)).1
  rw [Category.assoc, cycleProjection_ι, ha, zero_comp]

def cycleSequence : ShortComplex C :=
  ShortComplex.mk a (cycleProjection r δ hr) (by exact a_cycleProjection_zero a r δ ha hr)

theorem cycleSequence_exact (hAR : (ShortComplex.mk a r ha).Exact) :
    (cycleSequence a r δ ha hr).Exact := by
  let φ : cycleSequence a r δ ha hr ⟶ ShortComplex.mk a r ha :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι δ
      comm₁₂ := by
        change 𝟙 A₀ ≫ a = a ≫ 𝟙 A₁
        simp only [Category.comp_id, Category.id_comp]
      comm₂₃ := by
        change 𝟙 A₁ ≫ r = cycleProjection r δ hr ≫ kernel.ι δ
        rw [Category.id_comp, cycleProjection_ι] }
  letI : Epi φ.τ₁ := by change Epi (𝟙 A₀); infer_instance
  letI : IsIso φ.τ₂ := by change IsIso (𝟙 A₁); infer_instance
  letI : Mono φ.τ₃ := by change Mono (kernel.ι δ); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hAR

variable (x : X ⟶ A₁)

theorem leftToBiprodCokernel_zero : a ≫ cokernel.π (biprod.desc a x) = 0 := by
  have h := congrArg (fun t : A₀ ⊞ X ⟶ cokernel (biprod.desc a x) =>
    (biprod.inl : A₀ ⟶ A₀ ⊞ X) ≫ t) (cokernel.condition (biprod.desc a x))
  simpa only [biprod.inl_desc_assoc, comp_zero] using h

theorem boundaryToBiprodCokernel_zero : x ≫ cokernel.π (biprod.desc a x) = 0 := by
  have h := congrArg (fun t : A₀ ⊞ X ⟶ cokernel (biprod.desc a x) =>
    (biprod.inr : X ⟶ A₀ ⊞ X) ≫ t) (cokernel.condition (biprod.desc a x))
  simpa only [biprod.inr_desc_assoc, comp_zero] using h

/-- The quotient projection following the map to the connecting kernel. -/
def projection : A₁ ⟶ cokernel (x ≫ cycleProjection r δ hr) :=
  cycleProjection r δ hr ≫ cokernel.π (x ≫ cycleProjection r δ hr)

include ha in
theorem projection_zero : biprod.desc a x ≫ projection r δ hr x = 0 := by
  ext
  · change biprod.inl ≫ (biprod.desc a x ≫ projection r δ hr x) = biprod.inl ≫ 0
    rw [biprod.inl_desc_assoc, projection, ← Category.assoc,
      a_cycleProjection_zero a r δ ha hr, zero_comp, comp_zero]
  · change biprod.inr ≫ (biprod.desc a x ≫ projection r δ hr x) = biprod.inr ≫ 0
    rw [biprod.inr_desc_assoc, projection, ← Category.assoc,
      cokernel.condition, comp_zero]

variable (hAR : (ShortComplex.mk a r ha).Exact)
  (hRD : (ShortComplex.mk r δ hr).Exact)

include ha hAR hRD in
/-- Descent through the two successive cokernels. -/
def forward : cokernel (x ≫ cycleProjection r δ hr) ⟶ cokernel (biprod.desc a x) := by
  letI : Epi (cycleSequence a r δ ha hr).g := cycleProjection_epi r δ hr hRD
  let v : kernel δ ⟶ cokernel (biprod.desc a x) :=
    (cycleSequence_exact a r δ ha hr hAR).desc
      (cokernel.π (biprod.desc a x)) (leftToBiprodCokernel_zero a x)
  have hv : cycleProjection r δ hr ≫ v = cokernel.π (biprod.desc a x) :=
    (cycleSequence_exact a r δ ha hr hAR).g_desc _ _
  have hx : (x ≫ cycleProjection r δ hr) ≫ v = 0 := by
    calc
      (x ≫ cycleProjection r δ hr) ≫ v =
          x ≫ (cycleProjection r δ hr ≫ v) :=
        Category.assoc x (cycleProjection r δ hr) v
      _ = x ≫ cokernel.π (biprod.desc a x) :=
        congrArg (fun f : A₁ ⟶ cokernel (biprod.desc a x) => x ≫ f) hv
      _ = 0 := boundaryToBiprodCokernel_zero a x
  exact cokernel.desc (x ≫ cycleProjection r δ hr) v hx

def backward : cokernel (biprod.desc a x) ⟶ cokernel (x ≫ cycleProjection r δ hr) :=
  cokernel.desc (biprod.desc a x) (projection r δ hr x)
    (by exact projection_zero a r δ ha hr x)

@[reassoc]
theorem projection_forward : projection r δ hr x ≫ forward a r δ ha hr x hAR hRD =
    cokernel.π (biprod.desc a x) := by
  letI : Epi (cycleSequence a r δ ha hr).g := cycleProjection_epi r δ hr hRD
  let v : kernel δ ⟶ cokernel (biprod.desc a x) :=
    (cycleSequence_exact a r δ ha hr hAR).desc
      (cokernel.π (biprod.desc a x)) (leftToBiprodCokernel_zero a x)
  have hv : cycleProjection r δ hr ≫ v = cokernel.π (biprod.desc a x) :=
    (cycleSequence_exact a r δ ha hr hAR).g_desc _ _
  have hx : (x ≫ cycleProjection r δ hr) ≫ v = 0 :=
    Eq.trans (Category.assoc x (cycleProjection r δ hr) v) <|
      Eq.trans (congrArg (fun f : A₁ ⟶ cokernel (biprod.desc a x) => x ≫ f) hv)
        (boundaryToBiprodCokernel_zero a x)
  have hπ : cokernel.π (x ≫ cycleProjection r δ hr) ≫ forward a r δ ha hr x hAR hRD = v := by
    change cokernel.π (x ≫ cycleProjection r δ hr) ≫
      cokernel.desc (x ≫ cycleProjection r δ hr) v hx = v
    exact cokernel.π_desc (x ≫ cycleProjection r δ hr) v hx
  calc
    projection r δ hr x ≫ forward a r δ ha hr x hAR hRD =
        cycleProjection r δ hr ≫
          (cokernel.π (x ≫ cycleProjection r δ hr) ≫ forward a r δ ha hr x hAR hRD) :=
      Category.assoc _ _ _
    _ = cycleProjection r δ hr ≫ v :=
      congrArg (fun f : kernel δ ⟶ cokernel (biprod.desc a x) => cycleProjection r δ hr ≫ f) hπ
    _ = cokernel.π (biprod.desc a x) := hv

@[reassoc]
theorem π_backward : cokernel.π (biprod.desc a x) ≫ backward a r δ ha hr x =
    projection r δ hr x := cokernel.π_desc _ _ _

/-- The common-boundary quotient of the connecting kernel is the quotient by [a,x]. -/
def cokernelIso : cokernel (x ≫ cycleProjection r δ hr) ≅ cokernel (biprod.desc a x) where
  hom := forward a r δ ha hr x hAR hRD
  inv := backward a r δ ha hr x
  hom_inv_id := by
    letI : Epi (cycleProjection r δ hr) := cycleProjection_epi r δ hr hRD
    letI : Epi (projection r δ hr x) := by dsimp only [projection]; infer_instance
    apply (cancel_epi (projection r δ hr x)).1
    simp only [Category.comp_id]
    rw [← Category.assoc, projection_forward, π_backward]
  inv_hom_id := by
    apply (cancel_epi (cokernel.π (biprod.desc a x))).1
    simp only [Category.comp_id]
    rw [← Category.assoc, π_backward, projection_forward]

@[reassoc]
theorem projection_cokernelIso_hom : projection r δ hr x ≫
    (cokernelIso a r δ ha hr x hAR hRD).hom = cokernel.π (biprod.desc a x) :=
  projection_forward a r δ ha hr x hAR hRD

variable (b : A₁ ⟶ H) (hxb : x ≫ b = 0)
  (hXB : (ShortComplex.mk x b hxb).Exact)

/-- The connecting-kernel quotient is the grade between the two images in H. -/
def imageIso : cokernel (x ≫ cycleProjection r δ hr) ≅ cokernel (imageCompMap a b) :=
  cokernelIso a r δ ha hr x hAR hRD ≪≫ imageQuotientBiprodIso a x b hxb hXB

@[reassoc]
theorem projection_imageIso_hom : projection r δ hr x ≫
    (imageIso a r δ ha hr x hAR hRD b hxb hXB).hom =
      factorThruImage b ≫ cokernel.π (imageCompMap a b) := by
  change projection r δ hr x ≫
    ((cokernelIso a r δ ha hr x hAR hRD).hom ≫ imageQuotientForward a x b hxb) = _
  rw [← Category.assoc, projection_cokernelIso_hom, cokernel_π_imageQuotientForward]

end CategoryTheory.KernelBoundaryImageQuotient
