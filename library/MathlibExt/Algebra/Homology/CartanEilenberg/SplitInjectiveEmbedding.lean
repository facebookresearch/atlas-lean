/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# A split injective target for a cochain complex

In each degree, the target has the injective objects chosen under the boundary,
homology, and next boundary objects of the source. Its differential takes the
last summand to the first summand in the next degree. Injective extension
gives a monomorphism into this complex whose maps on boundaries and homology
are monomorphisms. The target is zero in every degree where the source is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.SplitInjectiveEmbedding

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex C ℤ)

/-- The boundary subobject of the native cycles object. -/
abbrev boundary (q : ℤ) : C := kernel (K.homologyπ q)

/-- The inclusion of boundaries into the term of the complex. -/
def boundaryι (q : ℤ) : boundary K q ⟶ K.X q :=
  kernel.ι (K.homologyπ q) ≫ K.iCycles q

instance (q : ℤ) : Mono (boundaryι K q) := by
  unfold boundaryι
  infer_instance

/-- The factor of the successor differential through its boundary object. -/
def boundaryπ (q : ℤ) : K.X q ⟶ boundary K (q + 1) :=
  kernel.lift (K.homologyπ (q + 1)) (K.toCycles q (q + 1))
    (K.toCycles_comp_homologyπ q (q + 1))

instance (q : ℤ) : Epi (boundaryπ K q) := by
  let S := ShortComplex.mk (K.toCycles q (q + 1)) (K.homologyπ (q + 1))
    (K.toCycles_comp_homologyπ q (q + 1))
  have h : S.Exact := S.exact_of_g_is_cokernel
    (K.homologyIsCokernel q (q + 1) (by simp))
  exact h.epi_kernelLift

@[reassoc (attr := simp)]
theorem boundaryπ_ι (q : ℤ) :
    boundaryπ K q ≫ boundaryι K (q + 1) = K.d q (q + 1) := by
  simp only [boundaryπ, boundaryι, kernel.lift_ι_assoc, HomologicalComplex.toCycles_i]

variable {K} in
/-- The native map on the kernels of the homology projections. -/
def boundaryMap {L : CochainComplex C ℤ} (f : K ⟶ L) (q : ℤ) :
    boundary K q ⟶ boundary L q :=
  kernel.map (K.homologyπ q) (L.homologyπ q)
    (HomologicalComplex.cyclesMap f q) (HomologicalComplex.homologyMap f q)
    (HomologicalComplex.homologyπ_naturality f q)

variable {K} in
@[reassoc (attr := simp)]
theorem boundaryMap_ι {L : CochainComplex C ℤ} (f : K ⟶ L) (q : ℤ) :
    boundaryMap f q ≫ boundaryι L q = boundaryι K q ≫ f.f q := by
  simp only [boundaryMap, boundaryι, kernel.map, Category.assoc, kernel.lift_ι_assoc,
    HomologicalComplex.cyclesMap_i]

variable {K} in
theorem boundaryMap_mono {L : CochainComplex C ℤ} (f : K ⟶ L) (q : ℤ)
    [Mono (f.f q)] : Mono (boundaryMap f q) :=
  mono_of_mono_fac (boundaryMap_ι f q)

section

variable [EnoughInjectives C]

/-- The chosen injective object under the boundaries in degree q. -/
abbrev boundaryTarget (q : ℤ) : C := Injective.under (boundary K q)

/-- The chosen injective object under the homology in degree q. -/
abbrev homologyTarget (q : ℤ) : C := Injective.under (K.homology q)

/-- The boundary, homology, and next boundary summands of the target. -/
abbrev term (q : ℤ) : C :=
  boundaryTarget K q ⊞ (homologyTarget K q ⊞ boundaryTarget K (q + 1))

/-- Projection onto the homology summand of the target term. -/
def middleProjection (q : ℤ) : term K q ⟶ homologyTarget K q :=
  biprod.snd ≫ biprod.fst

/-- Projection onto the last summand of the chosen injective target. -/
def lastProjection (q : ℤ) : term K q ⟶ boundaryTarget K (q + 1) :=
  biprod.snd ≫ biprod.snd

/-- The successor differential from the last summand to the first. -/
def step (q : ℤ) : term K q ⟶ term K (q + 1) :=
  lastProjection K q ≫ biprod.inl

private theorem step_step (q : ℤ) : step K q ≫ step K (q + 1) = 0 := by
  simp only [step, lastProjection, Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero]

/-- The split cochain complex of chosen injective objects. -/
def target : CochainComplex C ℤ :=
  CochainComplex.of (term K) (step K) (by
    intro q
    exact step_step K q)

@[simp]
theorem target_d_succ (q : ℤ) : (target K).d q (q + 1) = step K q :=
  CochainComplex.of_d (term K) (step K) q

instance (q : ℤ) : Injective ((target K).X q) := by
  change Injective (term K q)
  infer_instance

/-- The choices preserve vanishing terms, including internal zero terms. -/
theorem target_X_isZero (q : ℤ) (h : IsZero (K.X q)) : IsZero ((target K).X q) := by
  have hb : IsZero (boundary K q) := IsZero.of_mono (boundaryι K q) h
  have hb' : IsZero (boundary K (q + 1)) := IsZero.of_epi (boundaryπ K q) h
  have hz : IsZero (K.cycles q) := IsZero.of_mono (K.iCycles q) h
  have hh : IsZero (K.homology q) := IsZero.of_epi (K.homologyπ q) hz
  change IsZero (term K q)
  exact (biprod_isZero_iff _ _).2 ⟨Injective.isZero_under _ hb,
    (biprod_isZero_iff _ _).2 ⟨Injective.isZero_under _ hh, Injective.isZero_under _ hb'⟩⟩

private def firstComponent (q : ℤ) : K.X q ⟶ boundaryTarget K q :=
  Injective.factorThru (Injective.ι (boundary K q)) (boundaryι K q)

private def middleComponent (q : ℤ) : K.X q ⟶ homologyTarget K q :=
  Injective.factorThru (K.homologyπ q ≫ Injective.ι (K.homology q)) (K.iCycles q)

private def lastComponent (q : ℤ) : K.X q ⟶ boundaryTarget K (q + 1) :=
  boundaryπ K q ≫ Injective.ι (boundary K (q + 1))

private theorem first_extension (q : ℤ) :
    boundaryι K q ≫ firstComponent K q = Injective.ι (boundary K q) :=
  Injective.comp_factorThru _ _

private theorem middle_extension (q : ℤ) :
    K.iCycles q ≫ middleComponent K q = K.homologyπ q ≫ Injective.ι (K.homology q) :=
  Injective.comp_factorThru _ _

private def component (q : ℤ) : K.X q ⟶ term K q :=
  biprod.lift (firstComponent K q) (biprod.lift (middleComponent K q) (lastComponent K q))

private theorem component_first (q : ℤ) :
    component K q ≫ biprod.fst = firstComponent K q :=
  biprod.lift_fst _ _

private theorem component_middle (q : ℤ) :
    component K q ≫ middleProjection K q = middleComponent K q := by
  simp only [component, middleProjection, biprod.lift_snd_assoc, biprod.lift_fst]

private theorem component_last (q : ℤ) :
    component K q ≫ lastProjection K q = lastComponent K q := by
  simp only [component, lastProjection, biprod.lift_snd_assoc, biprod.lift_snd]

private theorem d_first (q : ℤ) :
    K.d q (q + 1) ≫ firstComponent K (q + 1) = lastComponent K q := by
  rw [← boundaryπ_ι K q, Category.assoc, first_extension, lastComponent]

private theorem d_middle (q : ℤ) :
    K.d q (q + 1) ≫ middleComponent K (q + 1) = 0 := by
  rw [← K.toCycles_i q (q + 1), Category.assoc, middle_extension,
    ← Category.assoc, K.toCycles_comp_homologyπ, zero_comp]

private theorem d_last (q : ℤ) :
    K.d q (q + 1) ≫ lastComponent K (q + 1) = 0 := by
  have h : K.d q (q + 1) ≫ boundaryπ K (q + 1) = 0 := by
    apply (cancel_mono (kernel.ι (K.homologyπ ((q + 1) + 1)))).1
    simp only [Category.assoc, boundaryπ, kernel.lift_ι, HomologicalComplex.d_toCycles, zero_comp]
  rw [lastComponent, ← Category.assoc, h, zero_comp]

private theorem component_comm (q : ℤ) :
    component K q ≫ (target K).d q (q + 1) = K.d q (q + 1) ≫ component K (q + 1) := by
  have h : component K q ≫ step K q = lastComponent K q ≫ biprod.inl := by
    rw [step, ← Category.assoc, component_last]
  have hcomponents : lastComponent K q ≫ biprod.inl =
      K.d q (q + 1) ≫ component K (q + 1) := by
    apply biprod.hom_ext
    · simpa only [Category.assoc, biprod.inl_fst, Category.comp_id, component_first] using
        (d_first K q).symm
    · apply biprod.hom_ext
      · simpa only [Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero, component,
          biprod.lift_snd_assoc, biprod.lift_fst] using (d_middle K q).symm
      · simpa only [Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero, component,
          biprod.lift_snd_assoc, biprod.lift_snd] using (d_last K q).symm
  exact (congrArg (fun d : term K q ⟶ term K (q + 1) => component K q ≫ d)
    (target_d_succ K q)).trans (h.trans hcomponents)

/-- The cochain map obtained by the two injective extensions and the boundary projection. -/
@[no_expose]
def embedding : K ⟶ target K :=
  CochainComplex.ofHom (component K) (component_comm K)

private theorem mono_component (q : ℤ) : Mono (component K q) := by
  apply Preadditive.mono_of_cancel_zero
  intro X f hf
  have hlast : f ≫ lastComponent K q = 0 := by
    simpa only [Category.assoc, component_last, zero_comp] using
      congrArg (fun g : X ⟶ term K q => g ≫ lastProjection K q) hf
  have hp : f ≫ boundaryπ K q = 0 := by
    apply (cancel_mono (Injective.ι (boundary K (q + 1)))).1
    simpa only [Category.assoc, zero_comp, lastComponent] using hlast
  have hd : f ≫ K.d q (q + 1) = 0 := by
    rw [← boundaryπ_ι K q, ← Category.assoc, hp, zero_comp]
  let z := K.liftCycles f (q + 1) (CochainComplex.next ℤ q) hd
  have hz : z ≫ K.iCycles q = f :=
    K.liftCycles_i f (q + 1) (CochainComplex.next ℤ q) hd
  have hmid : f ≫ middleComponent K q = 0 := by
    simpa only [Category.assoc, component_middle, zero_comp] using
      congrArg (fun g : X ⟶ term K q => g ≫ middleProjection K q) hf
  have hzπ : z ≫ K.homologyπ q = 0 := by
    apply (cancel_mono (Injective.ι (K.homology q))).1
    rw [zero_comp, Category.assoc, ← middle_extension, ← Category.assoc, hz, hmid]
  let b := kernel.lift (K.homologyπ q) z hzπ
  have hb : b ≫ boundaryι K q = f := by
    simpa only [b, boundaryι, kernel.lift_ι_assoc] using hz
  have hfirst : f ≫ firstComponent K q = 0 := by
    simpa only [Category.assoc, component_first, zero_comp] using
      congrArg (fun g : X ⟶ term K q => g ≫ biprod.fst) hf
  have hb0 : b = 0 := by
    apply (cancel_mono (Injective.ι (boundary K q))).1
    rw [zero_comp, ← first_extension, ← Category.assoc, hb, hfirst]
  simpa only [hb0, zero_comp] using hb.symm

instance (q : ℤ) : Mono ((embedding K).f q) :=
  mono_component K q

instance : Mono (embedding K) :=
  HomologicalComplex.mono_of_mono_f _ (fun _ => inferInstance)

/-- The embedding induces a monomorphism on the actual boundary subobjects. -/
theorem boundaryMap_embedding_mono (q : ℤ) : Mono (boundaryMap (embedding K) q) :=
  boundaryMap_mono (embedding K) q

private theorem target_d_middleProjection (p q : ℤ) :
    (target K).d p q ≫ middleProjection K q = 0 := by
  by_cases h : (ComplexShape.up ℤ).Rel p q
  · change p + 1 = q at h
    subst q
    have hstep : step K p ≫ middleProjection K (p + 1) = 0 := by
      simp only [step, middleProjection, Category.assoc, biprod.inl_snd_assoc,
        comp_zero, zero_comp]
    exact (congrArg (fun d : term K p ⟶ term K (p + 1) =>
      d ≫ middleProjection K (p + 1)) (target_d_succ K p)).trans hstep
  · exact (congrArg (fun d : term K p ⟶ term K q => d ≫ middleProjection K q)
      ((target K).shape p q h)).trans zero_comp

private theorem target_toCycles_middleProjection (q : ℤ) :
    ((target K).sc q).toCycles ≫ ((target K).iCycles q ≫ middleProjection K q) = 0 := by
  let S : ShortComplex C := (target K).sc q
  let projection : S.X₂ ⟶ homologyTarget K q := middleProjection K q
  have hf : S.f ≫ projection = 0 :=
    target_d_middleProjection K ((ComplexShape.up ℤ).prev q) q
  exact (ShortComplex.toCycles_i_assoc S projection).trans hf

/-- Projection onto the middle summand descends to the target's native homology. -/
def homologyReadout (q : ℤ) : (target K).homology q ⟶ homologyTarget K q :=
  ((target K).sc q).descHomology ((target K).iCycles q ≫ middleProjection K q)
    (by exact target_toCycles_middleProjection K q)

@[reassoc (attr := simp)]
theorem homologyπ_readout (q : ℤ) :
    (target K).homologyπ q ≫ homologyReadout K q =
      (target K).iCycles q ≫ middleProjection K q :=
  ShortComplex.π_descHomology ((target K).sc q)
    ((target K).iCycles q ≫ middleProjection K q) (target_toCycles_middleProjection K q)

/-- Under the middle-summand readout, the actual homology map is the chosen injection. -/
theorem homologyMap_embedding_readout (q : ℤ) :
    HomologicalComplex.homologyMap (embedding K) q ≫ homologyReadout K q =
      Injective.ι (K.homology q) := by
  apply (cancel_epi (K.homologyπ q)).1
  let projection : (target K).X q ⟶ homologyTarget K q := middleProjection K q
  have hπ : (target K).homologyπ q ≫ homologyReadout K q =
      (target K).iCycles q ≫ projection := homologyπ_readout K q
  have hcomponent : (embedding K).f q ≫ projection = middleComponent K q :=
    component_middle K q
  calc
    K.homologyπ q ≫ HomologicalComplex.homologyMap (embedding K) q ≫ homologyReadout K q =
        HomologicalComplex.cyclesMap (embedding K) q ≫
          (target K).homologyπ q ≫ homologyReadout K q :=
      HomologicalComplex.homologyπ_naturality_assoc (embedding K) q (homologyReadout K q)
    _ = HomologicalComplex.cyclesMap (embedding K) q ≫ (target K).iCycles q ≫ projection :=
      congrArg (fun f : (target K).cycles q ⟶ homologyTarget K q =>
        HomologicalComplex.cyclesMap (embedding K) q ≫ f) hπ
    _ = K.iCycles q ≫ (embedding K).f q ≫ projection :=
      HomologicalComplex.cyclesMap_i_assoc (embedding K) q projection
    _ = K.iCycles q ≫ middleComponent K q :=
      congrArg (fun f : K.X q ⟶ homologyTarget K q => K.iCycles q ≫ f) hcomponent
    _ = K.homologyπ q ≫ Injective.ι (K.homology q) := middle_extension K q

/-- The embedding induces a monomorphism on the actual homology objects. -/
theorem homologyMap_embedding_mono (q : ℤ) :
    Mono (HomologicalComplex.homologyMap (embedding K) q) :=
  mono_of_mono_fac (homologyMap_embedding_readout K q)

end

end CochainComplex.SplitInjectiveEmbedding

end
