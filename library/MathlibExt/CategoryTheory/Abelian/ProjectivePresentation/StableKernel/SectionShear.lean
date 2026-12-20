/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.StableKernelNaturality

/-!
# Actual change of section and its elementary shear

Two original lifts of the same presentation give two native split charts.
Their transition is an actual isomorphism. The kernel summand stays fixed,
the projective diagonal stays the identity, and the off-diagonal term is
the native kernel lift of the difference of the two sections. The
transition is the identity precisely when the original lifts agree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (P Q : ProjectivePresentation X)
  (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f)
  (t : P.p ⟶ Q.p) (ht : t ≫ Q.f = P.f)

include hs ht in
/-- The actual difference of two original lifts lies in the second relation kernel. -/
lemma twoLiftDifference_comp_zero : (s - t) ≫ Q.f = 0 := by
  rw [Preadditive.sub_comp, hs, ht, sub_self]

/-- The original relation inclusion gives the actual difference lift. -/
def sectionDifference : P.p ⟶ kernel Q.f :=
  kernel.lift Q.f (s - t) (twoLiftDifference_comp_zero P Q s hs t ht)

/-- The difference lift retains the original difference of the projective sections. -/
@[reassoc (attr := simp)] lemma sectionDifference_inclusion :
    sectionDifference P Q s hs t ht ≫ kernel.ι Q.f = s - t := kernel.lift_ι _ _ _

/-- The two native split charts construct the actual change-of-section isomorphism. -/
def sectionChangeIso : kernel Q.f ⊞ P.p ≅ kernel Q.f ⊞ P.p :=
  (pullbackChart P Q s hs).symm ≪≫ pullbackChart P Q t ht

/-- The chart transition is the actual identity-row transport between the two lifts. -/
lemma sectionChangeIso_hom_transport :
    (sectionChangeIso P Q s hs t ht).hom =
      chartTransport (𝟙 (ShortComplex.kernelSequence P.f))
        (𝟙 (ShortComplex.kernelSequence Q.f)) rfl s hs t ht := by
  simp only [sectionChangeIso, Iso.trans_hom, Iso.symm_hom, chartTransport,
    pullbackMap_id, Category.id_comp]

/-- The original kernel summand remains unchanged by changing section. -/
@[reassoc (attr := simp)] lemma sectionChangeIso_inl :
    biprod.inl ≫ (sectionChangeIso P Q s hs t ht).hom = biprod.inl := by
  rw [sectionChangeIso_hom_transport, chartTransport_inl]
  simp only [ShortComplex.id_τ₁, Category.id_comp]

/-- The projective diagonal is the identity for the actual chart transition. -/
@[reassoc (attr := simp)] lemma sectionChangeIso_inr_snd :
    biprod.inr ≫ (sectionChangeIso P Q s hs t ht).hom ≫ biprod.snd = 𝟙 P.p := by
  rw [sectionChangeIso_hom_transport, chartTransport_inr_snd]
  exact ShortComplex.id_τ₂ _

/-- The transition's upper-right component is the actual original section difference. -/
@[reassoc (attr := simp)] lemma sectionChangeIso_inr_fst :
    biprod.inr ≫ (sectionChangeIso P Q s hs t ht).hom ≫ biprod.fst =
      sectionDifference P Q s hs t ht := by
  rw [sectionChangeIso_hom_transport, chartTransport_inr_fst]
  apply (cancel_mono (kernel.ι Q.f)).mp
  simp only [sectionCorrection_inclusion, sectionDifference_inclusion,
    ShortComplex.id_τ₂, Category.comp_id, Category.id_comp]

/-- Identity transition implies equality of the two original projective lifts. -/
lemma sectionChangeIso_hom_eq_id_iff :
    (sectionChangeIso P Q s hs t ht).hom = 𝟙 _ ↔ s = t := by
  constructor
  · intro h
    have hd := congrArg (fun m : kernel Q.f ⊞ P.p ⟶ kernel Q.f ⊞ P.p =>
      biprod.inr ≫ m ≫ biprod.fst) h
    have hz : sectionDifference P Q s hs t ht = 0 := by
      simpa only [sectionChangeIso_inr_fst, Category.id_comp, biprod.inr_fst] using hd
    have hc := congrArg (fun m : P.p ⟶ kernel Q.f => m ≫ kernel.ι Q.f) hz
    exact sub_eq_zero.mp (by simpa only [sectionDifference_inclusion, zero_comp] using hc)
  · intro h
    subst t
    change (pullbackChart P Q s hs).inv ≫ (pullbackChart P Q s hs).hom = 𝟙 _
    exact (pullbackChart P Q s hs).inv_hom_id

variable (r : P.p ⟶ Q.p) (hr : r ≫ Q.f = P.f)

/-- Actual section changes compose by cancellation of the intervening native chart. -/
@[reassoc] lemma sectionChangeIso_comp :
    (sectionChangeIso P Q s hs t ht).hom ≫ (sectionChangeIso P Q t ht r hr).hom =
      (sectionChangeIso P Q s hs r hr).hom := by
  simp only [sectionChangeIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (pullbackChart P Q t ht).hom (pullbackChart P Q t ht).inv,
    Iso.hom_inv_id, Category.id_comp]

/-- The original section differences have the corresponding additive composition law. -/
lemma sectionDifference_add :
    sectionDifference P Q s hs t ht + sectionDifference P Q t ht r hr =
      sectionDifference P Q s hs r hr := by
  apply (cancel_mono (kernel.ι Q.f)).mp
  rw [Preadditive.add_comp, sectionDifference_inclusion,
    sectionDifference_inclusion, sectionDifference_inclusion]
  abel

/-- Changing the first lift acts on the stable comparison by this actual target-chart shear. -/
@[reassoc] lemma stableKernelIso_section_change
    (v : Q.p ⟶ P.p) (hv : v ≫ P.f = Q.f) :
    (stableKernelIso P Q s hs v hv).hom ≫ (sectionChangeIso P Q s hs t ht).hom =
      (stableKernelIso P Q t ht v hv).hom := by
  simp only [stableKernelIso, sectionChangeIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  rw [← Category.assoc (pullbackChart P Q s hs).hom (pullbackChart P Q s hs).inv,
    Iso.hom_inv_id, Category.id_comp]

end CategoryTheory.ProjectivePresentation.StableKernel
