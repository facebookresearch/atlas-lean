/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Original heterogeneous cokernels assemble by native wide pushouts

Retain an actual cokernel cofork for every map into a common target. Their
original projections have a native wide pushout. Its head projection is the
joint cokernel of the actual coproduct-desc map, by original individual
universality. All object, hom and index universes remain independent.

The given original colimits are the whole input; no desired quotient or
global exactness conclusion is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))

variable [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]

/-- The native wide pushout retains the actual individual quotient points. -/
abbrev wideJointCokernel : C :=
  widePushout X (fun i => (Q i).pt) (fun i => (Q i).π)

/-- The original joint quotient projection is the native wide-pushout head. -/
abbrev wideJointCokernelπ : X ⟶ wideJointCokernel f Q :=
  WidePushout.head (fun i => (Q i).π)

/-- Every original heterogeneous image is killed by the joint head projection. -/
@[reassoc (attr := simp)]
theorem wideJointCokernel_component_π (i : I) : f i ≫ wideJointCokernelπ f Q = 0 := by
  rw [wideJointCokernelπ, ← WidePushout.arrow_ι (fun i => (Q i).π) i,
    ← Category.assoc, (Q i).condition, zero_comp]

/-- Actual individual quotient universality supplies the original joint descent. -/
def wideJointCokernelDesc (hQ : ∀ i, IsColimit (Q i)) {T : C} (a : X ⟶ T)
    (ha : ∀ i, f i ≫ a = 0) : wideJointCokernel f Q ⟶ T :=
  WidePushout.desc (arrows := fun i => (Q i).π) a
    (fun i => (CokernelCofork.IsColimit.desc' (hQ i) a (ha i)).1)
    (by intro i; exact (CokernelCofork.IsColimit.desc' (hQ i) a (ha i)).2)

/-- The actual joint descent keeps its original quotient projection equation. -/
@[reassoc (attr := simp)]
theorem wideJointCokernelπ_desc (hQ : ∀ i, IsColimit (Q i)) {T : C} (a : X ⟶ T)
    (ha : ∀ i, f i ≫ a = 0) :
    wideJointCokernelπ f Q ≫ wideJointCokernelDesc f Q hQ a ha = a := by
  simp only [wideJointCokernelDesc, wideJointCokernelπ, WidePushout.head_desc]

/-- Every original wide-pushout coordinate is the actual individual cokernel descent. -/
@[reassoc (attr := simp)]
theorem wideJointCokernel_ι_desc (hQ : ∀ i, IsColimit (Q i)) {T : C} (a : X ⟶ T)
    (ha : ∀ i, f i ≫ a = 0) (i : I) :
    WidePushout.ι (fun i => (Q i).π) i ≫ wideJointCokernelDesc f Q hQ a ha =
      (CokernelCofork.IsColimit.desc' (hQ i) a (ha i)).1 := by
  simp only [wideJointCokernelDesc, WidePushout.ι_desc]

/-- The original head projection detects maps out of the actual joint quotient. -/
theorem wideJointCokernel_hom_ext (hQ : ∀ i, IsColimit (Q i)) {T : C}
    (a b : wideJointCokernel f Q ⟶ T)
    (h : wideJointCokernelπ f Q ≫ a = wideJointCokernelπ f Q ≫ b) : a = b := by
  apply WidePushout.hom_ext (fun i => (Q i).π) a b ?_ h
  intro i
  letI := epi_of_isColimit_cofork (hQ i)
  apply (cancel_epi (Q i).π).mp
  simpa only [← Category.assoc, WidePushout.arrow_ι] using h

/-- Original individual quotient limits earn epimorphic joint projection. -/
theorem wideJointCokernelπ_epi (hQ : ∀ i, IsColimit (Q i)) :
    Epi (wideJointCokernelπ f Q) where
  left_cancellation a b h := wideJointCokernel_hom_ext f Q hQ a b h

/-- Every original joint descent is unique through its actual head projection. -/
theorem wideJointCokernelDesc_unique (hQ : ∀ i, IsColimit (Q i)) {T : C}
    (a : X ⟶ T) (ha : ∀ i, f i ≫ a = 0) (m : wideJointCokernel f Q ⟶ T)
    (hm : wideJointCokernelπ f Q ≫ m = a) : m = wideJointCokernelDesc f Q hQ a ha := by
  apply wideJointCokernel_hom_ext f Q hQ
  rw [wideJointCokernelπ_desc, hm]

section Coproduct

variable [HasCoproduct Y]

/-- Vanishing of the original coproduct desc is exactly componentwise image vanishing. -/
theorem familyCoproduct_comp_zero_iff {T : C} (a : X ⟶ T) :
    Sigma.desc f ≫ a = 0 ↔ ∀ i, f i ≫ a = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun g => Sigma.ι Y i ≫ g) h
    simpa only [← Category.assoc, Sigma.ι_comp_desc, comp_zero] using hi
  · intro h
    apply Sigma.hom_ext
    intro i
    simpa only [← Category.assoc, Sigma.ι_comp_desc, comp_zero] using h i

/-- The original native head gives a cokernel cofork for the actual coproduct desc. -/
def wideJointCokernelCofork : CokernelCofork (Sigma.desc f) :=
  CokernelCofork.ofπ (wideJointCokernelπ f Q)
    ((familyCoproduct_comp_zero_iff f _).mpr (wideJointCokernel_component_π f Q))

/-- Actual individual quotient universality earns the joint cokernel property. -/
def wideJointCokernelCoforkIsColimit (hQ : ∀ i, IsColimit (Q i)) :
    IsColimit (wideJointCokernelCofork f Q) := by
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun a ha => wideJointCokernelDesc f Q hQ a ((familyCoproduct_comp_zero_iff f a).mp ha))
    (fun a ha => wideJointCokernelπ_desc f Q hQ a ((familyCoproduct_comp_zero_iff f a).mp ha)) ?_
  intro T a ha m hm
  exact wideJointCokernelDesc_unique f Q hQ a ((familyCoproduct_comp_zero_iff f a).mp ha) m hm

variable [HasCokernel (Sigma.desc f)]

/-- The original joint point identifies with the actual chosen coproduct cokernel. -/
def wideJointCokernelCoproductIso (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernel f Q ≅ cokernel (Sigma.desc f) :=
  (wideJointCokernelCoforkIsColimit f Q hQ).coconePointUniqueUpToIso
    (cokernelIsCokernel (Sigma.desc f))

/-- The earned coproduct-cokernel isomorphism keeps the actual original projection. -/
@[reassoc (attr := simp)]
theorem wideJointCokernelπ_coproductIso_hom (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelπ f Q ≫ (wideJointCokernelCoproductIso f Q hQ).hom =
      cokernel.π (Sigma.desc f) :=
  (wideJointCokernelCoforkIsColimit f Q hQ).comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (Sigma.desc f)) WalkingParallelPair.one

/-- The inverse chosen-cokernel comparison retains the native head projection. -/
@[reassoc (attr := simp)]
theorem wideJointCokernelπ_coproductIso_inv (hQ : ∀ i, IsColimit (Q i)) :
    cokernel.π (Sigma.desc f) ≫ (wideJointCokernelCoproductIso f Q hQ).inv =
      wideJointCokernelπ f Q :=
  (wideJointCokernelCoforkIsColimit f Q hQ).comp_coconePointUniqueUpToIso_inv
    (cokernelIsCokernel (Sigma.desc f)) WalkingParallelPair.one

end Coproduct

end CategoryTheory.Limits.JointEquations

