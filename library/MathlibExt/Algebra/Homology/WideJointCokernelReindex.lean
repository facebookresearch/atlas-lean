/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointCokernelCoefficientMaps

/-!
# Original image coverage controls heterogeneous joint cokernels

The quotient for selected original images maps to the quotient for all images.
Surjective index coverage earns its inverse, with the original head projection
retained. Independent image coefficients and actual index composition commute
with these maps by native quotient universality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w w' w'' u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {J : Type w'} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  (r : J → I)
  [HasWidePushout X (fun j => (Q (r j)).pt) (fun j => (Q (r j)).π)]

/-- The actual quotient for selected images maps to the original full joint quotient. -/
def wideJointCokernelReindex (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernel (fun j => f (r j)) (fun j => Q (r j)) ⟶ wideJointCokernel f Q :=
  wideJointCokernelDesc _ _ (fun j => hQ (r j)) (wideJointCokernelπ f Q)
    (fun j => wideJointCokernel_component_π f Q (r j))

/-- Actual image selection retains the original common-target head projection. -/
@[reassoc (attr := simp)]
theorem wideJointCokernelπ_reindex (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelπ (fun j => f (r j)) (fun j => Q (r j)) ≫
      wideJointCokernelReindex f Q r hQ = wideJointCokernelπ f Q :=
  wideJointCokernelπ_desc _ _ _ _ _

/-- Original surjective image coverage earns the reverse native joint descent. -/
def wideJointCokernelCoverInverse (hQ : ∀ i, IsColimit (Q i))
    (hr : Function.Surjective r) :
    wideJointCokernel f Q ⟶ wideJointCokernel (fun j => f (r j)) (fun j => Q (r j)) :=
  wideJointCokernelDesc f Q hQ
    (wideJointCokernelπ (fun j => f (r j)) (fun j => Q (r j)))
    (by
      intro i
      obtain ⟨j, rfl⟩ := hr i
      exact wideJointCokernel_component_π (fun j => f (r j)) (fun j => Q (r j)) j)

/-- The reverse image-coverage descent keeps its actual original projection. -/
@[reassoc (attr := simp)]
theorem wideJointCokernelπ_coverInverse (hQ : ∀ i, IsColimit (Q i))
    (hr : Function.Surjective r) :
    wideJointCokernelπ f Q ≫ wideJointCokernelCoverInverse f Q r hQ hr =
      wideJointCokernelπ (fun j => f (r j)) (fun j => Q (r j)) :=
  wideJointCokernelπ_desc _ _ _ _ _

/-- Actual coverage of all original images earns the joint-quotient isomorphism. -/
def wideJointCokernelCoverIso (hQ : ∀ i, IsColimit (Q i)) (hr : Function.Surjective r) :
    wideJointCokernel (fun j => f (r j)) (fun j => Q (r j)) ≅ wideJointCokernel f Q where
  hom := wideJointCokernelReindex f Q r hQ
  inv := wideJointCokernelCoverInverse f Q r hQ hr
  hom_inv_id := by
    apply wideJointCokernel_hom_ext _ _ (fun j => hQ (r j))
    rw [← Category.assoc, wideJointCokernelπ_reindex, wideJointCokernelπ_coverInverse,
      Category.comp_id]
  inv_hom_id := by
    apply wideJointCokernel_hom_ext f Q hQ
    rw [← Category.assoc, wideJointCokernelπ_coverInverse, wideJointCokernelπ_reindex,
      Category.comp_id]

/-- Original identity image coverage gives the actual identity quotient map. -/
theorem wideJointCokernelReindex_id (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelReindex f Q (fun i : I => i) hQ = 𝟙 (wideJointCokernel f Q) := by
  apply wideJointCokernel_hom_ext f Q hQ
  rw [wideJointCokernelπ_reindex, Category.comp_id]

section Composition

variable {T : Type w''} (s : T → J)
  [HasWidePushout X (fun t => (Q (r (s t))).pt) (fun t => (Q (r (s t))).π)]

/-- Actual original image selection respects its composed index map. -/
theorem wideJointCokernelReindex_comp (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelReindex (fun j => f (r j)) (fun j => Q (r j)) s (fun j => hQ (r j)) ≫
      wideJointCokernelReindex f Q r hQ =
        wideJointCokernelReindex f Q (fun t => r (s t)) hQ := by
  apply wideJointCokernel_hom_ext _ _ (fun t => hQ (r (s t)))
  simp only [Category.assoc, wideJointCokernelπ_reindex, wideJointCokernelπ_reindex_assoc]

end Composition

section Coefficients

variable {X' : C} {Y' : I → C} (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasWidePushout X' (fun j => (S (r j)).pt) (fun j => (S (r j)).π)]

/-- Actual image selection commutes with every original heterogeneous coefficient square. -/
theorem wideJointCokernelReindex_naturality (hQ : ∀ i, IsColimit (Q i))
    (hS : ∀ i, IsColimit (S i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideJointCokernelReindex f Q r hQ ≫ wideJointCokernelMap f Q g S hQ p q w =
      wideJointCokernelMap (fun j => f (r j)) (fun j => Q (r j))
        (fun j => g (r j)) (fun j => S (r j)) (fun j => hQ (r j))
        (fun j => p (r j)) q (fun j => w (r j)) ≫ wideJointCokernelReindex g S r hS := by
  apply wideJointCokernel_hom_ext _ _ (fun j => hQ (r j))
  simp only [Category.assoc, wideJointCokernelπ_reindex, wideJointCokernelπ_reindex_assoc,
    wideJointCokernelπ_map,
    wideJointCokernelπ_map_assoc]

end Coefficients

end CategoryTheory.Limits.JointEquations

