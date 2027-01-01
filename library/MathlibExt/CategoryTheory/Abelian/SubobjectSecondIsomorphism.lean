/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# The second isomorphism theorem for subobjects

The literal intersection–sum square in an abelian category is a pushout. Its map on
cokernels identifies `B / (A ⊓ B)` with `(A ⊔ B) / A` and respects the quotient projections.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- The intersection–sum square on subobject inclusions commutes. -/
theorem infSupCommSq (A B : Subobject X) :
    CommSq (ofLE (A ⊓ B) B _root_.inf_le_right) (ofLE (A ⊓ B) A _root_.inf_le_left)
      (ofLE B (A ⊔ B) le_sup_right) (ofLE A (A ⊔ B) le_sup_left) :=
  ⟨by rw [ofLE_comp_ofLE, ofLE_comp_ofLE]⟩

/-- The two inclusions into the join are jointly epimorphic. -/
theorem epi_biprodDesc_ofLE_sup (A B : Subobject X) :
    Epi (biprod.desc (ofLE A (A ⊔ B) le_sup_left) (ofLE B (A ⊔ B) le_sup_right)) := by
  let F := supMonoFactorisation A B
  let e := (supIsImage A B).isoExt (Image.isImage (coprod.desc A.arrow B.arrow))
  have hF : Epi F.e := by
    have h := (supIsImage A B).e_isoExt_inv (Image.isImage (coprod.desc A.arrow B.arrow))
    change factorThruImage (coprod.desc A.arrow B.arrow) ≫ e.inv = F.e at h
    rw [← h]
    infer_instance
  have h : (biprod.isoCoprod (A : C) (B : C)).hom ≫ F.e =
      biprod.desc (ofLE A (A ⊔ B) le_sup_left) (ofLE B (A ⊔ B) le_sup_right) := by
    apply biprod.hom_ext' <;> simp [F]
  rw [← h]
  infer_instance

/-- The literal square of the meet and join inclusions is a pushout in an abelian category. -/
theorem infSupIsPushout (A B : Subobject X) :
    IsPushout (ofLE (A ⊓ B) B _root_.inf_le_right) (ofLE (A ⊓ B) A _root_.inf_le_left)
      (ofLE B (A ⊔ B) le_sup_right) (ofLE A (A ⊔ B) le_sup_left) := by
  let i := ofLE A (A ⊔ B) le_sup_left
  let j := ofLE B (A ⊔ B) le_sup_right
  let e := biprod.desc i j
  have : Epi e := epi_biprodDesc_ofLE_sup A B
  let k := kernel.ι e
  have hk : (k ≫ biprod.fst) ≫ A.arrow = (-(k ≫ biprod.snd)) ≫ B.arrow := by
    have h : k ≫ biprod.fst ≫ i + k ≫ biprod.snd ≫ j = 0 := by
      simpa only [e, biprod.desc_eq, Preadditive.comp_add] using kernel.condition e
    have hi : k ≫ biprod.fst ≫ i = -(k ≫ biprod.snd ≫ j) := eq_neg_of_add_eq_zero_left h
    simpa [i, j, Category.assoc, Preadditive.neg_comp, Preadditive.comp_neg] using
      congrArg (fun m => m ≫ (A ⊔ B).arrow) hi
  let p := inf_isPullback A B
  let t := p.lift (k ≫ biprod.fst) (-(k ≫ biprod.snd)) hk
  have ht₁ : t ≫ ofLE (A ⊓ B) A _root_.inf_le_left = k ≫ biprod.fst := p.lift_fst _ _ _
  have ht₂ : t ≫ ofLE (A ⊓ B) B _root_.inf_le_right = -(k ≫ biprod.snd) := p.lift_snd _ _ _
  have hz (s : PushoutCocone (ofLE (A ⊓ B) B _root_.inf_le_right)
      (ofLE (A ⊓ B) A _root_.inf_le_left)) : k ≫ biprod.desc s.inr s.inl = 0 := by
    have hs := congrArg (fun m => t ≫ m) s.condition
    simp only [← Category.assoc, ht₁, ht₂, Preadditive.neg_comp] at hs
    rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← hs]
    exact neg_add_cancel _
  let d (s : PushoutCocone (ofLE (A ⊓ B) B _root_.inf_le_right)
      (ofLE (A ⊓ B) A _root_.inf_le_left)) := Abelian.epiDesc e (biprod.desc s.inr s.inl) (hz s)
  have hd (s) : e ≫ d s = biprod.desc s.inr s.inl := Abelian.comp_epiDesc _ _ _
  have hl (s) : j ≫ d s = s.inl := by
    simpa [e] using congrArg (fun m => biprod.inr ≫ m) (hd s)
  have hr (s) : i ≫ d s = s.inr := by
    simpa [e] using congrArg (fun m => biprod.inl ≫ m) (hd s)
  refine ⟨infSupCommSq A B, ⟨PushoutCocone.IsColimit.mk (infSupCommSq A B).w d hl hr ?_⟩⟩
  intro s m hm₁ hm₂
  apply (cancel_epi e).1
  rw [hd]
  apply biprod.hom_ext'
  · simpa only [e, biprod.inl_desc_assoc, biprod.inl_desc, i] using hm₂
  · simpa only [e, biprod.inr_desc_assoc, biprod.inr_desc, j] using hm₁

/-- The canonical second-isomorphism map, induced by the inclusion of `B` into the join. -/
noncomputable def infSupCokernelIso (A B : Subobject X) :
    cokernel (ofLE (A ⊓ B) B _root_.inf_le_right) ≅ cokernel (ofLE A (A ⊔ B) le_sup_left) := by
  letI := isIso_cokernel_map_of_isPushout (infSupIsPushout A B)
  exact asIso (cokernel.map _ _ _ _ (infSupCommSq A B).w)

/-- The second isomorphism sends the class of an element of `B` to the class of its inclusion,
expressed by the equality of morphisms out of `B`. -/
@[reassoc (attr := simp)]
theorem cokernel_π_infSupCokernelIso_hom (A B : Subobject X) :
    cokernel.π (ofLE (A ⊓ B) B _root_.inf_le_right) ≫ (infSupCokernelIso A B).hom =
      ofLE B (A ⊔ B) le_sup_right ≫ cokernel.π (ofLE A (A ⊔ B) le_sup_left) := by
  simp [infSupCokernelIso]

end CategoryTheory.Subobject
