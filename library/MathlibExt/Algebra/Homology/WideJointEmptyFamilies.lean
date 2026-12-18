/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelReindex
public import MathlibExt.Algebra.Homology.WideJointCokernelReindex

/-!
# Empty original families retain the whole source or target

An empty family imposes no kernel equation and no quotient image. Its actual
native wide diagram therefore retains the original object. The two earned
isomorphisms keep their original base and head morphisms, in arbitrary
category and index worlds.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} [IsEmpty I] {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]

/-- The original empty joint kernel is the whole source, through the native base map. -/
def wideJointKernelEmptyIso : wideJointKernel f K ≅ X where
  hom := wideJointKernelι f K
  inv := WidePullback.lift (arrows := fun i => (K i).ι) (𝟙 X)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  hom_inv_id := by
    apply WidePullback.hom_ext (fun i => (K i).ι) _ _ ?_ ?_
    · intro i; exact isEmptyElim i
    · simp only [wideJointKernelι, Category.assoc, WidePullback.lift_base,
        Category.comp_id, Category.id_comp]
  inv_hom_id := by
    simp only [wideJointKernelι, WidePullback.lift_base]

/-- The actual empty-family chart retains its original source inclusion. -/
theorem wideJointKernelEmptyIso_hom :
    (wideJointKernelEmptyIso f K).hom = wideJointKernelι f K := rfl

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]

/-- The original empty image quotient is the whole target, through its native head map. -/
def wideJointCokernelEmptyIso : X ≅ wideJointCokernel f Q where
  hom := wideJointCokernelπ f Q
  inv := WidePushout.desc (arrows := fun i => (Q i).π) (𝟙 X)
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  hom_inv_id := by
    simp only [wideJointCokernelπ, WidePushout.head_desc]
  inv_hom_id := by
    apply WidePushout.hom_ext (fun i => (Q i).π) _ _ ?_ ?_
    · intro i; exact isEmptyElim i
    · simp only [wideJointCokernelπ, ← Category.assoc, WidePushout.head_desc,
        Category.id_comp, Category.comp_id]

/-- The actual empty-image chart retains the original target projection. -/
theorem wideJointCokernelEmptyIso_hom :
    (wideJointCokernelEmptyIso f Q).hom = wideJointCokernelπ f Q := rfl

end Cokernel

end CategoryTheory.Limits.JointEquations

