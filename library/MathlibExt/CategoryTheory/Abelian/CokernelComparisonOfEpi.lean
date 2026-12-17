/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.EpiSubobjectCorrespondence

/-!
# Cokernel comparison along epimorphisms

In a commutative square of monomorphisms with epimorphic vertical arrows, the
induced cokernel map is invertible if the kernel of the ambient epimorphism
lies in the source subobject. Its inverse descends the source cokernel projection
through that epimorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

section Cover

variable {A B B' : C} (a : A ⟶ B) [Mono a] (p : B ⟶ B') [Epi p]
  (hk : kernelSubobject p ≤ Subobject.mk a)

/-- The original quotient projection descends through the actual epic cover
because its kernel lies in the original subobject being quotiented. -/
def cokernelComparisonCoverDesc : B' ⟶ cokernel a :=
  let t : kernel p ⟶ A :=
    (kernelSubobjectIso p).inv ≫ Subobject.ofLEMk _ a hk
  let ht : t ≫ a = kernel.ι p := by
    simp only [t, Category.assoc, Subobject.ofLEMk_comp, kernelSubobject_arrow']
  let hq : kernel.ι p ≫ cokernel.π a = 0 := by
    rw [← ht, Category.assoc, cokernel.condition, comp_zero]
  (asIso (Abelian.factorThruCoimage p)).inv ≫
    cokernel.desc (kernel.ι p) (cokernel.π a) hq

/-- The epimorphism `p` followed by the descended map is the quotient projection of `a`. -/
@[reassoc (attr := simp)]
theorem cokernelComparisonCoverDesc_projection :
    p ≫ cokernelComparisonCoverDesc a p hk = cokernel.π a := by
  let desc : B' ⟶ cokernel a := cokernelComparisonCoverDesc a p hk
  have hcomp : p ≫ desc = (Abelian.coimage.π p ≫ Abelian.factorThruCoimage p) ≫ desc :=
    congrArg (fun g : B ⟶ B' => g ≫ desc) (Abelian.coimage.fac p).symm
  refine hcomp.trans ?_
  change (Abelian.coimage.π p ≫ (asIso (Abelian.factorThruCoimage p)).hom) ≫
    ((asIso (Abelian.factorThruCoimage p)).inv ≫ _) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc, cokernel.π_desc]

end Cover

variable {A B A' B' : C} (a : A ⟶ B) (a' : A' ⟶ B') [Mono a] [Mono a']
  (f : A ⟶ A') (p : B ⟶ B') [Epi f] [Epi p]
  (w : a ≫ p = f ≫ a') (hk : kernelSubobject p ≤ Subobject.mk a)

include f w in
/-- The target subobject has zero image under the descended original quotient projection. -/
theorem cokernelComparisonCoverDesc_zero :
    a' ≫ cokernelComparisonCoverDesc a p hk = 0 := by
  apply (cancel_epi f).1
  rw [← Category.assoc, ← w, Category.assoc,
    cokernelComparisonCoverDesc_projection, cokernel.condition, comp_zero]

/-- The inverse comparison is the native cokernel descent of the actual epic-cover quotient map. -/
def cokernelComparisonInverse : cokernel a' ⟶ cokernel a :=
  cokernel.desc a' (cokernelComparisonCoverDesc a p hk)
    (cokernelComparisonCoverDesc_zero a a' f p w hk)

/-- The quotient projection of `a'` followed by the inverse comparison is the descended map. -/
@[reassoc (attr := simp)]
theorem cokernelComparisonInverse_projection :
    cokernel.π a' ≫ cokernelComparisonInverse a a' f p w hk =
      cokernelComparisonCoverDesc a p hk := cokernel.π_desc _ _ _

/-- The actual native cokernel map and its constructed inverse cancel on the original quotient. -/
theorem cokernelComparison_hom_inv :
    cokernel.map a a' f p w ≫ cokernelComparisonInverse a a' f p w hk = 𝟙 _ := by
  apply (cancel_epi (cokernel.π a)).1
  rw [← Category.assoc]
  change (cokernel.π a ≫ cokernel.desc a (p ≫ cokernel.π a') _) ≫ _ = _
  rw [cokernel.π_desc, Category.assoc, cokernelComparisonInverse_projection,
    cokernelComparisonCoverDesc_projection, Category.comp_id]

/-- The inverse comparison returns the original target quotient projection. -/
theorem cokernelComparisonCoverDesc_map :
    cokernelComparisonCoverDesc a p hk ≫ cokernel.map a a' f p w = cokernel.π a' := by
  apply (cancel_epi p).1
  rw [← Category.assoc, cokernelComparisonCoverDesc_projection]
  exact cokernel.π_desc _ _ _

/-- The constructed inverse and actual native cokernel map cancel on the target quotient. -/
theorem cokernelComparison_inv_hom :
    cokernelComparisonInverse a a' f p w hk ≫ cokernel.map a a' f p w = 𝟙 _ := by
  apply (cancel_epi (cokernel.π a')).1
  rw [← Category.assoc, cokernelComparisonInverse_projection,
    cokernelComparisonCoverDesc_map, Category.comp_id]

/-- An epic cover gives an actual quotient isomorphism when both subobjects
map epically and the cover kernel is contained in the original subobject. -/
def cokernelComparisonIsoOfEpi : cokernel a ≅ cokernel a' where
  hom := cokernel.map a a' f p w
  inv := cokernelComparisonInverse a a' f p w hk
  hom_inv_id := cokernelComparison_hom_inv a a' f p w hk
  inv_hom_id := cokernelComparison_inv_hom a a' f p w hk

/-- The comparison isomorphism commutes with the quotient projections and the epimorphism `p`. -/
@[reassoc (attr := simp)]
theorem cokernelComparisonIsoOfEpi_projection :
    cokernel.π a ≫ (cokernelComparisonIsoOfEpi a a' f p w hk).hom = p ≫ cokernel.π a' :=
  cokernel.π_desc _ _ _

end CategoryTheory.Abelian
