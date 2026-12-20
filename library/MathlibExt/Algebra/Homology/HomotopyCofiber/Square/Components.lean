/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Images
public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Coefficients

/-!
# Coordinate readers for additive cofiber comparisons

The native source and target inclusions detect maps out of a cofiber
component. Their additive images have the same detection property. These
readers identify the source and target projections of the coefficient chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD w

namespace HomologicalComplex.CofiberSquare

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {K L : HomologicalComplex C c} (φ : K ⟶ L) [HasHomotopyCofiber φ]

/-- Without an outgoing edge, the native target inclusion is an isomorphism. -/
lemma isIso_inrX_of_not_rel (j : ι) (hj : ¬ c.Rel j (c.next j)) :
    IsIso (homotopyCofiber.inrX φ j) := by
  rw [homotopyCofiber.inrX, dif_neg hj]
  infer_instance

/-- Without an outgoing edge, the native target projection is an isomorphism. -/
lemma isIso_sndX_of_not_rel (j : ι) (hj : ¬ c.Rel j (c.next j)) :
    IsIso (homotopyCofiber.sndX φ j) := by
  rw [homotopyCofiber.sndX, dif_neg hj]
  infer_instance

/-- The native coordinate inclusions detect a map out of every component. -/
lemma coordinate_hom_ext (j : ι) {M : C}
    {f g : (homotopyCofiber φ).X j ⟶ M}
    (hl : ∀ i (hji : c.Rel j i),
      homotopyCofiber.inlX φ i j hji ≫ f = homotopyCofiber.inlX φ i j hji ≫ g)
    (hr : homotopyCofiber.inrX φ j ≫ f = homotopyCofiber.inrX φ j ≫ g) : f = g := by
  by_cases hj : c.Rel j (c.next j)
  · exact homotopyCofiber.ext_from_X φ (c.next j) j hj (hl _ hj) hr
  · haveI := isIso_inrX_of_not_rel φ j hj
    exact (cancel_epi (homotopyCofiber.inrX φ j)).1 hr

/-- The source and target coordinates detect a native cofiber morphism. -/
lemma hom_ext {M : HomologicalComplex C c} {f g : homotopyCofiber φ ⟶ M}
    (hl : ∀ i j (hji : c.Rel j i),
      homotopyCofiber.inlX φ i j hji ≫ f.f j =
        homotopyCofiber.inlX φ i j hji ≫ g.f j)
    (hr : ∀ j, homotopyCofiber.inrX φ j ≫ f.f j =
      homotopyCofiber.inrX φ j ≫ g.f j) : f = g := by
  ext j
  exact coordinate_hom_ext φ j (fun i hji => hl i j hji) (hr j)

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable (H : C ⥤ D) [H.Additive]

attribute [local instance] mappedCofiberData

/-- The shifted source inclusion has its existing native coefficient reader. -/
@[reassoc] theorem coefficientIso_inlX (i j : ι) (hji : c.Rel j i) :
    H.map (homotopyCofiber.inlX φ i j hji) ≫ (coefficientIso H φ).hom.f j =
      mappedInlX H φ i j hji := by
  exact homotopyCofiber.coefficient_inlX_hom (H := H) (φ := φ) i j hji

/-- The target inclusion has its existing native coefficient reader. -/
@[reassoc] theorem coefficientIso_inrX (j : ι) :
    H.map (homotopyCofiber.inrX φ j) ≫ (coefficientIso H φ).hom.f j =
      mappedInrX H φ j := by
  exact homotopyCofiber.coefficient_inrX_hom (H := H) (φ := φ) j

/-- The native target chain map is retained by the coefficient chart. -/
@[reassoc] theorem coefficientIso_inr :
    (H.mapHomologicalComplex c).map (homotopyCofiber.inr φ) ≫
      (coefficientIso H φ).hom = mappedInr H φ := by
  exact homotopyCofiber.inr_mapHomologicalComplexObjIso_hom φ H

/-- The additive images of the coordinate inclusions detect component maps. -/
lemma mapped_coordinate_hom_ext (j : ι) {M : D}
    {f g : H.obj ((homotopyCofiber φ).X j) ⟶ M}
    (hl : ∀ i (hji : c.Rel j i),
      H.map (homotopyCofiber.inlX φ i j hji) ≫ f =
        H.map (homotopyCofiber.inlX φ i j hji) ≫ g)
    (hr : H.map (homotopyCofiber.inrX φ j) ≫ f =
      H.map (homotopyCofiber.inrX φ j) ≫ g) : f = g := by
  let e := homotopyCofiber.mapHomologicalComplexObjXIso φ H j
  apply (cancel_epi e.inv).1
  apply coordinate_hom_ext ((H.mapHomologicalComplex c).map φ) j
  · intro i hji
    dsimp only [e]
    simpa only [← Category.assoc,
      homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv] using hl i hji
  · dsimp only [e]
    simpa only [← Category.assoc,
      homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv] using hr

/-- The coefficient chart retains the actual target projection. -/
@[reassoc] theorem coefficientIso_sndX (j : ι) :
    (coefficientIso H φ).hom.f j ≫ mappedSndX H φ j =
      H.map (homotopyCofiber.sndX φ j) := by
  apply mapped_coordinate_hom_ext φ H j
  · intro i hji
    change H.map (homotopyCofiber.inlX φ i j hji) ≫
      (coefficientIso H φ).hom.f j ≫ mappedSndX H φ j = _
    rw [← Category.assoc, coefficientIso_inlX,
      homotopyCofiber.inlX_sndX, ← H.map_comp,
      homotopyCofiber.inlX_sndX, H.map_zero]
  · change H.map (homotopyCofiber.inrX φ j) ≫
      (coefficientIso H φ).hom.f j ≫ mappedSndX H φ j = _
    rw [← Category.assoc, coefficientIso_inrX,
      homotopyCofiber.inrX_sndX, ← H.map_comp,
      homotopyCofiber.inrX_sndX, H.map_id]

/-- The coefficient chart retains every existing shifted source projection. -/
@[reassoc] theorem coefficientIso_fstX (j i : ι) (hji : c.Rel j i) :
    (coefficientIso H φ).hom.f j ≫ mappedFstX H φ j i hji =
      H.map (homotopyCofiber.fstX φ j i hji) := by
  apply mapped_coordinate_hom_ext φ H j
  · intro i' hji'
    have hi : i' = i := (c.next_eq' hji').symm.trans (c.next_eq' hji)
    subst i'
    change H.map (homotopyCofiber.inlX φ i j hji) ≫
      (coefficientIso H φ).hom.f j ≫ mappedFstX H φ j i hji = _
    rw [← Category.assoc, coefficientIso_inlX,
      homotopyCofiber.inlX_fstX, ← H.map_comp,
      homotopyCofiber.inlX_fstX, H.map_id]
  · change H.map (homotopyCofiber.inrX φ j) ≫
      (coefficientIso H φ).hom.f j ≫ mappedFstX H φ j i hji = _
    rw [← Category.assoc, coefficientIso_inrX,
      homotopyCofiber.inrX_fstX, ← H.map_comp,
      homotopyCofiber.inrX_fstX, H.map_zero]

/-- The native coefficient isomorphism has its componentwise hom-inverse identity. -/
theorem coefficientIso_hom_inv_f (j : ι) :
    (coefficientIso H φ).hom.f j ≫ (coefficientIso H φ).inv.f j =
      𝟙 (H.obj ((homotopyCofiber φ).X j)) := by
  have h := congrArg
    (fun f : (H.mapHomologicalComplex c).obj (homotopyCofiber φ) ⟶
      (H.mapHomologicalComplex c).obj (homotopyCofiber φ) => f.f j)
    (coefficientIso H φ).hom_inv_id
  exact h

/-- The native coefficient isomorphism has its inverse-hom component identity. -/
theorem coefficientIso_inv_hom_f (j : ι) :
    (coefficientIso H φ).inv.f j ≫ (coefficientIso H φ).hom.f j =
      𝟙 ((mappedCofiber H φ).X j) := by
  have h := congrArg (fun f : mappedCofiber H φ ⟶ mappedCofiber H φ => f.f j)
    (coefficientIso H φ).inv_hom_id
  exact h

/-- The inverse coefficient chart retains the shifted original source inclusion. -/
@[reassoc] theorem mappedInlX_coefficientIso_inv (i j : ι) (hji : c.Rel j i) :
    mappedInlX H φ i j hji ≫ (coefficientIso H φ).inv.f j =
      H.map (homotopyCofiber.inlX φ i j hji) := by
  calc
    _ = (H.map (homotopyCofiber.inlX φ i j hji) ≫
        (coefficientIso H φ).hom.f j) ≫ (coefficientIso H φ).inv.f j :=
      congrArg (fun z => z ≫ (coefficientIso H φ).inv.f j)
        (coefficientIso_inlX φ H i j hji).symm
    _ = H.map (homotopyCofiber.inlX φ i j hji) ≫
        ((coefficientIso H φ).hom.f j ≫ (coefficientIso H φ).inv.f j) :=
      Category.assoc _ _ _
    _ = _ := by rw [coefficientIso_hom_inv_f, Category.comp_id]

/-- The inverse coefficient chart retains the original target inclusion. -/
@[reassoc] theorem mappedInrX_coefficientIso_inv (j : ι) :
    mappedInrX H φ j ≫ (coefficientIso H φ).inv.f j =
      H.map (homotopyCofiber.inrX φ j) := by
  calc
    _ = (H.map (homotopyCofiber.inrX φ j) ≫ (coefficientIso H φ).hom.f j) ≫
        (coefficientIso H φ).inv.f j :=
      congrArg (fun z => z ≫ (coefficientIso H φ).inv.f j) (coefficientIso_inrX φ H j).symm
    _ = H.map (homotopyCofiber.inrX φ j) ≫
        ((coefficientIso H φ).hom.f j ≫ (coefficientIso H φ).inv.f j) := Category.assoc _ _ _
    _ = _ := by rw [coefficientIso_hom_inv_f, Category.comp_id]

/-- The inverse chart retains the actual target projection. -/
@[reassoc] theorem coefficientIso_inv_sndX (j : ι) :
    (coefficientIso H φ).inv.f j ≫ H.map (homotopyCofiber.sndX φ j) =
      mappedSndX H φ j := by
  calc
    _ = (coefficientIso H φ).inv.f j ≫
        ((coefficientIso H φ).hom.f j ≫ mappedSndX H φ j) :=
      congrArg (fun z => (coefficientIso H φ).inv.f j ≫ z) (coefficientIso_sndX φ H j).symm
    _ = ((coefficientIso H φ).inv.f j ≫ (coefficientIso H φ).hom.f j) ≫
        mappedSndX H φ j := (Category.assoc _ _ _).symm
    _ = _ := by rw [coefficientIso_inv_hom_f, Category.id_comp]

/-- The inverse chart retains each existing shifted source projection. -/
@[reassoc] theorem coefficientIso_inv_fstX (j i : ι) (hji : c.Rel j i) :
    (coefficientIso H φ).inv.f j ≫ H.map (homotopyCofiber.fstX φ j i hji) =
      mappedFstX H φ j i hji := by
  calc
    _ = (coefficientIso H φ).inv.f j ≫
        ((coefficientIso H φ).hom.f j ≫ mappedFstX H φ j i hji) :=
      congrArg (fun z => (coefficientIso H φ).inv.f j ≫ z)
        (coefficientIso_fstX φ H j i hji).symm
    _ = ((coefficientIso H φ).inv.f j ≫ (coefficientIso H φ).hom.f j) ≫
        mappedFstX H φ j i hji := (Category.assoc _ _ _).symm
    _ = _ := by rw [coefficientIso_inv_hom_f, Category.id_comp]

end HomologicalComplex.CofiberSquare
