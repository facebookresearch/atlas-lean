/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Postcomposition

/-!
# Additive coefficients and chosen cofiber homotopies

The native cofiber comparison carries homotopy-change maps to the maps
constructed from the mapped homotopies. It also carries descents to the
descents of their mapped target maps and nullhomotopies. Only additivity
is used: the comparison involves the native binary biproducts and does
not assert preservation of arbitrary exact sequences.

A mapped loop descent is zero exactly when all mapped loop components
are zero. This describes the possible loss of distinct choices under a
nonfaithful coefficient functor, including nonflat tensor functors.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [catC : Category.{v} C] [preC : Preadditive C]
variable {D : Type u'} [catD : Category.{v'} D] [preD : Preadditive D]
variable {ι : Type w} {c : ComplexShape ι} [decRel : DecidableRel c.Rel]
variable {F G K : HomologicalComplex C c} {φ : F ⟶ G}
variable [sourceCof : HasHomotopyCofiber (C := C) φ]
variable (H : C ⥤ D) [addH : H.Additive]

local notation "FH" => H.mapHomologicalComplex c



/-- The mapped shifted-source inclusion is the native inclusion after
the actual cofiber comparison. Source: derived here. -/
@[reassoc] theorem coefficient_inlX_hom
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)] (i j : ι) (hji : c.Rel j i) :
    H.map (inlX φ i j hji) ≫ (@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D
      catD preD H addH mappedCof).hom.f j =
      inlX ((FH).map φ) i j hji := by
  apply (cancel_mono (@mapHomologicalComplexObjXIso C catC preC ι c F G φ sourceCof decRel D catD
    preD H addH mappedCof j).inv).1
  change (H.map (inlX φ i j hji) ≫ (@mapHomologicalComplexObjXIso C catC preC ι c F G φ sourceCof
    decRel D catD preD H addH mappedCof j).hom) ≫
    (@mapHomologicalComplexObjXIso C catC preC ι c F G φ sourceCof decRel D catD preD H addH
      mappedCof j).inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    (@inlX_mapHomologicalComplexObjXIso_inv C catC preC ι c F G φ sourceCof decRel D catD preD H
      addH mappedCof)]

/-- The mapped target inclusion is the native target inclusion.
Source: derived here. -/
@[reassoc] theorem coefficient_inrX_hom
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)] (j : ι) :
    H.map (inrX φ j) ≫ (@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D catD
      preD H addH mappedCof).hom.f j = inrX ((FH).map φ) j := by
  exact @map_inrX_mapHomologicalComplexObjXIso_hom C catC preC ι c F G φ sourceCof decRel D catD
    preD H addH mappedCof j

/-- Mapped cofiber inclusions determine maps out of the mapped cofiber.
This uses the actual native comparison, not product preservation.
Source: derived here. -/
theorem mappedCofiber_hom_ext
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)] {L : HomologicalComplex D c}
    {f g : (FH).obj (homotopyCofiber φ) ⟶ L}
    (hl : ∀ i j (hji : c.Rel j i),
      H.map (inlX φ i j hji) ≫ f.f j = H.map (inlX φ i j hji) ≫ g.f j)
    (hr : ∀ j, H.map (inrX φ j) ≫ f.f j = H.map (inrX φ j) ≫ g.f j) : f = g := by
  ext j
  apply (cancel_epi (@mapHomologicalComplexObjXIso C catC preC ι c F G φ sourceCof decRel D catD
    preD H addH mappedCof j).inv).1
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X (C := D) (c := c) ((FH).map φ) (c.next j) j hj
    · simp only [← Category.assoc, (@inlX_mapHomologicalComplexObjXIso_inv C catC preC ι c F G φ
      sourceCof decRel D catD preD H addH mappedCof)]
      exact hl (c.next j) j hj
    · simp only [← Category.assoc, (@inrX_mapHomologicalComplexObjXIso_inv C catC preC ι c F G φ
      sourceCof decRel D catD preD H addH mappedCof)]
      exact hr j
  · apply ext_from_X' (C := D) (c := c) ((FH).map φ) j hj
    simp only [← Category.assoc, (@inrX_mapHomologicalComplexObjXIso_inv C catC preC ι c F G φ
      sourceCof decRel D catD preD H addH mappedCof)]
    exact hr j

/-- Map the nullhomotopy using the native functor operation and the
functor's composition and zero identities. Source: derived here. -/
def coefficientNullHomotopy {α : G ⟶ K} (h : Homotopy (φ ≫ α) 0) :
    Homotopy ((FH).map φ ≫ (FH).map α) 0 :=
  (Homotopy.ofEq ((FH).map_comp φ α).symm).trans
    ((H.mapHomotopy h).trans (Homotopy.ofEq (by simp only [Functor.map_zero])))

omit [DecidableRel c.Rel] [HasHomotopyCofiber (C := C) φ] in
/-- The mapped nullhomotopy has exactly the mapped original components.
Source: derived here. -/
theorem coefficientNullHomotopy_hom {α : G ⟶ K} (h : Homotopy (φ ≫ α) 0) (i j : ι) :
    (coefficientNullHomotopy H h).hom i j = H.map (h.hom i j) := by
  change 0 + (H.map (h.hom i j) + 0) = _
  simp only [zero_add, add_zero]

/-- Native descent commutes with the actual additive cofiber comparison.
Source: derived here. -/
theorem desc_coefficients
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)]
    (α : G ⟶ K) (h : Homotopy (φ ≫ α) 0) :
    (FH).map (desc φ α h) = (@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D
      catD preD H addH mappedCof).hom ≫
      desc ((FH).map φ) ((FH).map α) (coefficientNullHomotopy H h) := by
  apply mappedCofiber_hom_ext (C := C) (D := D) (φ := φ) H
  · intro i j hji
    change H.map (inlX φ i j hji) ≫ H.map ((desc φ α h).f j) =
      H.map (inlX φ i j hji) ≫ ((@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel
        D catD preD H addH mappedCof).hom.f j ≫ _)
    rw [← H.map_comp, inlX_desc_f, ← Category.assoc, (coefficient_inlX_hom (φ := φ) H),
      inlX_desc_f, coefficientNullHomotopy_hom]
  · intro j
    change H.map (inrX φ j) ≫ H.map ((desc φ α h).f j) =
      H.map (inrX φ j) ≫ ((@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D
        catD preD H addH mappedCof).hom.f j ≫ _)
    rw [← H.map_comp, inrX_desc_f, ← Category.assoc, (coefficient_inrX_hom (φ := φ) H), inrX_desc_f]
    rfl

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The native cofiber comparisons
intertwine the original and mapped homotopy-change maps. No faithfulness or exactness is
required. Source: derived here. -/
theorem homotopyChangeMap_coefficients
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)] {ψ : F ⟶ G}
    [sourceCofψ : HasHomotopyCofiber (C := C) ψ]
    [mappedCofψ : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map
      ψ)] (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j) :
    (FH).map (homotopyChangeMap h hc) ≫ (@mapHomologicalComplexObjIso C catC preC ι c F G ψ
      sourceCofψ decRel D catD preD H addH mappedCofψ).hom =
      (@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D catD preD H addH
        mappedCof).hom ≫ homotopyChangeMap (H.mapHomotopy h) hc := by
  apply mappedCofiber_hom_ext (C := C) (D := D) (φ := φ) H
  · intro i j hji
    change H.map (inlX φ i j hji) ≫
        (H.map ((homotopyChangeMap h hc).f j) ≫ (@mapHomologicalComplexObjIso C catC preC ι c F G ψ
          sourceCofψ decRel D catD preD H addH mappedCofψ).hom.f j) =
      H.map (inlX φ i j hji) ≫
        ((@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D catD preD H addH
          mappedCof).hom.f j ≫ _)
    calc
      _ = H.map (inlX φ i j hji ≫ (homotopyChangeMap h hc).f j) ≫
          (@mapHomologicalComplexObjIso C catC preC ι c F G ψ sourceCofψ decRel D catD preD H addH
            mappedCofψ).hom.f j := by rw [H.map_comp, Category.assoc]
      _ =
          (show H.obj (F.X i) ⟶ (homotopyCofiber ((FH).map ψ)).X j from
            H.map (h.hom i j) ≫ inrX ((FH).map ψ) j) +
          (show H.obj (F.X i) ⟶ (homotopyCofiber ((FH).map ψ)).X j from
            inlX ((FH).map ψ) i j hji) := by
        rw [inlX_homotopyChangeMap, H.map_add, H.map_comp, Preadditive.add_comp,
          Category.assoc, (coefficient_inrX_hom (φ := ψ) H), (coefficient_inlX_hom (φ := ψ) H)]
      _ = inlX ((FH).map φ) i j hji ≫ (homotopyChangeMap (H.mapHomotopy h) hc).f j := by
        rw [inlX_homotopyChangeMap]
        rfl
      _ = _ := by rw [← Category.assoc, (coefficient_inlX_hom (φ := φ) H)]
  · intro j
    change H.map (inrX φ j) ≫
        (H.map ((homotopyChangeMap h hc).f j) ≫ (@mapHomologicalComplexObjIso C catC preC ι c F G ψ
          sourceCofψ decRel D catD preD H addH mappedCofψ).hom.f j) =
      H.map (inrX φ j) ≫ ((@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D
        catD preD H addH mappedCof).hom.f j ≫ _)
    rw [← Category.assoc, ← H.map_comp, inrX_homotopyChangeMap, (coefficient_inrX_hom (φ := ψ) H),
      ← Category.assoc, (coefficient_inrX_hom (φ := φ) H), inrX_homotopyChangeMap]

/-- The exact criterion for a coefficient functor to kill a loop descent
is vanishing of the mapped loop components. Source: derived here. -/
theorem map_loopDescent_eq_zero_iff
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)]
    (k : Homotopy (0 : F ⟶ K) 0) :
    (FH).map (loopDescent (φ := φ) k) = 0 ↔ ∀ i j, H.map (k.hom i j) = 0 := by
  constructor
  · intro e i j
    by_cases hji : c.Rel j i
    · have q := congrArg (fun f : (FH).obj (homotopyCofiber φ) ⟶ (FH).obj K =>
        H.map (inlX φ i j hji) ≫ f.f j) e
      change H.map (inlX φ i j hji) ≫ H.map ((loopDescent (φ := φ) k).f j) = _ at q
      rw [← H.map_comp, inlX_loopDescent] at q
      simpa only [zero_f, comp_zero] using q
    · rw [k.zero i j hji, H.map_zero]
  · intro hk
    apply mappedCofiber_hom_ext (C := C) (D := D) (φ := φ) H
    · intro i j hji
      change H.map (inlX φ i j hji) ≫ H.map ((loopDescent (φ := φ) k).f j) = _
      simp only [← H.map_comp, inlX_loopDescent, hk, zero_f, comp_zero]
    · intro j
      change H.map (inrX φ j) ≫ H.map ((loopDescent (φ := φ) k).f j) = _
      simp only [← H.map_comp, inrX_loopDescent, H.map_zero, zero_f, comp_zero]

/-- An additive coefficient functor identifies two descents with the same target restriction
exactly when every mapped difference of their nullhomotopy components vanishes: `H.map (k.hom i
j - h.hom i j) = 0` for all i and j. Source: derived here. -/
theorem map_desc_eq_iff
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)]
    (α : G ⟶ K) (h k : Homotopy (φ ≫ α) 0) :
    (FH).map (desc φ α h) = (FH).map (desc φ α k) ↔
      ∀ i j, H.map (k.hom i j - h.hom i j) = 0 := by
  have e : ((FH).map (desc φ α h) = (FH).map (desc φ α k)) ↔
      (FH).map (desc φ α k - desc φ α h) = 0 := by
    rw [(FH).map_sub, sub_eq_zero, eq_comm]
  rw [e, desc_sub_eq_loopDescent, map_loopDescent_eq_zero_iff]
  change (∀ i j, H.map (-h.hom i j + k.hom i j) = 0) ↔ _
  simp only [sub_eq_add_neg, add_comm]

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. The coefficient functor
identifies two homotopy-change maps precisely when it identifies every homotopy component.
Source: derived here. -/
theorem map_homotopyChangeMap_eq_iff
    [mappedCof : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map φ)] {ψ : F ⟶ G}
    [sourceCofψ : HasHomotopyCofiber (C := C) ψ]
    [mappedCofψ : HasHomotopyCofiber.{v', u', w} (C := D) ((FH).map
      ψ)] (h k : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j) :
    (FH).map (homotopyChangeMap h hc) = (FH).map (homotopyChangeMap k hc) ↔
      ∀ i j, H.map (h.hom i j) = H.map (k.hom i j) := by
  rw [← cancel_mono (@mapHomologicalComplexObjIso C catC preC ι c F G ψ sourceCofψ decRel D catD
    preD H addH mappedCofψ).hom,
    (homotopyChangeMap_coefficients (φ := φ) (ψ := ψ) H),
    (homotopyChangeMap_coefficients (φ := φ) (ψ := ψ) H),
    cancel_epi (@mapHomologicalComplexObjIso C catC preC ι c F G φ sourceCof decRel D catD preD H
      addH mappedCof).hom]
  constructor
  · intro e
    have q := homotopyChangeMap_injective hc e
    intro i j
    exact congrArg (fun t => t.hom i j) q
  · intro hh
    apply congrArg (fun t => homotopyChangeMap t hc)
    apply Homotopy.ext
    funext i j
    exact hh i j

end HomologicalComplex.homotopyCofiber
