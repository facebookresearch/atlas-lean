/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Coefficients

/-!
# Exact component criteria for filled cofiber comparison maps

The actual cofiber map detects every target-map component and every correction.
Its first projection detects a source component when that source index is
represented by a cofiber summand. These readouts give the complete equality
criterion in arbitrary shapes. Native coefficient comparisons transport the
criterion without any faithfulness hypothesis on the coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

namespace HomologicalComplex.CofiberSquare.HomotopySquare

open CategoryTheory homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {A B A' B' : HomologicalComplex C c} {φ : A ⟶ B} {ψ : A' ⟶ B'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- The second projection of the first-inclusion readout detects the original correction. -/
lemma inlX_map_sndX (s : HomotopySquare φ ψ) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ s.map.f j ≫ sndX ψ j = s.homotopy.hom i j := by
  calc
    _ = (s.left.f i ≫ inlX ψ i j hji + s.homotopy.hom i j ≫ inrX ψ j) ≫ sndX ψ j :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ sndX ψ j) (s.inlX_map_f i j hji))
    _ = _ := by
      simp only [Preadditive.add_comp, Category.assoc, inlX_sndX, inrX_sndX,
        comp_zero, Category.comp_id, zero_add]

/-- The second projection of the second-inclusion readout detects the original target map. -/
lemma inrX_map_sndX (s : HomotopySquare φ ψ) (j : ι) :
    inrX φ j ≫ s.map.f j ≫ sndX ψ j = s.right.f j := by
  calc
    _ = (s.right.f j ≫ inrX ψ j) ≫ sndX ψ j :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ sndX ψ j) (s.inrX_map_f j))
    _ = _ := by simp only [Category.assoc, inrX_sndX, Category.comp_id]

/-- A represented source index is detected by the first projection of its actual inclusion. -/
lemma inlX_map_fstX (s : HomotopySquare φ ψ) (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ s.map.f j ≫ fstX ψ j i hji = s.left.f i := by
  calc
    _ = (s.left.f i ≫ inlX ψ i j hji + s.homotopy.hom i j ≫ inrX ψ j) ≫
        fstX ψ j i hji :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ fstX ψ j i hji) (s.inlX_map_f i j hji))
    _ = _ := by
      simp only [Preadditive.add_comp, Category.assoc, inlX_fstX, inrX_fstX,
        Category.comp_id, comp_zero, add_zero]

/-- Equal actual cofiber maps have equal original target maps in every shape. -/
lemma right_eq_of_map_eq {s t : HomotopySquare φ ψ} (h : s.map = t.map) :
    s.right = t.right := by
  apply HomologicalComplex.hom_ext
  intro j
  have hj := congrArg (fun f : homotopyCofiber φ ⟶ homotopyCofiber ψ =>
    inrX φ j ≫ f.f j ≫ sndX ψ j) h
  simpa only [inrX_map_sndX] using hj

/-- Equal actual cofiber maps have equal corrections on edges and on non-edges. -/
lemma hom_eq_of_map_eq {s t : HomotopySquare φ ψ} (h : s.map = t.map) (i j : ι) :
    s.homotopy.hom i j = t.homotopy.hom i j := by
  by_cases hji : c.Rel j i
  · have hij := congrArg (fun f : homotopyCofiber φ ⟶ homotopyCofiber ψ =>
      inlX φ i j hji ≫ f.f j ≫ sndX ψ j) h
    simpa only [inlX_map_sndX] using hij
  · rw [s.homotopy.zero i j hji, t.homotopy.zero i j hji]

/-- Equal actual cofiber maps have equal source components at every represented index. -/
lemma left_f_eq_of_map_eq {s t : HomotopySquare φ ψ} (h : s.map = t.map)
    (i j : ι) (hji : c.Rel j i) : s.left.f i = t.left.f i := by
  have hij := congrArg (fun f : homotopyCofiber φ ⟶ homotopyCofiber ψ =>
    inlX φ i j hji ≫ f.f j ≫ fstX ψ j i hji) h
  simpa only [inlX_map_fstX] using hij

/-- Target maps, corrections and represented source components give the full map-equality criterion. -/
lemma map_eq_iff_coordinates (s t : HomotopySquare φ ψ) :
    s.map = t.map ↔ s.right = t.right ∧
      (∀ i j, s.homotopy.hom i j = t.homotopy.hom i j) ∧
      (∀ i j, c.Rel j i → s.left.f i = t.left.f i) := by
  constructor
  · intro h
    exact ⟨right_eq_of_map_eq h, hom_eq_of_map_eq h, left_f_eq_of_map_eq h⟩
  · rintro ⟨hr, hh, hl⟩
    apply CofiberSquare.hom_ext φ
    · intro i j hji
      rw [inlX_map_f, inlX_map_f, hl i j hji, hh i j]
    · intro j
      rw [inrX_map_f, inrX_map_f, hr]

/-- Representation of every source index makes the actual map faithful on the entire filled square. -/
lemma eq_of_map_eq (hc : ∀ i, ∃ j, c.Rel j i)
    {s t : HomotopySquare φ ψ} (h : s.map = t.map) : s = t := by
  apply HomotopySquare.ext
  · apply HomologicalComplex.hom_ext
    intro i
    obtain ⟨j, hji⟩ := hc i
    exact left_f_eq_of_map_eq h i j hji
  · exact right_eq_of_map_eq h
  · exact hom_eq_of_map_eq h

/-- Fixed original endpoint maps leave exactly the original correction as the equality criterion. -/
lemma map_eq_iff_hom {s t : HomotopySquare φ ψ}
    (hl : s.left = t.left) (hr : s.right = t.right) :
    s.map = t.map ↔ ∀ i j, s.homotopy.hom i j = t.homotopy.hom i j := by
  constructor
  · exact hom_eq_of_map_eq
  · intro hh
    exact congrArg (fun u : HomotopySquare φ ψ => u.map) (HomotopySquare.ext hl hr hh)

attribute [local instance] CofiberSquare.mappedCofiberData

variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- Native cofiber isomorphisms transport equality of the original coefficient images exactly. -/
lemma map_coefficients_eq_iff (s t : HomotopySquare φ ψ) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map s.map = (F.mapHomologicalComplex c).map t.map ↔
      (s.mapCoefficients F).map = (t.mapCoefficients F).map := by
  constructor
  · intro h
    apply (cancel_epi (mapHomologicalComplexObjIso φ F).hom).mp
    calc
      _ = (F.mapHomologicalComplex c).map s.map ≫ (mapHomologicalComplexObjIso ψ F).hom :=
        (map_coefficients s F).symm
      _ = (F.mapHomologicalComplex c).map t.map ≫ (mapHomologicalComplexObjIso ψ F).hom :=
        congrArg (fun f => f ≫ (mapHomologicalComplexObjIso ψ F).hom) h
      _ = _ := map_coefficients t F
  · intro h
    apply (cancel_mono (mapHomologicalComplexObjIso ψ F).hom).mp
    calc
      _ = (mapHomologicalComplexObjIso φ F).hom ≫ (s.mapCoefficients F).map :=
        map_coefficients s F
      _ = (mapHomologicalComplexObjIso φ F).hom ≫ (t.mapCoefficients F).map :=
        congrArg (fun f => (mapHomologicalComplexObjIso φ F).hom ≫ f) h
      _ = _ := (map_coefficients t F).symm

/-- With fixed endpoints, coefficients identify maps precisely when they identify the corrections. -/
lemma map_coefficients_eq_iff_hom {s t : HomotopySquare φ ψ}
    (hl : s.left = t.left) (hr : s.right = t.right) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map s.map = (F.mapHomologicalComplex c).map t.map ↔
      ∀ i j, F.map (s.homotopy.hom i j) = F.map (t.homotopy.hom i j) := by
  rw [map_coefficients_eq_iff]
  have hlF : (s.mapCoefficients F).left = (t.mapCoefficients F).left := by
    simpa only [mapCoefficients_left] using congrArg (fun f : A ⟶ A' => (F.mapHomologicalComplex c).map f) hl
  have hrF : (s.mapCoefficients F).right = (t.mapCoefficients F).right := by
    simpa only [mapCoefficients_right] using congrArg (fun f : B ⟶ B' => (F.mapHomologicalComplex c).map f) hr
  simpa only [mapCoefficients_hom] using
    (map_eq_iff_hom hlF hrF)

/-- The native coefficient comparison also transports vanishing of an original map exactly. -/
lemma map_coefficients_eq_zero_iff (s : HomotopySquare φ ψ) (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex c).map s.map = 0 ↔ (s.mapCoefficients F).map = 0 := by
  constructor
  · intro h
    apply (cancel_epi (mapHomologicalComplexObjIso φ F).hom).mp
    calc
      _ = (F.mapHomologicalComplex c).map s.map ≫ (mapHomologicalComplexObjIso ψ F).hom :=
        (map_coefficients s F).symm
      _ = 0 := by rw [h, zero_comp]
      _ = _ := by simp only [comp_zero]
  · intro h
    apply (cancel_mono (mapHomologicalComplexObjIso ψ F).hom).mp
    calc
      _ = (mapHomologicalComplexObjIso φ F).hom ≫ (s.mapCoefficients F).map :=
        map_coefficients s F
      _ = 0 := by rw [h, comp_zero]
      _ = _ := by simp only [zero_comp]

end HomologicalComplex.CofiberSquare.HomotopySquare
