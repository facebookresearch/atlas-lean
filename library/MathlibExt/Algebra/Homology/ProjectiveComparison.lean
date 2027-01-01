/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Comparing K-projective replacements before applying an additive functor

Two K-projective complexes over the same complex, with quasi-isomorphisms as
structure maps, are isomorphic over it in the homotopy category. Thus
after applying an additive functor and postcomposing both maps with
another cochain map, one composite is a quasi-isomorphism if the other is.
-/

@[expose] public noncomputable section

namespace CochainComplex.IsKProjective

open CategoryTheory DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {P K T : CochainComplex C ℤ} [P.IsKProjective] [K.IsKProjective]
  (a : P ⟶ T) (b : K ⟶ T) [QuasiIso a] [QuasiIso b]

/-- Quasi-isomorphisms from two K-projective complexes to the same
complex in an abelian category are related by an isomorphism over
the target in the homotopy category, by `Qh_map_bijective`. -/
theorem exists_iso_over :
    ∃ e : (HomotopyCategory.quotient _ _).obj P ≅ (HomotopyCategory.quotient _ _).obj K,
      e.hom ≫ (HomotopyCategory.quotient _ _).map b =
        (HomotopyCategory.quotient _ _).map a := by
  let L := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have ha : IsIso (Qh.map (L.map a)) :=
    (isIso_Qh_map_iff _).mpr ((HomotopyCategory.quotient_map_mem_quasiIso_iff a).mpr
      (show QuasiIso a by infer_instance))
  have hb : IsIso (Qh.map (L.map b)) :=
    (isIso_Qh_map_iff _).mpr ((HomotopyCategory.quotient_map_mem_quasiIso_iff b).mpr
      (show QuasiIso b by infer_instance))
  let e := asIso (Qh.map (L.map a)) ≪≫ (asIso (Qh.map (L.map b))).symm
  obtain ⟨f, hf⟩ := (Qh_map_bijective P (L.obj K)).surjective e.hom
  obtain ⟨g, hg⟩ := (Qh_map_bijective K (L.obj P)).surjective e.inv
  have u : f ≫ g = 𝟙 _ := (Qh_map_bijective P _).injective (by
    rw [CategoryTheory.Functor.map_comp, hf, hg, e.hom_inv_id, CategoryTheory.Functor.map_id])
  have v : g ≫ f = 𝟙 _ := (Qh_map_bijective K _).injective (by
    rw [CategoryTheory.Functor.map_comp, hg, hf, e.inv_hom_id, CategoryTheory.Functor.map_id])
  refine ⟨⟨f, g, u, v⟩, (Qh_map_bijective P _).injective ?_⟩
  change Qh.map (f ≫ L.map b) = Qh.map (L.map a)
  rw [CategoryTheory.Functor.map_comp, hf]
  simp [e]

/-- Given quasi-isomorphisms `a` and `b` from K-projective complexes
to `T` in an abelian category and any additive functor `H` to another
abelian category, a map out of `H T` giving a quasi-isomorphism after
precomposition with `H b` also does so after precomposition with `H a`. -/
theorem quasiIso_map_comp (H : C ⥤ D) [H.Additive] {Z : CochainComplex D ℤ}
    (q : (H.mapHomologicalComplex _).obj T ⟶ Z)
    (h : QuasiIso ((H.mapHomologicalComplex _).map b ≫ q)) :
    QuasiIso ((H.mapHomologicalComplex _).map a ≫ q) := by
  obtain ⟨e, he⟩ := exists_iso_over a b
  let L := HomotopyCategory.quotient D (ComplexShape.up ℤ)
  let V := H.mapHomotopyCategory (ComplexShape.up ℤ)
  have hw (P : CochainComplex C ℤ) (a : P ⟶ T) :
      QuasiIso ((H.mapHomologicalComplex _).map a ≫ q) ↔
      IsIso (Qh.map (V.map ((HomotopyCategory.quotient _ _).map a) ≫ L.map q)) := by
    rw [isIso_Qh_map_iff]
    change _ ↔ HomotopyCategory.quasiIso _ _ (L.map ((H.mapHomologicalComplex _).map a) ≫ L.map q)
    rw [← L.map_comp, HomotopyCategory.quotient_map_mem_quasiIso_iff]
    rfl
  rw [hw] at h ⊢
  rw [← he, V.map_comp, Category.assoc, CategoryTheory.Functor.map_comp]
  infer_instance

end CochainComplex.IsKProjective
