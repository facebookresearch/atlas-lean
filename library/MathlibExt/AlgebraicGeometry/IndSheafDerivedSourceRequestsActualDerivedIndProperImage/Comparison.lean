/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CokernelSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Comparing monic quasi-isomorphisms into a class of complexes

Suppose every cochain complex in an abelian category admits a monic quasi-isomorphism
to a complex satisfying `P`. Let `F` be an additive functor on these cochain complexes
with preadditive target. Assume it kills nullhomotopic maps and inverts quasi-isomorphisms
between complexes satisfying `P`. For a monic quasi-isomorphism `i : X ⟶ Y` and maps
`f, g : Y ⟶ Z` with `P Z` and `i ≫ f = i ≫ g`, a mapping cone and a further replacement
give `F.map f = F.map g`.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomotopyCategory CochainComplex

set_option backward.isDefEq.respectTransparency false

variable {C E : Type*} [Category* C] [Abelian C] [Category* E] [Preadditive E]
  (P : CochainComplex C ℤ → Prop)
  (rep : ∀ X : CochainComplex C ℤ, ∃ I, P I ∧ ∃ i : X ⟶ I, Mono i ∧ QuasiIso i)
  (F : CochainComplex C ℤ ⥤ E) [F.Additive]
  (invF : ∀ {X Y}, P X → P Y → ∀ f : X ⟶ Y, QuasiIso f → IsIso (F.map f))
  (nullF : ∀ {X Y} (f : X ⟶ Y), Homotopy f 0 → F.map f = 0)
  {X Y Z : CochainComplex C ℤ}

include rep in
private lemma common (i : X ⟶ Y) [Mono i] [QuasiIso i] (f : X ⟶ Z) :
    ∃ (J : CochainComplex C ℤ) (a : Y ⟶ J) (b : Z ⟶ J),
      P J ∧ Mono b ∧ QuasiIso b ∧ i ≫ a = f ≫ b := by
  let sq := IsPushout.of_hasPushout i f
  have := isIso_cokernel_map_of_isPushout sq
  let e : cokernel i ≅ cokernel (pushout.inr i f) := asIso (cokernel.map _ _ _ _ sq.w)
  have : QuasiIso (pushout.inr i f) := by
    rw [HomologicalComplex.quasiIso_iff_acyclic_cokernel]
    exact fun n => ((HomologicalComplex.quasiIso_iff_acyclic_cokernel i).mp
      inferInstance n).of_iso e
  obtain ⟨J, hJ, j, hj, hj'⟩ := rep (pushout i f)
  exact ⟨J, pushout.inl i f ≫ j, pushout.inr i f ≫ j, hJ, inferInstance, inferInstance,
    by rw [← Category.assoc, sq.w, Category.assoc]⟩

include rep invF nullF in
private lemma agree (i : X ⟶ Y) [Mono i] [QuasiIso i] (hZ : P Z)
    (f g : Y ⟶ Z) (he : i ≫ f = i ≫ g) : F.map f = F.map g := by
  have hd : i ≫ (f - g) = 0 := by rw [Preadditive.comp_sub, he, sub_self]
  let d := cokernel.desc i _ hd
  let u := mappingCone.inr d
  have hu : QuasiIso u := by
    change HomologicalComplex.quasiIso C (.up ℤ) u
    rw [← quotient_map_mem_quasiIso_iff, quasiIso_eq_trW_subcategoryAcyclic]
    exact ((subcategoryAcyclic C).trW_iff_of_distinguished' _
      (mappingCone_triangleh_distinguished d)).mpr
        ((quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr
          ((HomologicalComplex.quasiIso_iff_acyclic_cokernel i).mp inferInstance))
  have hz : F.map (d ≫ u) = 0 := by
    apply nullF
    apply homotopyOfEq
    rw [Functor.map_comp, Functor.map_zero]
    exact comp_distTriang_mor_zero₁₂ _ (mappingCone_triangleh_distinguished d)
  obtain ⟨J, hJ, j, hj, hj'⟩ := rep (mappingCone d)
  have := invF hZ hJ (u ≫ j) inferInstance
  apply sub_eq_zero.mp
  apply (cancel_mono (F.map (u ≫ j))).mp
  rw [zero_comp, ← F.map_sub, ← F.map_comp, ← cokernel.π_desc i _ hd, Category.assoc,
    ← Category.assoc d, F.map_comp, F.map_comp, hz, zero_comp, comp_zero]

include rep invF nullF in
private lemma compare (i : X ⟶ Y) [Mono i] [QuasiIso i] (hZ : P Z) (f : X ⟶ Z) :
    ∃ r : F.obj Y ⟶ F.obj Z, ∀ (J : CochainComplex C ℤ) (a : Y ⟶ J) (b : Z ⟶ J),
      P J → Mono b → QuasiIso b → i ≫ a = f ≫ b → r ≫ F.map b = F.map a := by
  obtain ⟨J, a, b, hJ, hb, qb, h⟩ := common P rep i f
  have := invF hZ hJ b qb
  refine ⟨F.map a ≫ inv (F.map b), ?_⟩
  intro J' a' b' hJ' hb' qb' h'
  obtain ⟨K, c, c', hK, hc', qc', he⟩ := common P rep b b'
  have := invF hJ' hK c' qc'
  have eq : i ≫ a ≫ c = i ≫ a' ≫ c' := by
    rw [← Category.assoc, h, ← Category.assoc i, h', Category.assoc, Category.assoc, he]
  apply (cancel_mono (F.map c')).mp
  rw [Category.assoc, ← F.map_comp b', ← he, F.map_comp, Category.assoc,
    IsIso.inv_hom_id_assoc, ← F.map_comp, ← F.map_comp]
  exact agree P rep F invF nullF i hK _ _ eq

include rep invF nullF in
/-- Suppose that in an abelian category every cochain complex admits a monic
quasi-isomorphism into a complex satisfying `P`. Let `F` be an additive functor on
these unbounded complexes with preadditive target. If it kills nullhomotopic maps
and inverts quasi-isomorphisms between complexes satisfying `P`, it admits a universal
natural transformation to a functor inverting all quasi-isomorphisms. -/
public theorem exists_comparison :
    ∃ (R : CochainComplex C ℤ ⥤ E) (η : F ⟶ R),
      (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy R ∧
      ∀ G : CochainComplex C ℤ ⥤ E, (HomologicalComplex.quasiIso C (.up ℤ)).IsInvertedBy G →
        ∀ α : F ⟶ G, ∃! u : R ⟶ G, η ≫ u = α := by
  have replacements := rep
  choose I hI i hi qi using replacements
  have aux (X Y : CochainComplex C ℤ) (f : X ⟶ Y) :=
    compare P rep F invF nullF (i X) (hI Y) (f ≫ i Y)
  choose r hr using aux
  let R : CochainComplex C ℤ ⥤ E :=
    { obj := fun X => F.obj (I X)
      map := fun {X Y} f => r X Y f
      map_id := by
        intro X
        simpa using hr X X (𝟙 X) (I X) (𝟙 _) (𝟙 _) (hI X) inferInstance inferInstance
          (by simp)
      map_comp := by
        intro X Y Z f g
        obtain ⟨J, a, b, hJ, hb, qb, h⟩ := common P rep (i X) (f ≫ i Y)
        obtain ⟨K, c, d, hK, hd, qd, k⟩ := common P rep (i Y) (g ≫ i Z)
        obtain ⟨L, s, t, hL, ht, qt, l⟩ := common P rep b c
        have := invF (hI Z) hL (d ≫ t) inferInstance
        have m : i X ≫ a ≫ s = ((f ≫ g) ≫ i Z) ≫ d ≫ t := by
          rw [← Category.assoc, h, Category.assoc, l, ← Category.assoc _ c,
            Category.assoc f, k]
          simp
        apply (cancel_mono (F.map (d ≫ t))).mp
        rw [hr _ _ _ _ _ _ hL inferInstance inferInstance m, Category.assoc, F.map_comp d,
          ← Category.assoc (r Y Z g), hr _ _ _ _ _ _ hK hd qd k, ← F.map_comp c, ← l,
          F.map_comp b, ← Category.assoc, hr _ _ _ _ _ _ hJ hb qb h, F.map_comp] }
  let η : F ⟶ R :=
    { app := fun X => F.map (i X)
      naturality := by
        intro X Y f
        obtain ⟨J, a, b, hJ, hb, qb, h⟩ := common P rep (i X) (f ≫ i Y)
        have := invF (hI Y) hJ b qb
        change F.map f ≫ F.map (i Y) = F.map (i X) ≫ r X Y f
        apply (cancel_mono (F.map b)).mp
        rw [Category.assoc (F.map (i X)), hr _ _ _ _ _ _ hJ hb qb h,
          ← F.map_comp, ← F.map_comp, ← F.map_comp, h] }
  refine ⟨R, η, ?_, ?_⟩
  · intro X Y f hf
    obtain ⟨J, a, b, hJ, hb, qb, h⟩ := common P rep (i X) (f ≫ i Y)
    have : QuasiIso f := hf
    have : QuasiIso (i X ≫ a) := by rw [h]; infer_instance
    have := invF (hI X) hJ a (quasiIso_of_comp_left (i X) a)
    have := invF (hI Y) hJ b qb
    have : IsIso (R.map f ≫ F.map b) := by
      change IsIso (r X Y f ≫ F.map b)
      rw [hr _ _ _ _ _ _ hJ hb qb h]
      infer_instance
    exact IsIso.of_isIso_comp_right (R.map f) (F.map b)
  · intro G hG α
    have gi (X) : IsIso (G.map (i X)) := hG _ (qi X)
    let u : R ⟶ G :=
      { app := fun X => α.app (I X) ≫ inv (G.map (i X))
        naturality := by
          intro X Y f
          obtain ⟨J, a, b, hJ, hb, qb, h⟩ := common P rep (i X) (f ≫ i Y)
          have : IsIso (G.map b) := hG _ qb
          change r X Y f ≫ α.app (I Y) ≫ inv (G.map (i Y)) =
            (α.app (I X) ≫ inv (G.map (i X))) ≫ G.map f
          apply (cancel_mono (G.map (i Y) ≫ G.map b)).mp
          simp only [Category.assoc, IsIso.inv_hom_id_assoc]
          rw [← α.naturality b, ← Category.assoc, hr _ _ _ _ _ _ hJ hb qb h,
            α.naturality, ← Category.assoc (G.map f), ← G.map_comp f, ← G.map_comp, ← h, G.map_comp,
            IsIso.inv_hom_id_assoc] }
    refine ⟨u, ?_, ?_⟩
    · ext X
      change F.map (i X) ≫ α.app (I X) ≫ inv (G.map (i X)) = α.app X
      rw [← Category.assoc, α.naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · intro v hv
      ext X
      have h : R.map (i X) = η.app (I X) := by
        simpa using hr X (I X) (i X) (I (I X)) (i (I X)) (𝟙 _) (hI (I X)) inferInstance
          inferInstance (by simp)
      apply (cancel_mono (G.map (i X))).mp
      rw [← v.naturality, h]
      change (η ≫ v).app (I X) = (α.app (I X) ≫ inv (G.map (i X))) ≫ G.map (i X)
      rw [hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
