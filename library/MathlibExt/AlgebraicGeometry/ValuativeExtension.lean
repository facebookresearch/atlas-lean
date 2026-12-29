/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Extending morphisms to proper schemes over valuation-ring stalks

Let `P` be an integral scheme over `S` all of whose local rings are valuation rings, for instance
a regular curve over a field, and let `X` be proper over `S`. A morphism over `S` from a nonempty
open subscheme of `P` to `X` extends uniquely to a morphism `P ⟶ X` over `S`
(`AlgebraicGeometry.IsProper.existsUnique_extension_of_valuationRing_stalk`).
-/

public section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.IsProper

variable {P X S : Scheme.{u}} [IsIntegral P] (ρ : P ⟶ S) (π : X ⟶ S) [IsProper π]

-- The valuative criterion extends the value at the generic point over the local ring at `x`.
private theorem exists_lift_stalk (x : P) [ValuationRing (P.presheaf.stalk x)] (g : P.PartialMap X)
    [g.IsOver ρ π] :
    ∃ l : Spec (P.presheaf.stalk x) ⟶ X,
      Spec.map (P.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l =
        g.fromFunctionField ∧ l ≫ π = P.fromSpecStalk x ≫ ρ := by
  have hvc : ValuativeCriterion.Existence π := by
    have h : UniversallyClosed π := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let i := Spec.map (CommRingCat.ofHom (algebraMap (P.presheaf.stalk x) P.functionField))
  have he : P.presheaf.stalkSpecializes (genericPoint_specializes x) =
      CommRingCat.ofHom (algebraMap (P.presheaf.stalk x) P.functionField) := rfl
  have hi : i ≫ P.fromSpecStalk x = P.fromSpecStalk (genericPoint P) := by
    unfold i
    rw [← he, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have w : g.fromFunctionField ≫ π = i ≫ P.fromSpecStalk x ≫ ρ := by
    rw [← Category.assoc, hi]
    simp only [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem,
      Category.assoc, g.over ρ π, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  rw [he]
  obtain ⟨l, h₁, h₂⟩ := (hvc {
    R := P.presheaf.stalk x
    commRing := inferInstanceAs (CommRing (P.presheaf.stalk x))
    domain := inferInstanceAs (IsDomain (P.presheaf.stalk x))
    valuationRing := inferInstanceAs (ValuationRing (P.presheaf.stalk x))
    K := P.functionField
    field := inferInstanceAs (Field P.functionField)
    algebra := stalkFunctionFieldAlgebra P x
    isFractionRing := inferInstanceAs (IsFractionRing (P.presheaf.stalk x) P.functionField)
    i₁ := g.fromFunctionField
    i₂ := P.fromSpecStalk x ≫ ρ
    commSq := ⟨w⟩ }).exists_lift
  exact ⟨l, h₁, h₂⟩

-- The lift spreads out to a neighbourhood of `x`, where it represents the same rational map.
private theorem exists_partialMap (x : P) [ValuationRing (P.presheaf.stalk x)]
    (g : P.PartialMap X) [g.IsOver ρ π] :
    ∃ t : P.PartialMap X, x ∈ t.domain ∧ t.IsOver ρ π ∧ t.equiv g := by
  obtain ⟨l, h₁, h₂⟩ := exists_lift_stalk ρ π x g
  let t := Scheme.PartialMap.ofFromSpecStalk ρ π l h₂
  have ht : x ∈ t.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk ρ π l h₂
  refine ⟨t, ht, ⟨Scheme.PartialMap.ofFromSpecStalk_comp ρ π l h₂⟩, ?_⟩
  apply Scheme.PartialMap.toRationalMap_eq_iff.mp
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap, ← h₁]
  have he : t.fromSpecStalkOfMem ht = l :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk ρ π l h₂
  rw [← he]
  unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono t.domain.ι).mp
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- **Extension of morphisms to proper schemes.** Let `P` be an integral scheme over `S` all of
whose local rings are valuation rings, and let `X` be proper over `S`. A morphism over `S` from a
nonempty open subscheme `A` of `P` to `X` extends uniquely to a morphism `P ⟶ X` over `S`. -/
theorem existsUnique_extension_of_valuationRing_stalk
    (hP : ∀ x : P, ValuationRing (P.presheaf.stalk x)) {A : Scheme.{u}} [Nonempty A] (j : A ⟶ P)
    [IsOpenImmersion j] (a : A ⟶ X) (ha : a ≫ π = j ≫ ρ) :
    ∃! f : P ⟶ X, f ≫ π = ρ ∧ j ≫ f = a := by
  have hj : Dense (Set.range j) := j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)
  let g : P.PartialMap X := ⟨j.opensRange, hj, j.isoOpensRange.inv ≫ a⟩
  have hg : g.IsOver ρ π := by
    constructor
    change (j.isoOpensRange.inv ≫ a) ≫ π = j.opensRange.ι ≫ ρ
    rw [Category.assoc, ha, ← Category.assoc, j.isoOpensRange_inv_comp]
  choose t hx ho ht using fun x : P ↦ (have := hP x; exists_partialMap ρ π x g)
  let 𝒰 := P.openCoverOfIsOpenCover (fun x ↦ (t x).domain)
    (.mk (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩))
  let f : P ⟶ X := 𝒰.glueMorphisms (fun x ↦ (t x).hom) fun x y ↦ by
    have := ho x
    have := ho y
    refine (cancel_epi (isPullback_opens_inf (t x).domain (t y).domain).isoPullback.hom).mp ?_
    change _ ≫ pullback.fst (t x).domain.ι (t y).domain.ι ≫ _ =
      _ ≫ pullback.snd (t x).domain.ι (t y).domain.ι ≫ _
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact (Scheme.PartialMap.equiv_iff_of_isSeparated ρ π).mp ((ht x).trans (ht y).symm)
  have hf (x : P) : (t x).domain.ι ≫ f = (t x).hom := 𝒰.ι_glueMorphisms _ _ x
  have hfπ : f ≫ π = ρ := Scheme.hom_ext_of_forall _ _ fun x ↦
    ⟨_, hx x, by rw [← Category.assoc, hf, (t x).over ρ π]⟩
  have hfj : j ≫ f = a := by
    have h := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated ρ π hfπ).mp
      ((ht (genericPoint P)).symm.trans
        ((Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated ρ π hfπ).mpr (hf _).symm))
    change j.isoOpensRange.inv ≫ a = j.opensRange.ι ≫ f at h
    rw [Iso.inv_comp_eq, ← Category.assoc, j.isoOpensRange_hom_ι] at h
    exact h.symm
  refine ⟨f, ⟨hfπ, hfj⟩, fun f' ⟨h₁, h₂⟩ ↦ ?_⟩
  have : IsDominant j := ⟨hj⟩
  exact ext_of_isDominant_of_isSeparated π (h₁.trans hfπ.symm) j (h₂.trans hfj.symm)

end AlgebraicGeometry.IsProper
