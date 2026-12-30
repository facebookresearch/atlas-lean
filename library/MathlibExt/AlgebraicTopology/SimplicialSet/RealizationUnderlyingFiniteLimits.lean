/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Sort
import MathlibExt.Topology.Convenient.StdSimplexProductCellGluing

/-!
# Finite limits of the underlying geometric realization

The points of the topological standard simplices form a flat cosimplicial
type: their category of elements is cofiltered.  Two points have a common
refinement because the shuffle cells cover the product of two standard
simplices, and two parallel monotone maps that send a point to the same image
are equalized by restricting to its positive support.  The density presentation
then identifies underlying geometric realization with a filtered colimit of
evaluation functors, hence it preserves finite limits.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Convexity
open CategoryTheory.Functor
open scoped BigOperators Simplicial

namespace SimplexCategory

private noncomputable def cutHom {m : ℕ} (t j : Fin (m + 1)) : ℝ →+ ℝ :=
  if j ≤ t then AddMonoidHom.id ℝ else 0

private noncomputable def massBelow {m : ℕ}
    (x : StdSimplex ℝ (Fin (m + 1))) (t : Fin (m + 1)) : ℝ :=
  x.weights.sum fun j a ↦ cutHom t j a

private lemma massBelow_map {n m : ℕ} (x : StdSimplex ℝ (Fin (n + 1)))
    (α : Fin (n + 1) →o Fin (m + 1)) (t : Fin (m + 1)) :
    massBelow (x.map α) t =
      x.weights.sum (fun i a ↦ cutHom t (α i) a) := by
  rw [massBelow, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index_addMonoidHom]

private lemma massBelow_map_lt_of_apply_lt {n m : ℕ}
    (x : StdSimplex ℝ (Fin (n + 1)))
    (α β : Fin (n + 1) →o Fin (m + 1)) {i : Fin (n + 1)}
    (hi : x.weights i ≠ 0) (hiαβ : α i < β i) :
    massBelow (x.map β) (α i) < massBelow (x.map α) (α i) := by
  rw [massBelow_map, massBelow_map, Finsupp.sum, Finsupp.sum]
  apply Finset.sum_lt_sum
  · intro k hk
    by_cases hβ : β k ≤ α i
    · have hki : k < i := by
        by_contra h
        have hik : i ≤ k := le_of_not_gt h
        exact (not_lt_of_ge ((β.monotone hik).trans hβ)) hiαβ
      have hα : α k ≤ α i := α.monotone hki.le
      simp [cutHom, hβ, hα]
    · by_cases hα : α k ≤ α i
      · simp [cutHom, hβ, hα]
      · simp [cutHom, hβ, hα]
  · refine ⟨i, ?_, ?_⟩
    · simpa [Finsupp.mem_support_iff] using hi
    · have hpos : 0 < x.weights i :=
        lt_of_le_of_ne (x.weights_nonneg i) (Ne.symm hi)
      have hβ : ¬ β i ≤ α i := not_le_of_gt hiαβ
      simpa [cutHom, hβ] using hpos

private lemma eq_on_support_of_map_eq {n m : ℕ}
    (x : StdSimplex ℝ (Fin (n + 1)))
    (α β : Fin (n + 1) →o Fin (m + 1))
    (h : x.map α = x.map β) {i : Fin (n + 1)}
    (hi : x.weights i ≠ 0) : α i = β i := by
  apply le_antisymm
  · by_contra hnot
    have hs := massBelow_map_lt_of_apply_lt x β α hi (lt_of_not_ge hnot)
    rw [h] at hs
    exact (lt_irrefl _ hs).elim
  · by_contra hnot
    have hs := massBelow_map_lt_of_apply_lt x α β hi (lt_of_not_ge hnot)
    rw [h] at hs
    exact (lt_irrefl _ hs).elim

private theorem exists_monotoneCouplingDim {n m : ℕ}
    (x : StdSimplex ℝ (Fin (n + 1))) (y : StdSimplex ℝ (Fin (m + 1))) :
    ∃ (d : ℕ) (z : StdSimplex ℝ (Fin (d + 1)))
      (left : Fin (d + 1) →o Fin (n + 1))
      (right : Fin (d + 1) →o Fin (m + 1)),
      z.map left = x ∧ z.map right = y := by
  obtain ⟨S, z, hz⟩ := exists_shuffleCell_mem_range x y
  exact ⟨n + m, z, ⟨S.projA, S.monoA⟩, ⟨S.projB, S.monoB⟩, Prod.mk.inj hz⟩

private theorem exists_supportEqualizer {n m : ℕ}
    (x : StdSimplex ℝ (Fin (n + 1)))
    (α β : Fin (n + 1) →o Fin (m + 1)) (h : x.map α = x.map β) :
    ∃ (k : ℕ) (_ : 0 < k) (z : StdSimplex ℝ (Fin k))
      (γ : Fin k →o Fin (n + 1)), z.map γ = x ∧ α.comp γ = β.comp γ := by
  classical
  let s := x.weights.support
  have hs : s.Nonempty := x.support_weights_nonempty
  let γ : Fin s.card →o Fin (n + 1) := (s.orderEmbOfFin rfl).toOrderHom
  have hx : x ∈ Set.range (StdSimplex.map γ) :=
    (StdSimplex.mem_range_map_iff γ x).2 (by
      intro i hi
      apply Finsupp.notMem_support_iff.mp
      intro his
      apply hi
      change i ∈ Set.range ⇑(s.orderEmbOfFin rfl)
      rw [s.range_orderEmbOfFin rfl]
      exact his)
  obtain ⟨z, hz⟩ := hx
  refine ⟨s.card, Finset.card_pos.mpr hs, z, γ, hz, ?_⟩
  ext i
  have hi : γ i ∈ x.weights.support := by
    change s.orderEmbOfFin rfl i ∈ x.weights.support
    exact s.orderEmbOfFin_mem rfl i
  exact congrArg Fin.val
    (eq_on_support_of_map_eq x α β h (Finsupp.mem_support_iff.mp hi))

private theorem exists_supportEqualizerDim {n m : ℕ}
    (x : StdSimplex ℝ (Fin (n + 1)))
    (α β : Fin (n + 1) →o Fin (m + 1)) (h : x.map α = x.map β) :
    ∃ (d : ℕ) (z : StdSimplex ℝ (Fin (d + 1)))
      (γ : Fin (d + 1) →o Fin (n + 1)),
      z.map γ = x ∧ α.comp γ = β.comp γ := by
  obtain ⟨k, hk, z, γ, hz, hγ⟩ := exists_supportEqualizer x α β h
  have hdk : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.ne')
  let e : Fin (k - 1 + 1) ≃o Fin k := Fin.castOrderIso hdk
  let eh : Fin (k - 1 + 1) →o Fin k := e.toOrderEmbedding.toOrderHom
  let z' : StdSimplex ℝ (Fin (k - 1 + 1)) := z.map e.symm
  let γ' : Fin (k - 1 + 1) →o Fin (n + 1) := γ.comp eh
  refine ⟨k - 1, z', γ', ?_, ?_⟩
  · simpa [z', γ', eh, e, StdSimplex.map_map] using hz
  · ext i
    exact congrArg Fin.val (DFunLike.congr_fun hγ (e i))

private noncomputable abbrev simplexPoints : SimplexCategory ⥤ Type u :=
  SimplexCategory.toTop.{u} ⋙ forget TopCat.{u}

noncomputable instance isCofiltered_elements_toTop_forget :
    IsCofiltered
      (SimplexCategory.toTop.{u} ⋙ forget TopCat.{u}).Elements where
  nonempty := ⟨simplexPoints.{u}.elementsMk ⦋0⦌
    (ULift.up (StdSimplex.single (R := ℝ) (0 : Fin 1)))⟩
  cone_objs p q := by
    obtain ⟨n⟩ := p.obj
    obtain ⟨m⟩ := q.obj
    obtain ⟨d, z, left, right, hleft, hright⟩ :=
      exists_monotoneCouplingDim p.val.down q.val.down
    let r : simplexPoints.{u}.Elements :=
      simplexPoints.{u}.elementsMk ⦋d⦌ (ULift.up z)
    let f : r ⟶ p := Functor.Elements.homMk (SimplexCategory.Hom.mk left) (by
      change ULift.up (z.map left) = p.val
      rw [hleft]
      exact ULift.up_down p.val)
    let g : r ⟶ q := Functor.Elements.homMk (SimplexCategory.Hom.mk right) (by
      change ULift.up (z.map right) = q.val
      rw [hright]
      exact ULift.up_down q.val)
    exact ⟨r, f, g, trivial⟩
  cone_maps {p q} f g := by
    obtain ⟨n⟩ := p.obj
    obtain ⟨m⟩ := q.obj
    have hmap : p.val.down.map f.hom.toOrderHom =
        p.val.down.map g.hom.toOrderHom := by
      have h := congrArg ULift.down (f.map_val.trans g.map_val.symm)
      change StdSimplex.map f.hom.toOrderHom p.val.down =
        StdSimplex.map g.hom.toOrderHom p.val.down at h
      exact h
    obtain ⟨d, z, γ, hz, hγ⟩ :=
      exists_supportEqualizerDim p.val.down f.hom.toOrderHom g.hom.toOrderHom hmap
    let r : simplexPoints.{u}.Elements :=
      simplexPoints.{u}.elementsMk ⦋d⦌ (ULift.up z)
    let h : r ⟶ p := Functor.Elements.homMk (SimplexCategory.Hom.mk γ) (by
      change ULift.up (z.map γ) = p.val
      rw [hz]
      exact ULift.up_down p.val)
    refine ⟨r, h, ?_⟩
    apply Functor.Elements.hom_ext
    apply SimplexCategory.Hom.ext'
    exact hγ

end SimplexCategory

namespace SSet

private noncomputable abbrev standardSimplexPoints : SimplexCategory ⥤ Type u :=
  SimplexCategory.toTop.{u} ⋙ forget TopCat.{u}

private noncomputable abbrev realizationExplicitLan : SSet.{u} ⥤ Type u :=
  (Functor.whiskeringLeft standardSimplexPoints.{u}.Elementsᵒᵖ
      SimplexCategoryᵒᵖ (Type u)).obj
      (Functor.Elements.π standardSimplexPoints.{u}).op ⋙ colim

private noncomputable def realizationExplicitLanExtensionIso :
    standardSimplexPoints.{u} ≅ stdSimplex.{u} ⋙ realizationExplicitLan.{u} :=
  (Functor.Elements.shrinkYonedaCompWhiskeringLeftObjπCompColimIso
    standardSimplexPoints.{u}).symm ≪≫
      (Functor.isoWhiskerRight
        (uliftYonedaIsoShrinkYoneda (C := SimplexCategory))
        realizationExplicitLan.{u}).symm

private noncomputable instance :
    realizationExplicitLan.{u}.IsLeftKanExtension
      realizationExplicitLanExtensionIso.{u}.hom :=
  Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits realizationExplicitLanExtensionIso.{u}.symm

private noncomputable def toTopForgetExtension :
    standardSimplexPoints.{u} ⟶
      stdSimplex.{u} ⋙ (toTop.{u} ⋙ forget TopCat.{u}) :=
  whiskerRight toTopSimplex.inv (forget TopCat.{u}) ≫
    (Functor.associator _ _ _).hom

private noncomputable instance :
    (toTop.{u} ⋙ forget TopCat.{u}).IsLeftKanExtension
      toTopForgetExtension.{u} := by
  unfold toTopForgetExtension
  infer_instance

private noncomputable def underlyingRealizationComparison :
    (toTop.{u} ⋙ forget TopCat.{u}) ≅ realizationExplicitLan.{u} :=
  leftKanExtensionUnique _ toTopForgetExtension.{u} _
    realizationExplicitLanExtensionIso.{u}.hom

/-- Geometric realization, after forgetting the topology, preserves finite
limits. -/
noncomputable instance preservesFiniteLimits_toTop_forget :
    PreservesFiniteLimits (toTop.{u} ⋙ forget TopCat.{u}) :=
  preservesFiniteLimits_of_natIso underlyingRealizationComparison.{u}.symm

end SSet
