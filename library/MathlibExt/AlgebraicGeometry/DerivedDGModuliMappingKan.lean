/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedDGModuli
import MathlibExt.CategoryTheory.DGFrameMappingKan
import MathlibExt.CategoryTheory.Enriched.OfObjectFunction

/-!
# Mapping spaces from a DG frame are Kan complexes

Let `T` be a small DG category over a commutative ring `k`, `R` a DG frame on `T`, and `D` a DG
category over `k` with objects in the next universe. `dg_cosimplicial_mapping_kan` states that the
simplicial set whose `n`-simplices are the DG functors from the `n`-th term of `R` to `D` is a Kan
complex.

References: Toën--Vaquié, arXiv:math/0503269v5, §3.1, pp. 36--37 (not read; unverified);
Hovey, Model Categories, §5 (not read; unverified).
-/

public section

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGFibrations
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open scoped Simplicial

universe u v w w₁

namespace MathlibExt.AlgebraicGeometry.DerivedDGModuli

section FullSubcategory

variable {k : Type u} [CommRing k] {I : Type v} {D : Type w} [DGCategory k D]

/- The index type of a family of objects, with the full DG subcategory on that family. -/
private def FullOn (_o : I → D) : Type v := I

private noncomputable instance instDGCategoryFullOn (o : I → D) : DGCategory k (FullOn o) :=
  EnrichedCategory.ofObjectFunction o

/- The inclusion of the full DG subcategory on a family of objects. -/
private noncomputable def fullOnInclusion (k : Type u) [CommRing k] [DGCategory k D] (o : I → D) :
    EnrichedFunctor (Cochains k) (FullOn o) D where
  obj := o
  map _ _ := 𝟙 _

variable {A : Type w₁} [DGCategory k A]

private lemma exists_comp_fullOnInclusion_eq (o : I → D) (K : EnrichedFunctor (Cochains k) A D)
    (hK : ∀ a, K.obj a ∈ Set.range o) :
    ∃ K₀ : EnrichedFunctor (Cochains k) A (FullOn o),
      K₀.comp (Cochains k) (fullOnInclusion k o) = K := by
  choose a₀ ha₀ using hK
  obtain ⟨K₀, K₁, hid, hcomp⟩ := K
  obtain rfl : (fun a ↦ o (a₀ a)) = K₀ := funext ha₀
  exact ⟨⟨a₀, K₁, hid, hcomp⟩, dgFunctor_ext (fun _ ↦ rfl) (fun _ _ _ a ↦ heq_of_eq (by
    rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply]
    rfl))⟩

private lemma comp_fullOnInclusion_injective {o : I → D} (ho : Function.Injective o)
    {K K' : EnrichedFunctor (Cochains k) A (FullOn o)}
    (h : K.comp (Cochains k) (fullOnInclusion k o) = K'.comp (Cochains k) (fullOnInclusion k o)) :
    K = K' := by
  obtain ⟨K₀, K₁, _, _⟩ := K
  obtain ⟨K₀', K₁', _, _⟩ := K'
  obtain rfl : K₀ = K₀' := funext fun a ↦
    ho (congrArg (fun L : EnrichedFunctor (Cochains k) A D ↦ L.obj a) h)
  refine dgFunctor_ext (fun _ ↦ rfl) (fun _ _ _ a ↦ heq_of_eq ?_)
  have := eq_of_heq (dgMap_heq_of_eq h a)
  rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply] at this ⊢
  exact this

end FullSubcategory

end MathlibExt.AlgebraicGeometry.DerivedDGModuli

open SSet in
/-- The native source frame computes a Kan mapping space into a fibrant enhanced DG category. -/
theorem dg_cosimplicial_mapping_kan (k : Type u) [CommRing k]
    (T : DGCat k) (R : DGFrame k T) (D : LargeDGCategory k) :
  SSet.KanComplex (dgMapping R D) := by
  rw [KanComplex.iff]
  intro n i f hf
  let φ (j : Fin (n + 2)) (hj : j ≠ i) :
      EnrichedFunctor (Cochains k) (R.diagram.obj ⦋n⦌) D := yonedaEquiv (f j hj)
  -- The horn takes values in the full DG subcategory on a small set of objects.
  let S : Set D := ⋃ j : { j : Fin (n + 2) // j ≠ i }, Set.range (φ j.1 j.2).obj
  have : Small.{u} S := small_iUnion _
  let o : Shrink.{u} S → D := fun z ↦ ((equivShrink S).symm z).1
  have ho : Function.Injective o := Subtype.val_injective.comp (equivShrink S).symm.injective
  have hφ (j : Fin (n + 2)) (hj : j ≠ i) (a : R.diagram.obj ⦋n⦌) :
      (φ j hj).obj a ∈ Set.range o :=
    ⟨equivShrink S ⟨_, Set.mem_iUnion.2 ⟨⟨j, hj⟩, a, rfl⟩⟩, by simp [o]⟩
  choose φ₀ hφ₀ using fun j hj ↦ exists_comp_fullOnInclusion_eq o (φ j hj) (hφ j hj)
  let E : DGCat k := DGCat.of k (FullOn o)
  have := kanComplex_cosimplicialHom_diagram_obj R E
  let x₀ (j : Fin (n + 2)) (hj : j ≠ i) : ((cosimplicialHom R.diagram).obj E) _⦋n⦌ := φ₀ j hj
  have hf₀ : horn.IsCompatible (fun j hj ↦ yonedaEquiv.symm (x₀ j hj)) := by
    obtain _ | n := n
    · simp
    · rw [horn.isCompatible_iff]
      intro j l hj hl hjl
      have h := congrArg yonedaEquiv ((horn.isCompatible_iff f).1 hf j l hj hl hjl)
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      refine congrArg yonedaEquiv.symm (comp_fullOnInclusion_injective ho ?_)
      change ((R.diagram.map _).comp (Cochains k) (φ₀ j hj)).comp (Cochains k) _ =
        ((R.diagram.map _).comp (Cochains k) (φ₀ l hl)).comp (Cochains k) _
      rw [EnrichedFunctor.comp_assoc, EnrichedFunctor.comp_assoc, hφ₀, hφ₀]
      exact h
  obtain ⟨y, hy⟩ := hf₀.exists_lift_of_kanComplex
  let y₀ : EnrichedFunctor (Cochains k) (R.diagram.obj ⦋n + 1⦌) (FullOn o) := yonedaEquiv y
  let z : (dgMapping R D) _⦋n + 1⦌ := y₀.comp (Cochains k) (fullOnInclusion k o)
  refine ⟨yonedaEquiv.symm z, fun j hj ↦ ?_⟩
  have h := congrArg yonedaEquiv (hy j hj)
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_eq]
  change (R.diagram.map _).comp (Cochains k) (y₀.comp (Cochains k) (fullOnInclusion k o)) = φ j hj
  rw [← EnrichedFunctor.comp_assoc, ← hφ₀]
  exact congrArg (fun K : EnrichedFunctor (Cochains k) (R.diagram.obj ⦋n⦌) (FullOn o) ↦
    K.comp (Cochains k) (fullOnInclusion k o)) h
