/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ToricCoxUniformization
import Mathlib.LinearAlgebra.StdBasis

/-! # Cox coordinates for the projective-line fan

The rays have primitive generators `1` and `-1`. The Cox open is the punctured plane,
the kernel acts diagonally, and on the positive chart the coordinate is `z₀ / z₁`.
-/

noncomputable section
open MathlibExt.AlgebraicGeometry.FiniteToricCoordinates
open MathlibExt.AlgebraicGeometry.CoxGradedSheaves
open MathlibExt.AlgebraicGeometry.CoxNormalizedSheafification
open MathlibExt.AlgebraicGeometry.ToricCoxCoordinates
namespace MathlibExtTest.ToricCoxUniformization

@[instance_reducible]
private def coneDecidableEq : DecidableEq (Cone 1) := Classical.decEq _

attribute [local instance] coneDecidableEq

private def gen (i : Fin 2) : Lattice 1 := if i = 0 then 1 else -1
private def ray (i : Fin 2) : Cone 1 := PointedCone.hull ℝ {latticeCast 1 (gen i)}
private lemma gen_mem (i : Fin 2) : latticeCast 1 (gen i) ∈ ray i :=
  PointedCone.subset_hull (Set.mem_singleton _)
private lemma pos_mem (x : RealSpace 1) : x ∈ ray 0 ↔ 0 ≤ x 0 := by
  change x ∈ PointedCone.hull ℝ {_} ↔ _
  rw [PointedCone.mem_hull_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa [gen, latticeCast] using ha
  · intro hx; refine ⟨x 0, hx, ?_⟩; funext j; fin_cases j; simp [gen, latticeCast]
private lemma neg_mem (x : RealSpace 1) : x ∈ ray 1 ↔ x 0 ≤ 0 := by
  change x ∈ PointedCone.hull ℝ {_} ↔ _
  rw [PointedCone.mem_hull_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa [gen, latticeCast] using ha
  · intro hx; refine ⟨-x 0, neg_nonneg.mpr hx, ?_⟩; funext j; fin_cases j; simp [gen, latticeCast]
private lemma ray_ne_bot (i : Fin 2) : ray i ≠ ⊥ := by
  intro h
  have hx := gen_mem i
  rw [h, Submodule.mem_bot] at hx
  have := congrFun hx 0
  fin_cases i <;> norm_num [latticeCast, gen] at this
private lemma pos_not_le_neg : ¬ray 0 ≤ ray 1 := by
  intro h; have := (neg_mem _).mp (h (gen_mem 0)); norm_num [gen, latticeCast] at this
private lemma neg_not_le_pos : ¬ray 1 ≤ ray 0 := by
  intro h; have := (pos_mem _).mp (h (gen_mem 1)); norm_num [gen, latticeCast] at this
private lemma meet : ray 0 ⊓ ray 1 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  funext j; fin_cases j; exact le_antisymm ((neg_mem x).mp hx.2) ((pos_mem x).mp hx.1)
private lemma ray_salient (i : Fin 2) : (ray i : ConvexCone ℝ (RealSpace 1)).Salient := by
  intro x hx h0 hx'
  apply h0; funext j; fin_cases j; fin_cases i
  · have := (pos_mem x).mp hx; have := (pos_mem (-x)).mp hx'; change x 0 = 0; simp at *; linarith
  · have := (neg_mem x).mp hx; have := (neg_mem (-x)).mp hx'; change x 0 = 0; simp at *; linarith
private lemma bot_face (i : Fin 2) : (⊥ : Cone 1).IsFaceOf (ray i) := by
  apply PointedCone.IsFaceOf.of_mem_of_add_mem_left bot_le
  intro x y hx hy h
  rw [Submodule.mem_bot] at h ⊢
  by_contra hn
  exact ray_salient i x hx hn ((neg_eq_of_add_eq_zero_right h).symm ▸ hy)
private lemma subray {τ : Cone 1} {i : Fin 2} (h : τ ≤ ray i) : τ = ⊥ ∨ τ = ray i := by
  by_cases ht : τ = ⊥
  · exact .inl ht
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  obtain ⟨a, ha, he⟩ := PointedCone.mem_hull_singleton.mp (h hx)
  have hn : a ≠ 0 := by rintro rfl; simp_all
  refine .inr (h.antisymm (Submodule.span_le.mpr ?_))
  rw [Set.singleton_subset_iff]
  simpa [← he, smul_smul, hn] using τ.smul_mem (inv_nonneg.mpr ha) hx
private def fan : FiniteFan 1 where
  cones := {⊥, ray 0, ray 1}
  rational σ hs := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact ⟨∅, by simp [PointedCone.hull]⟩
    · exact ⟨{gen 0}, by simp [ray]⟩
    · exact ⟨{gen 1}, by simp [ray]⟩
  salient σ hs := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · intro x hx hn
      change x ∈ (⊥ : Cone 1) at hx
      rw [Submodule.mem_bot] at hx
      exact (hn hx).elim
    · exact ray_salient 0
    · exact ray_salient 1
  faces σ hs τ ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl|rfl|rfl
    · exact .inl (le_bot_iff.mp ht.le)
    · rcases subray ht.le with h|h <;> simp [h]
    · rcases subray ht.le with h|h <;> simp [h]
  intersection_face σ hs τ ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;>
      simp only [bot_inf_eq, inf_bot_eq, inf_idem, meet,
        show ray 1 ⊓ ray 0 = ⊥ by rw [inf_comm, meet]] <;>
      first | exact .rfl | exact bot_face _

private lemma decomp_pos (x : RealSpace 1) : (x 0) • latticeCast 1 (gen 0) = x := by
  funext j; fin_cases j; simp [gen, latticeCast]
private lemma decomp_neg (x : RealSpace 1) : (-x 0) • latticeCast 1 (gen 1) = x := by
  funext j; fin_cases j; simp [gen, latticeCast]
private lemma coneSpan_ray (i : Fin 2) : coneSpan (ray i) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hm : latticeCast 1 (gen i) ∈ coneSpan (ray i) := Submodule.subset_span (gen_mem i)
  fin_cases i
  · exact decomp_pos x ▸ (coneSpan (ray 0)).smul_mem (x 0) hm
  · exact decomp_neg x ▸ (coneSpan (ray 1)).smul_mem (-x 0) hm
private lemma dim_ray (i : Fin 2) : coneDimension (ray i) = 1 := by
  rw [coneDimension, coneSpan_ray, finrank_top, Module.finrank_pi, Fintype.card_fin]
private lemma dim_bot : coneDimension (⊥ : Cone 1) = 0 := by
  have h : coneSpan (⊥ : Cone 1) = ⊥ := by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    intro x hx
    change x ∈ (⊥ : Cone 1) at hx
    change x ∈ (⊥ : Submodule ℝ (RealSpace 1))
    rw [Submodule.mem_bot] at hx ⊢
    exact hx
  rw [coneDimension, h, finrank_bot]
private abbrev rays : Rays fan where
  count := 2
  cone := ray
  generator := gen
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (pos_not_le_neg h.le).elim | exact (neg_not_le_pos h.le).elim
  enumerates := by
    ext σ; constructor
    · rintro ⟨i, rfl⟩; refine ⟨?_, dim_ray i⟩; fin_cases i <;> simp [fan]
    · rintro ⟨h, h'⟩; change σ ∈ ({⊥, ray 0, ray 1} : Finset _) at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · simp [dim_bot] at h'
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  cone_eq _ := rfl
  primitive i := by
    apply le_antisymm
    · intro x _; change latticeCast 1 x ∈ coneSpan (ray i); rw [coneSpan_ray]; trivial
    · intro x _; apply AddSubgroup.mem_zmultiples_iff.mpr
      fin_cases i
      · refine ⟨x 0, ?_⟩; ext j; fin_cases j; simp [gen]
      · refine ⟨-x 0, ?_⟩; ext j; fin_cases j; simp [gen]
  spanning := by
    apply eq_top_iff.mpr; intro x _
    apply decomp_pos x ▸ Submodule.smul_mem _ _ _
    exact Submodule.subset_span ⟨0, rfl⟩

private lemma in_ray (i j : Fin 2) : rayInCone rays (ray i) j ↔ j = i := by
  change ray j ≤ ray i ↔ _
  fin_cases i <;> fin_cases j <;> simp [pos_not_le_neg, neg_not_le_pos]
private lemma rayHull (i : Fin 2) : ray i = PointedCone.hull ℝ (latticeCast 1 ''
    {v | ∃ j, rayInCone rays (ray i) j ∧ rays.generator j = v}) := by
  have h : {v | ∃ j, rayInCone rays (ray i) j ∧ rays.generator j = v} = {gen i} := by
    ext v
    change (∃ j : Fin 2, rayInCone rays (ray i) j ∧ gen j = v) ↔ v = gen i
    constructor
    · rintro ⟨j, hj, rfl⟩; exact congrArg gen ((in_ray i j).mp hj)
    · intro hv; exact ⟨i, (in_ray i i).mpr rfl, hv.symm⟩
  rw [h, Set.image_singleton]; rfl
private lemma smoothComplete : SmoothComplete rays where
  smooth σ hs := by
    change σ ∈ ({⊥, ray 0, ray 1} : Finset _) at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · have hem (i : Fin 2) : ¬rayInCone rays ⊥ i := fun h => ray_ne_bot i (le_bot_iff.mp h)
      refine ⟨⟨Pi.basisFun ℤ _, fun _ => 0, fun i => (hem i.val i.property).elim,
        fun i => (hem i.val i.property).elim⟩, ?_⟩
      have h : {v | ∃ i, rayInCone rays ⊥ i ∧ rays.generator i = v} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, hi, _⟩ => hem i hi
      rw [h]; simp [PointedCone.hull]
    · refine ⟨⟨Pi.basisFun ℤ _, fun _ => 0, ?_, ?_⟩, rayHull 0⟩
      · intro i j _
        exact Subtype.ext (((in_ray _ _).mp i.property).trans ((in_ray _ _).mp j.property).symm)
      · rintro ⟨i, hi⟩
        obtain rfl := (in_ray _ _).mp hi
        ext j
        fin_cases j
        simp [gen, Pi.basisFun_apply]
    · refine ⟨⟨(Pi.basisFun ℤ _).map (LinearEquiv.neg ℤ), fun _ => 0, ?_, ?_⟩, rayHull 1⟩
      · intro i j _
        exact Subtype.ext (((in_ray _ _).mp i.property).trans ((in_ray _ _).mp j.property).symm)
      · rintro ⟨i, hi⟩
        obtain rfl := (in_ray _ _).mp hi
        ext j
        fin_cases j
        simp [gen, Pi.basisFun_apply]
  complete := by
    apply Set.eq_univ_of_forall; intro x
    simp only [FiniteFan.support, Set.mem_iUnion, SetLike.mem_coe]
    rcases le_total 0 (x 0) with h|h
    · exact ⟨ray 0, by simp [fan], (pos_mem x).mpr h⟩
    · exact ⟨ray 1, by simp [fan], (neg_mem x).mpr h⟩

private lemma punctured (z : Fin 2 → ℂ) : z ∈ coxLocus rays ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    change σ ∈ ({⊥, ray 0, ray 1} : Finset _) at hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl|rfl|rfl
    · exact .inl (h (0 : Fin 2) (fun h0 => ray_ne_bot 0 (le_bot_iff.mp h0)))
    · exact .inr (h (1 : Fin 2) (by rw [in_ray]; decide))
    · exact .inl (h (0 : Fin 2) (by rw [in_ray]; decide))
  · rintro (h|h)
    · refine ⟨ray 1, by simp [fan], ?_⟩; intro (i : Fin 2) hi
      fin_cases i
      · exact h
      · exact (hi ((in_ray 1 1).mpr rfl)).elim
    · refine ⟨ray 0, by simp [fan], ?_⟩; intro (i : Fin 2) hi
      fin_cases i
      · exact (hi ((in_ray 0 0).mpr rfl)).elim
      · exact h

example (g : Fin 2 → ℂˣ) : g ∈ CoxGroup rays ↔ g 0 = g 1 := by
  change characterHom rays g = 1 ↔ _
  have h (j : Fin 1) : characterHom rays g j = g 0 / g 1 := by
    simp [characterHom, rays, Fin.prod_univ_two, gen, div_eq_mul_inv]
  constructor
  · intro e; exact div_eq_one.mp ((h 0).symm.trans (congrFun e 0))
  · intro e; funext j; rw [h, e, div_self']; rfl


private def positive : fan.Face := ⟨ray 0, by simp [fan]⟩
private def affineCoordinate : dualSemigroup (ray 0) := ⟨1, by
  intro x hx
  simpa [character, Fin.sum_univ_one] using (pos_mem x).mp hx⟩

open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open WantedExt.AlgebraicGeometry.ToricCoxUniformizationWanted

example (T : Realization ℂ fan) (z : Fin 2 → ℂ) (h : z 1 ≠ 0) :
    let w : CoxOpen rays := ⟨z, (punctured z).mpr (.inr h)⟩
    ∃ p : space (affineChart ℂ (ray 0)),
      (coxUniformization rays smoothComplete T).homeomorphism (Quotient.mk'' w) =
        spaceMap (T.chartMap positive) p ∧
      characterValue (ray 0) affineCoordinate p = z 0 / z 1 := by
  let w : CoxOpen rays := ⟨z, (punctured z).mpr (.inr h)⟩
  have hw (i : Fin 2) (hi : ¬rayInCone rays positive.val i) : w.val i ≠ 0 := by
    fin_cases i
    · exact (hi ((in_ray 0 0).mpr rfl)).elim
    · exact h
  obtain ⟨p, hp, hv⟩ := (coxUniformization rays smoothComplete T).normalization w positive hw
  refine ⟨p, hp, (hv affineCoordinate).trans ?_⟩
  change (∏ i : Fin 2, z i ^ rayPairing rays (1 : Lattice 1) i) = z 0 / z 1
  simp [Fin.prod_univ_two, rayPairing, gen, div_eq_mul_inv]

example : (![0, 1] : Fin 2 → ℂ) ∈ coxLocus rays ∧ (0 : Fin 2 → ℂ) ∉ coxLocus rays := by
  constructor
  · apply (punctured _).mpr
    exact .inr (show (1 : ℂ) ≠ 0 from one_ne_zero)
  · intro h
    rcases (punctured (0 : Fin 2 → ℂ)).mp h with h₀ | h₁
    · exact h₀ rfl
    · exact h₁ rfl

end MathlibExtTest.ToricCoxUniformization
