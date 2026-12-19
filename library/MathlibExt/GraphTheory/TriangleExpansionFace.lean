/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
openai/math, lean/ComparatorChallenges/TriangleFace.lean (3344da59991ed94f9ba711217b29c1d760badfa6).
No copyright holder is stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import MathlibExt.Analysis.Convex.MinimalFace
public import MathlibExt.Combinatorics.Matching.TriangleExpansion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The perfect-matching face under triangle expansion

The statement below uses labelled multigraphs, so parallel edges retain independent coordinates.
The face is cut out by the single condition that the mass across the new triangle's boundary is
one. The proved coordinate and endpoint facts are in the triangle expansion module.

## References

* OpenAI, [*Entropy and Face Dimension of the Perfect-Matching Polytope*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf), 2026, §5.1 and Lemma 5.1.
* OpenAI, `OAI.TriangleFace198.triangle_expansion_face` in
  [TriangleFace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TriangleFace.lean#L169-L186).
-/

public section

namespace EndpointMapMultigraph.TriangleExpansion

open scoped BigOperators


open scoped Classical in
private theorem edgeAt_tip {V E : Type*} [Fintype E] (end₁ end₂ : E → V) (v : V)
    (labels : Labels end₁ end₂ v) (e : E)
    (h : e ∈ incident end₁ end₂ v Finset.univ) :
    edgeAt end₁ end₂ v labels (tipOfEdge end₁ end₂ v labels e) = e := by
  classical
  simp only [tipOfEdge, dite_eq_left h, edgeAt]
  exact congrArg Subtype.val (labels.toEquiv.apply_symm_apply ⟨e, h⟩)

open scoped Classical in
private theorem old_tip_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v) (e : E) (i : Fin 3) :
    (first end₁ end₂ v labels (Sum.inl e) = Sum.inr i ∨
      second end₁ end₂ v labels (Sum.inl e) = Sum.inr i) ↔
      e = edgeAt end₁ end₂ v labels i := by
  classical
  have hr (u : V) (j : Fin 3) : reattach v j u = Sum.inr i ↔ u = v ∧ j = i := by
    by_cases h : u = v <;> simp [reattach, h]
  simp only [first, second, Sum.elim_inl, hr]
  constructor
  · rintro (⟨h, hi⟩ | ⟨h, hi⟩)
    · have he : e ∈ incident end₁ end₂ v Finset.univ := by simp [h]
      exact (edgeAt_tip end₁ end₂ v labels e he).symm.trans (congrArg _ hi)
    · have he : e ∈ incident end₁ end₂ v Finset.univ := by simp [h]
      exact (edgeAt_tip end₁ end₂ v labels e he).symm.trans (congrArg _ hi)
  · intro h
    subst e
    have he := (labels.toEquiv i).property
    simp only [mem_incident, Finset.mem_univ, true_and] at he
    change end₁ (edgeAt end₁ end₂ v labels i) = v ∨
      end₂ (edgeAt end₁ end₂ v labels i) = v at he
    simpa only [tipOfEdge_label, and_true] using he

open scoped Classical in
private theorem incident_tip {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v) (i : Fin 3) :
    incident (first end₁ end₂ v labels) (second end₁ end₂ v labels)
      (Sum.inr i) Finset.univ =
      {Sum.inl (edgeAt end₁ end₂ v labels i), Sum.inr (i + 1), Sum.inr (i + 2)} := by
  classical
  ext e
  cases e with
  | inl e => simp [old_tip_iff]
  | inr j =>
    simp only [mem_incident, Finset.mem_univ, true_and, first_side, second_side,
      Sum.inr.injEq, Finset.mem_insert, Finset.mem_singleton, Sum.inr_ne_inl, false_or]
    fin_cases i <;> fin_cases j <;> decide

open scoped Classical in
private theorem incident_survivor {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v) (u : {u : V // u ≠ v}) :
    incident (first end₁ end₂ v labels) (second end₁ end₂ v labels)
      (Sum.inl u) Finset.univ =
      (incident end₁ end₂ u.val Finset.univ).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  classical
  have hr (w : V) (i : Fin 3) : reattach v i w = Sum.inl u ↔ w = u.val := by
    by_cases h : w = v
    · simp [reattach, h, u.property.symm]
    · simp only [reattach, dite_eq_right h, Sum.inl.injEq, Subtype.ext_iff]
  ext e
  cases e with
  | inl e => simp [first, second, hr]
  | inr i => simp [first, second]

open scoped Classical in
private theorem incident_vertex {V E : Type*} [Fintype E]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v) :
    incident end₁ end₂ v Finset.univ =
      Finset.univ.map ⟨edgeAt end₁ end₂ v labels, fun _ _ h =>
        labels.toEquiv.injective (Subtype.ext h)⟩ := by
  classical
  ext e
  constructor
  · intro he
    exact Finset.mem_map.mpr ⟨tipOfEdge end₁ end₂ v labels e, Finset.mem_univ _,
      edgeAt_tip end₁ end₂ v labels e he⟩
  · rintro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    exact (labels.toEquiv i).property

open scoped Classical in
private theorem indicator_mass {V E : Type*} [Fintype E] (end₁ end₂ : E → V)
    (M : Finset E) (u : V) :
    (∑ e ∈ incident end₁ end₂ u Finset.univ, labelledEdgeIndicator M e) =
      ((incident end₁ end₂ u M).card : ℝ) := by
  classical
  have h : (incident end₁ end₂ u Finset.univ).filter (fun e => e ∈ M) =
      incident end₁ end₂ u M := by
    ext e
    simp only [Finset.mem_filter, mem_incident, Finset.mem_univ, true_and]
    tauto
  calc
    _ = ∑ e ∈ incident end₁ end₂ u Finset.univ, (if e ∈ M then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e ∈ M <;> simp [he]
    _ = _ := by rw [Finset.sum_boole, h]

open scoped Classical in
private theorem matching_mass {V E : Type*} [Fintype E] (end₁ end₂ : E → V)
    (loopless : ∀ e, end₁ e ≠ end₂ e) (M : Finset E)
    (hM : IsLabelledPerfectMatching end₁ end₂ M) (u : V) :
    (∑ e ∈ incident end₁ end₂ u Finset.univ, labelledEdgeIndicator M e) = 1 := by
  rw [indicator_mass, (isLabelledPerfectMatching_iff_card_incident
    (fun e _ => loopless e)).mp hM u]
  norm_num

open scoped Classical in
private theorem matching_of_mass {V E : Type*} [Fintype E] (end₁ end₂ : E → V)
    (loopless : ∀ e, end₁ e ≠ end₂ e) (x : E → ℝ)
    (hx : ∀ e, x e = 0 ∨ x e = 1)
    (hm : ∀ u, (∑ e ∈ incident end₁ end₂ u Finset.univ, x e) = 1) :
    ∃ M : Finset E, IsLabelledPerfectMatching end₁ end₂ M ∧ x = labelledEdgeIndicator M := by
  classical
  let M := Finset.univ.filter (fun e => x e = 1)
  have hi : x = labelledEdgeIndicator M := by
    funext e
    rcases hx e with h | h
    · rw [h, labelledEdgeIndicator_apply_of_not_mem (by simp [M, h])]
    · rw [h, labelledEdgeIndicator_apply_of_mem (by simp [M, h])]
  refine ⟨M, ?_, hi⟩
  apply (isLabelledPerfectMatching_iff_card_incident (fun e _ => loopless e)).mpr
  intro u
  have h := hm u
  rw [hi, indicator_mass] at h
  exact_mod_cast h

open scoped Classical in
private theorem sum_tip {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v)
    (x : E ⊕ Fin 3 → ℝ) (i : Fin 3) :
    (∑ e ∈ incident (first end₁ end₂ v labels) (second end₁ end₂ v labels)
      (Sum.inr i) Finset.univ, x e) =
      x (Sum.inl (edgeAt end₁ end₂ v labels i)) + x (Sum.inr (i + 1)) +
      x (Sum.inr (i + 2)) := by
  rw [incident_tip]
  have hi : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [hi, add_assoc]

open scoped Classical in
private theorem sum_vertex {V E : Type*} [Fintype E] (end₁ end₂ : E → V)
    (v : V) (labels : Labels end₁ end₂ v) (x : E → ℝ) :
    (∑ e ∈ incident end₁ end₂ v Finset.univ, x e) =
      x (edgeAt end₁ end₂ v labels 0) + x (edgeAt end₁ end₂ v labels 1) +
      x (edgeAt end₁ end₂ v labels 2) := by
  rw [incident_vertex end₁ end₂ v labels, Finset.sum_map]
  change (∑ i : Fin 3, x (edgeAt end₁ end₂ v labels i)) = _
  exact Fin.sum_univ_three _

open scoped Classical in
private theorem sum_cut {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v)
    (loopless : ∀ e, end₁ e ≠ end₂ e) (x : E ⊕ Fin 3 → ℝ) :
    (∑ e ∈ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v), x e) =
      x (Sum.inl (edgeAt end₁ end₂ v labels 0)) +
      x (Sum.inl (edgeAt end₁ end₂ v labels 1)) +
      x (Sum.inl (edgeAt end₁ end₂ v labels 2)) := by
  classical
  have hc : cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v) =
      (incident end₁ end₂ v Finset.univ).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext e
    cases e with
    | inl e => simp [inl_mem_cut_tips_iff end₁ end₂ v labels loopless]
    | inr i => simp
  rw [hc, Finset.sum_map]
  exact sum_vertex end₁ end₂ v labels (fun e => x (Sum.inl e))

open scoped Classical in
private theorem indicator_binary {E : Type*} (M : Finset E) (e : E) :
    labelledEdgeIndicator M e = 0 ∨ labelledEdgeIndicator M e = 1 := by
  classical
  by_cases h : e ∈ M <;> simp [h]

open scoped Classical in
private theorem extend_generator {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v)
    (loopless : ∀ e, end₁ e ≠ end₂ e) (M : Finset E)
    (hM : IsLabelledPerfectMatching end₁ end₂ M) :
    extend end₁ end₂ v labels (labelledEdgeIndicator M) ∈ cutOne end₁ end₂ v labels := by
  classical
  let x := labelledEdgeIndicator M
  let y := extend end₁ end₂ v labels x
  have hv : x (edgeAt end₁ end₂ v labels 0) + x (edgeAt end₁ end₂ v labels 1) +
      x (edgeAt end₁ end₂ v labels 2) = 1 := by
    rw [← sum_vertex]
    exact matching_mass end₁ end₂ loopless M hM v
  have hm (u : Vertex v) :
      (∑ e ∈ incident (first end₁ end₂ v labels) (second end₁ end₂ v labels)
        u Finset.univ, y e) = 1 := by
    cases u with
    | inl u =>
      rw [incident_survivor end₁ end₂ v labels u, Finset.sum_map]
      change (∑ e ∈ incident end₁ end₂ u.val Finset.univ, x e) = 1
      exact matching_mass end₁ end₂ loopless M hM u.val
    | inr i =>
      rw [sum_tip]
      change x (edgeAt end₁ end₂ v labels i) +
        x (edgeAt end₁ end₂ v labels (i + 1)) +
        x (edgeAt end₁ end₂ v labels (i + 2)) = 1
      fin_cases i <;> norm_num at * <;> linarith
  have hb (e : E ⊕ Fin 3) : y e = 0 ∨ y e = 1 := by
    cases e with
    | inl e => exact indicator_binary M e
    | inr i => exact indicator_binary M (edgeAt end₁ end₂ v labels i)
  obtain ⟨N, hN, hy⟩ := matching_of_mass (first end₁ end₂ v labels)
    (second end₁ end₂ v labels) (first_ne_second end₁ end₂ v labels loopless) y hb hm
  refine ⟨?_, ?_⟩
  · change y ∈ _
    rw [hy]
    exact labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope hN
  · rw [sum_cut end₁ end₂ v labels loopless]
    exact hv

open scoped Classical in
private theorem generator_classification {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v)
    (loopless : ∀ e, end₁ e ≠ end₂ e) (N : Finset (E ⊕ Fin 3))
    (hN : IsLabelledPerfectMatching (first end₁ end₂ v labels)
      (second end₁ end₂ v labels) N) :
    let y := labelledEdgeIndicator N
    let c := ∑ e ∈ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v), y e
    1 ≤ c ∧ (c = 1 → ∃ M : Finset E, IsLabelledPerfectMatching end₁ end₂ M ∧
      y = extend end₁ end₂ v labels (labelledEdgeIndicator M)) := by
  classical
  dsimp only
  let y := labelledEdgeIndicator N
  let a := fun i => y (Sum.inl (edgeAt end₁ end₂ v labels i))
  let b := fun i => y (Sum.inr i)
  have ht (i : Fin 3) : a i + b (i + 1) + b (i + 2) = 1 := by
    rw [← sum_tip]
    exact matching_mass (first end₁ end₂ v labels) (second end₁ end₂ v labels)
      (first_ne_second end₁ end₂ v labels loopless) N hN (Sum.inr i)
  have h0 : a 0 + b 1 + b 2 = 1 := by simpa using ht 0
  have h1 : a 1 + b 2 + b 0 = 1 := by simpa using ht 1
  have h2 : a 2 + b 0 + b 1 = 1 := by simpa using ht 2
  have ha (i : Fin 3) : 0 ≤ a i := by
    rcases indicator_binary N (Sum.inl (edgeAt end₁ end₂ v labels i)) with h | h <;>
      simp [a, y, h]
  have hb (i : Fin 3) : b i = 0 ∨ b i = 1 := indicator_binary N (Sum.inr i)
  rw [sum_cut end₁ end₂ v labels loopless]
  change 1 ≤ a 0 + a 1 + a 2 ∧ (_ → _)
  constructor
  · rcases hb 0 with h | h <;> rcases hb 1 with h' | h' <;>
      rcases hb 2 with h'' | h'' <;> linarith [ha 0, ha 1, ha 2]
  · intro hc
    change a 0 + a 1 + a 2 = 1 at hc
    have hab (i : Fin 3) : a i = b i := by
      fin_cases i <;> norm_num at * <;> linarith
    have hm (u : V) : (∑ e ∈ incident end₁ end₂ u Finset.univ, restrict y e) = 1 := by
      by_cases hu : u = v
      · subst u
        rw [sum_vertex end₁ end₂ v labels]
        exact hc
      · have hn := matching_mass (first end₁ end₂ v labels) (second end₁ end₂ v labels)
          (first_ne_second end₁ end₂ v labels loopless) N hN (Sum.inl ⟨u, hu⟩)
        rw [incident_survivor end₁ end₂ v labels ⟨u, hu⟩, Finset.sum_map] at hn
        exact hn
    obtain ⟨M, hM, hx⟩ := matching_of_mass end₁ end₂ loopless (restrict y)
      (fun e => indicator_binary N (Sum.inl e)) hm
    refine ⟨M, hM, ?_⟩
    rw [← hx]
    funext e
    cases e with
    | inl e => rfl
    | inr i => exact (hab i).symm

private theorem extreme_supporting_slice {A : Type*} [AddCommGroup A] [Module ℝ A]
    (S : Set A) (c : A →ₗ[ℝ] ℝ) (hc : ∀ x ∈ S, 1 ≤ c x) :
    IsExtreme ℝ S {x | x ∈ S ∧ c x = 1} := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have he : a * c x + b * c y = 1 := by
    simpa only [map_add, map_smul, smul_eq_mul] using hz.2
  refine ⟨hx, ?_⟩
  have hcx := hc x hx
  have hcy := hc y hy
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hcx),
    mul_nonneg hb.le (sub_nonneg.mpr hcy)]

private theorem hull_supporting_slice {A : Type*} [AddCommGroup A] [Module ℝ A]
    (G T : Set A) (hT : Convex ℝ T) (c : A →ₗ[ℝ] ℝ)
    (hG : ∀ x ∈ G, 1 ≤ c x ∧ (c x = 1 → x ∈ T)) :
    ∀ x ∈ convexHull ℝ G, 1 ≤ c x ∧ (c x = 1 → x ∈ T) := by
  change convexHull ℝ G ⊆ {x | 1 ≤ c x ∧ (c x = 1 → x ∈ T)}
  apply convexHull_min (fun _ hx => hG _ hx)
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  have hm : c (a • x + b • y) = a * c x + b * c y := by
    simp only [map_add, map_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hm]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx.1),
      mul_nonneg hb.le (sub_nonneg.mpr hy.1)]
  · intro he
    rw [hm] at he
    have hcx : c x = 1 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx.1),
        mul_nonneg hb.le (sub_nonneg.mpr hy.1)]
    have hcy : c y = 1 := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx.1),
        mul_nonneg hb.le (sub_nonneg.mpr hy.1)]
    exact hT (hx.2 hcx) (hy.2 hcy) ha.le hb.le hab

open scoped Classical in
private noncomputable def cutMass {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v) :
    (E ⊕ Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v),
    LinearMap.proj e

open scoped Classical in
private theorem cutMass_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v) (y : E ⊕ Fin 3 → ℝ) :
    cutMass end₁ end₂ v labels y =
      ∑ e ∈ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v), y e := by
  simp [cutMass]

open scoped Classical in
private theorem polytope_correspondence {V E : Type*} [Fintype E] [DecidableEq V]
    (end₁ end₂ : E → V) (v : V) (labels : Labels end₁ end₂ v)
    (loopless : ∀ e, end₁ e ≠ end₂ e) :
    let P := labelledPerfectMatchingPolytope end₁ end₂
    let P' := labelledPerfectMatchingPolytope
      (first end₁ end₂ v labels) (second end₁ end₂ v labels)
    let Q := cutOne end₁ end₂ v labels
    let f := extend end₁ end₂ v labels
    f '' P = Q ∧ Convex ℝ Q ∧ IsExtreme ℝ P' Q := by
  classical
  dsimp only
  let P := labelledPerfectMatchingPolytope end₁ end₂
  let P' := labelledPerfectMatchingPolytope
    (first end₁ end₂ v labels) (second end₁ end₂ v labels)
  let Q := cutOne end₁ end₂ v labels
  let f := extend end₁ end₂ v labels
  let c := cutMass end₁ end₂ v labels
  have hP : Convex ℝ P := by
    dsimp only [P]
    rw [labelledPerfectMatchingPolytope_eq_convexHull]
    exact convex_convexHull ℝ _
  have hP' : Convex ℝ P' := by
    dsimp only [P']
    rw [labelledPerfectMatchingPolytope_eq_convexHull]
    exact convex_convexHull ℝ _
  have hQ : Q = {y | y ∈ P' ∧ c y = 1} := by
    ext y
    simp only [Q, P', c, mem_cutOne_iff, Set.mem_ofPred_eq, cutMass_apply]
  have hconv : Convex ℝ Q := by
    rw [hQ]
    exact hP'.inter ((convex_singleton (1 : ℝ)).linear_preimage c)
  have hforward : f '' P ⊆ Q := by
    dsimp only [P]
    rw [labelledPerfectMatchingPolytope_eq_convexHull, LinearMap.image_convexHull]
    apply convexHull_min _ hconv
    rintro _ ⟨x, ⟨M, hM, rfl⟩, rfl⟩
    exact extend_generator end₁ end₂ v labels loopless M hM
  have hgen : ∀ y ∈ {y | ∃ N, IsLabelledPerfectMatching
      (first end₁ end₂ v labels) (second end₁ end₂ v labels) N ∧
        y = labelledEdgeIndicator N}, 1 ≤ c y ∧ (c y = 1 → y ∈ f '' P) := by
    rintro _ ⟨N, hN, rfl⟩
    rw [cutMass_apply]
    obtain ⟨hc, hN'⟩ := generator_classification end₁ end₂ v labels loopless N hN
    refine ⟨hc, fun he => ?_⟩
    obtain ⟨M, hM, hy⟩ := hN' he
    exact ⟨labelledEdgeIndicator M, labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope hM,
      hy.symm⟩
  have hh : ∀ y ∈ P', 1 ≤ c y ∧ (c y = 1 → y ∈ f '' P) := by
    dsimp only [P']
    rw [labelledPerfectMatchingPolytope_eq_convexHull]
    exact hull_supporting_slice _ (f '' P) (hP.linear_image f) c hgen
  change f '' P = Q ∧ Convex ℝ Q ∧ IsExtreme ℝ P' Q
  refine ⟨?_, hconv, ?_⟩
  · apply Set.Subset.antisymm hforward
    intro y hy
    rw [hQ] at hy
    exact (hh y hy.1).2 hy.2
  · rw [hQ]
    exact extreme_supporting_slice P' c (fun y hy => (hh y hy).1)

private theorem extreme_linear_image {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (hf : Function.Injective f)
    (P F : Set A) (hF : IsExtreme ℝ P F) : IsExtreme ℝ (f '' P) (f '' F) := by
  refine ⟨Set.image_mono hF.subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  have he' : a • x + b • y = z := by
    apply hf
    simpa only [map_add, map_smul] using he
  exact ⟨x, hF.left_mem_of_mem_openSegment hx hy hz ⟨a, b, ha, hb, hab, he'⟩, rfl⟩

private theorem extreme_linear_preimage {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (P : Set A) (S H : Set B)
    (hf : f '' P ⊆ S) (hH : IsExtreme ℝ S H) : IsExtreme ℝ P (P ∩ f ⁻¹' H) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  have he' : a • f x + b • f y = f z := by
    rw [← map_smul, ← map_smul, ← map_add, he]
  exact ⟨hx, hH.left_mem_of_mem_openSegment (hf ⟨x, hx, rfl⟩)
    (hf ⟨y, hy, rfl⟩) hz.2 ⟨a, b, ha, hb, hab, he'⟩⟩

private theorem minimal_face_image {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (hf : Function.Injective f)
    (P : Set A) (S : Set B) (hP : Convex ℝ P) (hS : Convex ℝ S)
    (hQ : IsExtreme ℝ S (f '' P)) (x : A) (hx : x ∈ P) :
    S.minimalConvexFace (f x) = f '' P.minimalConvexFace x := by
  have hFx : IsExtreme ℝ P (P.minimalConvexFace x) :=
    Set.isExtreme_minimalConvexFace hP hx
  have hFy : IsExtreme ℝ S (S.minimalConvexFace (f x)) :=
    Set.isExtreme_minimalConvexFace hS (hQ.subset ⟨x, hx, rfl⟩)
  apply Set.Subset.antisymm
  · apply Set.minimalConvexFace_subset
      ((Set.convex_minimalConvexFace P x).linear_image f)
      (hQ.trans (extreme_linear_image f hf P _ hFx))
    exact ⟨x, Set.mem_minimalConvexFace P x, rfl⟩
  · have hpre : P.minimalConvexFace x ⊆ P ∩ f ⁻¹' S.minimalConvexFace (f x) :=
      Set.minimalConvexFace_subset
        (hP.inter ((Set.convex_minimalConvexFace S (f x)).linear_preimage f))
        (extreme_linear_preimage f P S _ hQ.subset hFy)
        ⟨hx, Set.mem_minimalConvexFace S (f x)⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hpre hz).2

/-- **Face correspondence under triangle expansion.** In a finite loopless labelled multigraph
with a perfect matching, the three edges at a degree-three vertex can be labelled by its new
triangle's tips. The extension preserves old coordinates and puts the edge coordinate at tip
`i` on the side opposite `i`. Its image on the old perfect-matching polytope is the convex
extreme subset of the new polytope with triangle-cut mass one. Restriction is a left inverse on
all old vectors and a right inverse on that face. The extension transports minimal faces and
preserves the constant `1/3` vector. -/
public theorem face_correspondence {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (end₁ end₂ : E → V) (v : V) (loopless : ∀ e, end₁ e ≠ end₂ e)
    (degree_three : degreeWithin end₁ end₂ (Finset.univ : Finset E) v = 3)
    (matching : ∃ M : Finset E, IsLabelledPerfectMatching end₁ end₂ M) :
    ∃ labels : Labels end₁ end₂ v,
      let P := labelledPerfectMatchingPolytope end₁ end₂
      let P' := labelledPerfectMatchingPolytope
        (first end₁ end₂ v labels) (second end₁ end₂ v labels)
      let Q := cutOne end₁ end₂ v labels
      let f := extend end₁ end₂ v labels
      f '' P = Q ∧ Convex ℝ Q ∧ IsExtreme ℝ P' Q ∧
        (∀ x, restrict (f x) = x) ∧ (∀ y ∈ Q, f (restrict y) = y) ∧
        (∀ x e, f x (Sum.inl e) = x e) ∧
        (∀ x i, f x (Sum.inr i) = x (edgeAt end₁ end₂ v labels i)) ∧
        (∀ x, (∀ e, x e = (1 / 3 : ℝ)) → ∀ e, f x e = (1 / 3 : ℝ)) ∧
        (∀ x ∈ P, P'.minimalConvexFace (f x) = f '' P.minimalConvexFace x)
    := by
  classical
  rcases matching with ⟨_, _⟩
  have hcard : (incident end₁ end₂ v (Finset.univ : Finset E)).card = 3 := by
    rw [← degreeWithin_eq_card_incident_of_loopless end₁ end₂ Finset.univ v
      (fun e _ => loopless e)]
    exact degree_three
  let labels := labelsOfCard end₁ end₂ v hcard
  refine ⟨labels, ?_⟩
  dsimp only
  obtain ⟨himage, hconv, hext⟩ := polytope_correspondence end₁ end₂ v labels loopless
  refine ⟨himage, hconv, hext, restrict_extend end₁ end₂ v labels, ?_,
    extend_old end₁ end₂ v labels, extend_side end₁ end₂ v labels, ?_, ?_⟩
  · intro y hy
    rw [← himage] at hy
    obtain ⟨x, _, rfl⟩ := hy
    rw [restrict_extend]
  · intro x hx e
    have hx' : x = fun _ => (1 / 3 : ℝ) := funext hx
    rw [hx', extend_constant]
  · intro x hx
    have hP : Convex ℝ (labelledPerfectMatchingPolytope end₁ end₂) := by
      rw [labelledPerfectMatchingPolytope_eq_convexHull]
      exact convex_convexHull ℝ _
    have hP' : Convex ℝ (labelledPerfectMatchingPolytope
        (first end₁ end₂ v labels) (second end₁ end₂ v labels)) := by
      rw [labelledPerfectMatchingPolytope_eq_convexHull]
      exact convex_convexHull ℝ _
    have hinj : Function.Injective (extend end₁ end₂ v labels) :=
      Function.LeftInverse.injective (restrict_extend end₁ end₂ v labels)
    rw [← himage] at hext
    exact minimal_face_image _ hinj _ _ hP hP' hext x hx


end EndpointMapMultigraph.TriangleExpansion
