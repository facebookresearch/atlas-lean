/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CliqueUnitThreeTrackDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoSubdivisionDefs
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction

import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From SAT to CLIQUE on unit 3-track interval graphs

The reduction starts from Karp's independent-set instances. Its output is the
complement of an even subdivision, with an adjusted clique threshold. The vertex order and the
interval representation witness well-formedness; neither is part of the output encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack

open MetaMathlibExt.Complexity.NPComplete.UnitMultiTrackIntervalRecognition
  (IsUnitMultiTrackIntervalGraph)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementTwoSubdivisionPlanar
  (twoSubdivisionEdges)

/-! ### Independent sets of a 2-subdivision -/

/-- `I` contains no edge of `es`. -/
private def Indep (es : List (ℕ × ℕ)) (I : Finset ℕ) : Prop := ∀ e ∈ es, ¬ (e.1 ∈ I ∧ e.2 ∈ I)

private theorem mem_sub {n : ℕ} {es : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ twoSubdivisionEdges n es ↔ ∃ j, ∃ h : j < es.length,
      p = (es[j].1, n + 2 * j) ∨ p = (n + 2 * j, n + 2 * j + 1) ∨
        p = (n + 2 * j + 1, es[j].2) := by
  rw [twoSubdivisionEdges, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hp⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact ⟨j, by simpa using hj, by simpa [List.getElem_zipIdx] using hp⟩
  · rintro ⟨j, hj, h⟩
    have hz : j < es.zipIdx.length := by simpa
    exact ⟨_, List.getElem_mem hz, by simpa [List.getElem_zipIdx] using h⟩

/-- Forward direction: an independent set `I` of the graph gives an independent set of the
2-subdivision with `|es|` more vertices. -/
private theorem indep_sub_of_indep {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {I : Finset ℕ} (hI : Indep es I) (hIn : ∀ v ∈ I, v < n) :
    ∃ J : Finset ℕ, Indep (twoSubdivisionEdges n es) J ∧ (∀ v ∈ J, v < n + 2 * es.length) ∧
      J.card = I.card + es.length ∧ ∀ x ∈ J, x < n → x ∈ I := by
  classical
  let g : ℕ → ℕ := fun j => if h : j < es.length then
    (if es[j].1 ∈ I then n + 2 * j + 1 else n + 2 * j) else 0
  have hg (j : ℕ) (hj : j < es.length) : g j = n + 2 * j ∨ g j = n + 2 * j + 1 := by
    simp only [g, hj, dite_true]; split_ifs <;> simp
  have hgi : Set.InjOn g (Finset.range es.length : Set ℕ) := by
    intro a ha b hb' hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb'
    rcases hg a ha with h1 | h1 <;> rcases hg b hb' with h2 | h2 <;> omega
  have hsmall (x : ℕ) (hx : x ∈ I ∪ (Finset.range es.length).image g) (hxn : x < n) : x ∈ I := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rcases hg i (Finset.mem_range.mp hi) with h' | h' <;> omega
  refine ⟨I ∪ (Finset.range es.length).image g, ?_, ?_, ?_, hsmall⟩
  · intro p hp ⟨h1, h2⟩
    obtain ⟨j, hj, h⟩ := mem_sub.mp hp
    have hlt := hb _ (List.getElem_mem hj)
    have hmem (x : ℕ) (hx : x ∈ I ∪ (Finset.range es.length).image g) (hxn : n ≤ x) :
        ∃ i < es.length, g i = x := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact absurd (hIn x hx) (by omega)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i, Finset.mem_range.mp hi, rfl⟩
    rcases h with rfl | rfl | rfl
    · obtain ⟨i, hi, hgi'⟩ := hmem _ h2 (by dsimp only; omega)
      have hij : i = j := by rcases hg i hi with h' | h' <;> omega
      subst hij
      have h1' := hsmall _ h1 hlt.1
      simp only [g, hi, dite_true, h1', ite_true] at hgi'
      omega
    · obtain ⟨i, hi, hgi'⟩ := hmem _ h1 (by dsimp only; omega)
      obtain ⟨i', hi', hgi''⟩ := hmem _ h2 (by dsimp only; omega)
      have : i = j := by rcases hg i hi with h' | h' <;> omega
      have : i' = j := by rcases hg i' hi' with h' | h' <;> omega
      subst_vars
      omega
    · obtain ⟨i, hi, hgi'⟩ := hmem _ h1 (by dsimp only; omega)
      have hij : i = j := by rcases hg i hi with h' | h' <;> omega
      subst hij
      have h2' := hsmall _ h2 hlt.2
      by_cases h1' : es[i].1 ∈ I
      · exact hI _ (List.getElem_mem hi) ⟨h1', h2'⟩
      · simp only [g, hi, dite_true, h1', ite_false] at hgi'
        omega
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · have := hIn v hv; omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hi' := Finset.mem_range.mp hi
      rcases hg i hi' with h' | h' <;> omega
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn hgi, Finset.card_range]
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv'
    have := hIn _ hv
    rcases hg i (Finset.mem_range.mp hi) with h' | h' <;> omega

/-- Backward direction: an independent set `J` of the 2-subdivision gives an independent set
of the graph with at least `|J| - |es|` vertices. -/
private theorem indep_of_indep_sub {n : ℕ} {es : List (ℕ × ℕ)}
    {J : Finset ℕ} (hJ : Indep (twoSubdivisionEdges n es) J)
    (hJn : ∀ v ∈ J, v < n + 2 * es.length) :
    ∃ I : Finset ℕ, Indep es I ∧ (∀ v ∈ I, v < n) ∧ J.card ≤ I.card + es.length ∧ I ⊆ J := by
  classical
  let I0 := J.filter (· < n)
  let B := (Finset.range es.length).filter fun j =>
    ∃ h : j < es.length, es[j].1 ∈ I0 ∧ es[j].2 ∈ I0
  let fst : ℕ → ℕ := fun j => if h : j < es.length then es[j].1 else 0
  refine ⟨I0 \ B.image fst, ?_, ?_, ?_, fun x hx => (Finset.mem_filter.mp
    (Finset.mem_sdiff.mp hx).1).1⟩
  · intro e he ⟨h1, h2⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have h1' := Finset.mem_sdiff.mp h1
    have h2' := Finset.mem_sdiff.mp h2
    apply h1'.2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
      hj, h1'.1, h2'.1⟩, by simp [fst, hj]⟩
  · intro v hv
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
  · -- the vertices of `J` at least `n` inject into the edges outside `B`
    let f : ℕ → ℕ := fun x => (x - n) / 2
    have hmaps : ∀ x ∈ J.filter (n ≤ ·), f x ∈ Finset.range es.length \ B := by
      intro x hx
      obtain ⟨hxJ, hxn⟩ := Finset.mem_filter.mp hx
      have hx2 := hJn x hxJ
      have hj : f x < es.length := by simp only [f]; omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj, fun hB => ?_⟩
      obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hB
      have h1J := (Finset.mem_filter.mp h1).1
      have h2J := (Finset.mem_filter.mp h2).1
      rcases Nat.even_or_odd (x - n) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hxe : x = n + 2 * f x := by simp only [f]; omega
        refine hJ (es[f x].1, n + 2 * f x) (mem_sub.mpr ⟨f x, hj, Or.inl rfl⟩) ⟨h1J, ?_⟩
        rwa [← hxe]
      · have hxe : x = n + 2 * f x + 1 := by simp only [f]; omega
        refine hJ (n + 2 * f x + 1, es[f x].2) (mem_sub.mpr ⟨f x, hj, Or.inr (Or.inr rfl)⟩)
          ⟨?_, h2J⟩
        rwa [← hxe]
    have hinj : Set.InjOn f (J.filter (n ≤ ·) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      by_contra hne
      have hj : f x < es.length := by have := hJn x hx.1; simp only [f]; omega
      rcases lt_or_gt_of_ne hne with h | h
      · have hx' : x = n + 2 * f x := by simp only [f] at hxy ⊢; omega
        have hy' : y = n + 2 * f x + 1 := by simp only [f] at hxy ⊢; omega
        exact hJ _ (mem_sub.mpr ⟨f x, hj, Or.inr (Or.inl rfl)⟩) ⟨hx' ▸ hx.1, hy' ▸ hy.1⟩
      · have hy' : y = n + 2 * f x := by simp only [f] at hxy ⊢; omega
        have hx' : x = n + 2 * f x + 1 := by simp only [f] at hxy ⊢; omega
        exact hJ _ (mem_sub.mpr ⟨f x, hj, Or.inr (Or.inl rfl)⟩) ⟨hy' ▸ hy.1, hx' ▸ hx.1⟩
    have hhigh : (J.filter (n ≤ ·)).card ≤ es.length - B.card := by
      have := Finset.card_le_card_of_injOn f hmaps hinj
      rwa [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range] at this
    have hsplit : J.card = I0.card + (J.filter (n ≤ ·)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := J) (p := (· < n))
      have he : J.filter (fun x => ¬ x < n) = J.filter (n ≤ ·) :=
        Finset.filter_congr fun x _ => by omega
      rw [he] at h
      exact h.symm
    have hsd : I0.card ≤ (I0 \ B.image fst).card + B.card := by
      have h1 := Finset.card_le_card_sdiff_add_card (s := I0) (t := B.image fst)
      have h2 := Finset.card_image_le (s := B) (f := fst)
      omega
    have hBle : B.card ≤ es.length := by
      simpa using Finset.card_filter_le (Finset.range es.length) _
    omega

/-! ### The complement of the 2-subdivision -/

open Cslib.Complexity.Karp (pairs edgeGraph)

/-- All pairs `(i, j)` with `i < j < N` that are not joined by `es`. -/
private def coEdges (N : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (pairs N).filter fun p => decide (p ∉ es ∧ p.swap ∉ es)

private theorem mem_coEdges {N : ℕ} {es : List (ℕ × ℕ)} {i j : ℕ} :
    (i, j) ∈ coEdges N es ↔ i < j ∧ j < N ∧ (i, j) ∉ es ∧ (j, i) ∉ es := by
  simp [coEdges, Cslib.Complexity.Karp.mem_pairs, and_assoc]

private theorem coEdges_simple (N : ℕ) (es : List (ℕ × ℕ)) :
    (coEdges N es).Nodup ∧ ∀ e ∈ coEdges N es,
      e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ coEdges N es := by
  refine ⟨(Cslib.Complexity.Karp.pairs_nodup N).filter _, ?_⟩
  rintro ⟨i, j⟩ h
  rw [mem_coEdges] at h
  refine ⟨by omega, h.2.1, by dsimp only; omega, fun h' => ?_⟩
  rw [mem_coEdges] at h'
  omega

/-- For distinct vertices, adjacency in the complement graph is non-adjacency in `es`. -/
private theorem coEdges_adj {N : ℕ} {es : List (ℕ × ℕ)} {x y : Fin N} (hxy : x ≠ y) :
    (edgeGraph N (coEdges N es)).Adj x y ↔
      ((x : ℕ), (y : ℕ)) ∉ es ∧ ((y : ℕ), (x : ℕ)) ∉ es := by
  have hne : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
  simp only [edgeGraph, SimpleGraph.fromRel_adj, ne_eq, hxy, not_false_eq_true, true_and,
    mem_coEdges]
  constructor
  · rintro (⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, y.2, h1, h2⟩
    · exact Or.inr ⟨h, x.2, h2, h1⟩

/-- Cliques of the complement graph are the independent sets of `es`. -/
private theorem clique_iff_indep {N K : ℕ} {es : List (ℕ × ℕ)}
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) :
    (∃ S : Finset (Fin N), K ≤ S.card ∧
      (edgeGraph N (coEdges N es)).IsClique (S : Set (Fin N))) ↔
      ∃ J : Finset ℕ, Indep es J ∧ (∀ v ∈ J, v < N) ∧ K ≤ J.card := by
  classical
  constructor
  · rintro ⟨S, hK, hS⟩
    refine ⟨S.map Fin.valEmbedding, ?_, ?_, by simpa using hK⟩
    · rintro ⟨a, b⟩ he ⟨h1, h2⟩
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at h1 h2
      obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨y, hy, rfl⟩ := h2
      have hxy : x ≠ y := fun h => hloop _ he (by simp [h])
      exact ((coEdges_adj hxy).mp (hS hx hy hxy)).1 he
    · intro v hv
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hv
      obtain ⟨x, -, rfl⟩ := hv
      exact x.2
  · rintro ⟨J, hJ, hJN, hK⟩
    let S : Finset (Fin N) := Finset.univ.filter fun x => (x : ℕ) ∈ J
    have hmap : S.map Fin.valEmbedding = J := by
      ext v
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hv => ⟨⟨v, hJN v hv⟩, hv, rfl⟩⟩
    refine ⟨S, ?_, ?_⟩
    · rw [← Finset.card_map Fin.valEmbedding, hmap]
      exact hK
    · intro x hx y hy hxy
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact (coEdges_adj hxy).mpr ⟨fun h => hJ _ h ⟨hx, hy⟩, fun h => hJ _ h ⟨hy, hx⟩⟩

/-- The graph on one vertex is a unit 3-track interval graph. -/
private theorem unitThreeTrack_one : IsUnitMultiTrackIntervalGraph 3 (edgeGraph 1 []) :=
  ⟨fun _ _ => 0, fun u v huv => absurd (Subsingleton.elim u v) huv⟩

/-- Two closed unit intervals meet exactly when their left ends are at most `1` apart. -/
private theorem unitIcc_meet_iff (a b : ℝ) :
    (Set.Icc a (a + 1) ∩ Set.Icc b (b + 1)).Nonempty ↔ |a - b| ≤ 1 := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3, h4⟩
    rw [abs_le]; constructor <;> linarith
  · intro h
    rw [abs_le] at h
    refine ⟨max a b, ⟨le_max_left _ _, ?_⟩, le_max_right _ _, ?_⟩ <;>
      rcases le_total a b with hab | hab <;> simp [hab] <;> linarith

/-- Arithmetic form of adjacency in the 2-subdivision, for `i < j`. -/
private theorem sAdj_iff {n i j : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hij : i < j) (hj : j < n + 2 * es.length) :
    ((i, j) ∈ twoSubdivisionEdges n es ∨ (j, i) ∈ twoSubdivisionEdges n es) ↔
      (n ≤ i ∧ j - i = 1 ∧ (i - n) % 2 = 0) ∨
      (i < n ∧ n ≤ j ∧ (if (j - n) % 2 = 1 then es[(j - n) / 2]?.map Prod.snd = some i
        else es[(j - n) / 2]?.map Prod.fst = some i)) := by
  constructor
  · rintro (h | h) <;> obtain ⟨t, ht, h⟩ := mem_sub.mp h <;>
      have hlt := hb _ (List.getElem_mem ht)
    · rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · right
        refine ⟨hlt.1, by omega, ?_⟩
        have h1 : (n + 2 * t - n) % 2 = 0 := by omega
        have h2 : (n + 2 * t - n) / 2 = t := by omega
        simp [List.getElem?_eq_getElem ht]
      · left; omega
      · omega
    · rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · omega
      · omega
      · right
        refine ⟨hlt.2, by omega, ?_⟩
        have h1 : (n + 2 * t + 1 - n) % 2 = 1 := by omega
        have h2 : (n + 2 * t + 1 - n) / 2 = t := by omega
        simp [h1, h2, List.getElem?_eq_getElem ht]
  · rintro (⟨hn, h1, h2⟩ | ⟨hi, hn, h⟩)
    · left
      have ht : (i - n) / 2 < es.length := by omega
      refine mem_sub.mpr ⟨(i - n) / 2, ht, Or.inr (Or.inl ?_)⟩
      simp only [Prod.mk.injEq]; omega
    · have ht : (j - n) / 2 < es.length := by omega
      split_ifs at h with hpar
      · right
        rw [List.getElem?_eq_getElem ht] at h
        simp only [Option.map_some, Option.some.injEq] at h
        refine mem_sub.mpr ⟨(j - n) / 2, ht, Or.inr (Or.inr ?_)⟩
        simp only [Prod.mk.injEq]; exact ⟨by omega, h.symm⟩
      · left
        rw [List.getElem?_eq_getElem ht] at h
        simp only [Option.map_some, Option.some.injEq] at h
        refine mem_sub.mpr ⟨(j - n) / 2, ht, Or.inl ?_⟩
        simp only [Prod.mk.injEq]; exact ⟨h.symm, by omega⟩

/-! ### Two antitone classes of directed edges

A label marks the common position of an old vertex on the three tracks. For each arc `u → v`,
`leftPt` misses just `u` among the old vertices and `rightPt` misses just `v`. The second and
third tracks compare the two ends in opposite orders, breaking ties with the arc index. Swapping
the first two tracks for the second class makes all cross-class pairs meet.
-/

private abbrev Label := ℤ ×ₗ ℤ ×ₗ ℤ
private abbrev Edge := ℕ × ℕ
private abbrev Key := Label ×ₗ ℤ ×ₗ Labelᵒᵈ ×ₗ ℤ
private abbrev UnitPos := Set.Ioo (0 : ℝ) 1
private abbrev Scale := Key ↪o UnitPos
private abbrev Point := ℝ × ℝ × ℝ

private theorem scale_exists : Nonempty Scale := by
  let : Countable Key := by
    change Countable ((ℤ × ℤ × ℤ) × ℤ × (ℤ × ℤ × ℤ) × ℤ)
    infer_instance
  let : Nontrivial UnitPos := by
    refine ⟨⟨⟨1 / 3, by constructor <;> norm_num⟩, ⟨2 / 3, by constructor <;> norm_num⟩, ?_⟩⟩
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  exact Order.embedding_from_countable_to_dense _ _

open OrderDual

private def key (x : Label) (d : ℤ) (y : Label) (k : ℤ) : Key :=
  toLex (x, toLex (d, toLex (toDual y, k)))

private def Near (p q : Point) : Prop :=
  |p.1 - q.1| ≤ 1 ∨ |p.2.1 - q.2.1| ≤ 1 ∨ |p.2.2 - q.2.2| ≤ 1

private theorem near_comm {p q : Point} : Near p q ↔ Near q p := by
  simp only [Near, abs_sub_comm _ q.1, abs_sub_comm _ q.2.1, abs_sub_comm _ q.2.2]

private def cross (b : Bool) (x y z : ℝ) : Point := if b then (y, x, z) else (x, y, z)

private def basePt (s : Scale) (x : Label) : Point :=
  let p := (s (key x 0 x 0)).val
  (p, p, p)

private def leftPt (s : Scale) (b : Bool) (u v : Label) (j : ℕ) : Point :=
  cross b ((s (key u (-1) u 0)).val - 1) ((s (key u 1 v (2 * j))).val + 1)
    ((s (key v (-1) u (-2 * j - 1))).val - 2)

private def rightPt (s : Scale) (b : Bool) (u v : Label) (j : ℕ) : Point :=
  cross b ((s (key v 1 v 0)).val + 1) ((s (key u 1 v (2 * j + 1))).val + 2)
    ((s (key v (-1) u (-2 * j))).val - 1)

private theorem close_pos (s : Scale) (a b : Key) : |(s a).val - (s b).val| ≤ 1 := by
  have ha := (s a).property
  have hb := (s b).property
  rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem close_above (s : Scale) (a b : Key) :
    |(s a).val - ((s b).val + 1)| ≤ 1 ↔ b ≤ a := by
  rw [abs_le, ← s.le_iff_le, Subtype.mk_le_mk]
  have ha := (s a).property
  have hb := (s b).property
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; constructor <;> linarith [ha.2, hb.1]

private theorem close_below (s : Scale) (a b : Key) :
    |(s a).val - ((s b).val - 1)| ≤ 1 ↔ a ≤ b := by
  rw [← close_above s b a, abs_sub_comm (s b).val]
  rw [show (s a).val - ((s b).val - 1) = (s a).val + 1 - (s b).val by ring]

private theorem far_above (s : Scale) (a b : Key) :
    ¬ |(s a).val - ((s b).val + 2)| ≤ 1 := by
  rw [abs_le]
  rintro ⟨h, -⟩
  linarith [(s a).property.2, (s b).property.1]

private theorem far_below (s : Scale) (a b : Key) :
    ¬ |(s a).val - ((s b).val - 2)| ≤ 1 := by
  rw [abs_le]
  rintro ⟨-, h⟩
  linarith [(s a).property.1, (s b).property.2]

private theorem base_near_left (s : Scale) (b : Bool) (x u v : Label) (j : ℕ) :
    Near (basePt s x) (leftPt s b u v j) ↔ x ≠ u := by
  cases b <;>
    simp [Near, basePt, leftPt, cross, close_above, close_below, far_below, key,
      Prod.Lex.toLex_le_toLex]
  grind

private theorem base_near_right (s : Scale) (b : Bool) (x u v : Label) (j : ℕ) :
    Near (basePt s x) (rightPt s b u v j) ↔ x ≠ v := by
  cases b <;>
    simp [Near, basePt, rightPt, cross, close_above, close_below, far_above, key,
      Prod.Lex.toLex_le_toLex] <;> grind

private theorem left_near_right_same (s : Scale) (b : Bool) (u v x y : Label) (i j : ℕ)
    (h : u < x → y ≤ v) :
    Near (leftPt s b u v i) (rightPt s b x y j) ↔ (i ≠ j ∨ u ≠ x ∨ v ≠ y) := by
  have h₁ (a b : Key) : ¬ |(s a).val - 1 - ((s b).val + 1)| ≤ 1 := by
    rw [abs_le]
    rintro ⟨h₁, -⟩
    linarith [(s a).property.2, (s b).property.1]
  have h₂ (a b : Key) : |(s a).val + 1 - ((s b).val + 2)| ≤ 1 ↔ b ≤ a := by
    rw [← close_above s a b]
    rw [show (s a).val + 1 - ((s b).val + 2) = (s a).val - ((s b).val + 1) by ring]
  have h₃ (a b : Key) : |(s a).val - 2 - ((s b).val - 1)| ≤ 1 ↔ b ≤ a := by
    rw [← close_above s a b]
    rw [show (s a).val - 2 - ((s b).val - 1) = (s a).val - ((s b).val + 1) by ring]
  have hx := lt_trichotomy x u
  have hy := lt_trichotomy y v
  have hxy : u < x → ¬ v < y := fun hu => not_lt.mpr (h hu)
  cases b <;> simp only [Near, leftPt, rightPt, cross, Bool.false_eq_true, ite_false, ite_true,
    h₁, h₂, h₃, false_or, key, Prod.Lex.toLex_le_toLex, lt_self_iff_false, true_and,
    toDual_lt_toDual, toDual_inj] <;> grind

private theorem left_near_right_diff (s : Scale) {b c : Bool} (h : b ≠ c) (u v x y : Label)
    (i j : ℕ) : Near (leftPt s b u v i) (rightPt s c x y j) := by
  have he (a b : Key) : |(s a).val + 1 - ((s b).val + 1)| ≤ 1 := by
    simpa using close_pos s a b
  cases b <;> cases c
  · exact (h rfl).elim
  · exact Or.inr (Or.inl (he (key u 1 v (2 * i)) (key y 1 y 0)))
  · exact Or.inl (he (key u 1 v (2 * i)) (key y 1 y 0))
  · exact (h rfl).elim

private theorem left_near_left (s : Scale) (b c : Bool) (u v x y : Label) (i j : ℕ) :
    Near (leftPt s b u v i) (leftPt s c x y j) := by
  right; right
  cases b <;> cases c <;> simpa [leftPt, cross] using
    close_pos s (key v (-1) u (-2 * i - 1)) (key y (-1) x (-2 * j - 1))

private theorem right_near_right (s : Scale) (b c : Bool) (u v x y : Label) (i j : ℕ) :
    Near (rightPt s b u v i) (rightPt s c x y j) := by
  right; right
  cases b <;> cases c <;> simpa [rightPt, cross] using
    close_pos s (key v (-1) u (-2 * i)) (key y (-1) x (-2 * j))

/-- A vertex labelling in which each of the two classes of arcs is antitone. -/
private def Layout (n : ℕ) (es : List Edge) : Prop :=
  ∃ (w : ℕ → Label) (c : Edge → Bool), (∀ i < n, ∀ j < n, w i = w j → i = j) ∧
    ∀ e ∈ es, ∀ f ∈ es, c e = c f → w e.1 < w f.1 → w f.2 ≤ w e.2

private def place (s : Scale) (w : ℕ → Label) (c : Edge → Bool) (n : ℕ) (es : List Edge)
    (i : ℕ) : Point :=
  if i < n then basePt s (w i) else
    let j := (i - n) / 2
    let e := es.getD j (0, 0)
    if (i - n) % 2 = 1 then rightPt s (c e) (w e.1) (w e.2) j
    else leftPt s (c e) (w e.1) (w e.2) j

private theorem place_near (s : Scale) {n i j : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {w : ℕ → Label} {c : Edge → Bool}
    (hw : ∀ i < n, ∀ j < n, w i = w j → i = j)
    (hc : ∀ e ∈ es, ∀ f ∈ es, c e = c f → w e.1 < w f.1 → w f.2 ≤ w e.2)
    (hij : i < j) (hj : j < n + 2 * es.length) :
    Near (place s w c n es i) (place s w c n es j) ↔
      ¬ ((i, j) ∈ twoSubdivisionEdges n es ∨ (j, i) ∈ twoSubdivisionEdges n es) := by
  rw [sAdj_iff hb hij hj]
  by_cases hjn : j < n
  · have hin : i < n := hij.trans hjn
    simp only [place, hin, hjn, ite_true, not_le_of_gt hin, not_le_of_gt hjn, false_and,
      true_and, or_false, not_false_eq_true, iff_true]
    exact Or.inl (close_pos s (key (w i) 0 (w i) 0) (key (w j) 0 (w j) 0))
  have ht : (j - n) / 2 < es.length := by omega
  have hjb := hb _ (List.getElem_mem ht)
  by_cases hin : i < n
  · have he (k : ℕ) (hk : k < n) : w i ≠ w k ↔ k ≠ i :=
      ⟨fun h eq => h (eq ▸ rfl), fun h eq => h (hw i hin k hk eq).symm⟩
    simp only [place, hin, hjn, ite_true, ite_false, List.getD_eq_getElem _ _ ht,
      not_le_of_gt hin, le_of_not_gt hjn, List.getElem?_eq_getElem ht, Option.map_some,
      Option.some.injEq, false_and, true_and, false_or]
    split <;> simp [base_near_left, base_near_right, he _ hjb.1, he _ hjb.2]
  have hr : (i - n) / 2 < es.length := by omega
  have hlr (a b : ℕ) (ha : a < es.length) (hb' : b < es.length) :
      Near (leftPt s (c es[a]) (w es[a].1) (w es[a].2) a)
        (rightPt s (c es[b]) (w es[b].1) (w es[b].2) b) ↔ a ≠ b := by
    by_cases he : c es[a] = c es[b]
    · rw [he, left_near_right_same _ _ _ _ _ _ _ _
        (hc _ (List.getElem_mem ha) _ (List.getElem_mem hb') he)]
      constructor
      · rintro h rfl; simp at h
      · exact Or.inl
    · exact iff_of_true (left_near_right_diff s he _ _ _ _ _ _) (by rintro rfl; exact he rfl)
  simp only [place, hin, hjn, ite_false, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ ht,
    le_of_not_gt hin, true_and, false_and, or_false]
  split_ifs with hi' hj' hj'
  · exact iff_of_true (right_near_right _ _ _ _ _ _ _ _ _) (by omega)
  · rw [near_comm, hlr _ _ ht hr]; omega
  · rw [hlr _ _ hr ht]; omega
  · exact iff_of_true (left_near_left _ _ _ _ _ _ _ _ _) (by omega)

private def track (p : Point) (j : Fin 3) : ℝ :=
  if j = 0 then p.1 else if j = 1 then p.2.1 else p.2.2

/-- With a two-colour antitone layout, the complement of the 2-subdivision is representable. -/
private theorem unitThreeTrack_coSub {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hl : Layout n es) :
    IsUnitMultiTrackIntervalGraph 3 (edgeGraph (n + 2 * es.length)
      (coEdges (n + 2 * es.length) (twoSubdivisionEdges n es))) := by
  obtain ⟨w, c, hw, hc⟩ := hl
  obtain ⟨s⟩ := scale_exists
  let p := place s w c n es
  refine ⟨fun x => track (p x), ?_⟩
  intro x y hxy
  rw [coEdges_adj hxy, ← not_or]
  have ht (a b : Point) : (∃ j, (Set.Icc (track a j) (track a j + 1) ∩
      Set.Icc (track b j) (track b j + 1)).Nonempty) ↔ Near a b := by
    simp only [unitIcc_meet_iff, Fin.exists_fin_succ]
    simp [track, Near]
  rw [ht]
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun h => hxy (Fin.ext h)) with h | h
  · exact (place_near s hb hw hc h y.2).symm
  · rw [near_comm, or_comm]
    exact (place_near s hb hw hc h x.2).symm

/-! ### A longer subdivision

Number the incidences of edge `j` by `2 * j` and `2 * j + 1`. A layer adds one vertex per
incidence. The two arms of each edge meet at a central link in the last layer.
-/

private def width (es : List Edge) := 2 * es.length
private def depth (es : List Edge) := width es + 2
private def total (n : ℕ) (es : List Edge) (t : ℕ) := n + t * width es

private def endpoint (es : List Edge) (i : ℕ) : ℕ :=
  let e := es.getD (i / 2) (0, 0)
  if i % 2 = 1 then e.2 else e.1

private def tip (n : ℕ) (es : List Edge) (r i : ℕ) : ℕ :=
  if r = 0 then endpoint es i else total n es (r - 1) + i

private def stepEdges (n : ℕ) (es : List Edge) (r : ℕ) : List Edge :=
  (List.range (width es)).map fun i => (tip n es r i, tip n es (r + 1) i)

private def arms (n : ℕ) (es : List Edge) (t : ℕ) : List Edge :=
  (List.range t).flatMap (stepEdges n es)

private def middle (n : ℕ) (es : List Edge) (t : ℕ) : List Edge :=
  (List.range es.length).map fun j => (tip n es t (2 * j), tip n es t (2 * j + 1))

private def stretch (n : ℕ) (es : List Edge) (t : ℕ) := arms n es t ++ middle n es t

private theorem tip_succ (n : ℕ) (es : List Edge) (r i : ℕ) :
    tip n es (r + 1) i = total n es r + i := by simp [tip]

private theorem tip_lt {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (r : ℕ) {i : ℕ} (hi : i < width es) : tip n es r i < total n es r := by
  cases r with
  | zero =>
    have he : i / 2 < es.length := by unfold width at hi; omega
    have h := hb _ (List.getElem_mem he)
    simp only [tip, endpoint, total, ite_true, List.getD_eq_getElem _ _ he,
      Nat.zero_mul, Nat.add_zero]
    split <;> omega
  | succ r => rw [tip_succ]; unfold total; rw [Nat.succ_mul]; omega

private theorem mem_arms {n t : ℕ} {es : List Edge} {e : Edge} :
    e ∈ arms n es t ↔ ∃ r < t, ∃ i < width es, (tip n es r i, tip n es (r + 1) i) = e := by
  simp [arms, stepEdges]

private theorem mem_middle {n t : ℕ} {es : List Edge} {e : Edge} :
    e ∈ middle n es t ↔ ∃ j < es.length, (tip n es t (2 * j), tip n es t (2 * j + 1)) = e := by
  simp [middle]

private theorem arms_bounded {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (t : ℕ) : ∀ e ∈ arms n es t, e.1 < total n es t ∧ e.2 < total n es t := by
  intro e he
  obtain ⟨r, hr, i, hi, rfl⟩ := mem_arms.mp he
  have h (s : ℕ) (hs : s ≤ t) : tip n es s i < total n es t :=
    (tip_lt hb s hi).trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  exact ⟨h _ hr.le, h _ hr⟩

private theorem middle_bounded {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (t : ℕ) : ∀ e ∈ middle n es t, e.1 < total n es t ∧ e.2 < total n es t := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := mem_middle.mp he
  exact ⟨tip_lt hb t (by unfold width; omega), tip_lt hb t (by unfold width; omega)⟩

private theorem stretch_bounded {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (t : ℕ) : ∀ e ∈ stretch n es t, e.1 < total n es t ∧ e.2 < total n es t := by
  intro e he
  exact (List.mem_append.mp he).elim (arms_bounded hb t e) (middle_bounded hb t e)

/-! ### The order of the arms

Layers alternate between the two ends of the order, moving inwards. In each layer one
incidence is moved from endpoint order to the order for the central matching. Colour that
one arc separately; every other arc keeps the relative incidence order. The last transition
moves nothing, so the central links can use the second colour.
-/

private abbrev Slot := ℤ ×ₗ ℤ

private def zig (t r : ℕ) (a : Slot) : Label :=
  if r % 2 = 0 then toLex ((r : ℤ) - t, a)
  else toLex ((t : ℤ) - r, toLex (-(ofLex a).1, -(ofLex a).2))

private theorem zig_eq {r q t : ℕ} {a b : Slot} (hr : r ≤ t) (hq : q ≤ t)
    (h : zig t r a = zig t q b) : r = q ∧ a = b := by
  simp only [zig] at h
  split_ifs at h <;> simp only [toLex_inj, Prod.mk.injEq, neg_inj] at h
  · exact ⟨by omega, h.2⟩
  · omega
  · omega
  · exact ⟨by omega, ofLex.injective (Prod.ext h.2.1 h.2.2)⟩

private theorem zig_between {t r q : ℕ} (hr : r < q) (hq : q ≤ t) (a b : Slot) :
    (zig t r a < zig t q b ↔ r % 2 = 0) ∧ (zig t q b < zig t r a ↔ r % 2 = 1) := by
  unfold zig
  split_ifs <;> simp only [Prod.Lex.toLex_lt_toLex] <;> omega

private theorem zig_same (t r : ℕ) (a b : Slot) : zig t r a < zig t r b ↔
    (if r % 2 = 0 then a < b else b < a) := by
  unfold zig
  split
  · simp [Prod.Lex.toLex_lt_toLex]
  · rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, Prod.Lex.lt_iff (x := b)]
    simp [eq_comm]

private def slot (es : List Edge) (r i : ℕ) : Slot :=
  if i + 1 < r then toLex (-1, if i % 2 = 0 then -(i : ℤ) else i)
  else toLex (endpoint es i, if r = 0 then 0 else (i : ℤ))

private theorem slot_inj {es : List Edge} {r i j : ℕ} (hr : r ≠ 0)
    (h : slot es r i = slot es r j) : i = j := by
  simp only [slot, hr, ite_false] at h
  split_ifs at h <;> simp only [toLex_inj, Prod.mk.injEq] at h <;> omega

private theorem slot_step {es : List Edge} {r i j : ℕ}
    (hc : (i + 1 = r) ↔ (j + 1 = r)) (h : slot es r i < slot es r j) :
    ¬ slot es (r + 1) j < slot es (r + 1) i := by
  by_cases hr : r = 0
  · subst r
    simp [slot, Prod.Lex.toLex_lt_toLex] at h ⊢
    omega
  have hi : i + 1 ≠ r := by
    intro h'
    have : i = j := by have := hc.mp h'; omega
    exact lt_irrefl _ (this ▸ h)
  have hj : j + 1 ≠ r := mt hc.mpr hi
  have same (k : ℕ) (hk : k + 1 ≠ r) : slot es (r + 1) k = slot es r k := by
    simp only [slot, show (k + 1 < r + 1) = (k + 1 < r) by simp only [eq_iff_iff]; omega,
      Nat.succ_ne_zero, hr, ite_false]
  rw [same i hi, same j hj]
  exact h.not_gt

private def armLabel (n : ℕ) (es : List Edge) (x : ℕ) : Label :=
  if x < n then zig (depth es) 0 (toLex (x, 0)) else
    let r := (x - n) / width es + 1
    zig (depth es) r (slot es r ((x - n) % width es))

private theorem armLabel_tip {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (r : ℕ) {i : ℕ} (hi : i < width es) :
    armLabel n es (tip n es r i) = zig (depth es) r (slot es r i) := by
  cases r with
  | zero =>
    have h : endpoint es i < n := by simpa [tip, total] using tip_lt hb 0 hi
    simp [armLabel, tip, slot, h]
  | succ r =>
    have hw : 0 < width es := by omega
    have he : total n es r + i - n = i + r * width es := by unfold total; omega
    rw [tip_succ]
    simp only [armLabel, show ¬total n es r + i < n by unfold total; omega, ite_false, he,
      Nat.add_mul_div_right i r hw, Nat.div_eq_of_lt hi, Nat.zero_add, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]

private theorem armLabel_inj {n : ℕ} {es : List Edge} {i j : ℕ}
    (hi : i < total n es (depth es)) (hj : j < total n es (depth es))
    (h : armLabel n es i = armLabel n es j) : i = j := by
  have bound (x : ℕ) (hx : x < total n es (depth es)) (hn : ¬ x < n) :
      (x - n) / width es + 1 ≤ depth es := by
    unfold total at hx
    have hw : 0 < width es := Nat.pos_of_ne_zero (by intro he; rw [he, Nat.mul_zero] at hx; omega)
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    omega
  simp only [armLabel] at h
  split_ifs at h with ha hb hb
  · have h' := (zig_eq (Nat.zero_le _) (Nat.zero_le _) h).2
    simpa using congrArg (fun a : Slot => (ofLex a).1) h'
  · exact (Nat.succ_ne_zero _ (zig_eq (Nat.zero_le _) (bound j hj hb) h).1.symm).elim
  · exact (Nat.succ_ne_zero _ (zig_eq (bound i hi ha) (Nat.zero_le _) h).1).elim
  · obtain ⟨hr, he⟩ := zig_eq (bound i hi ha) (bound j hj hb) h
    rw [hr] at he
    have hm := slot_inj (Nat.succ_ne_zero _) he
    have hd := Nat.succ.inj hr
    have hi' := Nat.mod_add_div (i - n) (width es)
    rw [hm, hd] at hi'
    have := Nat.mod_add_div (j - n) (width es)
    omega

private def armKey (es : List Edge) (r i : ℕ) := zig (depth es) r (slot es r i)

private theorem arm_arm {es : List Edge} {r q i j : ℕ} (hr : r < depth es) (hq : q < depth es)
    (hc : (i + 1 = r) ↔ (j + 1 = q)) (h : armKey es r i < armKey es q j)
    (h' : armKey es (r + 1) i < armKey es (q + 1) j) : False := by
  unfold armKey at h h'
  rcases lt_trichotomy r q with hl | rfl | hl
  · have ha := (zig_between hl hq.le _ _).1.mp h
    have hb := (zig_between (Nat.succ_lt_succ hl) hq _ _).1.mp h'
    omega
  · rw [zig_same] at h h'
    split at h <;> split at h'
    · omega
    · exact slot_step hc h h'
    · exact slot_step hc.symm h h'
    · omega
  · have ha := (zig_between hl hr.le _ _).2.mp h
    have hb := (zig_between (Nat.succ_lt_succ hl) hr _ _).2.mp h'
    omega

private theorem arm_middle {es : List Edge} {r i : ℕ} (hi : i < width es) (hmove : i + 1 = r)
    (a b : ℕ) :
    (armKey es r i < armKey es (depth es) a →
      ¬ armKey es (r + 1) i < armKey es (depth es) b) ∧
    (armKey es (depth es) a < armKey es r i →
      ¬ armKey es (depth es) b < armKey es (r + 1) i) := by
  have hr : r + 1 < depth es := by unfold depth; omega
  have h := zig_between (Nat.lt_of_succ_lt hr) le_rfl (slot es r i) (slot es (depth es) a)
  have h' := zig_between hr le_rfl (slot es (r + 1) i) (slot es (depth es) b)
  unfold armKey
  rw [h.1, h.2, h'.1, h'.2]
  omega

private theorem middle_middle {es : List Edge} {i j : ℕ} (hi : i < es.length) (hj : j < es.length)
    (h : armKey es (depth es) (2 * i) < armKey es (depth es) (2 * j))
    (h' : armKey es (depth es) (2 * i + 1) < armKey es (depth es) (2 * j + 1)) : False := by
  have ha (k : ℕ) (hk : k < es.length) : slot es (depth es) (2 * k) = toLex (-1, -(2 * (k : ℤ))) ∧
      slot es (depth es) (2 * k + 1) = toLex (-1, 2 * (k : ℤ) + 1) := by
    have he : 2 * k + 1 < depth es := by unfold depth width; omega
    have ho : 2 * k + 1 + 1 < depth es := by unfold depth width; omega
    simp [slot, he, ho]
  simp only [armKey, zig_same, (ha i hi).1, (ha i hi).2, (ha j hj).1, (ha j hj).2,
    Prod.Lex.toLex_lt_toLex] at h h'
  split at h <;> split at h' <;> omega

private def Arc (n : ℕ) (es : List Edge) (e : Edge) (b : Bool) : Prop :=
  (∃ r < depth es, ∃ i < width es,
    (tip n es r i, tip n es (r + 1) i) = e ∧ b = decide (i + 1 = r)) ∨
  (∃ j < es.length, (tip n es (depth es) (2 * j), tip n es (depth es) (2 * j + 1)) = e ∧ b = true)

private theorem stretch_layout {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    Layout (total n es (depth es)) (stretch n es (depth es)) := by
  classical
  have ha (e : Edge) : ∃ b, e ∈ stretch n es (depth es) → Arc n es e b := by
    by_cases he : e ∈ stretch n es (depth es)
    · rcases List.mem_append.mp he with h | h
      · obtain ⟨r, hr, i, hi, rfl⟩ := mem_arms.mp h
        exact ⟨_, fun _ => Or.inl ⟨r, hr, i, hi, rfl, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := mem_middle.mp h
        exact ⟨true, fun _ => Or.inr ⟨j, hj, rfl, rfl⟩⟩
    · exact ⟨false, fun h => (he h).elim⟩
  choose c hc using ha
  refine ⟨armLabel n es, c, fun _ hi _ hj => armLabel_inj hi hj, ?_⟩
  intro e he f hf hcol h
  apply le_of_not_gt
  intro h'
  have htip (r i : ℕ) (hi : i < width es) : armLabel n es (tip n es r i) = armKey es r i :=
    armLabel_tip hb r hi
  have heven (j : ℕ) (hj : j < es.length) : 2 * j < width es := by unfold width; omega
  have hodd (j : ℕ) (hj : j < es.length) : 2 * j + 1 < width es := by unfold width; omega
  rcases hc e he with ⟨r, hr, i, hi, rfl, hci⟩ | ⟨i, hi, rfl, hci⟩ <;>
    rcases hc f hf with ⟨q, hq, j, hj, rfl, hcj⟩ | ⟨j, hj, rfl, hcj⟩ <;>
    rw [hci, hcj] at hcol
  · simp only [htip _ _ hi, htip _ _ hj] at h h'
    exact arm_arm hr hq (by simpa using hcol) h h'
  · simp only [htip _ _ hi, htip _ _ (heven j hj), htip _ _ (hodd j hj)] at h h'
    exact (arm_middle hi (of_decide_eq_true hcol) _ _).1 h h'
  · simp only [htip _ _ (heven i hi), htip _ _ (hodd i hi), htip _ _ hj] at h h'
    exact (arm_middle hj (of_decide_eq_true hcol.symm) _ _).2 h h'
  · simp only [htip _ _ (heven i hi), htip _ _ (hodd i hi), htip _ _ (heven j hj),
      htip _ _ (hodd j hj)] at h h'
    exact middle_middle hi hj h h'

private theorem indep_append {a b : List Edge} {I : Finset ℕ} :
    Indep (a ++ b) I ↔ Indep a I ∧ Indep b I := by
  simp only [Indep, List.mem_append, or_imp, forall_and]

private theorem middle_length (n : ℕ) (es : List Edge) (t : ℕ) :
    (middle n es t).length = es.length := by simp [middle]

private theorem middle_at (n : ℕ) (es : List Edge) (t j : ℕ)
    (hj : j < (middle n es t).length) :
    (middle n es t)[j] = (tip n es t (2 * j), tip n es t (2 * j + 1)) := by simp [middle]

private theorem stretch_zero (n : ℕ) (es : List Edge) : stretch n es 0 = es := by
  simp only [stretch, arms, List.range_zero, List.flatMap_nil, List.nil_append]
  apply List.ext_getElem (middle_length _ _ _)
  intro j hj hj'
  rw [middle_at]
  have hd : (2 * j + 1)/2 = j := by omega
  simp [tip, endpoint, hd, List.getElem?_eq_getElem hj']

/-- Adding a layer subdivides the central links twice, leaving the arms untouched. -/
private theorem stretch_succ {n t : ℕ} {es : List Edge} {I : Finset ℕ} :
    Indep (stretch n es (t + 1)) I ↔ Indep (arms n es t) I ∧
      Indep (twoSubdivisionEdges (total n es t) (middle n es t)) I := by
  have he : arms n es (t + 1) = arms n es t ++ stepEdges n es t := by
    simp [arms, List.range_succ]
  rw [stretch, he, indep_append, indep_append, and_assoc]
  refine and_congr_right fun _ => ?_
  have step (i : ℕ) (hi : i < width es) :
      (tip n es t i, total n es t + i) ∈ stepEdges n es t :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [tip_succ]⟩
  constructor
  · rintro ⟨hs, hm⟩ e he'
    obtain ⟨j, hj, h⟩ := mem_sub.mp he'
    rw [middle_at] at h
    rw [middle_length] at hj
    rcases h with rfl | rfl | rfl
    · exact hs _ (step (2 * j) (by unfold width; omega))
    · have h := hm _ (mem_middle.mpr ⟨j, hj, rfl⟩)
      simpa only [tip_succ, ← Nat.add_assoc] using h
    · have h := hs _ (step (2 * j + 1) (by unfold width; omega))
      rw [← Nat.add_assoc] at h
      exact fun p => h p.symm
  · intro hs
    constructor
    · intro e he'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he'
      rw [List.mem_range, width] at hi
      have hj : i / 2 < (middle n es t).length := by rw [middle_length]; omega
      rw [tip_succ]
      rcases Nat.even_or_odd i with ⟨j, hj'⟩ | ⟨j, hj'⟩
      · have hjm : j < (middle n es t).length := by omega
        rw [show i = 2 * j by omega]
        apply hs
        exact mem_sub.mpr ⟨j, hjm, Or.inl (by rw [middle_at])⟩
      · have hjm : j < (middle n es t).length := by omega
        rw [hj', ← Nat.add_assoc]
        exact fun p => hs _ (mem_sub.mpr ⟨j, hjm, Or.inr (Or.inr (by rw [middle_at]))⟩) p.symm
    · intro e he'
      obtain ⟨j, hj, rfl⟩ := mem_middle.mp he'
      rw [tip_succ, tip_succ, ← Nat.add_assoc]
      exact hs _ (mem_sub.mpr ⟨j, by rwa [middle_length], Or.inr (Or.inl rfl)⟩)

private theorem stretch_correct {n k : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (t : ℕ) :
    (∃ I : Finset ℕ, Indep (stretch n es t) I ∧ (∀ v ∈ I, v < total n es t) ∧
      k + t * es.length ≤ I.card) ↔
      ∃ I : Finset ℕ, Indep es I ∧ (∀ v ∈ I, v < n) ∧ k ≤ I.card := by
  induction t with
  | zero => simp [stretch_zero, total]
  | succ t ih =>
    rw [← ih]
    have ht : total n es (t + 1) = total n es t + 2 * (middle n es t).length := by
      rw [middle_length, total, total, Nat.succ_mul, width, Nat.add_assoc]
    simp only [stretch_succ, ht, Nat.succ_mul t es.length]
    constructor
    · rintro ⟨J, ⟨ha, hs⟩, hJ, hk⟩
      obtain ⟨I, hm, hI, hc, hsub⟩ := indep_of_indep_sub hs hJ
      rw [middle_length] at hc
      exact ⟨I, indep_append.mpr ⟨fun e he h => ha e he ⟨hsub h.1, hsub h.2⟩, hm⟩, hI, by omega⟩
    · rintro ⟨I, hs, hI, hk⟩
      obtain ⟨ha, hm⟩ := indep_append.mp hs
      obtain ⟨J, hJ, hJn, hc, hsub⟩ := indep_sub_of_indep (middle_bounded hb t) hm hI
      rw [middle_length] at hc
      refine ⟨J, ⟨?_, hJ⟩, hJn, by omega⟩
      intro e he h
      have hlt := arms_bounded hb t e he
      exact ha e he ⟨hsub _ h.1 hlt.1, hsub _ h.2 hlt.2⟩

/-! ### The reduction -/

/-- The graph transform: from a source graph `(n, es)` and bound `k`, the complement of the
2-subdivision with bound `k + |es|`. A zero output bound gives a one-vertex yes-instance. -/
private def transform (i : ℕ × List (ℕ × ℕ) × ℕ) : CliqueUnitThreeTrackInstance :=
  if i.2.2 + i.2.1.length = 0 then (1, [], 1) else
    (i.1 + 2 * i.2.1.length,
      coEdges (i.1 + 2 * i.2.1.length) (twoSubdivisionEdges i.1 i.2.1), i.2.2 + i.2.1.length)

private theorem sub_loopless {n : ℕ} {es : List (ℕ × ℕ)} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ e ∈ twoSubdivisionEdges n es, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨j, hj, h⟩ := mem_sub.mp he
  have := hb _ (List.getElem_mem hj)
  rcases h with rfl | rfl | rfl <;> dsimp only <;> omega

open Classical in
/-- Correctness of the final subdivision and complementation. -/
private theorem transform_correct {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hl : Layout n es) :
    cliqueUnitThreeTrackDec (MetaMathlibExt.BitstringEncoding.bitEncode (transform (n, es, k))) =
      decide (∃ I : Finset ℕ, Indep es I ∧ (∀ v ∈ I, v < n) ∧ k ≤ I.card) := by
  classical
  unfold cliqueUnitThreeTrackDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only
  congr 1
  apply propext
  unfold transform
  split_ifs with h0
  · dsimp only at h0
    have hk : k = 0 := by omega
    subst hk
    exact iff_of_true ⟨⟨⟨List.nodup_nil, by simp⟩, unitThreeTrack_one, by decide, le_rfl⟩,
      Finset.univ, by simp, by simp⟩
      ⟨∅, fun _ _ h => by simp at h, by simp, by simp⟩
  · dsimp only at h0 ⊢
    simp only [WellFormed, CliqueUnitThreeTrackFeasible, Graph]
    rw [clique_iff_indep (sub_loopless hb)]
    constructor
    · rintro ⟨-, J, hJ, hJN, hK⟩
      obtain ⟨I, hI, hIn, hc, -⟩ := indep_of_indep_sub hJ hJN
      exact ⟨I, hI, hIn, by omega⟩
    · rintro ⟨I, hI, hIn, hk⟩
      obtain ⟨J, hJ, hJN, hc, -⟩ := indep_sub_of_indep hb hI hIn
      have hIc : I.card ≤ n := by
        simpa using Finset.card_le_card (s := I) (t := Finset.range n)
          (fun v hv => Finset.mem_range.mpr (hIn v hv))
      refine ⟨⟨coEdges_simple _ _, unitThreeTrack_coSub hb hl, by omega, by omega⟩,
        J, hJ, hJN, by omega⟩

/-! ### The source instance -/

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits mem_edges
  edge_increasing)
open Cslib.Complexity.Karp (decodeKG encodeKG flipKG reduceClique toGraph adjBits indSetDec)

/-- Independent sets of `k` or more vertices in the pair-bit graph are the independent sets of
its edge list. -/
private theorem exists_indep_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔
      ∃ I : Finset ℕ, Indep (edgesOfBits n bits) I ∧ (∀ v ∈ I, v < n) ∧ k ≤ I.card := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map Fin.valEmbedding, ?_, ?_, by rw [Finset.card_map, hs.card_eq]⟩
    · rintro ⟨a, b⟩ he ⟨h1, h2⟩
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at h1 h2
      obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨y, hy, rfl⟩ := h2
      obtain ⟨hlt, hlt2⟩ := edge_increasing he
      have hadj := (mem_edges hb hlt hlt2).mp he
      have hxy : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt
      exact hs.isIndepSet hx hy hxy ⟨hxy, hadj⟩
    · intro v hv
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hv
      obtain ⟨x, -, rfl⟩ := hv
      exact x.2
  · rintro ⟨I, hI, hIn, hk⟩
    obtain ⟨I', hsub, hcard⟩ := Finset.exists_subset_card_eq hk
    let s : Finset (Fin n) := Finset.univ.filter fun x => (x : ℕ) ∈ I'
    have hmap : s.map Fin.valEmbedding = I' := by
      ext v
      simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hv => ⟨⟨v, hIn v (hsub hv)⟩, hv, rfl⟩⟩
    refine ⟨s, ⟨?_, ?_⟩⟩
    · intro x hx y hy hxy hadj
      simp only [s, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have hne : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact hI _ ((mem_edges hb h y.2).mpr hadj.2) ⟨hsub hx, hsub hy⟩
      · have hadj' : adjBits n bits y x = true := by
          rw [adjBits, min_comm, max_comm]; exact hadj.2
        exact hI _ ((mem_edges hb h x.2).mpr hadj') ⟨hsub hy, hsub hx⟩
    · rw [← Finset.card_map Fin.valEmbedding, hmap, hcard]

/-- The source reduction from SAT to an edge-list independent-set instance: Karp's CLIQUE
instance, complemented to INDEPENDENT-SET, read as an edge list. -/
private def source (x : List Bool) : ℕ × List (ℕ × ℕ) × ℕ :=
  let no : ℕ × List Edge × ℕ := (0, [], 1)
  match decodeKG (flipKG (reduceClique x)) with
  | none => no
  | some (k, n, bits) => if bits.length = (pairs n).length then (n, edgesOfBits n bits, k) else no

/-- The source edges are in range and the independent-set instance decides SAT. -/
private theorem source_correct (x : List Bool) :
    (∀ e ∈ (source x).2.1, e.1 < (source x).1 ∧ e.2 < (source x).1) ∧
    (Cslib.CookLevin.satDec x = true ↔ ∃ I : Finset ℕ, Indep (source x).2.1 I ∧
      (∀ v ∈ I, v < (source x).1) ∧ (source x).2.2 ≤ I.card) := by
  classical
  have hsat : Cslib.CookLevin.satDec x = indSetDec (flipKG (reduceClique x)) := by
    rw [Cslib.Complexity.Karp.satDec_eq_cliqueDec_reduceClique,
      Cslib.Complexity.Karp.cliqueDec_eq_indSetDec_flipKG]
  unfold source
  generalize flipKG (reduceClique x) = y at hsat ⊢
  have hno : (∀ k n bits, decodeKG y = some (k, n, bits) → bits.length ≠ (pairs n).length) →
      Cslib.CookLevin.satDec x = false := by
    intro h
    rw [hsat]
    unfold indSetDec Cslib.Complexity.Karp.kgDec
    rw [decide_eq_false_iff_not]
    rintro ⟨k, n, bits, he, hl, -⟩
    exact h k n bits (Cslib.Complexity.Karp.decodeKG_eq_some_iff.mpr he.symm) hl
  have hempty : ¬ ∃ I : Finset ℕ, Indep ([] : List (ℕ × ℕ)) I ∧ (∀ v ∈ I, v < 0) ∧ 1 ≤ I.card := by
    rintro ⟨I, -, hI, hc⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hc
    exact absurd (hI v hv) (Nat.not_lt_zero v)
  cases hd : decodeKG y with
  | none =>
    simp only
    refine ⟨by simp, ?_⟩
    rw [hno (fun k n bits h => by simp [hd] at h)]
    exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h hempty⟩
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    simp only
    split_ifs with hl
    · refine ⟨fun e he => ?_, ?_⟩
      · obtain ⟨hlt, hb⟩ := edge_increasing he
        exact ⟨hlt.trans hb, hb⟩
      · rw [hsat, ← exists_indep_iff hl]
        have hy := Cslib.Complexity.Karp.decodeKG_eq_some_iff.mp hd
        unfold indSetDec Cslib.Complexity.Karp.kgDec
        rw [decide_eq_true_iff]
        constructor
        · rintro ⟨k', n', bits', he, -, hs⟩
          rw [hy] at he
          have := Cslib.Complexity.Karp.decodeKG_encodeKG k' n' bits'
          rw [he, Cslib.Complexity.Karp.decodeKG_encodeKG] at this
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl, rfl⟩ := this
          exact hs
        · intro hs
          exact ⟨k, n, bits, hy.symm, hl, hs⟩
    · refine ⟨by simp, ?_⟩
      rw [hno (fun k' n' bits' h => by
        rw [hd] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact hl)]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h hempty⟩

private def stretchIn (i : ℕ × List Edge × ℕ) : ℕ × List Edge × ℕ :=
  let t := depth i.2.1
  (total i.1 i.2.1 t, stretch i.1 i.2.1 t, i.2.2 + t * i.2.1.length)

private def reduce (x : List Bool) : List Bool :=
  MetaMathlibExt.BitstringEncoding.bitEncode (transform (stretchIn (source x)))

private theorem reduce_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = cliqueUnitThreeTrackDec (reduce x) := by
  classical
  obtain ⟨hb, h3⟩ := source_correct x
  unfold reduce
  generalize source x = src at hb h3 ⊢
  obtain ⟨n, es, k⟩ := src
  dsimp only at hb
  simp only [stretchIn]
  rw [transform_correct (stretch_bounded hb _) (stretch_layout hb)]
  exact Bool.eq_iff_iff.mpr (h3.trans ((stretch_correct hb _).symm.trans decide_eq_true_iff.symm))

/-! ### Polynomial time -/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding (PolyCount polyFlatMapRange)
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Computability (encodeNat decodeNat)

private abbrev Bits := List Bool

/-- `b` without its first `|a|` bits. -/
private def dropLen (a b : Bits) : Bits := b.drop a.length

private theorem polyDropLen {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => dropLen (a s) (b s)) :=
  (polyPair ha hb).comp (PolyTime.dropU (α := Bool))

/-- Every other bit, as zeros: `⌊|x| / 2⌋` zeros. -/
private def halfU : Bits → Bits :=
  scan (fun q (_ : Bool) => (!q, if q then [false] else [])) (fun _ => []) false

private theorem halfU_eq_aux (q : Bool) (x : Bits) :
    scan (fun q (_ : Bool) => (!q, if q then [false] else [])) (fun _ => []) q x =
      List.replicate ((x.length + if q then 1 else 0) / 2) false := by
  induction x generalizing q with
  | nil => cases q <;> rfl
  | cons b x ih =>
    simp only [scan, ih, List.length_cons]
    cases q
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      rw [show (x.length + 1 + 1) / 2 = x.length / 2 + 1 by omega, List.replicate_succ]
      rfl

private theorem halfU_eq (x : Bits) : halfU x = List.replicate (x.length / 2) false := by
  rw [halfU, halfU_eq_aux]; simp

private theorem polyHalfU : IsPolyTime halfU := polyScan _ _ _

/-- Whether `|x|` is odd. -/
private def oddB (x : Bits) : Bool :=
  (scan (fun q (_ : Bool) => (!q, [])) (fun q => [q]) false x).headD false

private theorem oddB_aux (q : Bool) (x : Bits) :
    scan (fun q (_ : Bool) => (!q, [])) (fun q => [q]) q x =
      [decide ((x.length + if q then 1 else 0) % 2 = 1)] := by
  induction x generalizing q with
  | nil => cases q <;> rfl
  | cons b x ih =>
    simp only [scan, ih, List.length_cons, List.nil_append]
    cases q <;> simp; omega

private theorem oddB_eq (x : Bits) : oddB x = decide (x.length % 2 = 1) := by
  simp [oddB, oddB_aux]

private theorem polyOddB : IsPolyTime oddB := polyHead (polyScan _ _ _)

/-- The binary code of `|x|`. -/
private theorem polyBinLen {a : Bits → Bits} (ha : IsPolyTime a) :
    IsPolyTime (fun s => encodeNat (a s).length) :=
  (ha.comp PolyTime.length).comp PolyTime.natBits

private theorem polyEqL {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide (a s = b s)) :=
  (polyPair ha hb).comp MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP.polyListEq

/-! ### One emitted pair

Layout: `δ(0^{j'}) δ(0^i) δ(0^N) δ(0^n) ⟨es⟩`, with `j = N - 1 - j'`. -/

private def gj (s : Bits) : Bits := firstFrame s
private def gi (s : Bits) : Bits := firstFrame (afterFrame s)
private def gN (s : Bits) : Bits := firstFrame (afterFrame (afterFrame s))
private def gn (s : Bits) : Bits := firstFrame (afterFrame (afterFrame (afterFrame s)))
private def ges (s : Bits) : Bits := afterFrame (afterFrame (afterFrame (afterFrame s)))
private def gjU (s : Bits) : Bits := dropLen (false :: gj s) (gN s)

/-- The edge-list entry at index `⌊(j - n) / 2⌋`. -/
private def gent (s : Bits) : Bits :=
  frameAt (encodeNat (halfU (dropLen (gn s) (gjU s))).length) (ges s)

/-- The test that `{i, j}` (with `i < j`) is an edge of the 2-subdivision. -/
private def condS (s : Bits) : Bool :=
  ((dropLen (gi s) (gn s)).isEmpty && decide (dropLen (gi s) (gjU s) = [false]) &&
      !oddB (dropLen (gn s) (gi s))) ||
    (!(dropLen (gi s) (gn s)).isEmpty && (dropLen (gjU s) (gn s)).isEmpty &&
      (if oddB (dropLen (gn s) (gjU s)) then
        decide (decodeNat (afterFrame (gent s)) = decodeNat (encodeNat (gi s).length))
      else decide (decodeNat (firstFrame (gent s)) = decodeNat (encodeNat (gi s).length))))

/-- The code of the pair `(i, j)` when `i < j` and it is no edge of the 2-subdivision. -/
private def emitE (s : Bits) : Bits :=
  if !(dropLen (gi s) (gjU s)).isEmpty && !condS s then
    delimit (delimit (encodeNat (gi s).length) ++ encodeNat (gjU s).length)
  else []

private theorem polyEmitE : IsPolyTime emitE := by
  have hj : IsPolyTime gj := polyFirstFrame
  have h1 : IsPolyTime afterFrame := polyAfterFrame
  have h2 : IsPolyTime (fun s => afterFrame (afterFrame s)) := h1.comp polyAfterFrame
  have h3 : IsPolyTime (fun s => afterFrame (afterFrame (afterFrame s))) := h2.comp polyAfterFrame
  have hi : IsPolyTime gi := h1.comp polyFirstFrame
  have hN : IsPolyTime gN := h2.comp polyFirstFrame
  have hn : IsPolyTime gn := h3.comp polyFirstFrame
  have hes : IsPolyTime ges := h3.comp polyAfterFrame
  have hjU : IsPolyTime gjU := polyDropLen (polyAppend (polyConst [false]) hj) hN
  have hent : IsPolyTime gent :=
    polyFrameAt (polyBinLen ((polyDropLen hn hjU).comp polyHalfU)) hes
  have hiB := polyBinLen hi
  have hcond : IsPolyTime condS := by
    refine .combine or (.combine and (.combine and ((polyDropLen hi hn).comp polyIsEmpty)
      (polyEqL (polyDropLen hi hjU) (polyConst [false])))
      (polyNotB ((polyDropLen hn hi).comp polyOddB)))
      (.combine and (.combine and (polyNotB ((polyDropLen hi hn).comp polyIsEmpty))
        ((polyDropLen hjU hn).comp polyIsEmpty))
        (polyIteB ((polyDropLen hn hjU).comp polyOddB)
          (polyNatEq (hent.comp polyAfterFrame) hiB)
          (polyNatEq (hent.comp polyFirstFrame) hiB)))
  exact polyIte (.combine and (polyNotB ((polyDropLen hi hjU).comp polyIsEmpty)) (polyNotB hcond))
    ((polyAppend (hiB.comp polyDelimit) (polyBinLen hjU)).comp polyDelimit)
    (polyConst [])

/-! ### All emitted pairs -/

/-- Row `i`: the pairs `(i, N - 1 - j')` for `j' < N`, on `δ(0^i) ctx`. -/
private def innerE (s : Bits) : Bits :=
  (List.range (firstFrame (afterFrame s)).length).flatMap fun j' =>
    emitE (delimit (List.replicate j' false) ++ s)

private theorem polyInnerE : IsPolyTime innerE := by
  have hn : IsPolyTime (fun s => List.replicate (firstFrame (afterFrame s)).length false) :=
    PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hf : IsPolyTime (fun s => emitE (delimit (List.replicate (firstFrame s).length false) ++
      afterFrame s)) :=
    (polyPack (PolyCount.length polyFirstFrame) polyAfterFrame).comp polyEmitE
  exact polyFlatMapRange (f := fun s j' => emitE (delimit (List.replicate j' false) ++ s)) hn hf

/-- All rows, on `ctx = δ(0^N) δ(0^n) ⟨es⟩`. -/
private def allE (ctx : Bits) : Bits :=
  (List.range (firstFrame ctx).length).flatMap fun i =>
    innerE (delimit (List.replicate i false) ++ ctx)

private theorem polyAllE : IsPolyTime allE := by
  have hn : IsPolyTime (fun s => List.replicate (firstFrame s).length false) :=
    PolyCount.length polyFirstFrame
  have hf : IsPolyTime (fun s => innerE (delimit (List.replicate (firstFrame s).length false) ++
      afterFrame s)) :=
    (polyPack (PolyCount.length polyFirstFrame) polyAfterFrame).comp polyInnerE
  exact polyFlatMapRange (f := fun s i => innerE (delimit (List.replicate i false) ++ s)) hn hf

/-! ### Correctness of one emitted pair -/
private theorem rep_eq_single (k : ℕ) : (List.replicate k false = [false]) ↔ k = 1 := by
  rcases k with _ | _ | k <;> simp [List.replicate_succ]

private theorem dropLen_rep (a b : ℕ) : dropLen (List.replicate a false) (List.replicate b false) =
    List.replicate (b - a) false := by
  simp [dropLen, List.drop_replicate]

private theorem gent_fields {es : List (ℕ × ℕ)} {t : ℕ} (ht : t < es.length) :
    decodeNat (firstFrame (frameAt (encodeNat t) (bitEncode es))) = es[t].1 ∧
      decodeNat (afterFrame (frameAt (encodeNat t) (bitEncode es))) = es[t].2 := by
  have h := frameAt_decode (bitDecode_bitEncode es) (j := encodeNat t)
    (by rw [Computability.decode_encodeNat]; exact ht)
  simp only [Computability.decode_encodeNat] at h
  obtain ⟨h1, h2⟩ := decode_pair_fields (a := es[t].1) (b := es[t].2) h
  exact ⟨PolyTime.decodeNat_of_decode h1, PolyTime.decodeNat_of_decode h2⟩

/-- On a well-formed layout, `emitE` emits the code of `(i, j)` exactly when `i < j` and `{i, j}`
is no edge of the 2-subdivision, where `j = N - 1 - j'`. -/
private theorem emitE_eq {N n i j' : ℕ} {es : List (ℕ × ℕ)} (hN : N = n + 2 * es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hj' : j' < N) :
    emitE (delimit (List.replicate j' false) ++ (delimit (List.replicate i false) ++
      (delimit (List.replicate N false) ++ (delimit (List.replicate n false) ++ bitEncode es)))) =
    if i < N - 1 - j' ∧ (i, N - 1 - j') ∉ twoSubdivisionEdges n es ∧
        (N - 1 - j', i) ∉ twoSubdivisionEdges n es then
      delimit (bitEncode (i, N - 1 - j')) else [] := by
  have hjU : List.drop (j' + 1) (List.replicate N false) = List.replicate (N - 1 - j') false := by
    rw [List.drop_replicate]; congr 1; omega
  simp only [emitE, condS, gent, gi, gj, gN, gn, ges, gjU, firstFrame_delimit, afterFrame_delimit]
  simp only [dropLen, List.length_cons, List.length_replicate, hjU]
  simp only [List.drop_replicate, List.length_replicate, List.isEmpty_replicate, oddB_eq, halfU_eq,
    Computability.decode_encodeNat, rep_eq_single]
  set j := N - 1 - j' with hj
  have hjN : j < n + 2 * es.length := by omega
  have henc : bitEncode (i, j) = delimit (encodeNat i) ++ encodeNat j := rfl
  rw [henc]
  by_cases hij : i < j
  · have hS := sAdj_iff hb hij hjN
    refine if_congr ?_ rfl rfl
    rw [← not_or, hS]
    by_cases hnj : n ≤ j
    · have ht : (j - n) / 2 < es.length := by omega
      obtain ⟨hf1, hf2⟩ := gent_fields (es := es) ht
      rw [hf1, hf2, List.getElem?_eq_getElem ht]
      simp only [Option.map_some, Option.some.injEq]
      generalize es[(j - n) / 2].1 = a
      generalize es[(j - n) / 2].2 = b
      have e1 : (j - i = 0) = False := by simp only [eq_iff_iff, iff_false]; omega
      have e5 : (n - j = 0) = True := by simp only [eq_iff_iff, iff_true]; omega
      have e2 : (n - i = 0) = (n ≤ i) := by simp only [eq_iff_iff]; omega
      have e4 : ((i - n) % 2 = 1) = ¬ ((i - n) % 2 = 0) := by simp only [eq_iff_iff]; omega
      have e9 : (i < n) = ¬ (n ≤ i) := by simp only [eq_iff_iff]; omega
      simp only [e1, e5, e2, e4, e9, hnj, true_and]
      by_cases h2 : n ≤ i <;> by_cases h3 : j - i = 1 <;> by_cases h4 : (i - n) % 2 = 0 <;>
        by_cases h6 : (j - n) % 2 = 1 <;> by_cases h7 : b = i <;> by_cases h8 : a = i <;>
        simp [h2, h3, h4, h6, h7, h8, hij]
    · have e1 : (j - i = 0) = False := by simp only [eq_iff_iff, iff_false]; omega
      have e5 : (n - j = 0) = False := by simp only [eq_iff_iff, iff_false]; omega
      simp only [e1, e5, hnj, false_and, and_false, or_false, decide_false, Bool.false_and,
        Bool.and_false, Bool.or_false, Bool.not_false, Bool.true_and]
      by_cases h2 : n ≤ i <;> by_cases h3 : j - i = 1 <;> by_cases h4 : (i - n) % 2 = 0 <;>
        simp [h2, h3, h4, hij] <;> omega
  · have hz : j - i = 0 := by omega
    simp [hz, hij]

/-! ### The emitted list is the complement edge list -/

private theorem flatMap_filter_eq {α β : Type} (L : List α) (Q : α → Bool) (g : α → List β) :
    (L.filter Q).flatMap g = L.flatMap (fun x => if Q x then g x else []) := by
  induction L <;> simp_all [List.filter]
  split <;> simp_all

private theorem reverse_range_eq (N : ℕ) :
    (List.range N).reverse = (List.range N).map (N - 1 - ·) := by
  conv_lhs => rw [List.range_eq_range', List.reverse_range']
  simp

private theorem allE_eq {N n : ℕ} {es : List (ℕ × ℕ)} (hN : N = n + 2 * es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    allE (delimit (List.replicate N false) ++ (delimit (List.replicate n false) ++ bitEncode es)) =
      bitEncode (coEdges N (twoSubdivisionEdges n es)) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap (coEdges N _), coEdges,
    flatMap_filter_eq, pairs, List.flatMap_assoc]
  simp only [allE, innerE, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.flatMap_map, flatMap_filter_eq, reverse_range_eq, List.flatMap_map]
  refine List.flatMap_congr fun j' hj' => ?_
  rw [List.mem_range] at hj'
  rw [emitE_eq hN hb hj']
  simp only [Prod.swap_prod_mk]
  by_cases h1 : i < N - 1 - j' <;> simp [h1]

/-! ### The reduction on bit strings -/

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks marksStep frameMarks_frames)

/-- Reads the first unary block of `1^k 0 1^n 0 b` as `0^k`. -/
private def firstStep : Bool → Bool → Bool × Bits
  | false, true => (false, [false])
  | false, false => (true, [])
  | true, _ => (true, [])

private def firstU : Bits → Bits := scan firstStep (fun _ => []) false

/-- Reads the second unary block of `1^k 0 1^n 0 b` as `0^n`. -/
private def secondStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [false])
  | 1, false => (2, [])
  | 2, _ => (2, [])

private def secondU : Bits → Bits := scan secondStep (fun _ => []) 0

private theorem firstU_encodeKG (k n : ℕ) (bits : Bits) :
    firstU (encodeKG k n bits) = List.replicate k false := by
  have hdone (r : Bits) : scan firstStep (fun _ => []) true r = [] := by
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, firstStep, ih]
  unfold firstU encodeKG
  induction k with
  | zero => simp [scan, firstStep, hdone]
  | succ k ih => simp [List.replicate_succ, scan, firstStep, ih]

private theorem secondU_encodeKG (k n : ℕ) (bits : Bits) :
    secondU (encodeKG k n bits) = List.replicate n false := by
  have hdone (r : Bits) : scan secondStep (fun _ => []) 2 r = [] := by
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, secondStep, ih]
  have hmid (n : ℕ) (r : Bits) :
      scan secondStep (fun _ => []) 1 (List.replicate n true ++ false :: r) =
        List.replicate n false := by
    induction n with
    | zero => simp [scan, secondStep, hdone]
    | succ n ih => simp [List.replicate_succ, scan, secondStep, ih]
  unfold secondU encodeKG
  induction k with
  | zero => simp [scan, secondStep, hmid]
  | succ k ih => simp [List.replicate_succ, scan, secondStep, ih]

private def esOf (y : Bits) : Bits := firstFrame (afterFrame (cliqueToDensest y))

/-! ### Unary arithmetic and the longer subdivision -/

private theorem restCount {a : Bits → ℕ} (ha : PolyCount a) :
    PolyCount (fun x => a (afterFrame x)) :=
  polyAfterFrame.comp ha

private theorem predCount {a : Bits → ℕ} (ha : PolyCount a) : PolyCount (fun x => a x - 1) := by
  unfold PolyCount at *
  refine PolyTime.of_eq (ha.comp polyTail) fun x => ?_
  simp

private theorem halfCount {a : Bits → ℕ} (ha : PolyCount a) : PolyCount (fun x => a x / 2) := by
  unfold PolyCount at *
  refine PolyTime.of_eq (ha.comp polyHalfU) fun x => ?_
  simp [halfU_eq]

private theorem oddCount {a : Bits → ℕ} (ha : PolyCount a) :
    IsPolyTime (fun x => decide (a x % 2 = 1)) := by
  unfold PolyCount at ha
  refine PolyTime.of_eq (ha.comp polyOddB) fun x => ?_
  simp [oddB_eq]

private def countE (xs : Bits) : ℕ := (frameMarks xs).length

private theorem polyCountE {xs : Bits → Bits} (hx : IsPolyTime xs) :
    PolyCount (fun s => countE (xs s)) :=
  PolyCount.length (hx.comp (polyScan marksStep (fun _ => []) false))

private theorem countE_eq (es : List Edge) : countE (bitEncode es) = es.length := by
  change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
  simpa only [List.length_replicate, List.length_map] using
    congrArg List.length (frameMarks_frames (es.map bitEncode))

private def tipBits (n w r i : ℕ) (xs : Bits) : Bits :=
  if r = 0 then
    let e := frameAt (encodeNat (i / 2)) xs
    if i % 2 = 1 then afterFrame e else firstFrame e
  else encodeNat (n + (r - 1) * w + i)

private theorem polyTip {n w r i : Bits → ℕ} {xs : Bits → Bits}
    (hn : PolyCount n) (hw : PolyCount w) (hr : PolyCount r) (hi : PolyCount i)
    (hx : IsPolyTime xs) :
    IsPolyTime fun s => tipBits (n s) (w s) (r s) (i s) (xs s) := by
  have he := polyFrameAt (halfCount hi).binary hx
  have h := polyIte (hr.eq (.const 0))
    (polyIte (oddCount hi) (he.comp polyAfterFrame) (he.comp polyFirstFrame))
    ((hn.add ((predCount hr).mul hw)).add hi).binary
  simpa only [tipBits, Function.comp_def, decide_eq_true_eq, BinaryNatEncoding.bitEncode_nat]
    using h

private theorem tipBits_eq (n r : ℕ) {es : List Edge} {i : ℕ} (hi : i < width es) :
    tipBits n (width es) r i (bitEncode es) = bitEncode (tip n es r i) := by
  have hj : i / 2 < es.length := by unfold width at hi; omega
  have he : frameAt (encodeNat (i / 2)) (bitEncode es) = bitEncode es[i / 2] := by
    rw [frameAt, show bitEncode es = ((es.map bitEncode).map delimit).flatten from rfl,
      undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
    simp [List.getElem?_eq_getElem hj]
  unfold tipBits tip
  split
  · rw [he]
    simp only [endpoint, List.getD_eq_getElem _ _ hj,
      show bitEncode es[i / 2] = delimit (bitEncode es[i / 2].1) ++ bitEncode es[i / 2].2 from rfl,
      firstFrame_delimit, afterFrame_delimit]
    split <;> rfl
  · rfl

private def arcBits (a b : Bits) : Bits := delimit (delimit a ++ b)

private theorem polyArcBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => arcBits (a s) (b s) := (polyPack ha hb).comp polyDelimit

private def layerBits (n w r : ℕ) (xs : Bits) : Bits :=
  (List.range w).flatMap fun i => arcBits (tipBits n w r i xs) (tipBits n w (r + 1) i xs)

private theorem polyLayerBits {n w r : Bits → ℕ} {xs : Bits → Bits}
    (hn : PolyCount n) (hw : PolyCount w) (hr : PolyCount r) (hx : IsPolyTime xs) :
    IsPolyTime fun s => layerBits (n s) (w s) (r s) (xs s) := by
  refine polyFlatMapRange (f := fun s i => arcBits (tipBits (n s) (w s) (r s) i (xs s))
    (tipBits (n s) (w s) (r s + 1) i (xs s))) hw ?_
  have hi := PolyCount.length polyFirstFrame
  have hp {r : Bits → ℕ} (h : PolyCount r) := polyTip (restCount hn) (restCount hw) h
    (i := fun s => (firstFrame s).length) (xs := fun s => xs (afterFrame s))
  exact polyArcBits (hp (restCount hr) hi (polyAfterFrame.comp hx))
    (hp ((restCount hr).add (.const 1)) hi (polyAfterFrame.comp hx))

private def stretchBits (n m : ℕ) (xs : Bits) : Bits :=
  let w := 2 * m
  let t := w + 2
  (List.range t).flatMap (fun r => layerBits n w r xs) ++
    (List.range m).flatMap fun j =>
      arcBits (tipBits n w t (2 * j) xs) (tipBits n w t (2 * j + 1) xs)

private theorem polyStretchBits {n m : Bits → ℕ} {xs : Bits → Bits}
    (hn : PolyCount n) (hm : PolyCount m) (hx : IsPolyTime xs) :
    IsPolyTime fun s => stretchBits (n s) (m s) (xs s) := by
  have hw := (PolyCount.const 2).mul hm
  have ht := hw.add (.const 2)
  have hi := PolyCount.length polyFirstFrame
  have hj := (PolyCount.const 2).mul hi
  have tipAt {i : Bits → ℕ} (h : PolyCount i) :=
    polyTip (restCount hn) (restCount hw) (restCount ht) h (polyAfterFrame.comp hx)
  exact polyAppend (polyFlatMapRange (f := fun s r => layerBits (n s) (2 * m s) r (xs s)) ht
    (polyLayerBits (restCount hn) (restCount hw) hi (polyAfterFrame.comp hx)))
    (polyFlatMapRange (f := fun s j => arcBits
      (tipBits (n s) (2 * m s) (2 * m s + 2) (2 * j) (xs s))
      (tipBits (n s) (2 * m s) (2 * m s + 2) (2 * j + 1) (xs s))) hm
      (polyArcBits (tipAt hj) (tipAt (hj.add (.const 1)))))

private theorem stretchBits_eq (n : ℕ) (es : List Edge) :
    stretchBits n es.length (bitEncode es) = bitEncode (stretch n es (depth es)) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap (stretch n es _), stretch,
    List.flatMap_append, arms, List.flatMap_assoc, middle, List.flatMap_map]
  simp only [stretchBits]
  congr 1
  refine List.flatMap_congr fun r _ => ?_
  rw [layerBits, stepEdges, List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  have hi' : i < width es := List.mem_range.mp hi
  change arcBits (tipBits n (width es) r i (bitEncode es))
    (tipBits n (width es) (r + 1) i (bitEncode es)) = _
  rw [tipBits_eq n r hi', tipBits_eq n (r + 1) hi']
  rfl

/-! ### Composing both subdivisions -/

private def finishBits (n k : ℕ) (xs : Bits) : Bits :=
  let m := countE xs
  let N := n + 2 * m
  let ctx := delimit (List.replicate N false) ++ (delimit (List.replicate n false) ++ xs)
  if k + m = 0 then bitEncode (1, ([] : List Edge), (1 : ℕ))
  else delimit (encodeNat N) ++ (delimit (allE ctx) ++ encodeNat (k + m))

private theorem polyFinish {n k : Bits → ℕ} {xs : Bits → Bits} (hn : PolyCount n) (hk : PolyCount k)
    (hx : IsPolyTime xs) : IsPolyTime fun s => finishBits (n s) (k s) (xs s) := by
  have hm := polyCountE hx
  have hN := hn.add ((PolyCount.const 2).mul hm)
  have hK := hk.add hm
  have hctx := polyPack hN (polyPack hn hx)
  have h := polyIte (hK.eq (.const 0)) (polyConst (bitEncode (1, ([] : List Edge), (1 : ℕ))))
    (polyPack hN.binary (polyPack (hctx.comp polyAllE) hK.binary))
  simpa only [finishBits, Function.comp_def, decide_eq_true_eq, BinaryNatEncoding.bitEncode_nat]
    using h

private theorem finishBits_eq {n k : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    finishBits n k (bitEncode es) = bitEncode (transform (n, es, k)) := by
  simp only [finishBits, countE_eq, transform, allE_eq rfl hb]
  split <;> rfl

private def pushBits (n k : ℕ) (xs : Bits) : Bits :=
  let m := countE xs
  let t := 2 * m + 2
  finishBits (n + t * (2 * m)) (k + t * m) (stretchBits n m xs)

private theorem polyPush {n k : Bits → ℕ} {xs : Bits → Bits} (hn : PolyCount n) (hk : PolyCount k)
    (hx : IsPolyTime xs) : IsPolyTime fun s => pushBits (n s) (k s) (xs s) := by
  have hm := polyCountE hx
  have hw := (PolyCount.const 2).mul hm
  have ht := hw.add (.const 2)
  exact polyFinish (hn.add (ht.mul hw)) (hk.add (ht.mul hm)) (polyStretchBits hn hm hx)

private theorem pushBits_eq {n k : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    pushBits n k (bitEncode es) = bitEncode (transform (stretchIn (n, es, k))) := by
  simp only [pushBits, countE_eq, stretchBits_eq]
  exact finishBits_eq (stretch_bounded hb _)

private def phi (y : Bits) : Bits :=
  if (cliqueToDensest y).isEmpty then bitEncode (transform (stretchIn (0, [], 1)))
  else pushBits (secondU y).length (firstU y).length (esOf y)

private theorem polyPhi : IsPolyTime phi := by
  have hD := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hes : IsPolyTime esOf := (hD.comp polyAfterFrame).comp polyFirstFrame
  have hsec : IsPolyTime secondU := polyScan _ _ _
  have hfirst : IsPolyTime firstU := polyScan _ _ _
  exact polyIte (hD.comp polyIsEmpty) (polyConst _) (polyPush (.length hsec) (.length hfirst) hes)

private theorem phi_eq (x : List Bool) :
    phi (flipKG (reduceClique x)) = bitEncode (transform (stretchIn (source x))) := by
  unfold source
  generalize flipKG (reduceClique x) = y
  have hbad (h : cliqueToDensest y = []) :
      phi y = bitEncode (transform (stretchIn (0, [], 1))) := by
    simp [phi, h]
  cases hd : decodeKG y with
  | none => exact hbad (by simp [cliqueToDensest, hd])
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    simp only
    split_ifs with hl
    · have hy := Cslib.Complexity.Karp.decodeKG_eq_some_iff.mp hd
      have hD : cliqueToDensest y =
          bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [cliqueToDensest, hd, hl]
      have hne : (cliqueToDensest y).isEmpty = false := by
        rw [hD]
        change (delimit (bitEncode n) ++ _).isEmpty = false
        cases bitEncode n <;> rfl
      set es := edgesOfBits n bits
      have hes : esOf y = bitEncode es := by
        rw [esOf, hD]
        change firstFrame (afterFrame (delimit (bitEncode n) ++
          (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)))) = _
        rw [afterFrame_delimit, firstFrame_delimit]
      have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he =>
        ⟨(edge_increasing he).1.trans (edge_increasing he).2, (edge_increasing he).2⟩
      unfold phi
      rw [hne, hes]
      simp only [Bool.false_eq_true, ite_false, hy, secondU_encodeKG, firstU_encodeKG,
        List.length_replicate]
      exact pushBits_eq (k := k) hb
    · exact hbad (by simp [cliqueToDensest, hd, hl])

/-- The reduction runs in polynomial time. -/
private theorem isPolyTime_reduce : IsPolyTime reduce :=
  PolyTime.of_eq ((Cslib.Complexity.Karp.isPolyTime_reduceClique.comp
    Cslib.Complexity.Karp.isPolyTime_flipKG).comp polyPhi) fun x => by
      simp only [Function.comp_apply, reduce]
      exact phi_eq x

/-- **SAT reduces to CLIQUE on unit 3-track interval graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Francis, Gonçalves and Ochem (2015), Theorem 10; Garey and
Johnson (1979), [GT19]. -/
public theorem satDec_polyManyOneRed_cliqueUnitThreeTrack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueUnitThreeTrackDec :=
  ⟨reduce, isPolyTime_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack
