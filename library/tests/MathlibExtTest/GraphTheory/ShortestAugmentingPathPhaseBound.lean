/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ShortestAugmentingPathPhaseBound

/-!
# Tests for shortest augmenting path phases

A four-vertex path requires two active phases, with lengths one and three, and then stays
stationary. A triangle exercises the general-graph case. The exported theorem supplies the
phase and square-root bounds for these runs.
`MathlibExtTest.GraphTheory.ShortestAugmentingPathPhaseBound.four_vertex_termination`
derives a uniform bound for admissible runs on four vertices. A zero-matching-number corollary
checks zero-time termination and stationarity of an arbitrary admissible run.

J. E. Hopcroft and R. M. Karp, *An n^{5/2} algorithm for maximum matchings in bipartite graphs*,
SIAM Journal on Computing 2 (1973), §2; N. Blum, *Maximum Matching in General Graphs
Without Explicit Consideration of Blossoms Revisited*, https://arxiv.org/abs/1509.04927, §3;
U. Zwick, *Lecture notes on: Maximum matching in bipartite and non-bipartite graphs*, §5;
S. Micali and V. V. Vazirani, *An O(sqrt(|V|) |E|) algorithm for finding maximum matching in
 general graphs*, FOCS (1980).
-/

public section

namespace MathlibExtTest.GraphTheory.ShortestAugmentingPathPhaseBound

open MathlibExt.Combinatorics.Matching MetaMathlibExt
open scoped symmDiff

private def pathGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet ({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4)))

private instance : DecidableRel pathGraph.Adj := by
  unfold pathGraph
  infer_instance

private def middle : pathGraph.Walk 1 2 := .cons (by decide) .nil

private def longPath : pathGraph.Walk 0 3 :=
  .cons (by decide : pathGraph.Adj 0 1)
    (.cons (by decide : pathGraph.Adj 1 2) (.cons (by decide) .nil))

private def pathMaximum : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}

private def pathRun (i : ℕ) : Finset (Sym2 (Fin 4)) :=
  match i with
  | 0 => ∅
  | 1 => {s(1, 2)}
  | _ + 2 => pathMaximum

private lemma singleton_phase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) {u v : V} (p : G.Walk u v)
    (hp : IsShortestAugmentingWalk M p)
    (hmax : ∀ a b (q : G.Walk a b), IsShortestAugmentingWalk M q →
      ¬ List.Disjoint q.support p.support) :
    IsShortestAugmentingPhase G M (M ∆ p.edges.toFinset) := by
  refine ⟨1, fun _ => ⟨u, v, p⟩, fun _ => hp, ?_, ?_, ?_⟩
  · intro i j h
    exact False.elim (h (Subsingleton.elim _ _))
  · intro a b q hq
    exact ⟨0, hmax a b q hq⟩
  · simp

private lemma empty_phase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V))
    (hno : ¬ ∃ u v : V, ∃ p : G.Walk u v, IsAugmentingWalk M p) :
    IsShortestAugmentingPhase G M M := by
  refine ⟨0, Fin.elim0, ?_, ?_, ?_, ?_⟩
  · intro i; exact i.elim0
  · intro i; exact i.elim0
  · intro u v p hp
    exact False.elim (hno ⟨u, v, p, hp.1⟩)
  · simp [Finset.symmDiff_def]

private lemma middle_shortest : IsShortestAugmentingWalk (pathRun 0) middle := by
  refine ⟨by simp only [IsAugmentingWalk]; decide, ?_⟩
  intro u v q hq
  exact hq.2.2.2.2.2

private lemma first_phase : IsShortestAugmentingPhase pathGraph (pathRun 0) (pathRun 1) := by
  have h := singleton_phase pathGraph (pathRun 0) middle middle_shortest (by
    intro u v q hq
    have hlen : q.length ≤ 1 := hq.2 1 2 middle middle_shortest.1
    have hfinite : ∀ a b : Fin 4, pathGraph.Adj a b →
        ¬ List.Disjoint [a, b] middle.support := by
      unfold List.Disjoint
      decide
    cases q with
    | nil => exact False.elim (hq.1.1 rfl)
    | cons h r =>
      cases r with
      | nil => exact hfinite _ _ h
      | cons h' r => simp at hlen)
  have heq : pathRun 0 ∆ middle.edges.toFinset = pathRun 1 := by decide
  rw [heq] at h
  exact h

private lemma long_shortest : IsShortestAugmentingWalk (pathRun 1) longPath := by
  refine ⟨by simp only [IsAugmentingWalk]; decide, ?_⟩
  intro u v q hq
  change 3 ≤ q.length
  by_contra! hlen
  cases q with
  | nil => exact False.elim (hq.1 rfl)
  | @cons u w v h r =>
    have hf : s(u, w) ∉ pathRun 1 := fun hm => hq.2.2.1 _ hm (Sym2.mem_mk_left _ _)
    cases r with
    | nil =>
      have hfinite : ∀ a b : Fin 4, pathGraph.Adj a b →
          (∀ e ∈ pathRun 1, a ∉ e) → (∀ e ∈ pathRun 1, b ∉ e) → False := by decide
      exact hfinite _ _ h hq.2.2.1 hq.2.2.2.1
    | @cons w x v h' t =>
      cases t with
      | nil =>
        have hl : s(w, v) ∉ pathRun 1 :=
          fun hm => hq.2.2.2.1 _ hm (Sym2.mem_mk_right _ _)
        have hc := (List.isChain_cons_cons.mp hq.2.2.2.2.1).1
        exact hc (propext (iff_of_false hf hl))
      | cons h'' t => simp only [SimpleGraph.Walk.length_cons] at hlen; omega

private lemma second_phase : IsShortestAugmentingPhase pathGraph (pathRun 1) (pathRun 2) := by
  have h := singleton_phase pathGraph (pathRun 1) longPath long_shortest (by
    intro u v q _ hd
    have hall : ∀ x : Fin 4, x ∈ longPath.support := by decide
    exact hd q.start_mem_support (hall u))
  have heq : pathRun 1 ∆ longPath.edges.toFinset = pathRun 2 := by decide
  rwa [heq] at h

private lemma path_no_augmentation :
    ¬ ∃ u v : Fin 4, ∃ p : pathGraph.Walk u v, IsAugmentingWalk pathMaximum p := by
  rintro ⟨u, v, p, hp⟩
  have hcovered : ∀ x : Fin 4, ∃ e ∈ pathMaximum, x ∈ e := by decide
  obtain ⟨e, he, hu⟩ := hcovered u
  exact hp.2.2.1 e he hu

private lemma path_phases (i : ℕ) :
    IsShortestAugmentingPhase pathGraph (pathRun i) (pathRun (i + 1)) := by
  cases i with
  | zero => exact first_phase
  | succ i =>
    cases i with
    | zero => exact second_phase
    | succ i => exact empty_phase pathGraph pathMaximum path_no_augmentation

private lemma path_edges (i : ℕ) : ∀ e ∈ pathRun i, e ∈ pathGraph.edgeSet := by
  cases i with
  | zero => simp [pathRun]
  | succ i =>
    cases i with
    | zero => simp only [pathRun]; decide
    | succ i => simp only [pathRun]; decide

private lemma path_matching (i : ℕ) : ∀ e ∈ pathRun i, ∀ f ∈ pathRun i,
    e ≠ f → ∀ x : Fin 4, x ∈ e → x ∉ f := by
  cases i with
  | zero => simp [pathRun]
  | succ i =>
    cases i with
    | zero => simp only [pathRun]; decide
    | succ i => simp only [pathRun]; decide

private lemma path_maximum (K : Finset (Sym2 (Fin 4)))
    (hKG : ∀ e ∈ K, e ∈ pathGraph.edgeSet)
    (hK : ∀ e ∈ K, ∀ f ∈ K, e ≠ f → ∀ x : Fin 4, x ∈ e → x ∉ f) :
    K.card ≤ pathMaximum.card := by
  have hsub (e : Sym2 (Fin 4)) (he : e ∈ K) :
      e ∈ ({s(0, 1), s(1, 2), s(2, 3)} : Finset _) := by
    have h := hKG e he
    change e ∈ (SimpleGraph.fromEdgeSet _).edgeSet at h
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h
    exact h.1
  by_cases hm : s(1, 2) ∈ K
  · have hfirst : s(0, 1) ∉ K := fun he =>
      hK _ hm _ he (by decide) 1 (by decide) (by decide)
    have hlast : s(2, 3) ∉ K := fun he =>
      hK _ hm _ he (by decide) 2 (by decide) (by decide)
    have hs : K ⊆ {s(1, 2)} := by
      intro e he
      have h := hsub e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl
      · exact False.elim (hfirst he)
      · rfl
      · exact False.elim (hlast he)
    have hc := Finset.card_le_card hs
    have hn : pathMaximum.card = 2 := by decide
    simp only [Finset.card_singleton] at hc
    omega
  · apply Finset.card_le_card
    intro e he
    have h := hsub e he
    simp only [pathMaximum, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hm he)
    · exact Or.inr rfl

private theorem pathConclusion :
    (∀ (i : ℕ) (u v a b : Fin 4) (p : pathGraph.Walk u v) (q : pathGraph.Walk a b),
      IsShortestAugmentingWalk (pathRun i) p → IsAugmentingWalk (pathRun (i + 1)) q →
        p.length < q.length) ∧
    (∃ t : ℕ, t ≤ Nat.ceil (Real.sqrt (pathMaximum.card : ℝ)) +
      Nat.floor (Real.sqrt (pathMaximum.card : ℝ)) ∧
      (pathRun t).card = pathMaximum.card ∧ ∀ i, t ≤ i → pathRun i = pathRun t) ∧
    ((Nat.ceil (Real.sqrt (pathMaximum.card : ℝ)) +
      Nat.floor (Real.sqrt (pathMaximum.card : ℝ)) : ℕ) : ℝ) ≤
      2 * Real.sqrt (pathMaximum.card : ℝ) + 1 ∧
    2 * Real.sqrt (pathMaximum.card : ℝ) + 1 ≤ Real.sqrt (2 * (Fintype.card (Fin 4) : ℝ)) + 1 ∧
    (pathGraph.IsBipartite → ∃ t : ℕ, (t : ℝ) ≤ 2 * Real.sqrt (Fintype.card (Fin 4) : ℝ) ∧
      (pathRun t).card = pathMaximum.card ∧ ∀ i, t ≤ i → pathRun i = pathRun t) :=
  shortest_augmenting_path_phase_bound pathGraph pathMaximum
  (by decide) (by decide) path_maximum pathRun path_edges path_matching rfl path_phases

example : middle.length < longPath.length :=
  pathConclusion.1 0 1 2 0 3 middle longPath middle_shortest
    (by simp only [IsAugmentingWalk]; decide)

example : ∃ t ≤ 3, (pathRun t).card = 2 ∧ ∀ i, t ≤ i → pathRun i = pathRun t := by
  obtain ⟨t, ht, hc, hs⟩ := pathConclusion.2.1
  have hround := pathConclusion.2.2.1
  have hx := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  have hcard : pathMaximum.card = 2 := by decide
  rw [hcard] at ht hc hround
  have ht' : (t : ℝ) ≤ 2 * Real.sqrt (2 : ℝ) + 1 :=
    (by exact_mod_cast ht : (t : ℝ) ≤
      ((Nat.ceil (Real.sqrt (2 : ℝ)) + Nat.floor (Real.sqrt (2 : ℝ)) : ℕ) : ℝ)).trans hround
  have hfour : (t : ℝ) < 4 := by nlinarith
  have hnat : t < 4 := by exact_mod_cast hfour
  exact ⟨t, by omega, hc, hs⟩

example : 2 * Real.sqrt (2 : ℝ) + 1 ≤ Real.sqrt (8 : ℝ) + 1 := by
  have h := pathConclusion.2.2.2.1
  have hcard : pathMaximum.card = 2 := by decide
  simpa only [hcard, Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 4 = 8 by norm_num] using h

private lemma path_bipartite : pathGraph.IsBipartite := by
  apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨({0, 2} : Set (Fin 4)), ({1, 3} : Set (Fin 4)), ?_, ?_⟩
  · simp only [Set.disjoint_left]
    decide
  · decide

example : ∃ t : ℕ, (t : ℝ) ≤ 4 ∧ (pathRun t).card = 2 ∧
    ∀ i, t ≤ i → pathRun i = pathRun t := by
  obtain ⟨t, ht, hc, hs⟩ := pathConclusion.2.2.2.2 path_bipartite
  have hcard : pathMaximum.card = 2 := by decide
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have heq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)
    have hn := Real.sqrt_nonneg (4 : ℝ)
    nlinarith
  have ht4 : (t : ℝ) ≤ 4 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat, h4, show (2 : ℝ) * 2 = 4 by norm_num] using ht
  exact ⟨t, ht4, hcard ▸ hc, hs⟩

/-- `MathlibExtTest.GraphTheory.ShortestAugmentingPathPhaseBound.four_vertex_termination`
derives a three-phase bound for every admissible run on four vertices. -/
public theorem four_vertex_termination (G : SimpleGraph (Fin 4)) (N : Finset (Sym2 (Fin 4)))
    (hNG : ∀ e ∈ N, e ∈ G.edgeSet)
    (hN : ∀ e ∈ N, ∀ f ∈ N, e ≠ f → ∀ x : Fin 4, x ∈ e → x ∉ f)
    (hmax : ∀ K : Finset (Sym2 (Fin 4)), (∀ e ∈ K, e ∈ G.edgeSet) →
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ∀ x : Fin 4, x ∈ e → x ∉ f) → K.card ≤ N.card)
    (M : ℕ → Finset (Sym2 (Fin 4)))
    (hMG : ∀ i, ∀ e ∈ M i, e ∈ G.edgeSet)
    (hM : ∀ i, ∀ e ∈ M i, ∀ f ∈ M i, e ≠ f → ∀ x : Fin 4, x ∈ e → x ∉ f)
    (hstart : M 0 = ∅) (hphase : ∀ i, IsShortestAugmentingPhase G (M i) (M (i + 1))) :
    ∃ t ≤ 3, (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t := by
  have h := shortest_augmenting_path_phase_bound G N hNG hN hmax M hMG hM hstart hphase
  obtain ⟨t, ht, hc, hs⟩ := h.2.1
  have ht' : (t : ℝ) ≤ Real.sqrt (8 : ℝ) + 1 := by
    have hround := h.2.2.1
    have hvertices := h.2.2.2.1
    have hreal : (t : ℝ) ≤ ((Nat.ceil (Real.sqrt (N.card : ℝ)) +
        Nat.floor (Real.sqrt (N.card : ℝ)) : ℕ) : ℝ) := by exact_mod_cast ht
    simp only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * 4 = 8 by norm_num] at hvertices
    exact (hreal.trans hround).trans hvertices
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have hn := Real.sqrt_nonneg (8 : ℝ)
  have hlt : (t : ℝ) < 4 := by nlinarith
  have hnat : t < 4 := by exact_mod_cast hlt
  exact ⟨t, by omega, hc, hs⟩

private def triangle : SimpleGraph (Fin 3) := ⊤

private instance : DecidableRel triangle.Adj := by
  unfold triangle
  infer_instance

private def triangleEdge : triangle.Walk 0 1 := .cons (by decide) .nil

private def triangleMaximum : Finset (Sym2 (Fin 3)) := {s(0, 1)}

private def triangleRun (i : ℕ) : Finset (Sym2 (Fin 3)) :=
  if i = 0 then ∅ else triangleMaximum

private lemma triangle_shortest : IsShortestAugmentingWalk (triangleRun 0) triangleEdge := by
  refine ⟨by simp only [IsAugmentingWalk]; decide, ?_⟩
  intro u v q hq
  exact hq.2.2.2.2.2

private lemma triangle_first_phase :
    IsShortestAugmentingPhase triangle (triangleRun 0) triangleMaximum := by
  have h := singleton_phase triangle (triangleRun 0) triangleEdge triangle_shortest (by
    intro u v q hq
    have hlen : q.length ≤ 1 := hq.2 0 1 triangleEdge triangle_shortest.1
    have hfinite : ∀ a b : Fin 3, triangle.Adj a b →
        ¬ List.Disjoint [a, b] triangleEdge.support := by
      unfold List.Disjoint
      decide
    cases q with
    | nil => exact False.elim (hq.1.1 rfl)
    | cons h r =>
      cases r with
      | nil => exact hfinite _ _ h
      | cons h' r => simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
  have heq : triangleRun 0 ∆ triangleEdge.edges.toFinset = triangleMaximum := by decide
  rw [heq] at h
  exact h

private lemma triangle_no_augmentation :
    ¬ ∃ u v : Fin 3, ∃ p : triangle.Walk u v, IsAugmentingWalk triangleMaximum p := by
  rintro ⟨u, v, p, hp⟩
  have hexposed : ∀ a b : Fin 3, a ≠ b → (∀ e ∈ triangleMaximum, a ∉ e) →
      (∀ e ∈ triangleMaximum, b ∉ e) → False := by decide
  exact hexposed u v hp.1 hp.2.2.1 hp.2.2.2.1

private lemma triangle_phases (i : ℕ) :
    IsShortestAugmentingPhase triangle (triangleRun i) (triangleRun (i + 1)) := by
  cases i with
  | zero => exact triangle_first_phase
  | succ i =>
    simpa only [triangleRun, Nat.add_eq_zero_iff, Nat.succ_ne_zero,
      Nat.one_ne_zero, and_false, not_false_eq_true, ite_false] using
      empty_phase triangle triangleMaximum triangle_no_augmentation

private lemma triangle_edges (i : ℕ) : ∀ e ∈ triangleRun i, e ∈ triangle.edgeSet := by
  by_cases hi : i = 0
  · simp [triangleRun, hi]
  · simpa only [triangleRun, hi, ite_false] using
      (show ∀ e ∈ triangleMaximum, e ∈ triangle.edgeSet by decide)

private lemma triangle_matching (i : ℕ) : ∀ e ∈ triangleRun i, ∀ f ∈ triangleRun i,
    e ≠ f → ∀ x : Fin 3, x ∈ e → x ∉ f := by
  by_cases hi : i = 0
  · simp [triangleRun, hi]
  · simpa only [triangleRun, hi, ite_false] using
      (show ∀ e ∈ triangleMaximum, ∀ f ∈ triangleMaximum,
        e ≠ f → ∀ x : Fin 3, x ∈ e → x ∉ f by decide)

private lemma triangle_maximum (K : Finset (Sym2 (Fin 3)))
    (hKG : ∀ e ∈ K, e ∈ triangle.edgeSet)
    (hK : ∀ e ∈ K, ∀ f ∈ K, e ≠ f → ∀ x : Fin 3, x ∈ e → x ∉ f) :
    K.card ≤ triangleMaximum.card := by
  have hinter : ∀ e f : Sym2 (Fin 3), e ∈ triangle.edgeSet → f ∈ triangle.edgeSet →
      e ≠ f → ∃ x : Fin 3, x ∈ e ∧ x ∈ f := by decide
  have hc : K.card ≤ 1 := Finset.card_le_one.mpr (by
    intro e he f hf
    by_contra h
    obtain ⟨x, hx, hy⟩ := hinter e f (hKG e he) (hKG f hf) h
    exact hK e he f hf h x hx hy)
  exact hc

example : ¬ triangle.IsBipartite := by
  rintro ⟨c⟩
  have h01 := c.valid (by decide : triangle.Adj 0 1)
  have h12 := c.valid (by decide : triangle.Adj 1 2)
  have h20 := c.valid (by decide : triangle.Adj 2 0)
  have hfinite : ∀ a b d : Fin 2, a ≠ b → b ≠ d → d ≠ a → False := by decide
  exact hfinite (c 0) (c 1) (c 2) h01 h12 h20

example : ∃ t ≤ 2, (triangleRun t).card = 1 ∧
    ∀ i, t ≤ i → triangleRun i = triangleRun t := by
  have h := shortest_augmenting_path_phase_bound triangle triangleMaximum
    (by decide) (by decide) triangle_maximum triangleRun triangle_edges triangle_matching
    (by decide) triangle_phases
  obtain ⟨t, ht, hc, hs⟩ := h.2.1
  have hcard : triangleMaximum.card = 1 := by decide
  rw [hcard] at ht hc
  have ht2 : t ≤ 2 := by
    simpa only [Nat.cast_one, Real.sqrt_one, Nat.ceil_one, Nat.floor_one] using ht
  exact ⟨t, ht2, hc, hs⟩

example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hzero : ∀ K : Finset (Sym2 V), (∀ e ∈ K, e ∈ G.edgeSet) →
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ∀ x : V, x ∈ e → x ∉ f) → K.card ≤ 0)
    (M : ℕ → Finset (Sym2 V)) (hMG : ∀ i, ∀ e ∈ M i, e ∈ G.edgeSet)
    (hM : ∀ i, ∀ e ∈ M i, ∀ f ∈ M i, e ≠ f → ∀ x : V, x ∈ e → x ∉ f)
    (hstart : M 0 = ∅) (hphase : ∀ i, IsShortestAugmentingPhase G (M i) (M (i + 1))) :
    ∃ t, t = 0 ∧ (M t).card = 0 ∧ ∀ i, t ≤ i → M i = M t := by
  have h := shortest_augmenting_path_phase_bound G ∅ (by simp) (by simp) hzero M
    hMG hM hstart hphase
  obtain ⟨t, ht, hc, hs⟩ := h.2.1
  have ht0 : t = 0 := by
    simpa only [Finset.card_empty, Nat.cast_zero, Real.sqrt_zero, Nat.ceil_zero,
      Nat.floor_zero, Nat.add_zero, Nat.le_zero] using ht
  exact ⟨t, ht0, hc, hs⟩


end MathlibExtTest.GraphTheory.ShortestAugmentingPathPhaseBound
