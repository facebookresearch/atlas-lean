/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BirthHybridizationPrior.Basic

/-!
# The structure of the stopped birth–hybridization network

This file reads the network off one marked jump history, without probability. If every waiting time
is positive and every event is valid, the growing network keeps the invariants `WellFormed`, and
stopping it at a time after the last event gives a rooted binary species network with one tip per
active lineage.

## Main definitions

* `inDegree`, `outDegree`, `inWeight`: the numbers of edges into and out of a vertex, and the total
  inheritance weight into it.
* `WellFormed`: the invariants of the growing network.
* `closeAt`: the network of a state of the growing network, stopped at the present.

## Main results

* `wellFormed_grow`: the growing network is well formed after every event.
* `WellFormed.isSpeciesNetwork_closeAt`: the stopped network is a species network, and its tips are
  the vertices added for the active lineages.
* `isSpeciesTree_closeAt`: if every event is a split, the stopped network is a species tree.
* `hasParallelBranches_closeAt`: if the second event is a merge, the network has parallel branches.
-/

@[expose] public section

namespace WantedExt.Biology.BirthHybridizationPriorWanted

open Filter Topology

/-! ### Degrees in an edge list -/

/-- The number of edges of the list `E` into the vertex `v`, with multiplicity. -/
def inDegree (E : List Edge) (v : ℕ) : ℕ := (E.filter (fun e => e.2.1 == v)).length

/-- The number of edges of the list `E` out of the vertex `v`, with multiplicity. -/
def outDegree (E : List Edge) (v : ℕ) : ℕ := (E.filter (fun e => e.1 == v)).length

/-- The sum of the inheritance weights of the edges of the list `E` into the vertex `v`. -/
def inWeight (E : List Edge) (v : ℕ) : ℝ :=
  ((E.filter (fun e => e.2.1 == v)).map (fun e => e.2.2)).sum

theorem inDegree_append (E E' : List Edge) (v : ℕ) :
    inDegree (E ++ E') v = inDegree E v + inDegree E' v := by
  simp [inDegree, List.filter_append]

theorem outDegree_append (E E' : List Edge) (v : ℕ) :
    outDegree (E ++ E') v = outDegree E v + outDegree E' v := by
  simp [outDegree, List.filter_append]

theorem inWeight_append (E E' : List Edge) (v : ℕ) :
    inWeight (E ++ E') v = inWeight E v + inWeight E' v := by
  simp [inWeight, List.filter_append]

theorem inDegree_eq_zero {E : List Edge} {v : ℕ} (h : ∀ e ∈ E, e.2.1 ≠ v) : inDegree E v = 0 := by
  rw [inDegree, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simpa using h

theorem outDegree_eq_zero {E : List Edge} {v : ℕ} (h : ∀ e ∈ E, e.1 ≠ v) : outDegree E v = 0 := by
  rw [outDegree, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simpa using h

theorem inWeight_eq_zero {E : List Edge} {v : ℕ} (h : ∀ e ∈ E, e.2.1 ≠ v) : inWeight E v = 0 := by
  have : E.filter (fun e => e.2.1 == v) = [] := by
    rw [List.filter_eq_nil_iff]
    simpa using h
  simp [inWeight, this]

theorem inDegree_eq_length {E : List Edge} {v : ℕ} (h : ∀ e ∈ E, e.2.1 = v) :
    inDegree E v = E.length := by
  rw [inDegree, List.filter_eq_self.mpr]
  simpa using h

theorem inWeight_eq_sum {E : List Edge} {v : ℕ} (h : ∀ e ∈ E, e.2.1 = v) :
    inWeight E v = (E.map (fun e => e.2.2)).sum := by
  rw [inWeight, List.filter_eq_self.mpr]
  simpa using h

/-! ### One event -/

/-- What one valid event does: it adds one vertex, one or two edges into this vertex, from active
sources and with inheritance weights in `[0, 1]` of sum one, and passes the vertex to two or one
of the active lineages. -/
private lemma exists_advance_eq {s : GrowthState} {e : Event} (he : ValidEvent s.active.length e)
    (hs : ∀ a ∈ s.active, a < s.times.length) (time : ℝ) :
    ∃ (A : List ℕ) (E : List Edge),
      advance s time e = ⟨A, s.edges ++ E, s.times ++ [time]⟩ ∧
      (∀ e' ∈ E, e'.1 ∈ s.active ∧ e'.2.1 = s.times.length ∧ e'.2.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a ∈ A, a ∈ s.active ∨ a = s.times.length) ∧
      (∀ v, v ≠ s.times.length → outDegree E v + A.count v = s.active.count v) ∧
      ((E.length = 1 ∧ A.count s.times.length = 2) ∨
        (E.length = 2 ∧ A.count s.times.length = 1)) ∧
      (E.map (fun e' => e'.2.2)).sum = 1 ∧ ((∃ i, e = Sum.inl i) → E.length = 1) := by
  set n := s.times.length with hn
  have hn0 : s.active.count n = 0 := List.count_eq_zero.mpr fun h => lt_irrefl _ (hs n h)
  have herase : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length) (v : ℕ),
      (l.eraseIdx i).count v + (if l[i] = v then 1 else 0) = l.count v := by
    intro l i hi v
    rw [← (List.getElem_cons_eraseIdx_perm hi).count_eq v, List.count_cons]
    simp
  rcases e with i | ⟨i, j, γ⟩
  · have hi : i < s.active.length := he
    refine ⟨s.active.eraseIdx i ++ [n, n], [(s.active[i], n, 1)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [advance, hn, List.getElem?_eq_getElem hi]
    · simp
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact Or.inl (List.mem_of_mem_eraseIdx h)
      · exact Or.inr (by simpa using h)
    · intro v hv
      rw [← herase s.active i hi v, List.count_append]
      by_cases h : s.active[i] = v <;> simp [outDegree, h, Ne.symm hv, add_comm]
    · refine Or.inl ⟨rfl, ?_⟩
      have h1 := herase s.active i hi n
      rw [hn0] at h1
      rw [List.count_append]
      have h2 : (s.active.eraseIdx i).count n = 0 := by omega
      simp [h2]
    · simp
    · simp
  · obtain ⟨hij, hj, hγ⟩ := he
    have hi : i < s.active.length := hij.trans hj
    have hi' : i < (s.active.eraseIdx j).length := by
      rw [List.length_eraseIdx_of_lt hj]
      omega
    have hget : (s.active.eraseIdx j)[i] = s.active[i] := List.getElem_eraseIdx_of_lt hi' hij
    refine ⟨(s.active.eraseIdx j).eraseIdx i ++ [n],
      [(s.active[i], n, γ), (s.active[j], n, 1 - γ)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [advance, hn, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    · have hγ' : 1 - γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨List.getElem_mem hi, rfl, hγ⟩
      · obtain rfl := List.mem_singleton.mp he'
        exact ⟨List.getElem_mem hj, rfl, hγ'⟩
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact Or.inl (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx h))
      · exact Or.inr (by simpa using h)
    · intro v hv
      rw [← herase s.active j hj v, ← herase (s.active.eraseIdx j) i hi' v, hget,
        List.count_append]
      by_cases h : s.active[i] = v <;> by_cases h' : s.active[j] = v <;>
        simp [outDegree, h, h', Ne.symm hv, add_comm, add_left_comm]
    · refine Or.inr ⟨rfl, ?_⟩
      have h1 := herase s.active j hj n
      have h2 := herase (s.active.eraseIdx j) i hi' n
      rw [hn0] at h1
      rw [List.count_append]
      have h3 : ((s.active.eraseIdx j).eraseIdx i).count n = 0 := by omega
      simp [h3]
    · simp
    · simp

/-- Reachability is preserved when edges are added. -/
private lemma reach_append (E E' : List Edge) {v : ℕ}
    (h : Relation.ReflTransGen (fun a b => ∃ e ∈ E, e.1 = a ∧ e.2.1 = b) 0 v) :
    Relation.ReflTransGen (fun a b => ∃ e ∈ E ++ E', e.1 = a ∧ e.2.1 = b) 0 v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    obtain ⟨e, he, h⟩ := h
    exact ih.tail ⟨e, List.mem_append_left _ he, h⟩

/-! ### The growing network -/

/-- **Invariants of the growing network.** The state `s` of the growing network is well formed at
elapsed time `T` when: it has a vertex `0`, the origin, at time `0`, and all node times lie in
`[0, T]`; every active lineage starts at a vertex; every edge goes from a vertex to one with a
larger number and a later time, with a weight in `[0, 1]`; the origin has no incoming edge and, in
all, one outgoing edge or active lineage; every other vertex has either one incoming edge and, in
all, two outgoing edges or active lineages, or two incoming edges and, in all, one outgoing edge or
active lineage, and the weights of its incoming edges sum to `1`; and every vertex is reached from
the origin along edges. -/
structure WellFormed (s : GrowthState) (T : ℝ) : Prop where
  times_pos : 0 < s.times.length
  times_zero : s.times[0]?.getD 0 = 0
  times_mem : ∀ v < s.times.length, 0 ≤ s.times[v]?.getD 0 ∧ s.times[v]?.getD 0 ≤ T
  active_lt : ∀ a ∈ s.active, a < s.times.length
  edge : ∀ e ∈ s.edges, e.1 < e.2.1 ∧ e.2.1 < s.times.length ∧
    s.times[e.1]?.getD 0 < s.times[e.2.1]?.getD 0 ∧ e.2.2 ∈ Set.Icc (0 : ℝ) 1
  root : inDegree s.edges 0 = 0 ∧ outDegree s.edges 0 + s.active.count 0 = 1
  vertex : ∀ v, 0 < v → v < s.times.length →
    ((inDegree s.edges v = 1 ∧ outDegree s.edges v + s.active.count v = 2) ∨
      (inDegree s.edges v = 2 ∧ outDegree s.edges v + s.active.count v = 1)) ∧
    inWeight s.edges v = 1
  reach : ∀ v < s.times.length,
    Relation.ReflTransGen (fun a b => ∃ e ∈ s.edges, e.1 = a ∧ e.2.1 = b) 0 v

theorem wellFormed_initialState : WellFormed initialState 0 where
  times_pos := by simp [initialState]
  times_zero := by simp [initialState]
  times_mem v hv := by
    obtain rfl : v = 0 := by simpa [initialState] using hv
    simp [initialState]
  active_lt a ha := by
    obtain rfl : a = 0 := by simpa [initialState] using ha
    simp [initialState]
  edge e he := by simp [initialState] at he
  root := by simp [initialState, inDegree, outDegree]
  vertex v hv hv' := by
    simp only [initialState, List.length_singleton] at hv'
    omega
  reach v hv := by
    obtain rfl : v = 0 := by simpa [initialState] using hv
    exact Relation.ReflTransGen.refl

theorem WellFormed.advance {s : GrowthState} {T T' : ℝ} (h : WellFormed s T) (hT : T < T')
    {e : Event} (he : ValidEvent s.active.length e) : WellFormed (advance s T' e) T' := by
  obtain ⟨A, E, heq, hE, hA, hdeg, hnew, hsum, -⟩ := exists_advance_eq he h.active_lt T'
  rw [heq]
  set n := s.times.length with hn
  have hn0 : 0 < n := h.times_pos
  have hlen : (s.times ++ [T']).length = n + 1 := by simp [hn]
  have hold : ∀ v < n, (s.times ++ [T'])[v]?.getD 0 = s.times[v]?.getD 0 := fun v hv => by
    rw [List.getElem?_append_left hv]
  have hnow : (s.times ++ [T'])[n]?.getD 0 = T' := by simp [hn]
  have hEn : ∀ e' ∈ E, e'.2.1 = n := fun e' he' => (hE e' he').2.1
  have hEs : ∀ e' ∈ E, e'.1 < n := fun e' he' => h.active_lt _ (hE e' he').1
  have hin : ∀ v < n, inDegree (s.edges ++ E) v = inDegree s.edges v := fun v hv => by
    rw [inDegree_append, inDegree_eq_zero (E := E) fun e' he' => by rw [hEn e' he']; omega,
      add_zero]
  have hwt : ∀ v < n, inWeight (s.edges ++ E) v = inWeight s.edges v := fun v hv => by
    rw [inWeight_append, inWeight_eq_zero (E := E) fun e' he' => by rw [hEn e' he']; omega,
      add_zero]
  have hout : ∀ v < n, outDegree (s.edges ++ E) v + A.count v =
      outDegree s.edges v + s.active.count v := fun v hv => by
    rw [outDegree_append, add_assoc, hdeg v hv.ne]
  have hreach : ∀ v < n, Relation.ReflTransGen
      (fun a b => ∃ e ∈ s.edges ++ E, e.1 = a ∧ e.2.1 = b) 0 v := fun v hv =>
    reach_append s.edges E (h.reach v hv)
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hold 0 hn0, h.times_zero]
  · intro v hv
    rw [hlen] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
    · rw [hold v hv]
      exact ⟨(h.times_mem v hv).1, (h.times_mem v hv).2.trans hT.le⟩
    · rw [hnow]
      have := h.times_mem 0 hn0
      exact ⟨by linarith, le_rfl⟩
  · intro a ha
    rw [hlen]
    rcases hA a ha with h' | rfl
    · exact Nat.lt_succ_of_lt (h.active_lt a h')
    · exact Nat.lt_succ_self _
  · intro e' he'
    rw [hlen]
    rcases List.mem_append.mp he' with h' | h'
    · obtain ⟨h1, h2, h3, h4⟩ := h.edge e' h'
      exact ⟨h1, Nat.lt_succ_of_lt h2, by rwa [hold _ (h1.trans h2), hold _ h2], h4⟩
    · have h1 := hEs e' h'
      have h2 := hEn e' h'
      refine ⟨by omega, by omega, ?_, (hE e' h').2.2⟩
      rw [h2, hnow, hold _ h1]
      exact (h.times_mem _ h1).2.trans_lt hT
  · rw [hin 0 hn0, hout 0 hn0]
    exact h.root
  · intro v hv hv'
    rw [hlen] at hv'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hv' | rfl
    · rw [hin v hv', hout v hv', hwt v hv']
      exact h.vertex v hv hv'
    · have h1 : inDegree s.edges n = 0 := inDegree_eq_zero fun e' he' => by
        have := (h.edge e' he').2.1
        omega
      have h2 : inWeight s.edges n = 0 := inWeight_eq_zero fun e' he' => by
        have := (h.edge e' he').2.1
        omega
      have h3 : outDegree (s.edges ++ E) n = 0 := outDegree_eq_zero fun e' he' => by
        rcases List.mem_append.mp he' with h' | h'
        · have := h.edge e' h'
          omega
        · have := hEs e' h'
          omega
      rw [inDegree_append, h1, zero_add, inDegree_eq_length hEn, h3, zero_add, inWeight_append, h2,
        zero_add, inWeight_eq_sum hEn]
      exact ⟨hnew, hsum⟩
  · intro v hv
    rw [hlen] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
    · exact hreach v hv
    · have hne : E ≠ [] := by
        rintro rfl
        simp at hnew
      obtain ⟨e', he'⟩ := List.exists_mem_of_ne_nil E hne
      exact (hreach e'.1 (hEs e' he')).tail
        ⟨e', List.mem_append_right _ he', rfl, hEn e' he'⟩

/-- **The growing network is well formed.** Along a history whose waiting times are positive and
whose events are valid among the lineages present before them, for every `n` the state of the
growing network after `n` events is well formed at the time of the `n`-th event. -/
theorem wellFormed_grow {ω : History}
    (hω : ∀ n, 0 < (ω n).1 ∧ ValidEvent (grow ω n).active.length (ω n).2) (n : ℕ) :
    WellFormed (grow ω n) (arrival ω n) := by
  induction n with
  | zero => simpa [arrival, grow] using wellFormed_initialState
  | succ n ih =>
    refine ih.advance ?_ (hω n).2
    simp only [arrival, Finset.sum_range_succ]
    linarith [(hω n).1]

/-! ### Stopping at the present -/

/-- The edges, of weight `1`, that join the sources `A` of the active lineages to their tips: the
lineage at position `i` ends at the vertex `n + i`. -/
def tipEdges (n : ℕ) (A : List ℕ) : List Edge := A.mapIdx fun i v => (v, n + i, 1)

/-- **Stopping the growing network.** The network of the state `s` at elapsed time `t₀`: every
active lineage ends at a new tip of age `0`, and the vertex of node time `t` has age `t₀ - t`. -/
def closeAt (t₀ : ℝ) (s : GrowthState) : Network :=
  (s.times.map (fun t => t₀ - t) ++ List.replicate s.active.length 0,
    s.edges ++ tipEdges s.times.length s.active)

theorem networkAt_eq_closeAt (t₀ : ℝ) (ω : History) :
    networkAt t₀ ω = closeAt t₀ (grow ω (eventCount ω t₀)) := rfl

theorem mem_tipEdges {n : ℕ} {A : List ℕ} {e : Edge} :
    e ∈ tipEdges n A ↔ ∃ (i : ℕ) (h : i < A.length), e = (A[i], n + i, 1) := by
  simp only [tipEdges, List.mem_mapIdx, eq_comm]

theorem tipEdges_cons (n a : ℕ) (A : List ℕ) :
    tipEdges n (a :: A) = (a, n, 1) :: tipEdges (n + 1) A := by
  rw [tipEdges, List.mapIdx_cons, tipEdges]
  congr 2
  funext i v
  rw [show n + (i + 1) = n + 1 + i by omega]

theorem outDegree_tipEdges (n : ℕ) (A : List ℕ) (v : ℕ) :
    outDegree (tipEdges n A) v = A.count v := by
  induction A generalizing n with
  | nil => rfl
  | cons a A ih =>
    rw [tipEdges_cons, outDegree, List.filter_cons, List.count_cons]
    have := ih (n + 1)
    rw [outDegree] at this
    by_cases h : a = v <;> simp [h, this]

theorem filter_tipEdges (n : ℕ) (A : List ℕ) (i : ℕ) (hi : i < A.length) :
    (tipEdges n A).filter (fun e => e.2.1 == n + i) = [(A[i], n + i, 1)] := by
  induction A generalizing n i with
  | nil => simp at hi
  | cons a A ih =>
    rw [tipEdges_cons, List.filter_cons]
    cases i with
    | zero =>
      have h : (tipEdges (n + 1) A).filter (fun e => e.2.1 == n) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        obtain ⟨i, _, rfl⟩ := mem_tipEdges.mp he
        simp only [beq_iff_eq]
        omega
      simp only [Nat.add_zero, h, beq_self_eq_true, ite_true, List.getElem_cons_zero]
    | succ i =>
      have h1 : ¬ n = n + (i + 1) := by omega
      have h2 := ih (n + 1) i (by simpa using hi)
      rw [show n + 1 + i = n + (i + 1) by omega] at h2
      simp [h2]

/-- **The stopped network is a species network.** If the state `s` of the growing network is well
formed at an elapsed time `T < t₀`, the network stopped at `t₀` is a rooted binary species network
with origin age `t₀`, and its tips are exactly the vertices added for the active lineages of `s`. -/
theorem WellFormed.isSpeciesNetwork_closeAt {s : GrowthState} {T t₀ : ℝ} (h : WellFormed s T)
    (hT : T < t₀) : IsSpeciesNetwork t₀ (closeAt t₀ s) ∧
      tips (closeAt t₀ s) = Finset.Ico s.times.length (s.times.length + s.active.length) := by
  set n := s.times.length with hn
  set k := s.active.length with hk
  set G := closeAt t₀ s with hG
  have hn0 : 0 < n := h.times_pos
  have ht₀ : 0 < t₀ := by linarith [h.times_mem 0 hn0]
  have hlen : G.1.length = n + k := by simp [hG, closeAt, hn, hk]
  have hE : G.2 = s.edges ++ tipEdges n s.active := rfl
  -- ages
  have hold : ∀ v < n, G.1[v]?.getD 0 = t₀ - s.times[v]?.getD 0 := by
    intro v hv
    have hv' : v < (s.times.map fun t => t₀ - t).length := by simpa using hv
    change (s.times.map (fun t => t₀ - t) ++ List.replicate k 0)[v]?.getD 0 = _
    rw [List.getElem?_append_left hv', List.getElem?_map, List.getElem?_eq_getElem hv]
    rfl
  have htip : ∀ v, n ≤ v → G.1[v]?.getD 0 = 0 := by
    intro v hv
    change (s.times.map (fun t => t₀ - t) ++ List.replicate k 0)[v]?.getD 0 = _
    rw [List.getElem?_append_right (by simpa using hv), List.getElem?_replicate]
    split_ifs <;> rfl
  have hage : ∀ v < n, 0 < G.1[v]?.getD 0 ∧ G.1[v]?.getD 0 ≤ t₀ := by
    intro v hv
    rw [hold v hv]
    have := h.times_mem v hv
    constructor <;> linarith
  -- degrees
  have hlow : ∀ e ∈ tipEdges n s.active, ∀ v < n, e.2.1 ≠ v := by
    intro e he v hv
    obtain ⟨i, _, rfl⟩ := mem_tipEdges.mp he
    simp only
    omega
  have hin : ∀ v < n, inDegree G.2 v = inDegree s.edges v := fun v hv => by
    rw [hE, inDegree_append, inDegree_eq_zero fun e he => hlow e he v hv, add_zero]
  have hwt : ∀ v < n, inWeight G.2 v = inWeight s.edges v := fun v hv => by
    rw [hE, inWeight_append, inWeight_eq_zero fun e he => hlow e he v hv, add_zero]
  have hout : ∀ v < n, outDegree G.2 v = outDegree s.edges v + s.active.count v := fun v hv => by
    rw [hE, outDegree_append, outDegree_tipEdges]
  have hin' : ∀ i < k, inDegree G.2 (n + i) = 1 := fun i hi => by
    rw [hE, inDegree_append, inDegree_eq_zero fun e he => by
      have := (h.edge e he).2.1
      omega, zero_add, inDegree, filter_tipEdges n s.active i hi]
    rfl
  have hwt' : ∀ i < k, inWeight G.2 (n + i) = 1 := fun i hi => by
    rw [hE, inWeight_append, inWeight_eq_zero fun e he => by
      have := (h.edge e he).2.1
      omega, zero_add, inWeight, filter_tipEdges n s.active i hi]
    simp
  have hout' : ∀ v, n ≤ v → outDegree G.2 v = 0 := fun v hv => by
    refine outDegree_eq_zero fun e he => ?_
    rcases List.mem_append.mp he with h' | h'
    · have := h.edge e h'
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_tipEdges.mp h'
      have := h.active_lt _ (List.getElem_mem hi)
      simp only
      omega
  have houtpos : ∀ v < n, outDegree G.2 v ≠ 0 := by
    intro v hv
    rw [hout v hv]
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · have := h.root.2
      omega
    · rcases (h.vertex v hv0 hv).1 with h' | h' <;> omega
  have htips : tips G = Finset.Ico n (n + k) := by
    ext v
    simp only [tips, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hlen]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨not_lt.mp fun hv => houtpos v hv h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, hout' v h1⟩
  have hreach : ∀ v < n, Relation.ReflTransGen (fun a b => ∃ e ∈ G.2, e.1 = a ∧ e.2.1 = b) 0 v :=
    fun v hv => reach_append s.edges _ (h.reach v hv)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, htips⟩
  · intro h0
    have : G.1.length = 0 := by rw [h0]; rfl
    omega
  · rw [hold 0 hn0, h.times_zero, sub_zero]
  · intro e he
    rw [hlen]
    rcases List.mem_append.mp he with h' | h'
    · obtain ⟨h1, h2, h3, h4⟩ := h.edge e h'
      refine ⟨by omega, by omega, h1, ?_, h4⟩
      rw [hold _ h2, hold _ (h1.trans h2)]
      linarith
    · obtain ⟨i, hi, rfl⟩ := mem_tipEdges.mp h'
      have h1 := h.active_lt _ (List.getElem_mem hi)
      refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, ?_, by simp⟩
      simp only
      rw [htip _ (Nat.le_add_right n i)]
      exact (hage _ h1).1
  · change inDegree G.2 0 = 0
    rw [hin 0 hn0]
    exact h.root.1
  · change outDegree G.2 0 = 1
    rw [hout 0 hn0]
    exact h.root.2
  · intro v hv
    rw [hlen] at hv
    rw [htips, Finset.mem_Ico]
    rcases lt_or_ge v n with h' | h'
    · refine ⟨(hage v h').1.le, (hage v h').2, ?_, hreach v h'⟩
      constructor
      · intro h0
        exact absurd h0 (hage v h').1.ne'
      · intro h0
        omega
    · refine ⟨(htip v h').ge, (htip v h').le.trans ht₀.le, ?_, ?_⟩
      · exact ⟨fun _ => ⟨h', hv⟩, fun _ => htip v h'⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h'
        have hi : i < s.active.length := by omega
        exact (hreach _ (h.active_lt _ (List.getElem_mem hi))).tail
          ⟨_, List.mem_append_right _ (mem_tipEdges.mpr ⟨i, hi, rfl⟩), rfl, rfl⟩
  · intro v hv hv'
    rw [hlen] at hv'
    change ((inDegree G.2 v = 1 ∧ (outDegree G.2 v = 0 ∨ outDegree G.2 v = 2)) ∨
      (inDegree G.2 v = 2 ∧ outDegree G.2 v = 1)) ∧ inWeight G.2 v = 1
    rcases lt_or_ge v n with h' | h'
    · rw [hin v h', hout v h', hwt v h']
      obtain ⟨h1, h2⟩ := h.vertex v hv h'
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1
      · exact Or.inl ⟨h1.1, Or.inr h1.2⟩
      · exact Or.inr h1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h'
      have hi : i < k := by omega
      rw [hin' i hi, hout' _ h', hwt' i hi]
      simp

/-! ### Histories of splits -/

/-- If every event is a split, every vertex has at most one incoming edge. -/
private lemma inDegree_grow_le_one {ω : History}
    (hω : ∀ n, 0 < (ω n).1 ∧ ValidEvent (grow ω n).active.length (ω n).2)
    (hs : ∀ n, ∃ i, (ω n).2 = Sum.inl i) (n v : ℕ) : inDegree (grow ω n).edges v ≤ 1 := by
  induction n with
  | zero => simp [grow, initialState, inDegree]
  | succ n ih =>
    have h := wellFormed_grow hω n
    obtain ⟨A, E, heq, hE, -, -, -, -, hlen⟩ :=
      exists_advance_eq (hω n).2 h.active_lt (arrival ω (n + 1))
    rw [grow, heq, inDegree_append]
    by_cases hv : v = (grow ω n).times.length
    · rw [inDegree_eq_zero fun e he => by
        have := (h.edge e he).2.1
        omega, zero_add]
      exact (List.length_filter_le _ _).trans (hlen (hs n)).le
    · rw [inDegree_eq_zero (E := E) fun e he => by
        rw [(hE e he).2.1]
        exact fun h' => hv h'.symm, add_zero]
      exact ih

/-- **Histories of splits give species trees.** If every waiting time is positive and every event is
a split of a lineage present before it, then after any number `n` of events the network stopped at
any `t₀` has no reticulation: every vertex has at most one incoming edge. -/
theorem isSpeciesTree_closeAt {ω : History}
    (hω : ∀ n, 0 < (ω n).1 ∧ ValidEvent (grow ω n).active.length (ω n).2)
    (hs : ∀ n, ∃ i, (ω n).2 = Sum.inl i) (t₀ : ℝ) (n : ℕ) :
    IsSpeciesTree (closeAt t₀ (grow ω n)) := by
  have h := wellFormed_grow hω n
  intro v hv
  change inDegree ((grow ω n).edges ++ tipEdges _ _) v ≤ 1
  rw [inDegree_append]
  rcases lt_or_ge v (grow ω n).times.length with hv' | hv'
  · rw [inDegree_eq_zero (E := tipEdges _ _) fun e he => by
      obtain ⟨i, _, rfl⟩ := mem_tipEdges.mp he
      simp only
      omega, add_zero]
    exact inDegree_grow_le_one hω hs n v
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hv'
    have hi : i < (grow ω n).active.length := by
      simp only [closeAt, List.length_append, List.length_map, List.length_replicate] at hv
      omega
    rw [inDegree_eq_zero fun e he => by
      have := (h.edge e he).2.1
      omega, zero_add, inDegree, filter_tipEdges _ _ i hi]
    rfl

/-! ### Parallel branches -/

private lemma exists_edges_grow_add (ω : History) (m n : ℕ) :
    ∃ L, (grow ω (m + n)).edges = (grow ω m).edges ++ L := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    rw [← add_assoc, grow]
    rcases (ω (m + n)).2 with i | ⟨i, j, γ⟩ <;> simp [advance, hL]

/-- **An early merge gives parallel branches.** If the first two events are valid among the lineages
present before them and the second one is a merge, then after any number `n ≥ 2` of events the
network stopped at any `t₀` has two distinct edges with the same endpoints. -/
theorem hasParallelBranches_closeAt {ω : History}
    (hω : ∀ n < 2, ValidEvent (grow ω n).active.length (ω n).2)
    (h1 : (ω 1).2 ∈ Set.range (Sum.inr : ℕ × ℕ × ℝ → Event)) (t₀ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    HasParallelBranches (closeAt t₀ (grow ω n)) := by
  obtain ⟨⟨i, j, γ⟩, hγ⟩ := h1
  have h0 : (ω 0).2 = .inl 0 := by
    have h := hω 0 two_pos
    rcases h' : (ω 0).2 with i | ⟨i, j, γ⟩
    · rw [h'] at h
      have : i < 1 := h
      obtain rfl : i = 0 := by omega
      rfl
    · rw [h'] at h
      have h2 : i < j ∧ j < 1 := ⟨h.1, h.2.1⟩
      omega
  have hg1 : grow ω 1 = ⟨[1, 1], [(0, 1, 1)], [0, arrival ω 1]⟩ := by
    simp [grow, h0, advance, initialState]
  have hv := hω 1 one_lt_two
  rw [hg1, ← hγ] at hv
  have h2 : i < j ∧ j < 2 := ⟨hv.1, hv.2.1⟩
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  have hg2 : (grow ω 2).edges = [(0, 1, 1), (1, 2, γ), (1, 2, 1 - γ)] := by
    rw [grow, hg1, ← hγ]
    simp [advance]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨L, hL⟩ := exists_edges_grow_add ω 2 m
  have hG : (closeAt t₀ (grow ω (2 + m))).2 = (0, 1, 1) :: (1, 2, γ) :: (1, 2, 1 - γ) ::
      (L ++ tipEdges (grow ω (2 + m)).times.length (grow ω (2 + m)).active) := by
    simp [closeAt, hL, hg2]
  have hlen : 3 ≤ (closeAt t₀ (grow ω (2 + m))).2.length := by
    rw [hG]
    simp
  refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp, ?_, ?_⟩ <;> simp [hG]

end WantedExt.Biology.BirthHybridizationPriorWanted
