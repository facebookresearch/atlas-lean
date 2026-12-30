/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TspDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Rotate

/-!
# SAT reduces to TRAVELING SALESPERSON (SYMMETRIC)

This module proves `satDec_polyManyOneRed_tsp`: SAT reduces to TRAVELING SALESPERSON
(SYMMETRIC).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Tsp

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance HamiltonianPathUndirectedFeasible)

/-! ### From a graph to a TSP instance -/

-- The number of times the edge list `E` lists the pair `(a, b)`.
private def occ (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  (E.filter fun e => decide (e.1 = a) && decide (e.2 = b)).length

-- The weight between cities `a` and `b`: `0` when they coincide, `1` when `E` lists them in
-- some order, and `2` otherwise.
private def cost (E : List (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if decide (a = b) then 0 else if decide (occ E a b = 0) && decide (occ E b a = 0) then 2 else 1

-- The endpoints of the listed edges, two for each edge.
private def ends (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

-- The number of cities: the number `n` of vertices, unless it exceeds the number of endpoints
-- plus one, which a graph with a Hamiltonian path never does, and then `0`.
private def cities (g : HamiltonianPathUndirectedInstance) : ℕ :=
  if decide (g.1 < (ends g.2).length + 2) then g.1 else 0

-- The weight matrix on the cities.
private def weights (g : HamiltonianPathUndirectedInstance) : List (List ℕ) :=
  (List.range (cities g)).map fun a => (List.range (cities g)).map (cost g.2 a)

-- A listed pair `(u, v)` has `u, v < n` and `u ≠ v`, is listed once, and `(v, u)` is not listed.
private def goodPair (g : HamiltonianPathUndirectedInstance) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < g.1) && decide (e.2 < g.1) && !decide (e.1 = e.2) &&
    decide (occ g.2 e.1 e.2 = 1) && decide (occ g.2 e.2 e.1 = 0)

-- The graph is well formed and passes the size test of `cities`.
private def admissible (g : HamiltonianPathUndirectedInstance) : Bool :=
  decide (0 < g.1) && decide (g.1 < (ends g.2).length + 2) &&
    decide ((g.2.filter fun e => !goodPair g e).length = 0)

-- The TSP instance of a graph: its weight matrix and the bound `n + 1`. A graph that is not
-- admissible gives the malformed instance with no city.
private def toTsp (g : HamiltonianPathUndirectedInstance) : TspInstance :=
  if admissible g then (g.1, weights g, g.1 + 1) else (0, [], 0)

-- The reduction on bit strings.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := HamiltonianPathUndirectedInstance) x).elim
    ((0, [], 0) : TspInstance) toTsp)

/-! ### The reduction is polynomial-time -/

section Poly

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

-- Filtering a list by a test that reads a shared context.
private theorem polyFilter {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun q : α × δ => p q.1 q.2) : PolyRaw fun a => (h a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a d => if p a d then [d] else []) hh
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  generalize h a = l
  induction l with
  | nil => rfl
  | cons d l ih => cases hd : p a d <;> simp [hd, ih]

end Poly

-- The number of cities is at most twice the length of the encoding, plus one.
private theorem cities_le (g : HamiltonianPathUndirectedInstance) :
    cities g ≤ 2 * (bitEncode g).length + 1 := by
  have hends : (ends g.2).length = 2 * g.2.length := by
    simp only [ends, List.length_flatMap, List.length_cons, List.length_nil, zero_add,
      Nat.reduceAdd, List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  have hE := PolyRaw.length_le_encode_list g.2
  have hg : (bitEncode g.2).length ≤ (bitEncode g).length := by
    rw [PolyRaw.encode_prod g, List.length_append]
    omega
  unfold cities
  split_ifs with h <;> simp only [decide_eq_true_eq] at * <;> omega

private theorem polyToTsp : PolyRaw toTsp := by
  -- Tests on two natural numbers computed from the same input.
  have eqN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b = g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hf hg) PolyRaw.natEq
  have ltN : ∀ {β : Type} [BitstringEncoding β] {f g : β → ℕ}, PolyRaw f → PolyRaw g →
      PolyRaw fun b => decide (f b < g b) := fun hf hg =>
    PolyRaw.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (PolyRaw.pair hf hg) PolyRaw.natLt
  -- Counting the listed copies of a pair.
  have hocc : PolyRaw fun q : List (ℕ × ℕ) × (ℕ × ℕ) => occ q.1 q.2.1 q.2.2 := by
    -- The input `(q, e)` for a listed pair `e`.
    have he₁ : PolyRaw fun r : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.1 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have he₂ : PolyRaw fun r : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have ha : PolyRaw fun r : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.1 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst
    have hb : PolyRaw fun r : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.2 :=
      PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd
    exact PolyRaw.comp (polyFilter (p := fun (q : List (ℕ × ℕ) × (ℕ × ℕ)) (e : ℕ × ℕ) =>
        decide (e.1 = q.2.1) && decide (e.2 = q.2.2)) PolyRaw.fst
      (PolyRaw.boolOp (· && ·) (eqN he₁ ha) (eqN he₂ hb))) PolyRaw.length
  -- The same count for a pair read from any input.
  have occOf : ∀ {β : Type} [BitstringEncoding β] {E : β → List (ℕ × ℕ)} {a b : β → ℕ},
      PolyRaw E → PolyRaw a → PolyRaw b → PolyRaw fun x => occ (E x) (a x) (b x) :=
    fun hE ha hb => PolyRaw.comp (g := fun q : List (ℕ × ℕ) × (ℕ × ℕ) => occ q.1 q.2.1 q.2.2)
      (PolyRaw.pair hE (PolyRaw.pair ha hb)) hocc
  -- The weight between two cities read from the input `(E, (a, b))`.
  have hcost : PolyRaw fun q : List (ℕ × ℕ) × (ℕ × ℕ) => cost q.1 q.2.1 q.2.2 := by
    have ha : PolyRaw fun q : List (ℕ × ℕ) × (ℕ × ℕ) => q.2.1 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hb : PolyRaw fun q : List (ℕ × ℕ) × (ℕ × ℕ) => q.2.2 :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    exact PolyRaw.ite (eqN ha hb) (PolyRaw.const 0)
      (PolyRaw.ite (PolyRaw.boolOp (· && ·) (eqN (occOf PolyRaw.fst ha hb) (PolyRaw.const 0))
        (eqN (occOf PolyRaw.fst hb ha) (PolyRaw.const 0))) (PolyRaw.const 2) (PolyRaw.const 1))
  -- The size test and the number of cities.
  have hends : PolyRaw ends :=
    PolyRaw.listFlatMap (f := fun (_ : List (ℕ × ℕ)) (e : ℕ × ℕ) => [e.1, e.2]) PolyRaw.id
      (PolyRaw.cons (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
        (PolyRaw.singleton (PolyRaw.comp PolyRaw.snd PolyRaw.snd)))
  have hsize : PolyRaw fun g : HamiltonianPathUndirectedInstance =>
      decide (g.1 < (ends g.2).length + 2) :=
    ltN PolyRaw.fst (PolyRaw.comp (g := fun m : ℕ => m + 1)
      (PolyRaw.comp (g := fun m : ℕ => m + 1) (PolyRaw.comp (g := fun l : List ℕ => l.length)
        (PolyRaw.comp (g := ends) PolyRaw.snd hends) PolyRaw.length) PolyRaw.succ) PolyRaw.succ)
  have hcities : PolyRaw cities := PolyRaw.ite hsize PolyRaw.fst (PolyRaw.const 0)
  -- The weight matrix: one row for each city, under the input `(g, a)`.
  have hrow : PolyRaw fun p : HamiltonianPathUndirectedInstance × ℕ =>
      (List.range (cities p.1)).map (cost p.1.2 p.2) :=
    PolyRaw.listMap (h := fun p : HamiltonianPathUndirectedInstance × ℕ =>
        List.range (cities p.1)) (f := fun p b => cost p.1.2 p.2 b)
      (PolyRaw.range (PolyRaw.comp PolyRaw.fst hcities)
        (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun p => by
          have h₁ := cities_le p.1
          have h₂ : (bitEncode p.1).length ≤ (bitEncode p).length := by
            rw [PolyRaw.encode_prod p, List.length_append, length_delimit]
            omega
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega)
      (PolyRaw.comp (g := fun q : List (ℕ × ℕ) × (ℕ × ℕ) => cost q.1 q.2.1 q.2.2)
        (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
          (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)) hcost)
  have hweights : PolyRaw weights :=
    PolyRaw.listMap (h := fun g : HamiltonianPathUndirectedInstance => List.range (cities g))
      (f := fun g a => (List.range (cities g)).map (cost g.2 a))
      (PolyRaw.range hcities (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun g => by
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X] using cities_le g) hrow
  -- The admissibility test, with the test of one listed pair `e` under the input `(g, e)`.
  have hu : PolyRaw fun r : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => r.2.1 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hv : PolyRaw fun r : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => r.2.2 :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hn : PolyRaw fun r : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => r.1.1 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hE : PolyRaw fun r : HamiltonianPathUndirectedInstance × (ℕ × ℕ) => r.1.2 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hbad : PolyRaw fun r : HamiltonianPathUndirectedInstance × (ℕ × ℕ) =>
      !goodPair r.1 r.2 :=
    (PolyRaw.boolOp (fun x y => !(x && y))
      (PolyRaw.boolOp (fun x y => x && !y)
        (PolyRaw.boolOp (· && ·) (ltN hu hn) (ltN hv hn)) (eqN hu hv))
      (PolyRaw.boolOp (· && ·) (eqN (occOf hE hu hv) (PolyRaw.const 1))
        (eqN (occOf hE hv hu) (PolyRaw.const 0)))).congr fun r => by
      simp only [goodPair, Bool.and_assoc]
  have hadm : PolyRaw admissible :=
    PolyRaw.boolOp (· && ·)
      (PolyRaw.boolOp (· && ·) (ltN (PolyRaw.const 0) PolyRaw.fst) hsize)
      (eqN (PolyRaw.comp (polyFilter (p := fun (g : HamiltonianPathUndirectedInstance)
        (e : ℕ × ℕ) => !goodPair g e) PolyRaw.snd hbad) PolyRaw.length) (PolyRaw.const 0))
  exact PolyRaw.ite hadm (PolyRaw.pair PolyRaw.fst (PolyRaw.pair hweights
    (PolyRaw.comp PolyRaw.fst PolyRaw.succ))) (PolyRaw.const _)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical HamiltonianPathUndirectedInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable HamiltonianPathUndirectedInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  exact (PolyRaw.decodeElim hc hd polyToTsp _).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-! ### Weights and well-formedness -/

private theorem occ_eq_count (E : List (ℕ × ℕ)) (a b : ℕ) : occ E a b = E.count (a, b) := by
  rw [occ, List.count_eq_length_filter]
  congr 1

-- Between distinct cities, the weight is `1` when the pair is listed in some order and `2`
-- otherwise.
private theorem cost_of_ne {E : List (ℕ × ℕ)} {a b : ℕ} (h : a ≠ b) :
    cost E a b = if (a, b) ∈ E ∨ (b, a) ∈ E then 1 else 2 := by
  by_cases h₁ : (a, b) ∈ E <;> by_cases h₂ : (b, a) ∈ E <;>
    simp [cost, h, h₁, h₂, occ_eq_count, List.count_eq_zero]

private theorem cost_le_two (E : List (ℕ × ℕ)) (a b : ℕ) : cost E a b ≤ 2 := by
  unfold cost
  split_ifs <;> omega

private theorem cost_comm (E : List (ℕ × ℕ)) (a b : ℕ) : cost E a b = cost E b a := by
  by_cases h : a = b
  · rw [h]
  · simp only [cost_of_ne h, cost_of_ne (Ne.symm h), or_comm]

private theorem weights_getD {g : HamiltonianPathUndirectedInstance} {a b : ℕ}
    (ha : a < cities g) (hb : b < cities g) :
    ((weights g).getD a []).getD b 0 = cost g.2 a b := by
  simp [weights, List.getD_eq_getElem?_getD, ha, hb]

-- Two vertices are adjacent exactly when they are distinct and at weight `1`.
private theorem adj_iff {g : HamiltonianPathUndirectedInstance} {u v : Fin g.1} :
    (HamiltonianPathUndirected.Graph g).Adj u v ↔ u.val ≠ v.val ∧ cost g.2 u v = 1 := by
  rw [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    ← Fin.val_ne_iff]
  refine and_congr_right fun h => ?_
  rw [cost_of_ne h]
  split_ifs with hl <;> simp [hl]

private theorem goodPair_iff (g : HamiltonianPathUndirectedInstance) (e : ℕ × ℕ) :
    goodPair g e = true ↔
      (e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ g.2) ∧ g.2.count e = 1 := by
  simp only [goodPair, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, occ_eq_count, Prod.mk.eta, List.count_eq_zero]
  tauto

private theorem admissible_iff (g : HamiltonianPathUndirectedInstance) :
    admissible g = true ↔
      HamiltonianPathUndirected.WellFormed g ∧ g.1 < (ends g.2).length + 2 := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, List.length_eq_zero_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false, goodPair_iff,
    HamiltonianPathUndirected.WellFormed, List.nodup_iff_count_eq_one]
  constructor
  · rintro ⟨⟨hn, hs⟩, h⟩
    exact ⟨⟨hn, fun e he => (h e he).2, fun e he => (h e he).1⟩, hs⟩
  · rintro ⟨⟨hn, hc, h⟩, hs⟩
    exact ⟨⟨hn, hs⟩, fun e he => ⟨h e he, hc e he⟩⟩

-- With at least two vertices, every vertex on a Hamiltonian path has a neighbour, so it ends a
-- listed edge.
private theorem lt_of_feasible {g : HamiltonianPathUndirectedInstance}
    (h : HamiltonianPathUndirectedFeasible g) : g.1 < (ends g.2).length + 2 := by
  obtain ⟨path, -, hlen, hall, hadj⟩ := h
  rcases Nat.lt_or_ge g.1 2 with h2 | h2
  · omega
  have hsub : Finset.range g.1 ⊆ (ends g.2).toFinset := by
    intro v hv
    have hv' := Finset.mem_range.mp hv
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem (hall ⟨v, hv'⟩)
    obtain ⟨w, hw⟩ : ∃ w, (HamiltonianPathUndirected.Graph g).Adj ⟨v, hv'⟩ w := by
      rw [← hpj]
      by_cases hj₁ : j + 1 < path.length
      · exact ⟨_, hadj j hj₁⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        exact ⟨_, (hadj i hj).symm⟩
    rw [HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at hw
    simp only [ends, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    rcases hw.2 with he | he
    · exact ⟨_, he, Or.inl rfl⟩
    · exact ⟨_, he, Or.inr rfl⟩
  have h₁ := Finset.card_le_card hsub
  have h₂ := (ends g.2).toFinset_card_le
  rw [Finset.card_range] at h₁
  omega

/-! ### Tours and Hamiltonian paths -/

private theorem tourLength_eq {g : HamiltonianPathUndirectedInstance} (hc : cities g = g.1)
    {tour : List ℕ} (hin : ∀ x ∈ tour, x < g.1) :
    TourLength (weights g) tour = ((List.range tour.length).map fun j =>
      cost g.2 (tour.getD j 0) (tour.getD ((j + 1) % tour.length) 0)).sum := by
  unfold TourLength
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have hk := Nat.mod_lt (j + 1) (show 0 < tour.length by omega)
  rw [weights_getD (by rw [hc, List.getD_eq_getElem _ _ hj']; exact hin _ (List.getElem_mem _))
    (by rw [hc, List.getD_eq_getElem _ _ hk]; exact hin _ (List.getElem_mem _))]

-- A Hamiltonian path closes into a tour of `n - 1` legs of weight `1` and one of weight at most
-- `2`.
private theorem tsp_of_path {g : HamiltonianPathUndirectedInstance} (hn : 0 < g.1)
    (hc : cities g = g.1) (h : HamiltonianPathUndirectedFeasible g) :
    TspFeasible (g.1, weights g, g.1 + 1) := by
  obtain ⟨path, hnd, hlen, hall, hadj⟩ := h
  have hin : ∀ x ∈ path.map Fin.val, x < g.1 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.isLt
  refine ⟨path.map Fin.val, hnd.map Fin.val_injective, by rw [List.length_map, hlen],
    fun v hv => List.mem_map.mpr ⟨⟨v, hv⟩, hall _, rfl⟩, ?_⟩
  change TourLength (weights g) (path.map Fin.val) ≤ g.1 + 1
  rw [tourLength_eq hc hin, List.length_map, hlen]
  obtain ⟨m, hm⟩ : ∃ m, g.1 = m + 1 := ⟨g.1 - 1, by omega⟩
  calc ((List.range g.1).map fun j => cost g.2 ((path.map Fin.val).getD j 0)
          ((path.map Fin.val).getD ((j + 1) % g.1) 0)).sum
      ≤ ((List.range g.1).map fun j => if j + 1 < g.1 then 1 else 2).sum := by
        refine List.sum_le_sum fun j hj => ?_
        have hj' := List.mem_range.mp hj
        split_ifs with hj₁
        · rw [Nat.mod_eq_of_lt hj₁, List.getD_eq_getElem _ _ (by simpa [hlen] using hj'),
            List.getD_eq_getElem _ _ (by simpa [hlen] using hj₁), List.getElem_map,
            List.getElem_map]
          exact (adj_iff.mp (hadj j (by omega))).2.le
        · exact cost_le_two _ _ _
    _ = g.1 + 1 := by
        rw [hm, List.sum_range_succ]
        have hone : ((List.range m).map fun j => if j + 1 < m + 1 then 1 else 2) =
            (List.range m).map fun _ => 1 :=
          List.map_congr_left fun j hj => by simp [show j + 1 < m + 1 by
            have := List.mem_range.mp hj; omega]
        rw [hone]
        simp

-- A tour of weight at most `n + 1` has at most one leg of weight `2`; cutting it there leaves a
-- Hamiltonian path.
private theorem path_of_tour {E : List (ℕ × ℕ)} {tour : List ℕ} (hn : 0 < tour.length)
    (hnd : tour.Nodup) (hall : ∀ v < tour.length, v ∈ tour) (hin : ∀ x ∈ tour, x < tour.length)
    (hle : ((List.range tour.length).map fun j => cost E (tour.getD j 0)
      (tour.getD ((j + 1) % tour.length) 0)).sum ≤ tour.length + 1) :
    HamiltonianPathUndirectedFeasible (tour.length, E) := by
  rcases Nat.lt_or_ge tour.length 2 with h2 | h2
  · -- A single city.
    refine ⟨[⟨0, hn⟩], List.nodup_singleton _, by simp; omega, fun v => ?_, fun j hj => ?_⟩
    · have := v.isLt
      simp only [List.mem_singleton]
      exact Fin.ext (by simp at this ⊢; omega)
    · simp at hj
  set f : ℕ → ℕ := fun j => cost E (tour.getD j 0) (tour.getD ((j + 1) % tour.length) 0)
    with hf
  have hget : ∀ j (hj : j < tour.length), tour.getD j 0 = tour[j] := fun j hj =>
    List.getD_eq_getElem _ _ hj
  -- Consecutive cities of the tour differ.
  have hne : ∀ j < tour.length, tour.getD j 0 ≠ tour.getD ((j + 1) % tour.length) 0 := by
    intro j hj heq
    rw [hget j hj, hget _ (Nat.mod_lt _ hn), hnd.getElem_inj_iff] at heq
    rcases Nat.lt_or_ge (j + 1) tour.length with h | h
    · rw [Nat.mod_eq_of_lt h] at heq
      omega
    · rw [show j + 1 = tour.length by omega, Nat.mod_self] at heq
      omega
  have h₁ : ∀ j < tour.length, 1 ≤ f j := fun j hj => by
    simp only [hf]
    rw [cost_of_ne (hne j hj)]
    split_ifs <;> omega
  -- At most one leg weighs `2`.
  have huniq : ∀ j j', j < tour.length → j' < tour.length → 2 ≤ f j → 2 ≤ f j' → j = j' := by
    intro j j' hj hj' h₂ h₂'
    by_contra hjj
    have hs : ∑ i ∈ Finset.range tour.length, f i ≤ tour.length + 1 := hle
    have hsplit : ∑ i ∈ Finset.range tour.length, (f i - 1) + tour.length =
        ∑ i ∈ Finset.range tour.length, f i := by
      rw [← Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (h₁ i (Finset.mem_range.mp hi)),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hpair : f j - 1 + (f j' - 1) ≤ ∑ i ∈ Finset.range tour.length, (f i - 1) := by
      rw [← Finset.sum_pair (f := fun i => f i - 1) hjj]
      refine Finset.sum_le_sum_of_subset fun i hi => ?_
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
    omega
  -- Every leg but one, the `k`-th, weighs `1`.
  obtain ⟨k, hk, hone⟩ : ∃ k < tour.length, ∀ m < tour.length, m ≠ k → f m = 1 := by
    by_cases hex : ∃ k < tour.length, 2 ≤ f k
    · obtain ⟨k, hk, hk₂⟩ := hex
      refine ⟨k, hk, fun m hm hmk => ?_⟩
      by_contra hm₁
      exact hmk (huniq m k hm hk (by have := h₁ m hm; omega) hk₂)
    · simp only [not_exists, not_and, not_le] at hex
      exact ⟨tour.length - 1, by omega, fun m hm _ => by
        have := h₁ m hm
        have := hex m hm
        omega⟩
  -- The path starts right after the `k`-th leg.
  let toFin : ℕ → Fin tour.length := fun x => ⟨x % tour.length, Nat.mod_lt _ hn⟩
  have hval : ∀ i (hi : i < ((tour.rotate (k + 1)).map toFin).length),
      (((tour.rotate (k + 1)).map toFin)[i]).val = tour.getD ((i + (k + 1)) % tour.length) 0 := by
    intro i hi
    rw [List.getElem_map, List.getElem_rotate, hget _ (Nat.mod_lt _ hn)]
    exact Nat.mod_eq_of_lt (hin _ (List.getElem_mem _))
  refine ⟨(tour.rotate (k + 1)).map toFin, ?_, by simp, fun v => ?_, fun j hj => ?_⟩
  · refine (List.nodup_rotate.mpr hnd).map_on fun x hx y hy hxy => ?_
    have := congrArg Fin.val hxy
    simp only [toFin, Nat.mod_eq_of_lt (hin x (List.mem_rotate.mp hx)),
      Nat.mod_eq_of_lt (hin y (List.mem_rotate.mp hy))] at this
    exact this
  · exact List.mem_map.mpr ⟨v.val, List.mem_rotate.mpr (hall v.val v.isLt),
      Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
  · have hj' : j + 1 < tour.length := by simpa using hj
    set m := (j + (k + 1)) % tour.length with hm
    have hm₁ : (j + 1 + (k + 1)) % tour.length = (m + 1) % tour.length := by
      rw [hm, show j + 1 + (k + 1) = j + (k + 1) + 1 by ring, Nat.add_mod,
        Nat.mod_eq_of_lt (show 1 < tour.length by omega)]
    -- The leg `m` is not the `k`-th leg.
    have hmk : m ≠ k := by
      intro hmk
      rcases Nat.lt_or_ge (j + (k + 1)) tour.length with h | h
      · rw [hm, Nat.mod_eq_of_lt h] at hmk
        omega
      · rw [hm, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hmk
        omega
    rw [adj_iff, hval, hval, hm₁]
    exact ⟨hne m (Nat.mod_lt _ hn), hone m (Nat.mod_lt _ hn) hmk⟩

private theorem feasible_iff {g : HamiltonianPathUndirectedInstance} (hg : admissible g = true) :
    TspFeasible (g.1, weights g, g.1 + 1) ↔ HamiltonianPathUndirectedFeasible g := by
  obtain ⟨⟨hn, -, -⟩, hs⟩ := (admissible_iff g).mp hg
  have hc : cities g = g.1 := by simp [cities, hs]
  refine ⟨fun ⟨tour, hnd, hlen, hall, hle⟩ => ?_, tsp_of_path hn hc⟩
  -- The cities of a tour are the numbers below `n`.
  have hin : ∀ x ∈ tour, x < g.1 := by
    have hsub : Finset.range g.1 ⊆ tour.toFinset := fun v hv =>
      List.mem_toFinset.mpr (hall v (Finset.mem_range.mp hv))
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_range])
    exact fun x hx => Finset.mem_range.mp (heq ▸ List.mem_toFinset.mpr hx)
  rw [tourLength_eq hc hin] at hle
  obtain ⟨n, E⟩ := g
  dsimp only at hlen hall hin hle hn ⊢
  subst hlen
  exact path_of_tour hn hnd hall hin hle

private theorem wellFormed_weights {g : HamiltonianPathUndirectedInstance} (hn : 0 < g.1)
    (hc : cities g = g.1) : WellFormed (g.1, weights g, g.1 + 1) := by
  refine ⟨hn, by simp [weights, hc], fun row hrow => ?_, fun a ha b hb => ?_, fun a ha => ?_⟩
  · simp only [weights, List.mem_map] at hrow
    obtain ⟨a, -, rfl⟩ := hrow
    simp [hc]
  · rw [weights_getD (by rw [hc]; exact ha) (by rw [hc]; exact hb),
      weights_getD (by rw [hc]; exact hb) (by rw [hc]; exact ha), cost_comm]
  · rw [weights_getD (by rw [hc]; exact ha) (by rw [hc]; exact ha)]
    simp [cost]

/-! ### The reduction -/

private theorem hamDec_eq_tspDec (x : List Bool) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x = tspDec (reduce x) := by
  have htsp : ∀ y : TspInstance, tspDec (bitEncode y) = true ↔ WellFormed y ∧ TspFeasible y :=
    fun y => by simp [tspDec]
  rw [Bool.eq_iff_iff, reduce, htsp]
  unfold HamiltonianPathUndirected.hamiltonianPathUndirectedDec
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [WellFormed]
  | some g =>
    simp only [Option.elim_some, decide_eq_true_eq]
    unfold toTsp
    split_ifs with hg
    · obtain ⟨hw, hs⟩ := (admissible_iff g).mp hg
      rw [feasible_iff hg]
      exact ⟨fun h => ⟨wellFormed_weights hw.1 (by simp [cities, hs]), h.2⟩,
        fun h => ⟨hw, h.2⟩⟩
    · constructor
      · rintro ⟨hw, hf⟩
        exact absurd ((admissible_iff g).mpr ⟨hw, lt_of_feasible hf⟩) hg
      · rintro ⟨hw, -⟩
        exact absurd hw.1 (lt_irrefl 0)

/-- **SAT reduces to TRAVELING SALESPERSON (SYMMETRIC).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), TRAVELING SALESPERSON PROBLEM. -/
public theorem satDec_polyManyOneRed_tsp :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tspDec :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduce, polyReduce, hamDec_eq_tspDec⟩

end MetaMathlibExt.Complexity.NPComplete.Tsp
