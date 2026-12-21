/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TravelingRepairmanDefs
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
import Mathlib.Data.Sym.Sym2

/-!
# SAT reduces to TRAVELING REPAIRMAN (MINIMUM LATENCY)

This module proves `satDec_polyManyOneRed_travelingRepairman`: SAT reduces to TRAVELING REPAIRMAN
(MINIMUM LATENCY).

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TravelingRepairman

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

/-! ### The instance built from a graph -/

-- An instance of undirected Hamiltonian path: a vertex count `n` and an edge list `E`.
private abbrev Graph' := HamiltonianPathUndirected.HamiltonianPathUndirectedInstance

-- The pair `(a, b)` is listed in `E` in one of its two orders.
private def joined (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

-- The distance between locations `a` and `b` for the graph `(n, E)`: the locations are the
-- vertices `0, …, n - 1` and an apex `n` at distance `1` from all of them; two vertices are at
-- distance `1` when they are joined and `2` otherwise.
private def entry (g : Graph') (a b : ℕ) : ℕ :=
  if decide (a = b) then 0 else if decide (a = g.1) || decide (b = g.1) then 1
  else if joined g.2 a b then 1 else 2

-- The number `n + 1` of locations, cut to `0` unless `n` is at most the number of edges plus one,
-- as on every graph with a Hamiltonian path.
private def side (g : Graph') : ℕ := if decide (g.1 < g.2.length + 2) then g.1 + 1 else 0

-- The distance matrix of the locations.
private def matrix (g : Graph') : List (List ℕ) :=
  (List.range (side g)).map fun a => (List.range (side g)).map (entry g a)

-- The bound: one copy of `b` for each pair `b < a` of locations, so `0 + 1 + ⋯ + n` in all.
private def latencyBound (g : Graph') : ℕ :=
  ((List.range (side g)).flatMap fun a =>
    (List.range (side g)).flatMap fun b => if decide (b < a) then [b] else []).length

-- The edge `e` occurs exactly once in `E`.
private def once (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide ((E.flatMap fun f => if decide (f.1 = e.1) && decide (f.2 = e.2) then [f.1] else []).length
    = 1)

-- The edge `e = (u, v)` of `E` has `u, v < n`, `u ≠ v`, the pair `(v, u)` is not in `E`, and `e`
-- is not repeated.
private def edgeOk (g : Graph') (e : ℕ × ℕ) : Bool :=
  decide (e.1 < g.1) && decide (e.2 < g.1) && !decide (e.1 = e.2) &&
    !(g.2.any fun f => decide (f.1 = e.2) && decide (f.2 = e.1)) && once g.2 e

-- Well-formedness of a graph, as a test.
private def wellFormedB (g : Graph') : Bool := decide (0 < g.1) && g.2.all (edgeOk g)

-- The instance of TRAVELING REPAIRMAN built from a graph `(n, E)`: the `n + 1` locations of
-- `entry`, the apex `n` as the start and the bound `0 + 1 + ⋯ + n`. A malformed graph, or one with
-- more than one vertex beyond its number of edges, gives the malformed instance with no location.
private def image (g : Graph') : TravelingRepairmanInstance :=
  if wellFormedB g && decide (g.1 < g.2.length + 2) then (side g, matrix g, g.1, latencyBound g)
  else (0, [], 0, 0)

-- The reduction on bit strings.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Graph') x).elim ((0, [], 0, 0) : TravelingRepairmanInstance) image)

/-! ### The reduction is polynomial-time -/

-- Some entry of a list of Booleans is true.
private theorem polyAny : PolyRaw (fun l : List Bool => l.any id) := by
  have hf : PolyRaw (fun p : Bool × Bool => p.1 || p.2) :=
    PolyRaw.boolOp (· || ·) PolyRaw.fst PolyRaw.snd
  have h := PolyRaw.foldl hf (Polynomial.C 1) fun c l => by
    simp [PolyRaw.encode_bool]
  have key : ∀ (l : List Bool) (c : Bool), l.foldl (fun c a => c || a) c = (c || l.any id) := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons a l ih => intro c; simp [ih, Bool.or_assoc]
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const false) PolyRaw.id) h).congr fun l => by
    simp [key]

-- Every entry of a list of Booleans is true.
private theorem polyAll : PolyRaw (fun l : List Bool => l.all id) := by
  have hf : PolyRaw (fun p : Bool × Bool => p.1 && p.2) :=
    PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd
  have h := PolyRaw.foldl hf (Polynomial.C 1) fun c l => by
    simp [PolyRaw.encode_bool]
  have key : ∀ (l : List Bool) (c : Bool), l.foldl (fun c a => c && a) c = (c && l.all id) := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons a l ih => intro c; simp [ih, Bool.and_assoc]
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const true) PolyRaw.id) h).congr fun l => by
    simp [key]

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

-- A test of some element of a list with a shared context.
private theorem polyAnyOf {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) : PolyRaw (fun a => (h a).any (p a)) :=
  (PolyRaw.comp (PolyRaw.listMap hh hp) polyAny).congr fun a => by simp [List.any_map]

-- A test of every element of a list with a shared context.
private theorem polyAllOf {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw (fun q : α × δ => p q.1 q.2)) : PolyRaw (fun a => (h a).all (p a)) :=
  (PolyRaw.comp (PolyRaw.listMap hh hp) polyAll).congr fun a => by simp [List.all_map]

private theorem polySide : PolyRaw side :=
  PolyRaw.ite (PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.comp (PolyRaw.comp
      (PolyRaw.comp PolyRaw.snd PolyRaw.length) PolyRaw.succ) PolyRaw.succ)) PolyRaw.natLt)
    (PolyRaw.comp PolyRaw.fst PolyRaw.succ) (PolyRaw.const 0)

private theorem side_le (g : Graph') : side g ≤ (bitEncode g).length + 2 := by
  have h₁ : g.2.length ≤ (bitEncode g.2).length := PolyRaw.length_le_encode_list g.2
  have h₂ : (bitEncode g).length = (delimit (bitEncode g.1)).length + (bitEncode g.2).length := by
    rw [PolyRaw.encode_prod, List.length_append]
  unfold side
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    omega
  · omega

-- The side of the graph in the first component of a pair.
private theorem side_fst_le (p : Graph' × α) : side p.1 ≤ (bitEncode p).length + 2 := by
  have := side_le p.1
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

-- The locations, under a context that determines the graph.
private theorem polyRange {f : α → Graph'} (hf : PolyRaw f)
    (hb : ∀ a, side (f a) ≤ (bitEncode a).length + 2) :
    PolyRaw (fun a => List.range (side (f a))) :=
  PolyRaw.range (PolyRaw.comp hf polySide) (Polynomial.X + Polynomial.C 2) fun a => by
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using hb a

private theorem polyJoined :
    PolyRaw (fun q : (Graph' × ℕ) × ℕ => joined q.1.1.2 q.1.2 q.2) := by
  -- The context `q` and an edge `e`: `r = (q, e)`.
  have he₁ : PolyRaw (fun r : ((Graph' × ℕ) × ℕ) × (ℕ × ℕ) => r.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have he₂ : PolyRaw (fun r : ((Graph' × ℕ) × ℕ) × (ℕ × ℕ) => r.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have ha : PolyRaw (fun r : ((Graph' × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd
  have hb : PolyRaw (fun r : ((Graph' × ℕ) × ℕ) × (ℕ × ℕ) => r.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hE : PolyRaw (fun q : (Graph' × ℕ) × ℕ => q.1.1.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd
  exact polyAnyOf (p := fun q e => (decide (e.1 = q.1.2) && decide (e.2 = q.2)) ||
    (decide (e.1 = q.2) && decide (e.2 = q.1.2))) hE
    (PolyRaw.boolOp (· || ·)
      (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair he₁ ha) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair he₂ hb) PolyRaw.natEq))
      (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair he₁ hb) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair he₂ ha) PolyRaw.natEq)))

private theorem polyEntry : PolyRaw (fun q : (Graph' × ℕ) × ℕ => entry q.1.1 q.1.2 q.2) := by
  have ha : PolyRaw (fun q : (Graph' × ℕ) × ℕ => q.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hb : PolyRaw (fun q : (Graph' × ℕ) × ℕ => q.2) := PolyRaw.snd
  have hn : PolyRaw (fun q : (Graph' × ℕ) × ℕ => q.1.1.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst
  exact PolyRaw.ite (PolyRaw.comp (PolyRaw.pair ha hb) PolyRaw.natEq) (PolyRaw.const 0)
    (PolyRaw.ite (PolyRaw.boolOp (· || ·) (PolyRaw.comp (PolyRaw.pair ha hn) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair hb hn) PolyRaw.natEq))
      (PolyRaw.const 1) (PolyRaw.ite polyJoined (PolyRaw.const 1) (PolyRaw.const 2)))

private theorem polyMatrix : PolyRaw matrix := by
  have hrow : PolyRaw (fun p : Graph' × ℕ => (List.range (side p.1)).map (entry p.1 p.2)) :=
    PolyRaw.listMap (h := fun p : Graph' × ℕ => List.range (side p.1))
      (f := fun p b => entry p.1 p.2 b) (polyRange PolyRaw.fst side_fst_le) polyEntry
  exact PolyRaw.listMap (h := fun g : Graph' => List.range (side g))
    (f := fun g a => (List.range (side g)).map (entry g a))
    (polyRange PolyRaw.id side_le) hrow

private theorem polyLatencyBound : PolyRaw latencyBound := by
  have hcell : PolyRaw (fun q : (Graph' × ℕ) × ℕ =>
      if decide (q.2 < q.1.2) then [q.2] else []) :=
    PolyRaw.ite
      (PolyRaw.comp (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) PolyRaw.natLt)
      (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil
  have hrow : PolyRaw (fun p : Graph' × ℕ =>
      (List.range (side p.1)).flatMap fun b => if decide (b < p.2) then [b] else []) :=
    PolyRaw.listFlatMap (h := fun p : Graph' × ℕ => List.range (side p.1))
      (f := fun p b => if decide (b < p.2) then [b] else [])
      (polyRange PolyRaw.fst side_fst_le) hcell
  exact (PolyRaw.comp (PolyRaw.listFlatMap (h := fun g : Graph' => List.range (side g))
    (f := fun g a => (List.range (side g)).flatMap fun b => if decide (b < a) then [b] else [])
    (polyRange PolyRaw.id side_le) hrow) PolyRaw.length).congr fun _ => rfl

private theorem polyWellFormedB : PolyRaw wellFormedB := by
  -- The graph `g` and an edge `e`: `r = (g, e)`.
  have hn : PolyRaw (fun r : Graph' × (ℕ × ℕ) => r.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hE : PolyRaw (fun r : Graph' × (ℕ × ℕ) => r.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hu : PolyRaw (fun r : Graph' × (ℕ × ℕ) => r.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hv : PolyRaw (fun r : Graph' × (ℕ × ℕ) => r.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  -- The context `r` and a second edge `f`: `s = (r, f)`.
  have sf₁ : PolyRaw (fun s : (Graph' × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have sf₂ : PolyRaw (fun s : (Graph' × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have su : PolyRaw (fun s : (Graph' × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.1) :=
    PolyRaw.comp (f := fun s : (Graph' × (ℕ × ℕ)) × (ℕ × ℕ) => s.1) PolyRaw.fst hu
  have sv : PolyRaw (fun s : (Graph' × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.2) :=
    PolyRaw.comp (f := fun s : (Graph' × (ℕ × ℕ)) × (ℕ × ℕ) => s.1) PolyRaw.fst hv
  have hrev : PolyRaw (fun r : Graph' × (ℕ × ℕ) =>
      r.1.2.any fun f => decide (f.1 = r.2.2) && decide (f.2 = r.2.1)) :=
    polyAnyOf (p := fun r f => decide (f.1 = r.2.2) && decide (f.2 = r.2.1)) hE
      (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair sf₁ sv) PolyRaw.natEq)
        (PolyRaw.comp (PolyRaw.pair sf₂ su) PolyRaw.natEq))
  have hcount : PolyRaw (fun r : Graph' × (ℕ × ℕ) =>
      (r.1.2.flatMap fun f => if decide (f.1 = r.2.1) && decide (f.2 = r.2.2) then [f.1]
        else []).length) :=
    PolyRaw.comp (PolyRaw.listFlatMap
      (f := fun r f => if decide (f.1 = r.2.1) && decide (f.2 = r.2.2) then [f.1] else []) hE
      (PolyRaw.ite (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair sf₁ su) PolyRaw.natEq)
          (PolyRaw.comp (PolyRaw.pair sf₂ sv) PolyRaw.natEq))
        (PolyRaw.singleton sf₁) PolyRaw.nil)) PolyRaw.length
  have hloop : PolyRaw (fun r : Graph' × (ℕ × ℕ) => decide (r.2.1 = r.2.2)) :=
    PolyRaw.comp (PolyRaw.pair hu hv) PolyRaw.natEq
  have hok : PolyRaw (fun r : Graph' × (ℕ × ℕ) => edgeOk r.1 r.2) :=
    PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
      (PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair hu hn) PolyRaw.natLt)
        (PolyRaw.comp (PolyRaw.pair hv hn) PolyRaw.natLt))
      (PolyRaw.boolOp (fun b _ => !b) hloop hloop)) (PolyRaw.boolOp (fun b _ => !b) hrev hrev))
      (PolyRaw.comp (PolyRaw.pair hcount (PolyRaw.const 1)) PolyRaw.natEq)
  have hpos := PolyRaw.comp (PolyRaw.pair (PolyRaw.const (α := Graph') 0) PolyRaw.fst) PolyRaw.natLt
  exact PolyRaw.boolOp (· && ·) hpos (polyAllOf (p := edgeOk) PolyRaw.snd hok)

private theorem polyImage : PolyRaw image :=
  PolyRaw.ite (PolyRaw.boolOp (· && ·) polyWellFormedB
      (PolyRaw.comp (PolyRaw.pair PolyRaw.fst (PolyRaw.comp (PolyRaw.comp
        (PolyRaw.comp PolyRaw.snd PolyRaw.length) PolyRaw.succ) PolyRaw.succ)) PolyRaw.natLt))
    (PolyRaw.pair polySide (PolyRaw.pair polyMatrix (PolyRaw.pair PolyRaw.fst polyLatencyBound)))
    (PolyRaw.const _)

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical Graph' :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : FrameLoop.PolyDecodable Graph' :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  exact IsPolyTime.comp (PolyRaw.decodeElim hc hd polyImage _)
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-! ### Distances -/

private theorem entry_self (g : Graph') (a : ℕ) : entry g a a = 0 := by
  simp [entry]

private theorem one_le_entry (g : Graph') {a b : ℕ} (h : a ≠ b) : 1 ≤ entry g a b := by
  unfold entry
  split_ifs <;> simp_all

private theorem entry_le_two (g : Graph') (a b : ℕ) : entry g a b ≤ 2 := by
  unfold entry
  split_ifs <;> simp

private theorem entry_comm (g : Graph') (a b : ℕ) : entry g a b = entry g b a := by
  have hj : joined g.2 a b = joined g.2 b a := by
    unfold joined
    exact congrArg (List.any g.2) (funext fun e => Bool.or_comm _ _)
  by_cases h : a = b
  · subst h
    rfl
  · simp only [entry, decide_eq_true_eq, h, Ne.symm h, ↓reduceIte, hj, Bool.or_comm]

private theorem entry_triangle (g : Graph') (a b c : ℕ) :
    entry g a c ≤ entry g a b + entry g b c := by
  rcases eq_or_ne a c with rfl | hac
  · simp [entry_self]
  rcases eq_or_ne a b with rfl | hab
  · simp [entry_self]
  rcases eq_or_ne b c with rfl | hbc
  · simp [entry_self]
  have := one_le_entry g hab
  have := one_le_entry g hbc
  have := entry_le_two g a c
  omega

-- Leaving the apex costs `1`.
private theorem entry_apex (g : Graph') {b : ℕ} (hb : b ≠ g.1) : entry g g.1 b = 1 := by
  simp [entry, Ne.symm hb]

-- Between two vertices, distance `1` means an edge.
private theorem entry_eq_one {g : Graph'} {a b : ℕ} (ha : a ≠ g.1) (hb : b ≠ g.1) :
    entry g a b = 1 ↔ a ≠ b ∧ ((a, b) ∈ g.2 ∨ (b, a) ∈ g.2) := by
  have hj : joined g.2 a b = true ↔ ((a, b) ∈ g.2 ∨ (b, a) ∈ g.2) := by
    simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact .inl (by rw [← h₁, ← h₂]; exact he)
      · exact .inr (by rw [← h₁, ← h₂]; exact he)
    · rintro (h | h)
      · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  by_cases h : a = b
  · subst h
    simp [entry]
  · simp only [entry, decide_eq_true_eq, h, ha, hb, ↓reduceIte, Bool.or_self,
      ne_eq, not_false_eq_true, true_and]
    split_ifs with hj'
    · simpa using hj.mp hj'
    · simp only [OfNat.ofNat_ne_one, false_iff]
      exact fun h' => hj' (hj.mpr h')

/-! ### Route lengths -/

-- The length of a route for the distances `d`.
private def len (d : ℕ → ℕ → ℕ) (l : List ℕ) : ℕ := ((l.zip l.tail).map fun p => d p.1 p.2).sum

private theorem len_cons_cons (d : ℕ → ℕ → ℕ) (a b : ℕ) (l : List ℕ) :
    len d (a :: b :: l) = d a b + len d (b :: l) := by
  simp [len]

private theorem len_singleton (d : ℕ → ℕ → ℕ) (a : ℕ) : len d [a] = 0 := by
  simp [len]

private theorem len_congr {d d' : ℕ → ℕ → ℕ} {l : List ℕ}
    (h : ∀ x ∈ l, ∀ y ∈ l, d x y = d' x y) : len d l = len d' l := by
  unfold len
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := List.of_mem_zip hp
  exact h _ h₁ _ (List.mem_of_mem_tail h₂)

-- With every leg at least `1`, the first `k` legs have length at least `k`.
private theorem le_len_take {d : ℕ → ℕ → ℕ} :
    ∀ {l : List ℕ}, l.IsChain (fun u v => 1 ≤ d u v) → ∀ k < l.length,
      k ≤ len d (l.take (k + 1))
  | [], _, k, hk => absurd hk (Nat.not_lt_zero _)
  | [_], _, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    exact Nat.zero_le _
  | _ :: _ :: _, _, 0, _ => Nat.zero_le _
  | a :: b :: l, h, k + 1, hk => by
    rw [List.isChain_cons_cons] at h
    have ih := le_len_take h.2 k (by simpa using hk)
    rw [List.take_succ_cons] at ih
    rw [List.take_succ_cons, List.take_succ_cons, len_cons_cons]
    omega

-- With every leg `1`, the first `k` legs have length `k`.
private theorem len_take_of_ones {d : ℕ → ℕ → ℕ} :
    ∀ {l : List ℕ}, l.IsChain (fun u v => d u v = 1) → ∀ k < l.length,
      len d (l.take (k + 1)) = k
  | [], _, k, hk => absurd hk (Nat.not_lt_zero _)
  | [a], _, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    exact len_singleton d a
  | a :: _ :: _, _, 0, _ => len_singleton d a
  | a :: b :: l, h, k + 1, hk => by
    rw [List.isChain_cons_cons] at h
    have ih := len_take_of_ones h.2 k (by simpa using hk)
    rw [List.take_succ_cons] at ih
    rw [List.take_succ_cons, List.take_succ_cons, len_cons_cons, ih, h.1]
    omega

-- With every leg at least `1` and some leg longer, a route is at least as long as its number of
-- locations.
private theorem length_le_len {d : ℕ → ℕ → ℕ} :
    ∀ {l : List ℕ}, l.IsChain (fun u v => 1 ≤ d u v) → ¬ l.IsChain (fun u v => d u v = 1) →
      l.length ≤ len d l
  | [], _, h' => absurd List.isChain_nil h'
  | [a], _, h' => absurd (List.isChain_singleton a) h'
  | a :: b :: l, h, h' => by
    rw [List.isChain_cons_cons] at h h'
    rw [len_cons_cons]
    by_cases hab : d a b = 1
    · have := length_le_len h.2 fun hc => h' ⟨hab, hc⟩
      simp only [List.length_cons] at this ⊢
      omega
    · have hl := le_len_take h.2 l.length (by simp)
      rw [List.take_of_length_le (by simp)] at hl
      have := h.1
      simp only [List.length_cons]
      omega

/-! ### Latency -/

-- The bound is `0 + 1 + ⋯ + (side - 1)`.
private theorem latencyBound_eq (g : Graph') :
    latencyBound g = ∑ k ∈ Finset.range (side g), k := by
  have inner : ∀ a N : ℕ, ((List.range N).flatMap fun b =>
      if decide (b < a) then [b] else []).length = min a N := by
    intro a N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      by_cases h : N < a <;> simp [h] <;> omega
  have sum : ∀ N : ℕ, (List.range N).sum = ∑ k ∈ Finset.range N, k := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [List.range_succ, List.sum_append, ih, Finset.sum_range_succ]; simp
  unfold latencyBound
  rw [List.length_flatMap, List.map_congr_left fun a ha => by
    rw [inner, Nat.min_eq_left (List.mem_range.mp ha).le], List.map_id', sum]

/-! ### The instance of a well-formed graph -/

-- The graph passes the test of `image`.
private abbrev Good (g : Graph') : Prop := (wellFormedB g && decide (g.1 < g.2.length + 2)) = true

private theorem side_good {g : Graph'} (hg : Good g) : side g = g.1 + 1 := by
  simp only [Good, Bool.and_eq_true, decide_eq_true_eq] at hg
  simp [side, hg.2]

private theorem image_good {g : Graph'} (hg : Good g) :
    image g = (g.1 + 1, matrix g, g.1, latencyBound g) := by
  rw [image, ite_eq_left_iff.mpr fun h => absurd hg h, side_good hg]

private theorem dist_good {g : Graph'} (hg : Good g) {a b : ℕ} (ha : a < g.1 + 1)
    (hb : b < g.1 + 1) : dist (g.1 + 1, matrix g, g.1, latencyBound g) a b = entry g a b := by
  simp [dist, matrix, side_good hg, List.getD_eq_getElem?_getD, ha, hb]

private theorem wellFormed_image {g : Graph'} (hg : Good g) : WellFormed (image g) := by
  rw [image_good hg]
  refine ⟨by simp [matrix, side_good hg], fun row hrow => ?_, Nat.lt_succ_self _,
    fun a ha => ?_, fun a ha b hb => ?_, fun a ha b hb c hc => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hrow
    simp [side_good hg]
  · rw [dist_good hg ha ha, entry_self]
  · rw [dist_good hg ha hb, dist_good hg hb ha, entry_comm]
  · rw [dist_good hg ha hc, dist_good hg ha hb, dist_good hg hb hc]
    exact entry_triangle g a b c

-- A route through all locations has total latency at most the bound exactly when every leg has
-- length `1`.
private theorem latency_le_iff {g : Graph'} (hg : Good g) {r : List ℕ}
    (hr : r.Perm (List.range (g.1 + 1))) :
    totalLatency (g.1 + 1, matrix g, g.1, latencyBound g) r ≤ latencyBound g ↔
      r.IsChain (fun u v => entry g u v = 1) := by
  have hmem : ∀ x ∈ r, x < g.1 + 1 := fun x hx => List.mem_range.mp (hr.mem_iff.mp hx)
  have hterm : ∀ k, routeLength (g.1 + 1, matrix g, g.1, latencyBound g) (r.take (k + 1)) =
      len (entry g) (r.take (k + 1)) := fun k =>
    len_congr fun x hx y hy =>
      dist_good hg (hmem x (List.mem_of_mem_take hx)) (hmem y (List.mem_of_mem_take hy))
  have hlen : r.length = g.1 + 1 := by rw [hr.length_eq, List.length_range]
  have hne : r.IsChain (fun u v => 1 ≤ entry g u v) :=
    (List.Pairwise.isChain (hr.nodup_iff.mpr List.nodup_range)).imp fun _ _ h => one_le_entry g h
  unfold totalLatency
  simp only [hterm]
  rw [latencyBound_eq, side_good hg, hlen]
  constructor
  · intro hle
    by_contra hc
    have hlt : ∑ k ∈ Finset.range (g.1 + 1), k <
        ∑ k ∈ Finset.range (g.1 + 1), len (entry g) (r.take (k + 1)) := by
      apply Finset.sum_lt_sum
      · intro k hk
        exact le_len_take hne k (by rw [hlen]; exact Finset.mem_range.mp hk)
      · refine ⟨g.1, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        rw [List.take_of_length_le (by omega)]
        have := length_le_len hne hc
        omega
    omega
  · intro h
    rw [Finset.sum_congr rfl fun k hk =>
      len_take_of_ones h k (by rw [hlen]; exact Finset.mem_range.mp hk)]

-- Two vertices are adjacent in the graph exactly when they are at distance `1`.
private theorem adj_iff_entry {g : Graph'} {u v : Fin g.1} :
    (HamiltonianPathUndirected.Graph g).Adj u v ↔ entry g u v = 1 := by
  rw [entry_eq_one u.isLt.ne v.isLt.ne, Fin.val_ne_iff]
  exact SimpleGraph.fromRel_adj _ u v

private theorem feasible_iff {g : Graph'} (hg : Good g) :
    TravelingRepairmanFeasible (image g) ↔
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g := by
  rw [image_good hg]
  unfold TravelingRepairmanFeasible HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible
  constructor
  · rintro ⟨r, hr, hhead, hlat⟩
    have hchain := (latency_le_iff hg hr).mp hlat
    obtain ⟨σ, rfl⟩ := List.head?_eq_some_iff.mp hhead
    have hnd : (g.1 :: σ).Nodup := hr.nodup_iff.mpr List.nodup_range
    have hσ : ∀ x ∈ σ, x < g.1 := fun x hx => by
      have h₁ := List.mem_range.mp (hr.mem_iff.mp (List.mem_cons_of_mem _ hx))
      have h₂ : x ≠ g.1 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hx)
      omega
    set path : List (Fin g.1) := σ.pmap (fun x h => ⟨x, h⟩) hσ
    have hval : path.map Fin.val = σ := by
      rw [List.map_pmap]
      exact List.pmap_eq_self.mpr fun _ _ => rfl
    have hpath : path.IsChain (HamiltonianPathUndirected.Graph g).Adj := by
      have h := hchain.tail
      rw [List.tail_cons, ← hval, List.isChain_map] at h
      exact h.imp fun u v huv => adj_iff_entry.mpr huv
    refine ⟨path, List.Nodup.of_map Fin.val (hval ▸ (List.nodup_cons.mp hnd).2), ?_,
      fun v => ?_, List.isChain_iff_getElem.mp hpath⟩
    · rw [List.length_pmap]
      have := hr.length_eq
      simp only [List.length_cons, List.length_range] at this
      omega
    · have h₁ : (v : ℕ) ∈ g.1 :: σ := hr.mem_iff.mpr (List.mem_range.mpr (by omega))
      rcases List.mem_cons.mp h₁ with h | h
      · exact absurd h v.isLt.ne
      · exact List.mem_pmap.mpr ⟨v, h, rfl⟩
  · rintro ⟨path, hnd, hlen, hall, hadj⟩
    have hpath : path.IsChain (HamiltonianPathUndirected.Graph g).Adj :=
      List.isChain_iff_getElem.mpr hadj
    have hnd' : (g.1 :: path.map Fin.val).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => ?_, hnd.map Fin.val_injective⟩
      obtain ⟨v, -, hv⟩ := List.mem_map.mp h
      exact v.isLt.ne hv
    have hperm : (g.1 :: path.map Fin.val).Perm (List.range (g.1 + 1)) := by
      refine (List.perm_ext_iff_of_nodup hnd' List.nodup_range).mpr fun a => ?_
      rw [List.mem_range, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨v, -, rfl⟩)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt v.isLt
      · intro ha
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
        · exact .inr ⟨⟨a, ha⟩, hall _, rfl⟩
        · exact .inl rfl
    refine ⟨_, hperm, rfl, (latency_le_iff hg hperm).mpr ?_⟩
    rw [List.isChain_cons]
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hy)
      exact entry_apex g v.isLt.ne
    · rw [List.isChain_map]
      exact hpath.imp fun u v huv => adj_iff_entry.mp huv

/-! ### Graphs with a Hamiltonian path have at most one vertex beyond their edges -/

-- The consecutive pairs of a list without repetitions are distinct as unordered pairs.
private theorem nodup_steps : ∀ {l : List ℕ}, l.Nodup →
    ((l.zip l.tail).map fun p => s(p.1, p.2)).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: l, h => by
    have hb := List.nodup_cons.mp h
    rw [List.tail_cons, List.zip_cons_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, by simpa using nodup_steps hb.2⟩
    obtain ⟨⟨x, y⟩, hp, he⟩ := List.mem_map.mp hm
    obtain ⟨h₁, h₂⟩ := List.of_mem_zip hp
    rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hb.1 h₁
    · exact hb.1 (List.mem_cons_of_mem _ h₂)

-- Every consecutive pair of a list whose neighbours are joined is an edge.
private theorem steps_sub {E : List (ℕ × ℕ)} : ∀ {l : List ℕ},
    l.IsChain (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E) →
      (l.zip l.tail).map (fun p => s(p.1, p.2)) ⊆ E.map (fun p => s(p.1, p.2))
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.tail_cons, List.zip_cons_cons, List.map_cons, List.cons_subset]
    refine ⟨?_, by simpa using steps_sub h.2⟩
    rcases h.1 with h₁ | h₁
    · exact List.mem_map.mpr ⟨_, h₁, rfl⟩
    · exact List.mem_map.mpr ⟨_, h₁, Sym2.eq_swap⟩

private theorem lt_of_feasible {g : Graph'}
    (hf : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible g) :
    g.1 < g.2.length + 2 := by
  obtain ⟨path, hnd, hlen, -, hadj⟩ := hf
  have hchain : (path.map Fin.val).IsChain (fun u v => (u, v) ∈ g.2 ∨ (v, u) ∈ g.2) := by
    rw [List.isChain_map]
    exact (List.isChain_iff_getElem.mpr hadj).imp fun u v h =>
      ((entry_eq_one u.isLt.ne v.isLt.ne).mp (adj_iff_entry.mp h)).2
  have hl := (List.subperm_of_subset (nodup_steps (hnd.map Fin.val_injective))
    (steps_sub hchain)).length_le
  simp only [List.length_map, List.length_zip, List.length_tail, hlen] at hl
  omega

/-! ### The test of well-formedness -/

private theorem count_eq (E : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (E.flatMap fun f => if decide (f.1 = e.1) && decide (f.2 = e.2) then [f.1] else []).length =
      E.count e := by
  induction E with
  | nil => rfl
  | cons f E ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.count_cons]
    by_cases h : f = e
    · subst h
      simp only [decide_true, Bool.and_self, ↓reduceIte, List.length_singleton, beq_self_eq_true]
      omega
    · have h' : ¬ (f.1 = e.1 ∧ f.2 = e.2) := fun h' => h (Prod.ext h'.1 h'.2)
      simp [h, h']

private theorem edgeOk_iff (g : Graph') (e : ℕ × ℕ) :
    edgeOk g e = true ↔
      (e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ g.2) ∧ g.2.count e = 1 := by
  have hrev : (g.2.any fun f => decide (f.1 = e.2) && decide (f.2 = e.1)) = true ↔
      (e.2, e.1) ∈ g.2 := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨f, hf, h₁, h₂⟩ => by rwa [← h₁, ← h₂], fun h => ⟨_, h, rfl, rfl⟩⟩
  rw [edgeOk, once, count_eq]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.eq_false_iff, ne_eq,
    hrev]
  tauto

private theorem wellFormedB_iff (g : Graph') :
    wellFormedB g = true ↔ HamiltonianPathUndirected.WellFormed g := by
  simp only [wellFormedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, edgeOk_iff,
    HamiltonianPathUndirected.WellFormed, List.nodup_iff_count_eq_one]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun e he => (h e he).2, fun e he => (h e he).1⟩
  · rintro ⟨hn, hc, h⟩
    exact ⟨hn, fun e he => ⟨h e he, hc e he⟩⟩

/-! ### The reduction -/

private theorem hamiltonianPathUndirectedDec_eq (x : List Bool) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x =
      travelingRepairmanDec (reduce x) := by
  have hrep : ∀ y : TravelingRepairmanInstance, travelingRepairmanDec (bitEncode y) = true ↔
      WellFormed y ∧ TravelingRepairmanFeasible y := fun y => by
    simp [travelingRepairmanDec]
  rw [Bool.eq_iff_iff, reduce, hrep]
  unfold HamiltonianPathUndirected.hamiltonianPathUndirectedDec
  cases hx : bitDecode (α := Graph') x with
  | none => simp [WellFormed]
  | some g =>
    dsimp only
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases hg : Good g
    · rw [feasible_iff hg]
      have hw := (wellFormedB_iff g).mp (Bool.and_eq_true _ _ |>.mp hg).1
      exact ⟨fun h => ⟨wellFormed_image hg, h.2⟩, fun h => ⟨hw, h.2⟩⟩
    · rw [show image g = (0, [], 0, 0) from ite_eq_right_iff.mpr fun h => absurd h hg]
      constructor
      · rintro ⟨hw, hf⟩
        exact absurd (by simpa [Good, (wellFormedB_iff g).mpr hw] using lt_of_feasible hf) hg
      · rintro ⟨hw, -⟩
        exact absurd hw.2.2.1 (Nat.not_lt_zero _)

/-- **SAT reduces to TRAVELING REPAIRMAN (MINIMUM LATENCY).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Afrati et al. (1986); Crescenzi and Kann, MINIMUM TRAVELING
REPAIRMAN; Blum et al. (1994); Sitters (2002). -/
public theorem satDec_polyManyOneRed_travelingRepairman :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec travelingRepairmanDec :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduce, polyReduce, hamiltonianPathUndirectedDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.TravelingRepairman
