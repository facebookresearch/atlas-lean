/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Sign.Defs
public import MathlibExt.Combinatorics.EndpointMapMultigraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Even
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walk covers of a bidirected graph and its imbalance

Schmidt and Alanko (2023) model the de Bruijn graph of a set of DNA strings and their reverse
complements as a *bidirected graph* `G = (V, E, c)`: each arc has two incidences, each a node
with a sign `⊕`, `⊖` or `⊙`, and `c` marks the *self-complemental* nodes (a `(k - 1)`-mer equal
to its own reverse complement), which admit only incidences `v⊙`, while a normal node admits only
`v⊕` and `v⊖`. A walk traverses arcs forwards or backwards and leaves each node it passes through
with the opposite sign to the one it entered by. The imbalance of a normal node is its number of
`⊕` incidences minus its number of `⊖` incidences, that of a self-complemental node is the parity
of its number of incidences, and the imbalance of `G` is the sum of their absolute values.

The signs are `SignType`: `⊕` is `1`, `⊖` is `-1` and `⊙` is `0`, so that the negation of signs
`¬⊕ = ⊖`, `¬⊖ = ⊕`, `¬⊙ = ⊙` is `Neg`. The number of incidences `v^d` in arcs, a self-loop
counting twice, is the degree `EndpointMapMultigraph.degreeWithin` of `(v, d)` in the multigraph
on incidences whose edges are the arcs.

## Main definitions

* `BidirectedGraph V E`: nodes `V`, arcs `E`, the indicator `selfComplemental` of
  self-complemental nodes and the two incidences `fst e` and `snd e` of each arc.
* `BidirectedGraph.traverse`: the incidences a step `(e, b)` leaves and enters, forwards for
  `b = true` and backwards for `b = false`.
* `BidirectedGraph.IsWalk`, `BidirectedGraph.IsUniqueWalkCover`: walks, and sets of walks that
  use every arc exactly once, in either direction.
* `BidirectedGraph.imbalance`: the imbalance of a node.

## Main results

* `BidirectedGraph.walkCover_imbalance`: for a finite bidirected graph, the imbalance
  `∑ v, |imbalance v|` is even; in every unique walk cover, the numbers of walks that start and
  that end at a node `v` add up to at least `|imbalance v|`; and every unique walk cover has at
  least `(∑ v, |imbalance v|) / 2` walks.

## References

* S. Schmidt and J. N. Alanko, *Eulertigs: minimum plain text representation of `k`-mer sets
  without repetitions in linear time*, Algorithms Mol. Biol. 18 (2023), 5, Preliminaries
  (bidirected graphs and walks), Section "Linear-time minimum SPSS without repetitions" (unique
  walk covers), Lemma 9, Definition 10, Theorem 11 and Lemma 13.
-/

@[expose] public section

open Finset

/-- **Bidirected graph with self-complemental nodes** (Schmidt and Alanko, *Algorithms Mol.
Biol.* 18 (2023), 5, Preliminaries). A bidirected graph `G = (V, E, c)` has nodes `V`, arcs `E`
and an indicator `c : V → {0, 1}` of self-complemental nodes, here `selfComplemental`. Each arc
`e` is an ordered pair of incidences `fst e` and `snd e`, each a node with a sign in `SignType`
(`1` for `⊕`, `-1` for `⊖`, `0` for `⊙`); parallel arcs and self-loops are allowed. A
self-complemental node admits only incidences `v⊙`, and a normal node only `v⊕` and `v⊖`. -/
structure BidirectedGraph (V E : Type*) where
  /-- The indicator `c` of self-complemental nodes: `true` when `c(v) = 1`. -/
  selfComplemental : V → Bool
  /-- The first incidence of each arc. -/
  fst : E → V × SignType
  /-- The second incidence of each arc. -/
  snd : E → V × SignType
  /-- The first incidence of an arc has sign `⊙` exactly at a self-complemental node. -/
  fst_sign_eq_zero_iff : ∀ e, (fst e).2 = 0 ↔ selfComplemental (fst e).1 = true
  /-- The second incidence of an arc has sign `⊙` exactly at a self-complemental node. -/
  snd_sign_eq_zero_iff : ∀ e, (snd e).2 = 0 ↔ selfComplemental (snd e).1 = true

namespace BidirectedGraph

variable {V E : Type*} (G : BidirectedGraph V E)

/-- **Incidences of a traversed arc.** A step `(e, b)` of a walk traverses the arc `e` of a
bidirected graph forwards when `b = true` and backwards when `b = false`;
`G.traverse (e, b)` is the pair of the incidence it leaves and the incidence it enters:
`(fst e, snd e)` forwards and `(snd e, fst e)` backwards. -/
def traverse (s : E × Bool) : (V × SignType) × (V × SignType) :=
  if s.2 then (G.fst s.1, G.snd s.1) else (G.snd s.1, G.fst s.1)

/-- **Walk in a bidirected graph** (Schmidt and Alanko, *Algorithms Mol. Biol.* 18 (2023), 5,
Preliminaries). A walk is a nonempty list of steps `(e, b)`, each traversing an arc forwards or
backwards (`traverse`), such that for consecutive steps `s` and `t` the incidence `(v, d)` that
`s` enters and the incidence `(v', d')` that `t` leaves have `v = v'` and `d = -d'`: the walk
leaves each node it passes through with the opposite sign to the one it entered by (`⊙` is its
own opposite). It starts at the node of the incidence its first step leaves and ends at the node
of the incidence its last step enters. -/
def IsWalk (W : List (E × Bool)) : Prop :=
  W ≠ [] ∧ W.IsChain fun s t => (G.traverse s).2 = ((G.traverse t).1.1, -(G.traverse t).1.2)

/-- **Unique walk cover of a bidirected graph** (Schmidt and Alanko, *Algorithms Mol. Biol.* 18
(2023), 5, Section "Linear-time minimum SPSS without repetitions"): a set `C` of walks such that
every arc is traversed exactly once by the walks of `C`, forwards or backwards. -/
def IsUniqueWalkCover [DecidableEq E] (C : Finset (List (E × Bool))) : Prop :=
  (∀ W ∈ C, G.IsWalk W) ∧ ∀ e, ∑ W ∈ C, W.countP (fun s => s.1 = e) = 1

/-- **Imbalance of a node of a bidirected graph** (Schmidt and Alanko, *Algorithms Mol. Biol.* 18
(2023), 5, Preliminaries). Count the incidences `v^d` in the arcs, a self-loop with that
incidence counting twice: this is `EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, d)`.
A normal node `v` has outdegree `δ⁺(v)`, its number of incidences `v⊕`, indegree `δ⁻(v)`, its
number of incidences `v⊖`, and imbalance `δ⁺(v) - δ⁻(v)`; a self-complemental node `v` has degree
`δ(v)`, its number of incidences `v⊙`, and imbalance `1` if `δ(v)` is odd and `0` otherwise. -/
noncomputable def imbalance [Fintype E] (v : V) : ℤ :=
  if G.selfComplemental v then
    ((EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, 0) % 2 : ℕ) : ℤ)
  else
    (EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, 1) : ℤ) -
      EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, -1)

/-- A step contributes the same incidences in either direction. -/
private theorem add_traverse (g : V × SignType → ℤ) (s : E × Bool) :
    g (G.traverse s).1 + g (G.traverse s).2 = g (G.fst s.1) + g (G.snd s.1) := by
  rcases s with ⟨e, _ | _⟩ <;> simp [traverse, add_comm]

/-- Along a walk, the incidences of the steps, less those at the two ends, pair up at the nodes
passed through, into pairs `(u, d)`, `(u, -d)`. -/
private theorem sum_sub_ends_mem (S : AddSubmonoid ℤ) (g : V × SignType → ℤ)
    (hg : ∀ u d, g (u, d) + g (u, -d) ∈ S) {W : List (E × Bool)} (hW : G.IsWalk W) :
    (W.map fun s => g (G.traverse s).1 + g (G.traverse s).2).sum -
      W.head?.elim 0 (fun s => g (G.traverse s).1) -
      W.getLast?.elim 0 (fun s => g (G.traverse s).2) ∈ S := by
  obtain ⟨-, hW⟩ := hW
  induction hW with
  | nil => simp
  | singleton x => simp
  | cons_cons hr h ih =>
    rename_i x y l
    have hxy : g (G.traverse x).2 + g (G.traverse y).1 ∈ S := by
      rw [hr, add_comm]
      exact hg _ _
    have key : ((x :: y :: l).map fun s => g (G.traverse s).1 + g (G.traverse s).2).sum -
        (x :: y :: l).head?.elim 0 (fun s => g (G.traverse s).1) -
        (x :: y :: l).getLast?.elim 0 (fun s => g (G.traverse s).2) =
        (g (G.traverse x).2 + g (G.traverse y).1) +
          (((y :: l).map fun s => g (G.traverse s).1 + g (G.traverse s).2).sum -
            (y :: l).head?.elim 0 (fun s => g (G.traverse s).1) -
            (y :: l).getLast?.elim 0 (fun s => g (G.traverse s).2)) := by
      simp only [List.map_cons, List.sum_cons, List.head?_cons, Option.elim_some,
        List.getLast?_cons_cons]
      ring
    rw [key]
    exact S.add_mem hxy ih

/-- A sum over the steps of a list, by arc. -/
private theorem sum_map_eq_sum_countP [Fintype E] [DecidableEq E] (h : E → ℤ)
    (W : List (E × Bool)) :
    (W.map fun s => h s.1).sum = ∑ e, (W.countP (fun s => s.1 = e) : ℤ) * h e := by
  induction W with
  | nil => simp
  | cons s W ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih, Nat.cast_add, add_mul,
      sum_add_distrib, decide_eq_true_eq]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
    ring

/-- In a unique walk cover, each arc contributes its two incidences once. -/
private theorem sum_arcs_eq_sum_walks [Fintype E] [DecidableEq E] {C : Finset (List (E × Bool))}
    (hC : G.IsUniqueWalkCover C) (g : V × SignType → ℤ) :
    ∑ e, (g (G.fst e) + g (G.snd e)) =
      ∑ W ∈ C, (W.map fun s => g (G.traverse s).1 + g (G.traverse s).2).sum := by
  simp_rw [G.add_traverse g, sum_map_eq_sum_countP (fun e => g (G.fst e) + g (G.snd e))]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_mul, ← Nat.cast_sum, hC.2 e, Nat.cast_one, one_mul]

/-- The number of incidences `x` in arcs, as a sum over arcs. -/
private theorem degreeWithin_eq_sum [Fintype E] [DecidableEq V] (x : V × SignType) :
    (EndpointMapMultigraph.degreeWithin G.fst G.snd univ x : ℤ) =
      ∑ e, ((if G.fst e = x then 1 else 0) + (if G.snd e = x then 1 else 0)) := by
  simp only [EndpointMapMultigraph.degreeWithin, sum_add_distrib, sum_boole, Nat.cast_add]
  congr

/-- An end term of a walk weighted by `g`, which is at most `1` in absolute value and vanishes
away from `v`, is at most the indicator that the end lies at `v`. -/
private theorem abs_elim_le [DecidableEq V] {v : V} (g : V × SignType → ℤ)
    (hg : ∀ x, |g x| ≤ if x.1 = v then 1 else 0) (f : (E × Bool) → V × SignType)
    (o : Option (E × Bool)) :
    |o.elim 0 (fun s => g (f s))| ≤ if o.map (fun s => (f s).1) = some v then 1 else 0 := by
  cases o with
  | none => simp
  | some s => simpa using hg (f s)

/-- Summing a node count over all nodes counts every walk once. -/
private theorem sum_card_filter [Fintype V] [DecidableEq V] (C : Finset (List (E × Bool)))
    (f : List (E × Bool) → Option V) (hf : ∀ W ∈ C, f W ≠ none) :
    ∑ v, #{W ∈ C | f W = some v} = #C := by
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun W hW => ?_
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (hf W hW)
  simp [hu]

/-- The per-node bound for a unique walk cover. -/
private theorem abs_imbalance_le [Fintype E] [DecidableEq V] [DecidableEq E]
    {C : Finset (List (E × Bool))} (hC : G.IsUniqueWalkCover C) (v : V) :
    |G.imbalance v| ≤
      #{W ∈ C | W.head?.map (fun s => (G.traverse s).1.1) = some v} +
        #{W ∈ C | W.getLast?.map (fun s => (G.traverse s).2.1) = some v} := by
  -- The number of walks starting or ending at `v`, as a sum over walks.
  have hcount : (#{W ∈ C | W.head?.map (fun s => (G.traverse s).1.1) = some v} +
      #{W ∈ C | W.getLast?.map (fun s => (G.traverse s).2.1) = some v} : ℤ) =
      ∑ W ∈ C, ((if W.head?.map (fun s => (G.traverse s).1.1) = some v then 1 else 0) +
        (if W.getLast?.map (fun s => (G.traverse s).2.1) = some v then 1 else 0)) := by
    rw [sum_add_distrib, sum_boole, sum_boole]
  -- The ends of the walks, weighted by `g`, bounded by the number of walks at `v`.
  have hends (g : V × SignType → ℤ) (hg : ∀ x, |g x| ≤ if x.1 = v then 1 else 0) :
      ∑ W ∈ C, (|W.head?.elim 0 (fun s => g (G.traverse s).1)| +
        |W.getLast?.elim 0 (fun s => g (G.traverse s).2)|) ≤
      #{W ∈ C | W.head?.map (fun s => (G.traverse s).1.1) = some v} +
        #{W ∈ C | W.getLast?.map (fun s => (G.traverse s).2.1) = some v} := by
    rw [hcount]
    exact sum_le_sum fun W _ => add_le_add (abs_elim_le g hg (fun s => (G.traverse s).1) _)
      (abs_elim_le g hg (fun s => (G.traverse s).2) _)
  unfold imbalance
  split_ifs with hsc
  · -- A self-complemental node: the incidences `v⊙` inside the walks pair up.
    set ψ : V × SignType → ℤ := fun x => if x = (v, 0) then 1 else 0 with hψ
    have hψS : ∀ u d, ψ (u, d) + ψ (u, -d) ∈ AddSubmonoid.even ℤ := by
      intro u d
      by_cases h : (u, d) = (v, 0)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hψ]
      · have h' : (u, -d) ≠ (v, 0) := by
          simpa [Prod.mk.injEq, neg_eq_zero] using h
        simp [hψ, h, h']
    have hsum : (EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, 0) : ℤ) -
        ∑ W ∈ C, (W.head?.elim 0 (fun s => ψ (G.traverse s).1) +
          W.getLast?.elim 0 (fun s => ψ (G.traverse s).2)) ∈ AddSubmonoid.even ℤ := by
      have h1 : (EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, 0) : ℤ) =
          ∑ e, (ψ (G.fst e) + ψ (G.snd e)) := G.degreeWithin_eq_sum _
      rw [h1, G.sum_arcs_eq_sum_walks hC ψ, ← sum_sub_distrib]
      refine sum_mem fun W hW => ?_
      have := G.sum_sub_ends_mem _ ψ hψS (hC.1 W hW)
      rwa [sub_sub] at this
    have hψ1 : ∀ x, |ψ x| ≤ if x.1 = v then 1 else 0 := by
      intro x
      by_cases h : x = (v, 0)
      · simp [hψ, h, abs_one]
      · simp only [hψ, h, ite_false, abs_zero]
        split_ifs <;> norm_num
    have hψ0 : ∀ o : Option (E × Bool), ∀ f : (E × Bool) → V × SignType,
        0 ≤ o.elim 0 (fun s => ψ (f s)) := by
      intro o f
      cases o with
      | none => simp
      | some s => simp only [Option.elim_some, hψ]; split_ifs <;> norm_num
    have hle := hends ψ hψ1
    simp only [AddSubmonoid.mem_even] at hsum
    obtain ⟨r, hr⟩ := hsum
    set n := EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, 0)
    -- The parity of `n` is that of the sum of the end terms, which are nonnegative.
    have hnn : 0 ≤ ∑ W ∈ C, (W.head?.elim 0 (fun s => ψ (G.traverse s).1) +
        W.getLast?.elim 0 (fun s => ψ (G.traverse s).2)) :=
      sum_nonneg fun W _ => add_nonneg (hψ0 _ _) (hψ0 _ _)
    have habs : ∑ W ∈ C, (W.head?.elim 0 (fun s => ψ (G.traverse s).1) +
        W.getLast?.elim 0 (fun s => ψ (G.traverse s).2)) ≤
        ∑ W ∈ C, (|W.head?.elim 0 (fun s => ψ (G.traverse s).1)| +
          |W.getLast?.elim 0 (fun s => ψ (G.traverse s).2)|) :=
      sum_le_sum fun W _ => add_le_add (le_abs_self _) (le_abs_self _)
    rw [abs_of_nonneg (by positivity)]
    push_cast
    omega
  · -- A normal node: the signs of the incidences `v⊕`, `v⊖` inside the walks cancel.
    set φ : V × SignType → ℤ := fun x => if x.1 = v then (x.2 : ℤ) else 0 with hφ
    have hφS : ∀ u d, φ (u, d) + φ (u, -d) ∈ (⊥ : AddSubmonoid ℤ) := by
      intro u d
      rw [AddSubmonoid.mem_bot]
      by_cases h : u = v <;> simp [hφ, h]
    have hφx : ∀ x : V × SignType,
        φ x = (if x = (v, 1) then 1 else 0) - (if x = (v, -1) then 1 else 0) := by
      rintro ⟨u, d⟩
      by_cases h : u = v
      · subst h
        cases d <;> simp [hφ]
      · simp [hφ, h]
    have h1 : (EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, 1) : ℤ) -
        EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, -1) =
        ∑ e, (φ (G.fst e) + φ (G.snd e)) := by
      rw [G.degreeWithin_eq_sum, G.degreeWithin_eq_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [hφx, hφx]
      ring
    have hwalks : ∑ e, (φ (G.fst e) + φ (G.snd e)) =
        ∑ W ∈ C, (W.head?.elim 0 (fun s => φ (G.traverse s).1) +
          W.getLast?.elim 0 (fun s => φ (G.traverse s).2)) := by
      rw [G.sum_arcs_eq_sum_walks hC φ]
      refine sum_congr rfl fun W hW => ?_
      have := G.sum_sub_ends_mem _ φ hφS (hC.1 W hW)
      rw [AddSubmonoid.mem_bot] at this
      linarith
    have hφ1 : ∀ x, |φ x| ≤ if x.1 = v then 1 else 0 := by
      rintro ⟨u, d⟩
      by_cases h : u = v
      · subst h
        cases d <;> simp [hφ]
      · simp [hφ, h]
    rw [h1, hwalks]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun W _ => abs_add_le _ _).trans (hends φ hφ1))

/-- The sign condition: no arc has an incidence `(v, d)` with `d = ⊙` at a normal node `v`, or
with `d = ⊕` or `d = ⊖` at a self-complemental node `v`. -/
private theorem degreeWithin_eq_zero [Fintype E] {v : V} {d : SignType}
    (h : ¬(d = 0 ↔ G.selfComplemental v = true)) :
    EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, d) = 0 := by
  simp only [EndpointMapMultigraph.degreeWithin, Nat.add_eq_zero_iff, card_eq_zero,
    filter_eq_empty_iff]
  refine ⟨fun e _ he => h ?_, fun e _ he => h ?_⟩
  · simpa [he] using G.fst_sign_eq_zero_iff e
  · simpa [he] using G.snd_sign_eq_zero_iff e

/-- The parity of the imbalance: `|imbalance v|` has the parity of the number of incidences at
`v`, and these add up to twice the number of arcs. -/
private theorem even_sum_abs_imbalance [Fintype V] [Fintype E] :
    Even (∑ v, |G.imbalance v|) := by
  classical
  set c : V × SignType → ℤ :=
    fun x => (EndpointMapMultigraph.degreeWithin G.fst G.snd univ x : ℤ) with hc
  have hpt : ∀ (x : V × SignType) (v : V), (if x.1 = v then (1 : ℤ) else 0) =
      (if x = (v, 1) then 1 else 0) + (if x = (v, -1) then 1 else 0) +
        (if x = (v, 0) then 1 else 0) := by
    rintro ⟨u, d⟩ v
    by_cases h : u = v
    · subst h
      cases d <;> simp
    · simp [h]
  -- The incidences at `v`, of all signs, as a sum over arcs.
  have hdeg : ∀ v, c (v, 1) + c (v, -1) + c (v, 0) =
      ∑ e, ((if (G.fst e).1 = v then 1 else 0) + (if (G.snd e).1 = v then 1 else 0)) := by
    intro v
    simp only [hc, G.degreeWithin_eq_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [hpt (G.fst e) v, hpt (G.snd e) v]
    ring
  have htotal : ∑ v, (c (v, 1) + c (v, -1) + c (v, 0)) = 2 * Fintype.card E := by
    simp only [hdeg]
    rw [sum_comm]
    simp [sum_add_distrib, Finset.card_univ]
    ring
  have hnode : ∀ v, Even (|G.imbalance v| + (c (v, 1) + c (v, -1) + c (v, 0))) := by
    intro v
    unfold imbalance
    by_cases hsc : G.selfComplemental v = true
    · have h1 : c (v, 1) = 0 := by
        simp [hc, G.degreeWithin_eq_zero (d := 1) (v := v) (by simp [hsc])]
      have h2 : c (v, -1) = 0 := by
        simp [hc, G.degreeWithin_eq_zero (d := -1) (v := v) (by simp [hsc])]
      rw [ite_eq_left hsc, h1, h2, abs_of_nonneg (by positivity), Int.even_iff]
      simp only [hc]
      omega
    · have h0 : c (v, 0) = 0 := by
        simp [hc, G.degreeWithin_eq_zero (d := 0) (v := v) (by simp [hsc])]
      rw [ite_eq_right hsc, h0]
      simp only [hc]
      rcases abs_cases ((EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, 1) : ℤ) -
        EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, -1)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      · rw [h, Int.even_iff]
        omega
  have h : Even (∑ v, (|G.imbalance v| + (c (v, 1) + c (v, -1) + c (v, 0)))) :=
    AddSubmonoid.mem_even.mp (sum_mem fun v _ => AddSubmonoid.mem_even.mpr (hnode v))
  rw [sum_add_distrib, htotal, Int.even_add] at h
  exact h.mpr (even_two_mul _)

/-- **Walk covers of a bidirected graph and its imbalance** (Schmidt and Alanko, *Algorithms Mol.
Biol.* 18 (2023), 5, Lemma 13, Lemma 9 in the form its proof gives, Definition 10 and Theorem 11).
Let `G` be a bidirected graph with finitely many nodes and arcs (`BidirectedGraph`), and let its
imbalance be `∑ v, |imbalance v|` (`imbalance`). Then:

1. the imbalance of `G` is even;
2. in every unique walk cover `C` of `G` (`IsUniqueWalkCover`), for every node `v`, the number of
walks of `C` that start at `v` plus the number of walks of `C` that end at `v` is at least
`|imbalance v|`, a walk that starts and ends at `v` counting twice;
3. every unique walk cover `C` of `G` has at least `(∑ v, |imbalance v|) / 2` walks:
`∑ v, |imbalance v| ≤ 2 * #C`. -/
theorem walkCover_imbalance [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] :
    Even (∑ v, |G.imbalance v|) ∧
    ∀ C, G.IsUniqueWalkCover C →
      (∀ v, |G.imbalance v| ≤
        #{W ∈ C | W.head?.map (fun s => (G.traverse s).1.1) = some v} +
          #{W ∈ C | W.getLast?.map (fun s => (G.traverse s).2.1) = some v}) ∧
      ∑ v, |G.imbalance v| ≤ 2 * #C := by
  refine ⟨G.even_sum_abs_imbalance, fun C hC => ⟨G.abs_imbalance_le hC, ?_⟩⟩
  · have hstart := sum_card_filter C (fun W => W.head?.map fun s => (G.traverse s).1.1)
      fun W hW => by simpa [List.head?_eq_none_iff] using (hC.1 W hW).1
    have hend := sum_card_filter C (fun W => W.getLast?.map fun s => (G.traverse s).2.1)
      fun W hW => by simpa [List.getLast?_eq_none_iff] using (hC.1 W hW).1
    calc ∑ v, |G.imbalance v|
        ≤ ∑ v, ((#{W ∈ C | W.head?.map (fun s => (G.traverse s).1.1) = some v} : ℤ) +
          #{W ∈ C | W.getLast?.map (fun s => (G.traverse s).2.1) = some v}) :=
          sum_le_sum fun v _ => G.abs_imbalance_le hC v
      _ = 2 * #C := by
          rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hstart, hend]
          ring

end BidirectedGraph
