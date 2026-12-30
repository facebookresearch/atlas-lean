/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Nat

/-!
# Closing a path at an endpoint

The positions of the neighbours of a path endpoint bound the length of a cycle through it.
-/

namespace SimpleGraph.Walk

open Finset

/-- A path containing every neighbour of its start closes into a cycle with at least one more
vertex than that endpoint's degree, provided the degree is at least two. -/
public theorem IsPath.exists_cycle_of_start_neighbors {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hn : ∀ x, G.Adj a x → x ∈ p.support) (hd : 2 ≤ G.degree a) :
    ∃ c : G.Walk a a, c.IsCycle ∧ G.degree a + 1 ≤ c.length := by
  classical
  let f (x : V) := p.support.idxOf x
  have inv (x : V) (hx : x ∈ G.neighborFinset a) : p.getVert (f x) = x :=
    p.getVert_support_idxOf (hn x ((G.mem_neighborFinset a x).mp hx))
  obtain ⟨x, hx, hfar⟩ : ∃ x ∈ G.neighborFinset a, G.degree a ≤ f x := by
    by_contra! hnot
    have hmap : Set.MapsTo f (↑(G.neighborFinset a) : Set V) ↑(Ioo 0 (G.degree a)) := by
      intro x hx
      refine mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun hz ↦ ?_), hnot x hx⟩
      have ha := inv x hx
      rw [hz, getVert_zero] at ha
      exact ((G.mem_neighborFinset a x).mp hx).ne ha
    have hinj : Set.InjOn f (↑(G.neighborFinset a) : Set V) := fun x hx y hy h ↦
      (inv x hx).symm.trans ((congrArg p.getVert h).trans (inv y hy))
    have small := card_le_card_of_injOn f hmap hinj
    rw [G.card_neighborFinset_eq_degree, Nat.card_Ioo] at small
    omega
  have hax := (G.mem_neighborFinset a x).mp hx
  have hmem := hn x hax
  let c := (p.takeUntil x hmem).concat hax.symm
  have hlen : c.length = f x + 1 := by rw [length_concat, length_takeUntil]
  refine ⟨c, isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, by omega⟩, by omega⟩
  simpa [c] using hp.takeUntil hmem

/-- If a longest path in an induced graph starts at a vertex of ambient degree at least `d ≥ 3`
with at most one neighbour outside the induced graph, that vertex lies on an induced-graph cycle
of length at least `d`. -/
public theorem exists_cycle_in_induce_of_longest_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {a b : (X : Set V)}
    {p : (G.induce (X : Set V)).Walk a b} (hp : p.IsPath)
    (hmax : ∀ (i j : (X : Set V)) (q : (G.induce (X : Set V)).Walk i j),
      q.IsPath → q.length ≤ p.length)
    {d : ℕ} (h₃ : 3 ≤ d) (hd : d ≤ G.degree a.val) (hcut : (G.neighborFinset a.val \ X).card ≤ 1) :
    ∃ c : (G.induce (X : Set V)).Walk a a, c.IsCycle ∧ d ≤ c.length := by
  let H := G.induce (X : Set V)
  have hcount : H.degree a = (G.neighborFinset a.val ∩ X).card := by
    rw [← H.ncard_neighborSet]
    simpa only [Finset.card_map, Finset.toFinset_coe, SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.ncard_neighborSet]
      using congrArg Finset.card
        (SimpleGraph.map_neighborFinset_induce (G := G) (s := (X : Set V)) a)
  have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset a.val) X
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hdeg : d ≤ H.degree a + 1 := by omega
  have hn (x) (hx : H.Adj a x) : x ∈ p.support := by
    by_contra h
    have hlen := hmax x b (p.cons hx.symm) (hp.cons h)
    simp at hlen
  obtain ⟨c, hc, hlen⟩ := hp.exists_cycle_of_start_neighbors hn (show 2 ≤ H.degree a by omega)
  exact ⟨c, hc, hdeg.trans hlen⟩

end SimpleGraph.Walk
