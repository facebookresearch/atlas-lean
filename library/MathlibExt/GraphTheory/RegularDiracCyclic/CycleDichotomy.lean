/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CycleAttachments
import MathlibExt.GraphTheory.RegularDiracCyclic.ExteriorEndpoint

/-!
# A longest cycle or two disjoint cycles

For minimum degree at least three, a nonspanning longest cycle either has length twice the
minimum degree or more, or has a disjoint cycle of length at least the minimum degree.
-/

namespace SimpleGraph.Walk

open Finset

/-- In a graph of minimum degree at least `d ≥ 3`, a longest cycle that misses a vertex either
has length at least `2d` or is disjoint from a cycle of length at least `d`. -/
public theorem IsLongestCycle.twice_degree_le_or_disjoint_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {c : G.Walk a a} (hc : c.IsLongestCycle)
    (hmiss : ∃ v, v ∉ c.support) {d : ℕ} (hd : 3 ≤ d) (hdeg : ∀ x, d ≤ G.degree x) :
    2 * d ≤ c.length ∨ ∃ (z : V) (s : G.Walk z z), s.IsCycle ∧ d ≤ s.length ∧
      s.support.Disjoint c.support := by
  classical
  let X : Finset V := c.support.toFinsetᶜ
  let H := G.induce (X : Set V)
  let f := Embedding.induce (G := G) (X : Set V)
  obtain ⟨w, hw⟩ := hmiss
  have hne : Nonempty ↥(X : Set V) := ⟨⟨w, by simpa [X] using hw⟩⟩
  obtain ⟨x, y, p, hp, hmax⟩ := exists_isPath_forall_isPath_length_le_length H
  have separate {i j : (X : Set V)} (q : H.Walk i j) :
      (q.map f.toHom).support.Disjoint c.support := by
    intro z hz hzc
    rw [support_map] at hz
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
    exact (show (t : V) ∉ c.support by simpa [X] using t.property) hzc
  have low {i j : (X : Set V)} {q : H.Walk i j} (hq : q.IsPath) (heq : q.length = p.length)
      (hsmall : (G.neighborFinset i.val \ X).card ≤ 1) :
      ∃ (z : V) (s : G.Walk z z), s.IsCycle ∧ d ≤ s.length ∧ s.support.Disjoint c.support := by
    obtain ⟨s, hs, hl⟩ := exists_cycle_in_induce_of_longest_path G hq
      (fun k t r hr ↦ heq.symm ▸ hmax k t r hr) hd (hdeg i.val) hsmall
    exact ⟨_, s.map f.toHom, hs.map f.injective, by simpa only [length_map] using hl, separate s⟩
  by_cases hx : (G.neighborFinset x.val \ X).card ≤ 1
  · exact Or.inr (low hp rfl hx)
  by_cases hy : (G.neighborFinset y.val \ X).card ≤ 1
  · exact Or.inr (low hp.reverse (length_reverse _) hy)
  have cut (i : V) : G.neighborFinset i \ X = G.neighborFinset i ∩ c.support.toFinset := by
    ext z
    simp [X]
  rw [cut] at hx hy
  obtain ⟨z, hz⟩ := card_pos.mp
    (show 0 < (G.neighborFinset x.val ∩ c.support.toFinset).card by omega)
  have hza := mem_inter.mp hz
  have closed (u : V) (hadj : G.Adj y.val u) : u ∈ c.support ∨ u ∈ (p.map f.toHom).support := by
    by_cases huc : u ∈ c.support
    · exact Or.inl huc
    right
    let t : (X : Set V) := ⟨u, by simpa [X] using huc⟩
    have ht : t ∈ p.support := by
      by_contra hn
      have hab : H.Adj y t := hadj
      have hl := hmax x t (p.concat hab) (hp.concat hn hab)
      rw [length_concat] at hl
      omega
    rw [support_map]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have bound := hc.twice_degree_le_of_attachments (hp.map f.injective) (separate p)
    ⟨z, List.mem_toFinset.mp hza.2, ((G.mem_neighborFinset x.val z).mp hza.1).symm⟩
    (show 2 ≤ (G.neighborFinset y.val ∩ c.support.toFinset).card by omega) closed
  exact Or.inl ((Nat.mul_le_mul_left 2 (hdeg y.val)).trans bound)

end SimpleGraph.Walk
