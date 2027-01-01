/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CycleArcs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Nat

/-!
# Attachments of an exterior path

A path with attachments at both ends separates its terminal attachments along a longest cycle.
Counting those nonconsecutive positions and their successors bounds the endpoint degree.
-/

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {a u v x y : V}

open Finset in
/-- If a nonempty set of nonconsecutive positions stays `l` steps from both ends of `[0,c]`,
each position and its successor occupy distinct slots in the shortened interval. -/
private theorem sep_bound {S : Finset ℕ} {l c : ℕ} (hn : S.Nonempty)
    (hl : ∀ x ∈ S, l ≤ x ∧ x + l ≤ c) (hs : ∀ x ∈ S, x + 1 ∉ S) :
    2 * S.card + 2 * l ≤ c + 2 := by
  let T := S.image Nat.succ
  have hT : T.card = S.card := Finset.card_image_of_injective _ Nat.succ_injective
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro y hy ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact hs x hx hy
  have hsub : S ∪ T ⊆ Icc l (c + 1 - l) := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · have h := hl y hy
      exact mem_Icc.mpr ⟨h.1, by omega⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have h := hl x hx
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hb := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hT, Nat.card_Icc] at hb
  obtain ⟨x, hx⟩ := hn
  have h := hl x hx
  omega

private theorem exterior_ear {c : G.Walk a a} {q : G.Walk u v} (hq : q.IsPath)
    (hd : q.support.Disjoint c.support) (hx : x ∈ c.support) (hy : y ∈ c.support) (hne : x ≠ y)
    (hxu : G.Adj x u) (hvy : G.Adj v y) : ∃ p : G.Walk x y,
      p.IsPath ∧ p.length = q.length + 2 ∧ ∀ z ∈ p.support, z ∈ c.support → z = x ∨ z = y := by
  let p := (q.cons hxu).concat hvy
  have hxp : x ∉ q.support := fun h ↦ hd h hx
  have hyp : y ∉ (q.cons hxu).support := by
    simp only [support_cons, List.mem_cons, not_or]
    exact ⟨hne.symm, fun h ↦ hd h hy⟩
  refine ⟨p, (hq.cons hxp).concat hyp hvy, by simp [p, length_concat], ?_⟩
  intro z hz hzc
  simp only [p, support_concat, support_cons, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with (h | h) | h
  · exact Or.inl h
  · exact (hd h hzc).elim
  · exact Or.inr h

/-- If the endpoints of a path disjoint from a longest cycle attach at two distinct positions of
one turn, the intervening forward arc has room for that path and the two joining edges. -/
public theorem IsLongestCycle.attachment_spacing {c : G.Walk a a} (hc : c.IsLongestCycle)
    {q : G.Walk u v} (hq : q.IsPath) (hd : q.support.Disjoint c.support) {i j : ℕ}
    (hij : i < j) (hj : j < c.length) (hiu : G.Adj (c.getVert i) u) (hvj : G.Adj v (c.getVert j)) :
    q.length + 2 ≤ j - i := by
  have hne : c.getVert i ≠ c.getVert j := fun e ↦ hij.ne (hc.1.getVert_injOn'
    (by change _ ≤ _ - 1; omega) (by change _ ≤ _ - 1; omega) e)
  obtain ⟨p, hp, hlen, hout⟩ := exterior_ear hq hd (c.getVert_mem_support i)
    (c.getVert_mem_support j) hne hiu hvj
  exact hlen ▸ hc.exterior_path_length_le_index_gap hij hj hp hout (by omega)

open Finset in
/-- Suppose a path outside a longest cycle runs from a neighbour of its base vertex to a vertex
with at least two neighbours on the cycle. The cycle length is at least twice the sum of the path
length and the number of cycle neighbours of that last vertex. -/
public theorem IsLongestCycle.twice_attachments_add_length_le [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {c : G.Walk a a} (hc : c.IsLongestCycle) {q : G.Walk v u}
    (hq : q.IsPath) (hd : q.support.Disjoint c.support) (ha : G.Adj a v)
    (h₂ : 2 ≤ (G.neighborFinset u ∩ c.support.toFinset).card) :
    2 * ((G.neighborFinset u ∩ c.support.toFinset).card + q.length) ≤ c.length := by
  let T := G.neighborFinset u ∩ c.support.toFinset
  let D := T.erase a
  let f (z : V) := c.support.idxOf z
  let S := D.image f
  have hD : T.card - 1 ≤ D.card := pred_card_le_card_erase
  change 2 ≤ T.card at h₂
  change 2 * (T.card + q.length) ≤ c.length
  have mem {z} (hz : z ∈ D) : z ≠ a ∧ G.Adj u z ∧ z ∈ c.support := by
    simpa only [D, T, mem_erase, mem_inter, G.mem_neighborFinset, List.mem_toFinset] using hz
  have inv {z} (hz : z ∈ D) : c.getVert (f z) = z := c.getVert_support_idxOf (mem hz).2.2
  have hcard : S.card = D.card := card_image_of_injOn fun i hi j hj hij ↦
    (inv hi).symm.trans ((congrArg c.getVert hij).trans (inv hj))
  have hbounds (i : ℕ) (hi : i ∈ S) : q.length + 2 ≤ i ∧ i + (q.length + 2) ≤ c.length := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    obtain ⟨hne, hadj, hzc⟩ := mem hz
    obtain ⟨p, hp, hlen, ho⟩ := exterior_ear hq hd c.start_mem_support hzc hne.symm ha hadj
    have h := hc.exterior_path_length_le_arcs hp hzc hne.symm ho (by omega)
    rw [hlen, length_takeUntil, length_dropUntil] at h
    change q.length + 2 ≤ c.support.idxOf z ∧ c.support.idxOf z + (q.length + 2) ≤ c.length
    omega
  have hadj {i} (hi : i ∈ S) : G.Adj u (c.getVert i) := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    exact (inv hz).symm ▸ (mem hz).2.1
  have hsep (i : ℕ) (hi : i ∈ S) (hj : i + 1 ∈ S) : False := by
    have hj' := (hbounds _ hj).2
    have hij : c.getVert i ≠ c.getVert (i + 1) := (c.adj_getVert_succ (by omega)).ne
    have hn : (nil : G.Walk u u).support.Disjoint c.support := by
      simpa using (hd q.end_mem_support : u ∉ c.support)
    obtain ⟨p, hp, hlen, ho⟩ := exterior_ear .nil hn (c.getVert_mem_support i)
      (c.getVert_mem_support (i + 1)) hij (hadj hi).symm (hadj hj)
    simp only [length_nil, Nat.zero_add] at hlen
    have hgap := hc.exterior_path_length_le_index_gap (Nat.lt_succ_self i)
      (by omega) hp ho (by omega)
    omega
  have h := sep_bound (S := S) (Finset.card_pos.mp (by omega)) hbounds hsep
  omega

open Finset in
/-- If all neighbours of the last vertex of the exterior path lie on the path or the cycle,
two attachments there and one at the other end force the cycle to have at least twice the last
vertex's degree in edges. -/
public theorem IsLongestCycle.twice_degree_le_of_attachments [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {c : G.Walk a a} (hc : c.IsLongestCycle) {q : G.Walk v u}
    (hq : q.IsPath) (hd : q.support.Disjoint c.support) (ha : ∃ z ∈ c.support, G.Adj z v)
    (h₂ : 2 ≤ (G.neighborFinset u ∩ c.support.toFinset).card)
    (hclosed : ∀ w, G.Adj u w → w ∈ c.support ∨ w ∈ q.support) :
    2 * G.degree u ≤ c.length := by
  obtain ⟨z, hz, hza⟩ := ha
  let t := c.rotate z hz
  have hsup : t.support.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact c.mem_support_rotate_iff z hz
  have ht : t.IsLongestCycle := ⟨hc.1.rotate hz, fun i p hp ↦ by simpa [t] using hc.2 i p hp⟩
  have bound := ht.twice_attachments_add_length_le hq (fun _ h ht' ↦
    hd h ((c.mem_support_rotate_iff z hz).mp ht')) hza (hsup.symm ▸ h₂)
  rw [hsup, show t.length = c.length from length_rotate ..] at bound
  have hsub : G.neighborFinset u \ c.support.toFinset ⊆ q.support.toFinset.erase u := by
    intro w hw
    obtain ⟨hw, hnc⟩ := mem_sdiff.mp hw
    have hadj := (G.mem_neighborFinset u w).mp hw
    exact mem_erase.mpr ⟨hadj.ne.symm, List.mem_toFinset.mpr ((hclosed w hadj).resolve_left
      (fun hm ↦ hnc (List.mem_toFinset.mpr hm)))⟩
  have hsmall := card_le_card hsub
  rw [card_erase_of_mem (List.mem_toFinset.mpr q.end_mem_support),
    List.toFinset_card_of_nodup hq.support_nodup, length_support] at hsmall
  have hsplit := card_inter_add_card_sdiff (G.neighborFinset u) c.support.toFinset
  rw [G.card_neighborFinset_eq_degree] at hsplit
  omega

end SimpleGraph.Walk
