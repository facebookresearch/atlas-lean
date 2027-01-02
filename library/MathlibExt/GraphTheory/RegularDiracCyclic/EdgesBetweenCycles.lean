/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CycleAttachments
public import Mathlib.Combinatorics.SimpleGraph.Density
import MathlibExt.Combinatorics.SimpleGraph.Lattice.JordanCycleSpace

/-!
# Edges between two long disjoint cycles

A longest cycle comparable in length to a disjoint second cycle has at most three vertices with
multiple neighbours on that second cycle.
-/

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {a b x y : V}
open Finset

private theorem long_arc {s : G.Walk b b} (hs : s.IsCycle) (hx : x ∈ s.support)
    (hy : y ∈ s.support) (hne : x ≠ y) : ∃ p : G.Walk x y, p.IsPath ∧
      s.length ≤ 2 * p.length ∧ p.support ⊆ s.support := by
  classical
  let t := s.rotate x hx
  have ht : t.IsCycle := hs.rotate hx
  have hlen : t.length = s.length := length_rotate ..
  have hmem : y ∈ t.support := (s.mem_support_rotate_iff ..).mpr hy
  let l := t.takeUntil y hmem
  let r := t.dropUntil y hmem
  have hlr : l.append r = t := t.take_spec hmem
  have hsum : l.length + r.length = t.length := by rw [← length_append, hlr]
  by_cases hd : r.length ≤ l.length
  · refine ⟨l, ht.isPath_takeUntil hmem, by omega, fun z hz ↦ ?_⟩
    exact (s.mem_support_rotate_iff ..).mp (t.support_takeUntil_subset_support hmem hz)
  · have hr : r.IsPath :=
      (hlr ▸ ht : (l.append r).IsCycle).isPath_of_append_right (not_nil_of_ne hne)
    refine ⟨r.reverse, hr.reverse, by rw [length_reverse]; omega, fun z hz ↦ ?_⟩
    exact (s.mem_support_rotate_iff ..).mp
      (t.support_dropUntil_subset_support hmem (by simpa using hz))

private theorem heavy_positions [DecidableEq V] [DecidableRel G.Adj] {c : G.Walk a a}
    {s : G.Walk b b} (hc : c.IsLongestCycle) (hs : s.IsCycle) (hd : s.support.Disjoint c.support)
    (hratio : 2 * c.length ≤ 3 * s.length) :
    (c.support.toFinset.filter fun x ↦
      1 < (s.support.toFinset.filter (G.Adj x)).card).card ≤ 3 := by
  let I := c.support.toFinset
  let J := s.support.toFinset
  let K := I.filter fun z ↦ 1 < (J.filter (G.Adj z)).card
  let k := (s.length + 1) / 2
  have hk : 0 < k := by
    have hl := hs.three_le_length
    dsimp [k]
    omega
  let f (z : V) := c.support.idxOf z
  have hm {z} (hz : z ∈ K) : z ∈ c.support := List.mem_toFinset.mp (mem_filter.mp hz).1
  have hlt {z} (hz : z ∈ K) : f z < c.length := hc.1.idxOf_lt_length_of_mem (hm hz)
  have inv {z} (hz : z ∈ K) : c.getVert (f z) = z := c.getVert_support_idxOf (hm hz)
  have far {z w} (hz : z ∈ K) (hw : w ∈ K) (hzw : f z < f w) : k ≤ f w - f z := by
    obtain ⟨y₁, hy₁⟩ := card_pos.mp (Nat.zero_lt_of_lt (mem_filter.mp hz).2)
    obtain ⟨y₂, hy₂, hne⟩ := exists_mem_ne (mem_filter.mp hw).2 y₁
    obtain ⟨p, hp, hplen, hsub⟩ := long_arc hs (List.mem_toFinset.mp (mem_filter.mp hy₁).1)
      (List.mem_toFinset.mp (mem_filter.mp hy₂).1) hne.symm
    have hsep := hc.attachment_spacing hp (fun _ hx hy ↦ hd (hsub hx) hy) hzw (hlt hw)
      ((inv hz).symm ▸ (mem_filter.mp hy₁).2) ((inv hw).symm ▸ (mem_filter.mp hy₂).2.symm)
    dsimp [k]
    omega
  have hmap : Set.MapsTo (fun z ↦ f z / k) (↑K : Set V) ↑(range 3) := by
    intro z hz
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    have h := hlt hz
    dsimp [k]
    omega
  have hinj : Set.InjOn (fun z ↦ f z / k) (↑K : Set V) := by
    intro z hz w hw heq
    change f z / k = f w / k at heq
    have hzmod := Nat.mod_add_div (f z) k
    have hwmod := Nat.mod_add_div (f w) k
    rw [heq] at hzmod
    have hzlt := Nat.mod_lt (f z) hk
    have hwlt := Nat.mod_lt (f w) hk
    rcases lt_trichotomy (f z) (f w) with h | h | h
    · have sep := far hz hw h
      omega
    · exact (inv hz).symm.trans ((congrArg c.getVert h).trans (inv hw))
    · have sep := far hw hz h
      omega
  simpa only [card_range] using card_le_card_of_injOn _ hmap hinj

/-- For two disjoint cycles with the first longest and at most one and a half times as long as
the second, deleting at most three vertices from the first leaves at most one crossing edge
per remaining vertex. -/
public theorem IsLongestCycle.exists_sparse_subset_of_disjoint_cycle [DecidableEq V]
    [DecidableRel G.Adj]
    {c : G.Walk a a} {s : G.Walk b b} (hc : c.IsLongestCycle) (hs : s.IsCycle)
    (hd : s.support.Disjoint c.support) (hratio : 2 * c.length ≤ 3 * s.length) :
    ∃ A ⊆ c.support.toFinset, c.length ≤ A.card + 3 ∧
      ∀ P ⊆ A, (G.interedges P s.support.toFinset).card ≤ P.card := by
  let I := c.support.toFinset
  let J := s.support.toFinset
  let K := I.filter fun z ↦ 1 < (J.filter (G.Adj z)).card
  have hK : K.card ≤ 3 := heavy_positions hc hs hd hratio
  have hI : I.card = c.length := StatMech.Lattice.jcs_support_card c hc.1
  have hsize : (I \ K).card + K.card = I.card := card_sdiff_add_card_eq_card (filter_subset ..)
  refine ⟨I \ K, sdiff_subset, by omega, ?_⟩
  have hrow {z : V} (hz : z ∈ I \ K) : (J.filter (G.Adj z)).card ≤ 1 := by
    obtain ⟨hI, hn⟩ := mem_sdiff.mp hz
    exact le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hI, h⟩)
  intro P hP
  change (G.interedges P J).card ≤ _
  rw [G.interedges_def, card_filter, sum_product]
  calc
    _ ≤ ∑ _ ∈ P, 1 := by
      apply sum_le_sum
      intro z hz
      simpa only [card_filter] using hrow (hP hz)
    _ = _ := by simp

end SimpleGraph.Walk
