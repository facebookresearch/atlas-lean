/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CycleArcs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Independent successors on a longest cycle

If two neighbours of an exterior vertex had adjacent successors, the two complementary arcs
could be joined into a path between the neighbours that visits the whole cycle.
-/

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {a b u : V}

private theorem nonadjacent_cut_successors [DecidableEq V] {c : G.Walk a a}
    (hc : c.IsLongestCycle) (hb : b ∈ c.support) (hab : a ≠ b) (hu : u ∉ c.support)
    (hau : G.Adj a u) (hbu : G.Adj b u) :
    ¬ G.Adj (c.takeUntil b hb).snd (c.dropUntil b hb).snd := by
  let l := c.takeUntil b hb
  let r := c.dropUntil b hb
  have hlr : l.append r = c := c.take_spec hb
  have hln : ¬l.Nil := not_nil_of_ne hab
  have hrn : ¬r.Nil := not_nil_of_ne hab.symm
  have hc' : (l.append r).IsCycle := hlr ▸ hc.1
  have hn := hc'.support_nodup
  rw [tail_support_append, ← support_tail_of_not_nil l hln, ← support_tail_of_not_nil r hrn] at hn
  have hh := List.nodup_append.mp hn
  intro he
  let p := (l.tail.reverse.concat he).append r.tail
  have hsup : p.support = l.tail.support.reverse ++ r.tail.support := by
    rw [show p.support = _ from support_append .., support_concat, support_reverse,
      List.append_assoc]
    simp only [List.singleton_append, cons_tail_support]
  have hp : p.IsPath := by
    rw [isPath_def, hsup, List.nodup_append]
    exact ⟨by simpa using hh.1, hh.2.1, fun _ hx _ hy ↦ hh.2.2 _ (List.mem_reverse.mp hx) _ hy⟩
  have hup : u ∉ p.support := by
    rw [hsup, List.mem_append]
    rintro (hu' | hu')
    · exact hu (c.support_takeUntil_subset_support hb (List.mem_of_mem_tail
        ((support_tail_of_not_nil l hln) ▸ (List.mem_reverse.mp hu'))))
    · exact hu (c.support_dropUntil_subset_support hb (List.mem_of_mem_tail
        ((support_tail_of_not_nil r hrn) ▸ hu')))
  let q := (p.cons hbu.symm).concat hau
  have hsum : l.length + r.length = c.length := by rw [← length_append, hlr]
  have htl := length_tail_add_one hln
  have htr := length_tail_add_one hrn
  have hlen : q.length = c.length + 1 := by
    simp only [q, p, length_concat, length_cons, length_append, length_reverse]
    omega
  have hcyc : q.IsCycle := by
    apply isCycle_iff_isPath_dropLast_and_le_length.mpr
    refine ⟨?_, by have h₃ := hc.1.three_le_length; omega⟩
    simpa only [q, dropLast_concat, isPath_copy] using hp.cons (h := hbu.symm) hup
  have hmax := hc.2 _ q hcyc
  omega

private theorem nonadjacent_next_indices {c : G.Walk a a}
    (hc : c.IsLongestCycle) {i j : ℕ} (hij : i < j) (hj : j < c.length) (hu : u ∉ c.support)
    (hiu : G.Adj (c.getVert i) u) (hju : G.Adj (c.getVert j) u) :
    ¬ G.Adj (c.getVert (i + 1)) (c.getVert (j + 1)) := by
  classical
  let t := c.rotate (c.getVert i) (c.getVert_mem_support i)
  have ht : t.IsLongestCycle := ⟨hc.1.rotate _, fun _ p h ↦ by simpa [t] using hc.2 _ p h⟩
  have hlen : t.length = c.length := length_rotate ..
  have hget (r : ℕ) (hir : i ≤ r) (hr : r ≤ c.length) : t.getVert (r - i) = c.getVert r :=
    hc.1.getVert_rotate_sub (hij.trans hj) hir hr
  have hjm : c.getVert j ∈ t.support :=
    (c.mem_support_rotate_iff ..).mpr (c.getVert_mem_support _)
  have hne : c.getVert i ≠ c.getVert j := fun e ↦ hij.ne (hc.1.getVert_injOn'
    (by change _ ≤ _ - 1; omega) (by change _ ≤ _ - 1; omega) e)
  have hn := nonadjacent_cut_successors ht hjm hne
    (fun h ↦ hu ((c.mem_support_rotate_iff ..).mp h)) hiu hju
  have hidx : t.support.idxOf (c.getVert j) = j - i := by
    rw [← hget j hij.le hj.le, ht.1.idxOf_getVert_of_lt_length (by omega)]
  have h1 : (t.takeUntil (c.getVert j) hjm).snd = c.getVert (i + 1) := by
    rw [snd_takeUntil hne.symm]
    simpa only [Nat.add_sub_cancel_left] using hget (i + 1) (by omega) (by omega)
  have h2 : (t.dropUntil (c.getVert j) hjm).snd = c.getVert (j + 1) := by
    change (t.dropUntil (c.getVert j) hjm).getVert 1 = _
    rw [dropUntil_eq_drop, getVert_copy, drop_getVert, hidx, show j - i + 1 = (j + 1) - i by omega]
    exact hget (j + 1) (by omega) (by omega)
  rwa [h1, h2] at hn

open Finset in
/-- For a vertex outside a longest cycle, there is an independent set whose size equals the
number of neighbours of that vertex on the cycle. -/
public theorem IsLongestCycle.exists_indepSet_card_cycle_neighbors [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {c : G.Walk a a} (hc : c.IsLongestCycle) (hu : u ∉ c.support) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      S.card = (G.neighborFinset u ∩ c.support.toFinset).card := by
  let T := G.neighborFinset u ∩ c.support.toFinset
  let i (x : V) := c.support.idxOf x
  let f (x : V) := c.getVert (i x + 1)
  have hm {x} (hx : x ∈ T) : x ∈ c.support := List.mem_toFinset.mp (mem_inter.mp hx).2
  have hlt {x} (hx : x ∈ T) : i x < c.length := hc.1.idxOf_lt_length_of_mem (hm hx)
  have inv {x} (hx : x ∈ T) : c.getVert (i x) = x := c.getVert_support_idxOf (hm hx)
  have hAdj {x} (hx : x ∈ T) : G.Adj (c.getVert (i x)) u :=
    (inv hx).symm ▸ ((G.mem_neighborFinset u x).mp (mem_inter.mp hx).1).symm
  have inj : Set.InjOn f (↑T : Set V) := by
    intro x hx y hy e
    have hxlt := hlt hx
    have hylt := hlt hy
    have hh := hc.1.getVert_injOn (show 1 ≤ i x + 1 ∧ i x + 1 ≤ c.length by omega)
      (show 1 ≤ i y + 1 ∧ i y + 1 ≤ c.length by omega) e
    exact (inv hx).symm.trans ((congrArg c.getVert (show i x = i y by omega)).trans (inv hy))
  refine ⟨T.image f, ?_, card_image_of_injOn inj⟩
  intro x hx y hy hne hxy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
  rcases lt_trichotomy (i v) (i w) with h | h | h
  · exact nonadjacent_next_indices hc h (hlt hw) hu (hAdj hv) (hAdj hw) hxy
  · exact hne (congrArg (fun j ↦ c.getVert (j + 1)) h)
  · exact nonadjacent_next_indices hc h (hlt hv) hu (hAdj hw) (hAdj hv) hxy.symm

end SimpleGraph.Walk
