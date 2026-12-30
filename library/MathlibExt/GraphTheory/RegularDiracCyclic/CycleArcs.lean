/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LongestCycle

/-!
# Arcs and exterior paths of a longest cycle

Replacing either arc by a longer path with interior outside the cycle contradicts maximality.
-/

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {a b : V}

private lemma first_not_mem_tail {p : G.Walk a b} (hp : p.IsPath) : a ∉ p.support.tail :=
  (List.nodup_cons.mp (p.cons_tail_support ▸ hp.support_nodup : (a :: p.support.tail).Nodup)).1

private theorem paths_close {p : G.Walk a b} {q : G.Walk b a} (hp : p.IsPath) (hq : q.IsPath)
    (hi : ∀ z ∈ p.support, z ∈ q.support → z = a ∨ z = b) (hl : 1 < p.length ∨ 1 < q.length) :
    (p.append q).IsCycle := by
  apply hp.isCycle_append hq _ hl
  intro z hzp hzq
  rcases hi z (List.mem_of_mem_tail hzp) (List.mem_of_mem_tail hzq) with rfl | rfl
  · exact first_not_mem_tail hp hzp
  · exact first_not_mem_tail hq hzq

/-- An exterior path between distinct vertices of a longest cycle cannot exceed either intervening
arc in length. The path has at least two edges and its only cycle vertices are its endpoints. -/
public theorem IsLongestCycle.exterior_path_length_le_arcs [DecidableEq V] {c : G.Walk a a}
    (hc : c.IsLongestCycle) {p : G.Walk a b} (hp : p.IsPath) (hb : b ∈ c.support) (hab : a ≠ b)
    (hout : ∀ z ∈ p.support, z ∈ c.support → z = a ∨ z = b) (hlen : 1 < p.length) :
    p.length ≤ (c.takeUntil b hb).length ∧ p.length ≤ (c.dropUntil b hb).length := by
  let L := c.takeUntil b hb
  let R := c.dropUntil b hb
  have hLR : L.append R = c := c.take_spec hb
  have hl : L.IsPath := hc.1.isPath_takeUntil hb
  have hr : R.IsPath :=
    (hLR ▸ hc.1 : (L.append R).IsCycle).isPath_of_append_right (not_nil_of_ne hab)
  have hs : L.length + R.length = c.length := by rw [← length_append, hLR]
  have hcp : (p.append R).IsCycle := paths_close hp hr (fun z hz h ↦
    hout z hz (c.support_dropUntil_subset_support hb h)) (Or.inl hlen)
  have hpc : (L.append p.reverse).IsCycle := by
    apply paths_close hl hp.reverse _ (Or.inr (by simpa using hlen))
    intro z hz h
    exact hout z (by simpa using h) (c.support_takeUntil_subset_support hb hz)
  have h₁ := hc.2 _ _ hcp
  have h₂ := hc.2 _ _ hpc
  simp only [length_append, length_reverse] at h₁ h₂
  change p.length ≤ L.length ∧ p.length ≤ R.length
  omega

/-- Every vertex of a cycle occurs before the repeated closing vertex. -/
public theorem IsCycle.idxOf_lt_length_of_mem [DecidableEq V] {c : G.Walk a a} (hc : c.IsCycle)
    {z : V} (hz : z ∈ c.support) : c.support.idxOf z < c.length := by
  rw [← c.length_takeUntil hz]
  by_cases h : z = a
  · subst z
    simp only [takeUntil_first, length_nil]
    have hlen := hc.three_le_length
    omega
  · exact c.length_takeUntil_lt_length hz h

/-- On a simple cycle a vertex visited before the closing step first occurs at that index. -/
public theorem IsCycle.idxOf_getVert_of_lt_length [DecidableEq V] {c : G.Walk a a}
    (hc : c.IsCycle) {i : ℕ}
    (hi : i < c.length) : c.support.idxOf (c.getVert i) = i := by
  have hm := c.getVert_mem_support i
  have hi' : (c.takeUntil (c.getVert i) hm).length ≤ i := by
    by_contra! h
    exact c.getVert_lt_length_takeUntil_ne hm h rfl
  rw [length_takeUntil] at hi'
  apply hc.getVert_injOn' (by change _ ≤ _ - 1; omega) (by change _ ≤ _ - 1; omega)
  exact c.getVert_support_idxOf hm

/-- Rotating a simple cycle to position `i` shifts every subsequent position in the same turn
by `i`, including the closing vertex of the original cycle. -/
public theorem IsCycle.getVert_rotate_sub [DecidableEq V] {c : G.Walk a a}
    (hc : c.IsCycle) {i j : ℕ}
    (hi : i < c.length) (hij : i ≤ j) (hj : j ≤ c.length) :
    (c.rotate (c.getVert i) (c.getVert_mem_support i)).getVert (j - i) = c.getVert j := by
  have hpos := hc.idxOf_getVert_of_lt_length hi
  by_cases hlast : j = c.length
  · subst j
    simp only [rotate, getVert_append, length_dropUntil, hpos, lt_self_iff_false, ite_false,
      Nat.sub_self, getVert_zero, getVert_length]
  · have hbefore : j - i < (c.dropUntil (c.getVert i) (c.getVert_mem_support i)).length := by
      rw [length_dropUntil, hpos]
      omega
    rw [rotate, getVert_append, ite_eq_left hbefore, dropUntil_eq_drop,
      getVert_copy, drop_getVert, hpos, Nat.add_sub_of_le hij]

/-- A path of at least two edges which meets a longest cycle only at its endpoints cannot be
longer than the forward arc between the endpoints at positions `i < j` in one turn. -/
public theorem IsLongestCycle.exterior_path_length_le_index_gap {c : G.Walk a a}
    (hc : c.IsLongestCycle) {i j : ℕ} (hij : i < j) (hj : j < c.length)
    {p : G.Walk (c.getVert i) (c.getVert j)}
    (hp : p.IsPath)
    (hout : ∀ z ∈ p.support, z ∈ c.support → z = c.getVert i ∨ z = c.getVert j)
    (hlen : 1 < p.length) : p.length ≤ j - i := by
  classical
  have hi := hij.trans hj
  let t := c.rotate (c.getVert i) (c.getVert_mem_support i)
  have ht : t.IsLongestCycle := ⟨hc.1.rotate _, fun v q hq ↦ by simpa [t] using hc.2 v q hq⟩
  have hget : t.getVert (j - i) = c.getVert j := hc.1.getVert_rotate_sub hi hij.le hj.le
  have hjmem : c.getVert j ∈ t.support := hget ▸ t.getVert_mem_support (j - i)
  have hne : c.getVert i ≠ c.getVert j := fun e ↦ hij.ne (hc.1.getVert_injOn'
    (by change _ ≤ _ - 1; omega) (by change _ ≤ _ - 1; omega) e)
  have hpath := (ht.exterior_path_length_le_arcs hp hjmem hne (fun z hz hzc ↦
    hout z hz ((c.mem_support_rotate_iff ..).mp hzc)) hlen).1
  refine hpath.trans (le_of_not_gt fun hlt ↦ ?_)
  exact t.getVert_lt_length_takeUntil_ne hjmem hlt hget

end SimpleGraph.Walk
