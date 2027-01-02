/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Passage
import Mathlib.Data.List.Nodup

/-!
# Regularity and bipartition of the rendered graph

The incident edges at a vertex are its edges inside its fragment, together with the
links assigned to that label. The local lists together have length three. Distinct
links have distinct opposite sites, so they cannot duplicate an internal edge or one
another. All the contacts of a white fragment have its positive color.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Layout

open Selector Fragment

variable {k : ℕ} {arc : ℕ → ℕ → Bool}

/-- For `k > 0`, the opposite endpoint of the link at socket `c` of site `u`. -/
@[expose] public def opposite (hk : 0 < k) (arc : ℕ → ℕ → Bool) (u : Site) (c : ℕ) : Vertex k :=
  number hk (link k u c) (port arc (link k u c) u)

/-- At a valid site of a positive-size array and a socket below three, the opposite
endpoint has the specified neighbor site and the contact for the return link. -/
public theorem opposite_spec (hk : 0 < k) (arc : ℕ → ℕ → Bool) {u : Site} (hu : belongs k u)
    {c : ℕ} (hc : c < 3) : home (opposite hk arc u c) = link k u c ∧
      mark (opposite hk arc u c) = port arc (link k u c) u :=
  decode hk (slot_link hu hc).1 (port_proper _ _ _)

/-- At a valid site the three socket indices have distinct neighbors. -/
public theorem link_inj {u : Site} (hu : belongs k u) {c d : ℕ} (hc : c < 3) (hd : d < 3)
    (e : link k u c = link k u d) : c = d := by
  rw [← (slot_link hu hc).2.2, e, (slot_link hu hd).2.2]

/-- For `k > 0` each socket below three at a valid site joins the two numbered endpoints. -/
public theorem link_edge (hk : 0 < k) (arc : ℕ → ℕ → Bool) {u : Site} (hu : belongs k u)
    {c : ℕ} (hc : c < 3) : (output k arc).Adj
      (number hk u (port arc u (link k u c))) (opposite hk arc u c) := by
  obtain ⟨-, h, -⟩ := slot_link hu hc
  have ne : u ≠ link k u c := fun e => scaffold_color hk h (congrArg white e)
  obtain ⟨hx, mx⟩ := decode hk hu (port_proper arc u (link k u c))
  obtain ⟨hy, my⟩ := opposite_spec hk arc hu hc
  apply (across hk (by rwa [hx, hy])).mpr
  rw [hx, hy]
  exact ⟨h, mx, my⟩

private def inner (col ban : Bool) (i : ℕ) : List ℕ :=
  if col then (List.range' 2 65).filter (fun j => decide (internal ban i j)) else []

private def outer (col ban : Bool) (i : ℕ) : List ℕ :=
  (List.range 3).filter (fun c => decide (i = if col then terminal ban c else 1))

set_option maxHeartbeats 4000000 in
-- Count the internal neighbors and socket occurrences for both sets of 65 labels.
private theorem length_three (col ban : Bool) (i : ℕ)
    (hi : if col then 2 ≤ i ∧ i ≤ 66 else i = 1) :
    (inner col ban i).length + (outer col ban i).length = 3 := by
  cases col with
  | false =>
    change i = 1 at hi
    subst i
    cases ban <;> decide
  | true =>
    have check : ∀ b : Bool, ∀ j : Fin 65,
        (inner true b (j.val + 2)).length + (outer true b (j.val + 2)).length = 3 := by
      decide +kernel
    change 2 ≤ i ∧ i ≤ 66 at hi
    simpa only [Nat.sub_add_cancel hi.1] using check ban ⟨i - 2, by omega⟩

open Classical in
/-- The rendered graph has degree three at every vertex for `k > 0`. -/
public theorem regular (hk : 0 < k) (arc : ℕ → ℕ → Bool) : (output k arc).IsRegularOfDegree 3 := by
  intro x
  let u := home x
  let b := locked arc u
  let a := inner (white u) b (mark x)
  let c := outer (white u) b (mark x)
  let l := a.map (number hk u) ++ c.map (opposite hk arc u)
  have hu : belongs k u := (valid x).1
  have mi (i) : i ∈ a ↔ white u = true ∧ inside i ∧ internal b (mark x) i := by
    cases h : white u <;> simp [a, inner, h, labels.2]
  have mc (j) : j ∈ c ↔ j < 3 ∧ mark x = (if white u then terminal b j else 1) := by
    simp [c, outer]
  have di {i} (hi : i ∈ a) : home (number hk u i) = u ∧ mark (number hk u i) = i := by
    obtain ⟨hw, h, -⟩ := (mi i).mp hi
    exact decode hk hu (by simpa [proper, hw, inside] using h)
  have dc {j} (hj : j ∈ c) : home (opposite hk arc u j) = link k u j :=
    (opposite_spec hk arc hu ((mc j).mp hj).1).1
  have link_ne {j} (hj : j ∈ c) : u ≠ link k u j := fun eq =>
    scaffold_color hk (slot_link hu ((mc _).mp hj).1).2.1 (congrArg white eq)
  have nd : l.Nodup := by
    apply List.nodup_append.mpr
    have na : a.Nodup := by
      unfold a inner
      split
      · exact labels.1.filter _
      · exact List.nodup_nil
    have nc : c.Nodup := List.nodup_range.filter _
    refine ⟨na.map_on ?_, nc.map_on ?_, ?_⟩
    · intro i hi j hj eq
      rw [← (di hi).2, eq, (di hj).2]
    · intro i hi j hj eq
      apply link_inj hu ((mc i).mp hi).1 ((mc j).mp hj).1
      rw [← dc hi, ← dc hj, eq]
    · intro v hv w hw eq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact link_ne hj ((di hi).1.symm.trans ((congrArg home eq).trans (dc hj)))
  have eq : (output k arc).neighborFinset x = l.toFinset := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset, List.mem_append]
    constructor
    · intro hxy
      by_cases he : home x = home y
      · obtain ⟨hw, hin⟩ := within hxy he
        have hy := (valid y).2
        simp only [proper, ← he, hw, ↓reduceIte] at hy
        refine .inl (List.mem_map.mpr ⟨mark y, (mi _).mpr ⟨hw, hy, hin⟩, ?_⟩)
        change number hk (home x) (mark y) = y
        rw [he, encode]
      · obtain ⟨hs, hx, hy⟩ := (across hk he).mp hxy
        refine .inr (List.mem_map.mpr ⟨slot u (home y), (mc _).mpr ⟨slot_lt _ _, hx⟩, ?_⟩)
        unfold opposite
        rw [link_slot hu (valid y).1 hs, ← hy, encode]
    · rintro (hin | hout)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hin
        obtain ⟨hw, -, h⟩ := (mi i).mp hi
        apply inside_edge (di hi).1.symm hw
        rw [(di hi).2]
        exact h
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hout
        obtain ⟨hc, hm⟩ := (mc j).mp hj
        have edge := link_edge hk arc hu hc
        have port_eq : port arc u (link k u j) = mark x := by
          rw [port, (slot_link hu hc).2.2]; exact hm.symm
        rw [port_eq, show u = home x from rfl, encode] at edge
        exact edge
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, List.toFinset_card_of_nodup nd]
  simp only [l, List.length_append, List.length_map]
  exact length_three _ _ _ (valid x).2

/-- The rendered graph has a bipartition for `k > 0`. -/
public theorem bipartite (hk : 0 < k) (arc : ℕ → ℕ → Bool) : (output k arc).IsBipartite := by
  let col (x : Vertex k) := white (home x) && positive (locked arc (home x)) (mark x)
  have edge {x y : Vertex k} (h : (output k arc).Adj x y) : col x ≠ col y := by
    by_cases he : home x = home y
    · obtain ⟨hw, ha⟩ := within h he
      have hx := (valid x).2
      have hy := (valid y).2
      simp only [proper, ← he, hw, ↓reduceIte] at hx hy
      simp only [col, ← he, hw, Bool.true_and]
      exact internal_color hx hy ha
    · obtain ⟨hs, hx, hy⟩ := (across hk he).mp h
      have contact {z : Vertex k} {v} (hm : mark z = port arc (home z) v) :
          col z = white (home z) := by
        cases hc : white (home z) <;>
          simp [col, hc, hm, port, (terminal_mem _ (slot_lt _ _)).2]
      rw [contact hx, contact hy]
      exact scaffold_color hk hs
  apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
  refine ⟨{x | col x = false}, {x | col x = true}, Set.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    exact Bool.false_ne_true ((show col x = false from hx).symm.trans hy)
  · intro x y h
    have ne := edge h
    cases hx : col x <;> cases hy : col y <;> simp [hx, hy] at ne ⊢

end Layout

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
