/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.KStackerCraneDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to the K-STACKER CRANE PROBLEM

This module proves that SAT reduces to the K-STACKER CRANE PROBLEM
(`satDec_polyManyOneRed_kStackerCrane`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.KStackerCrane

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open StackerCrane (StackerCraneInstance moves)

-- The reduction follows the library's reduction from SAT to PARTITION by a map to two persons.
-- The items `a_0, …, a_{m-1}` become arcs `(j, j + 1)` of length `a_j` along the chain
-- `0, 1, …, m`, each beside an undirected bypass `{j, j + 1}` of length `0`, and the return path
-- `m, m + 1, m + 2, 0` of length `0` closes the chain. Each person runs along the chain, taking
-- the arcs of one half of the items and the bypasses of the others, so two cycles of length at
-- most half the total exist exactly when the items split into two halves of equal sum.

/-! ### The instance map -/

-- The bound on the cycle lengths: half the total, `1` when the total is `0`, and `0` (a
-- malformed instance) when the total is odd.
private def half (S : ℕ) : ℕ := if S % 2 = 0 then max 1 (S / 2) else 0

-- The undirected edges: the bypasses of the `m` items, then the return path.
private def edges (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range m).map (fun j => (j, j + 1, 0)) ++
    [(m, m + 1, 0), (m + 1, m + 2, 0), (m + 2, 0, 0)]

private def toCrane (as : List ℕ) : KStackerCraneInstance :=
  ((as.length + 3, as.zipIdx.map (fun p => (p.2, p.2 + 1, p.1)), edges as.length,
    half as.sum), 0, 2)

private theorem length_edges (m : ℕ) : (edges m).length = m + 3 := by
  simp [edges]

private theorem length_moves (as : List ℕ) :
    (moves (toCrane as).1).length = 3 * as.length + 6 := by
  simp only [moves, toCrane, List.length_append, List.length_map, List.length_zipIdx,
    length_edges]
  omega

private theorem moves_arc (as : List ℕ) {x : ℕ} (hx : x < as.length) (h) :
    (moves (toCrane as).1)[x]'h = (x, x + 1, as[x]) := by
  simp only [moves, toCrane]
  rw [List.getElem_append_left (by simp [length_edges]; omega),
    List.getElem_append_left (by simpa using hx)]
  simp [List.getElem_zipIdx]

private theorem moves_edge (as : List ℕ) {x : ℕ} (hx : x < as.length + 3) (h) :
    (moves (toCrane as).1)[as.length + x]'h = (edges as.length)[x]'(by
      rw [length_edges]; exact hx) := by
  simp [moves, toCrane, length_edges, hx]

private theorem edges_bypass {m j : ℕ} (hj : j < m) (h) : (edges m)[j]'h = (j, j + 1, 0) := by
  simp [edges, hj]

private theorem edges_back {m r : ℕ} (hr : r < 3) (h) :
    (edges m)[m + r]'h = [(m, m + 1, 0), (m + 1, m + 2, 0), (m + 2, 0, 0)][r] := by
  simp [edges]

/-! ### The cycles -/

-- The cycle, as positions in `moves`, that takes the arc of each item `j` with `p j` and the
-- bypass of every other item, then the return path.
private def route (m : ℕ) (p : ℕ → Bool) : List ℕ :=
  (List.range m).map (fun j => if p j then j else m + j) ++ [2 * m, 2 * m + 1, 2 * m + 2]

private theorem length_route (m : ℕ) (p : ℕ → Bool) : (route m p).length = m + 3 := by
  simp [route]

private theorem route_lt (as : List ℕ) (p : ℕ → Bool) :
    ∀ x ∈ route as.length p, x < (moves (toCrane as).1).length := by
  intro x hx
  rw [length_moves]
  simp only [route, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
  · split_ifs <;> omega
  all_goals omega

-- Step `j` of the route goes from `j` to `j + 1`, except the last one, which goes back to `0`;
-- it has length `a_j` when it is the arc of item `j`, and `0` otherwise.
private theorem moves_route (as : List ℕ) (p : ℕ → Bool) {j : ℕ} (hj : j < as.length + 3)
    {h₁ : j < (route as.length p).length}
    {h₂ : (route as.length p)[j]'h₁ < (moves (toCrane as).1).length} :
    (moves (toCrane as).1)[(route as.length p)[j]'h₁]'h₂ =
      (j, if j = as.length + 2 then 0 else j + 1,
        if j < as.length ∧ p j = true then as.getD j 0 else 0) := by
  by_cases hm : j < as.length
  · have hr : (route as.length p)[j] = if p j then j else as.length + j := by
      simp [route, hm]
    simp only [hr]
    by_cases hp : p j = true
    · simp only [hp, ite_true]
      rw [moves_arc as hm, List.getD_eq_getElem _ _ hm]
      simp [hm]
      omega
    · simp only [hp, Bool.false_eq_true, ite_false]
      rw [moves_edge as (by omega), edges_bypass hm]
      simp
      omega
  · obtain ⟨r, hr3, rfl⟩ : ∃ r, r < 3 ∧ j = as.length + r := ⟨j - as.length, by omega, by omega⟩
    have hr : (route as.length p)[as.length + r] = 2 * as.length + r := by
      interval_cases r <;> simp [route]
    simp only [hr]
    have e : (moves (toCrane as).1)[2 * as.length + r]'(by rw [length_moves]; omega) =
        (moves (toCrane as).1)[as.length + (as.length + r)]'(by rw [length_moves]; omega) := by
      congr 1
      omega
    rw [e, moves_edge as (by omega), edges_back hr3]
    interval_cases r <;> simp

private theorem isCycleAt_route (as : List ℕ) (p : ℕ → Bool)
    (hc : ∀ x ∈ route as.length p, x < (moves (toCrane as).1).length) :
    IsCycleAt (toCrane as).1 0 ((route as.length p).pmap Fin.mk hc) := by
  have hlen : ((route as.length p).pmap Fin.mk hc).length = as.length + 3 := by
    rw [List.length_pmap, length_route]
  refine ⟨fun j hj => ?_, fun h => ?_⟩
  · have hnext : (j + 1) % ((route as.length p).pmap Fin.mk hc).length =
        if j = as.length + 2 then 0 else j + 1 := by
      rw [hlen]
      split_ifs with h2
      · rw [h2, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hj' : j < as.length + 3 := by rwa [hlen] at hj
    have hj'' : (j + 1) % ((route as.length p).pmap Fin.mk hc).length < as.length + 3 := by
      rw [hnext]; split_ifs <;> omega
    simp only [List.getElem_pmap, Fin.getElem_fin]
    rw [moves_route as p hj', moves_route as p hj'']
    simp only [hnext]
  · simp only [List.getElem_pmap, Fin.getElem_fin]
    rw [moves_route as p (by omega)]

-- The length of the route: the sum of the items it takes the arc of.
private theorem route_sum (as : List ℕ) (p : ℕ → Bool)
    (hc : ∀ x ∈ route as.length p, x < (moves (toCrane as).1).length) :
    (((route as.length p).pmap Fin.mk hc).map fun x => ((moves (toCrane as).1)[x]).2.2).sum =
      ((List.range as.length).map fun j => if p j = true then as.getD j 0 else 0).sum := by
  have e : ((route as.length p).pmap Fin.mk hc).map
      (fun x => ((moves (toCrane as).1)[x]).2.2) = (List.range (as.length + 3)).map
        fun j => if j < as.length ∧ p j = true then as.getD j 0 else 0 := by
    refine List.ext_getElem (by simp [length_route]) fun j h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_pmap, Fin.getElem_fin, List.getElem_range]
    rw [moves_route as p (by simpa using h2)]
  rw [e, List.range_add, List.map_append, List.sum_append, List.map_map]
  have hz : ((List.range 3).map ((fun j => if j < as.length ∧ p j = true then as.getD j 0 else 0) ∘
      fun x => as.length + x)).sum = 0 := List.sum_eq_zero fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply]
    exact ite_eq_right (by omega)
  rw [hz, add_zero]
  exact congrArg List.sum (List.map_congr_left fun j hj => by
    simp [List.mem_range.mp hj])

private theorem mem_route (as : List ℕ) (p : ℕ → Bool)
    (hc : ∀ x ∈ route as.length p, x < (moves (toCrane as).1).length)
    (a : Fin (moves (toCrane as).1).length) (ha : (a : ℕ) < as.length) (hp : p a = true) :
    a ∈ (route as.length p).pmap Fin.mk hc :=
  List.mem_pmap.mpr ⟨a.val, List.mem_append_left _
    (List.mem_map.mpr ⟨a.val, List.mem_range.mpr ha, by simp [hp]⟩), rfl⟩

/-! ### Feasibility -/

private theorem map_getD_range (as : List ℕ) :
    (List.range as.length).map (fun j => as.getD j 0) = as :=
  List.ext_getElem (by simp) fun j _ h => by simp [List.getElem?_eq_getElem h]

-- Over the positions `l`, keeping the terms at the positions of a sublist `d` sums `d`'s terms.
private theorem sum_ite_mem (g : ℕ → ℕ) {d l : List ℕ} (hd : d.Sublist l) (hl : l.Nodup) :
    (l.map fun j => if j ∈ d then g j else 0).sum = (d.map g).sum := by
  induction hd with
  | slnil => rfl
  | cons a hd ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ha' : a ∉ _ := fun h => ha (hd.subset h)
    simp only [List.map_cons, List.sum_cons, ha', ite_false, ih hl, zero_add]
  | cons_cons a hd ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.sum_cons, List.mem_cons_self, ite_true]
    rw [← ih hl]
    refine congrArg (g a + ·) (congrArg List.sum (List.map_congr_left fun j hj => ?_))
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    simp [hja]

private theorem mem_edgePairs {m x y : ℕ} :
    (x, y) ∈ (edges m).map (fun e => (e.1, e.2.1)) ↔
      (x < m ∧ y = x + 1) ∨ (x = m ∧ y = m + 1) ∨ (x = m + 1 ∧ y = m + 2) ∨
        (x = m + 2 ∧ y = 0) := by
  simp only [edges, List.map_append, List.map_map, List.map_cons, List.map_nil, List.mem_append,
    List.mem_map, List.mem_range, Function.comp_apply, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨a, ha, rfl, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl, rfl⟩

private theorem wellFormed_toCrane_iff (as : List ℕ) :
    WellFormed (toCrane as) ↔ as.sum % 2 = 0 := by
  constructor
  · rintro ⟨⟨-, -, -, -, -, hB⟩, -, -⟩
    by_contra h
    simp [toCrane, half, h] at hB
  · intro hS
    have hpair : ((as.zipIdx.map fun p => (p.2, p.2 + 1, p.1)).map fun e => (e.1, e.2.1)) =
        (List.range as.length).map fun j => (j, j + 1) :=
      List.ext_getElem (by simp) fun j _ _ => by simp [List.getElem_zipIdx]
    refine ⟨⟨fun e he => ?_, ?_, fun e he => ?_, ?_, fun e he => ?_, ?_⟩, by simp [toCrane],
      by simp [toCrane]⟩
    · have he' := List.mem_map_of_mem (f := fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) he
      simp only [toCrane] at he' ⊢
      rw [hpair] at he'
      obtain ⟨j, hj, hje⟩ := List.mem_map.mp he'
      simp only [Prod.mk.injEq] at hje
      rw [List.mem_range] at hj
      omega
    · simp only [toCrane]
      rw [hpair]
      exact List.nodup_range.map fun j k h => by simpa using congrArg Prod.fst h
    · have he' := List.mem_map_of_mem (f := fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) he
      simp only [toCrane] at he' ⊢
      rcases mem_edgePairs.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have hE : ((edges as.length).map fun e => (e.1, e.2.1)) =
          (List.range as.length).map (fun j => (j, j + 1)) ++
            [(as.length, as.length + 1), (as.length + 1, as.length + 2), (as.length + 2, 0)] := by
        simp [edges]
      simp only [toCrane]
      rw [hE]
      refine List.nodup_append.mpr ⟨List.nodup_range.map fun j k h => by
        simpa using congrArg Prod.fst h, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩
      · intro x hx y hy hxy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hxy <;> omega
    · intro hrev
      have hm := List.mem_map_of_mem (f := fun e : ℕ × ℕ × ℕ => (e.1, e.2.1)) he
      simp only [toCrane] at hm hrev
      rcases mem_edgePairs.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases mem_edgePairs.mp hrev with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · simp only [toCrane, half, hS, ite_true]
      omega

private theorem crane_of_partition {as : List ℕ} (h : Partition.PartitionFeasible as) :
    KStackerCraneFeasible (toCrane as) := by
  classical
  obtain ⟨s, hs, hsum⟩ := h
  rw [← map_getD_range as] at hs
  obtain ⟨d, hd, rfl⟩ := List.sublist_map_iff.mp hs
  have hdr : d.Sublist (List.range as.length) := hd
  have htot : ((List.range as.length).map fun j => as.getD j 0).sum = as.sum :=
    congrArg List.sum (map_getD_range as)
  let p : ℕ → Bool := fun j => decide (j ∈ d)
  have h1 : ((List.range as.length).map fun j => if p j = true then as.getD j 0 else 0).sum =
      (d.map fun j => as.getD j 0).sum := by
    simpa [p] using sum_ite_mem (fun j => as.getD j 0) hdr List.nodup_range
  have h2 : ((List.range as.length).map fun j => if p j = true then as.getD j 0 else 0).sum +
      ((List.range as.length).map fun j => if (!p j) = true then as.getD j 0 else 0).sum =
        as.sum := by
    rw [← List.sum_map_add, ← htot]
    exact congrArg List.sum (List.map_congr_left fun j _ => by cases p j <;> simp)
  have hhalf : as.sum / 2 ≤ half as.sum := by
    have hS : as.sum % 2 = 0 := by omega
    simp only [half, hS, ite_true]
    omega
  refine ⟨[(route as.length p).pmap Fin.mk (route_lt as p),
    (route as.length fun j => !p j).pmap Fin.mk (route_lt as _)], rfl, fun c hc => ?_,
    fun a ha => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨isCycleAt_route as p _, ?_⟩
      rw [route_sum]
      change _ ≤ half as.sum
      omega
    · refine ⟨isCycleAt_route as _ _, ?_⟩
      rw [route_sum]
      change _ ≤ half as.sum
      omega
  · have ha' : (a : ℕ) < as.length := by simpa [toCrane] using ha
    by_cases hp : p a = true
    · exact ⟨_, List.mem_cons_self, mem_route as p _ a ha' hp⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        mem_route as _ _ a ha' (by simpa using hp)⟩

private theorem partition_of_crane {as : List ℕ} (hS : as.sum % 2 = 0)
    (h : KStackerCraneFeasible (toCrane as)) : Partition.PartitionFeasible as := by
  classical
  obtain ⟨cs, hlen, hcyc, hcov⟩ := h
  obtain ⟨c₁, c₂, rfl⟩ := List.length_eq_two.mp hlen
  -- The length of the move at a position, `0` past the end.
  let len : ℕ → ℕ := fun x => ((moves (toCrane as).1)[x]?.map fun e => e.2.2).getD 0
  have hcost (c : List (Fin (moves (toCrane as).1).length)) :
      (c.map fun x => ((moves (toCrane as).1)[x]).2.2) = (c.map Fin.val).map len := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => by simp [len, Fin.getElem_fin]
  have harc {j : ℕ} (hj : j < as.length) : len j = as.getD j 0 := by
    have hj' : j < (moves (toCrane as).1).length := by rw [length_moves]; omega
    simp [len, List.getElem?_eq_getElem hj', moves_arc as hj, List.getElem?_eq_getElem hj]
  -- The distinct positions `d` of a cycle's moves weigh at most the cycle.
  have key (c : List (Fin (moves (toCrane as).1).length)) (d : List ℕ) (hd : d.Nodup)
      (hsub : ∀ j ∈ d, j ∈ c.map Fin.val) :
      (d.map len).sum ≤ (c.map fun x => ((moves (toCrane as).1)[x]).2.2).sum := by
    obtain ⟨l, hp, hl⟩ := hd.subperm hsub
    rw [hcost, ← (hp.map len).sum_eq]
    exact (hl.map len).sum_le_sum fun _ _ => Nat.zero_le _
  have hbound (c) (hc : c ∈ [c₁, c₂]) :
      (c.map fun x => ((moves (toCrane as).1)[x]).2.2).sum ≤ half as.sum :=
    (hcyc c hc).2
  let q : ℕ → Prop := fun j => j ∈ c₁.map Fin.val
  let d₁ := (List.range as.length).filter fun j => decide (q j)
  let d₂ := (List.range as.length).filter fun j => decide ¬q j
  have hd₁ : d₁.Nodup := List.nodup_range.filter _
  have hd₂ : d₂.Nodup := List.nodup_range.filter _
  have hlt₁ : ∀ j ∈ d₁, j < as.length := fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1
  have hlt₂ : ∀ j ∈ d₂, j < as.length := fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1
  have hsub₁ : ∀ j ∈ d₁, j ∈ c₁.map Fin.val := fun j hj => by
    simpa [q] using (List.mem_filter.mp hj).2
  have hsub₂ : ∀ j ∈ d₂, j ∈ c₂.map Fin.val := by
    intro j hj
    have hj1 : ¬q j := by simpa using (List.mem_filter.mp hj).2
    have hjm := hlt₂ j hj
    have hjA : j < (moves (toCrane as).1).length := by rw [length_moves]; omega
    obtain ⟨c, hc, hjc⟩ := hcov ⟨j, hjA⟩ (by simpa [toCrane] using hjm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd (List.mem_map_of_mem (f := Fin.val) hjc) hj1
    · exact List.mem_map_of_mem (f := Fin.val) hjc
  have hx₁ := (key c₁ d₁ hd₁ hsub₁).trans (hbound c₁ List.mem_cons_self)
  have hx₂ := (key c₂ d₂ hd₂ hsub₂).trans
    (hbound c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
  have he₁ : d₁.map len = d₁.map fun j => as.getD j 0 :=
    List.map_congr_left fun j hj => harc (hlt₁ j hj)
  have he₂ : d₂.map len = d₂.map fun j => as.getD j 0 :=
    List.map_congr_left fun j hj => harc (hlt₂ j hj)
  rw [he₁] at hx₁
  rw [he₂] at hx₂
  have hsplit := List.sum_map_filter_add_sum_map_filter_not q (fun j => as.getD j 0)
    (List.range as.length)
  rw [congrArg List.sum (map_getD_range as)] at hsplit
  change (d₁.map fun j => as.getD j 0).sum + (d₂.map fun j => as.getD j 0).sum = as.sum at hsplit
  refine ⟨d₁.map fun j => as.getD j 0, ?_, ?_⟩
  · have := (List.filter_sublist (l := List.range as.length) (p := fun j => decide (q j))).map
      fun j => as.getD j 0
    rwa [map_getD_range] at this
  · simp only [half, hS, ite_true] at hx₁ hx₂
    by_cases h0 : as.sum = 0
    · omega
    · have hmax : max 1 (as.sum / 2) = as.sum / 2 := max_eq_right (by omega)
      rw [hmax] at hx₁ hx₂
      omega

private theorem feasible_iff (as : List ℕ) :
    Partition.PartitionFeasible as ↔
      WellFormed (toCrane as) ∧ KStackerCraneFeasible (toCrane as) := by
  rw [wellFormed_toCrane_iff]
  refine ⟨fun h => ⟨?_, crane_of_partition h⟩, fun h => partition_of_crane h.1 h.2⟩
  obtain ⟨s, -, hs⟩ := h
  omega

/-! ### Polynomial time -/

-- One more than the sum of a list of naturals is at most two to the power of the length of the
-- list's encoding.
private theorem sum_succ_le (l : List ℕ) : l.sum + 1 ≤ 2 ^ (bitEncode l).length := by
  induction l with
  | nil => exact Nat.one_le_two_pow
  | cons a l ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, PolyRaw.encode_nat,
      BinaryNatEncoding.length_encodeNat, List.sum_cons, pow_add, pow_succ]
    have ha : a + 1 ≤ 2 ^ (2 * a.size) :=
      (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have e : (a + 1) * (l.sum + 1) = a * l.sum + a + l.sum + 1 := by ring
    calc a + l.sum + 1 ≤ (a + 1) * (l.sum + 1) := by omega
      _ ≤ 2 ^ (2 * a.size) * 2 ^ (bitEncode l).length := Nat.mul_le_mul ha ih
      _ ≤ 2 ^ (2 * a.size) * 2 * 2 ^ (bitEncode l).length :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ two_pos)

private theorem polySum : PolyRaw fun l : List ℕ => l.sum := by
  have foldl_add_eq (c : ℕ) (l : List ℕ) : l.foldl (fun c a => c + a) c = c + l.sum := by
    rw [List.sum_eq_foldl, ← List.foldl_assoc (op := fun x y : ℕ => x + y), Nat.add_zero]
  have h := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.1 + p.2)
    (PolyRaw.natAdd PolyRaw.fst PolyRaw.snd) Polynomial.X fun c l => by
      change (bitEncode (l.foldl (fun c a => c + a) c)).length ≤ _
      rw [foldl_add_eq]
      have hlt : c + l.sum < 2 ^ (c.size + (bitEncode l).length) := by
        have h1 := Nat.lt_size_self c
        have h2 := sum_succ_le l
        rw [pow_add]
        have e : (c + 1) * (l.sum + 1) = c * l.sum + c + l.sum + 1 := by ring
        calc c + l.sum < (c + 1) * (l.sum + 1) := by omega
          _ ≤ _ := Nat.mul_le_mul h1 h2
      have hs := Nat.size_le.mpr hlt
      simp only [PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat, PolyRaw.encode_pair,
        List.length_append, length_delimit, Polynomial.eval_X]
      omega
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.id) h).congr fun l => by
    change l.foldl (fun c a => c + a) 0 = l.sum
    rw [foldl_add_eq, zero_add]

private theorem polyHalf : PolyRaw half := by
  have hd : PolyRaw fun S : ℕ => S / 2 := PolyRaw.natDiv PolyRaw.id (PolyRaw.const 2)
  have heven : PolyRaw fun S : ℕ => decide (S = 2 * (S / 2)) :=
    PolyRaw.comp (PolyRaw.pair PolyRaw.id (PolyRaw.natMul (PolyRaw.const 2) hd)) PolyRaw.natEq
  have hmax : PolyRaw fun S : ℕ => if decide (S / 2 < 1) then 1 else S / 2 :=
    PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hd (PolyRaw.const 1)) PolyRaw.natLt)
      (PolyRaw.const 1) hd
  refine (PolyRaw.ite heven hmax (PolyRaw.const 0)).congr fun S => ?_
  simp only [half, decide_eq_true_eq, max_def]
  split_ifs <;> omega

private theorem polyToCrane : PolyRaw toCrane := by
  have hm : PolyRaw fun as : List ℕ => as.length := PolyRaw.length
  have hA := PolyRaw.listMap (h := fun as : List ℕ => as.zipIdx)
    (f := fun _ p => (p.2, p.2 + 1, p.1)) PolyRaw.zipIdx
    (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.snd) (PolyRaw.pair
      (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.succ)
      (PolyRaw.comp PolyRaw.snd PolyRaw.fst)))
  have hbyp := PolyRaw.listMap (h := fun as : List ℕ => List.range as.length)
    (f := fun _ j => (j, j + 1, 0)) PolyRaw.rangeLength
    (PolyRaw.pair PolyRaw.snd (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.succ)
      (PolyRaw.const 0)))
  have hm1 := PolyRaw.natAdd hm (PolyRaw.const 1)
  have hm2 := PolyRaw.natAdd hm (PolyRaw.const 2)
  have hback := PolyRaw.cons (PolyRaw.pair hm (PolyRaw.pair hm1 (PolyRaw.const 0)))
    (PolyRaw.cons (PolyRaw.pair hm1 (PolyRaw.pair hm2 (PolyRaw.const 0)))
      (PolyRaw.singleton (PolyRaw.pair hm2 (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.const 0)))))
  have hE : PolyRaw fun as : List ℕ => edges as.length :=
    (PolyRaw.append hbyp hback).congr fun as => rfl
  have hB := PolyRaw.comp polySum polyHalf
  exact (PolyRaw.pair (PolyRaw.pair (PolyRaw.natAdd hm (PolyRaw.const 3))
    (PolyRaw.pair hA (PolyRaw.pair hE hB))) (PolyRaw.pair (PolyRaw.const 0)
      (PolyRaw.const 2))).congr fun as => rfl

/-! ### The reduction -/

-- An instance with no persons, malformed.
private def junk : KStackerCraneInstance := ((0, [], [], 0), 0, 0)

private theorem partition_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed Partition.partitionDec kStackerCraneDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := List ℕ) x).elim junk toCrane),
    (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (polyDecodable_list polyDecodable_nat) polyToCrane junk).comp polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp [Partition.partitionDec, kStackerCraneDec, hx, junk, WellFormed]
  | some as =>
    simp only [Partition.partitionDec, kStackerCraneDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (feasible_iff as)

/-- **SAT reduces to K-STACKER CRANE PROBLEM.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Frederickson, Hecht and Kim (1978) (abstract), which lists
the minimax $k$-person stacker-crane problem among the NP-complete routing problems it treats; the
problem is MINIMUM K-STACKER CRANE PROBLEM of Crescenzi and Kann's compendium. -/
public theorem satDec_polyManyOneRed_kStackerCrane :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kStackerCraneDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partition_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.KStackerCrane
