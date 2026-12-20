/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VehicleSchedulingOnTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange

/-!
# VEHICLE SCHEDULING ON TREE is NP-complete

This module proves `vehicleSchedulingOnTree_npComplete`, showing both membership in `NP` and
polynomial-time many-one NP-hardness for `vehicleSchedulingOnTreeDec`. Both halves of the proof
are derived here.

* **Membership in NP (`Verification.membership`).** A certificate for an instance
  `(edges, tasks, K)` with `m = edges.length` and `n = m + 1` records `n`, the index sequence
  `[1, ..., m]`, a vertex order `ord` with its inverse `inv`, the start-time list `starts`, and
  `m + 2` path legs (from `0` to `π 0`, from `π k` to `π (k + 1)`, and from `π m` to `0`), each leg
  listing its interior stops `(stepIndex, vertex, cumulativeTime)`. The raw bitstring verifier
  `Verification.verify` checks decodability of both inputs first and is correct on all bit strings
  (canonical or noncanonical binary natural payloads and undecodable bit strings alike). Its inner
  predicates `checkStep`, `checkLeg` and `checkMidTime` are correct on decodable bitstring frames
  as produced by `MetaMathlibExt.BitstringEncoding.bitEncode` (and noncanonical decodable frames),
  and are built directly from `FrameLoop` scans and `FrameLoop.polyEncodeAdd`.
* **NP-hardness (`Reduction.hardness`).** A polynomial-time many-one reduction from binary
  `PARTITION` (`MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete`) maps a list
  `as` of length `n` with sum `B` to a depth-2 rooted tree on `2n + 1` vertices: the root `0` has
  release time `3B` and handling time `5B + 1`, and each entry `a_j` produces a child `u_j = 2j + 1`
  of `0` (symmetric travel time `2a_j`, release time `0`, handling time `2a_j`) with a child
  `v_j = 2j + 2` (travel time `0`, release time `8B + 1`, handling time `0`), under bound
  `K = 13B + 1`. Inside `Reduction.reducePart`, the helpers `edgePairBits` and `taskPairBits` emit
  each branch's two edge entries and two task entries; they are correct on unary index bit strings
  paired with the well-formed weight list (and release threshold) produced by
  `Partition.reduceToSubsetSum`. The full bitstring map `Reduction.reducePart` preserves the
  decision on all bit strings, sending undecodable bit strings to the empty string `[]` (rejected
  by `vehicleSchedulingOnTreeDec`).

## References

* [P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000),
  MINIMUM VEHICLE SCHEDULING ON TREE][crescenzi2000compendium] (not read; unverified). Credited
  for the problem statement and NP-completeness.
* [Y. Karuno, H. Nagamochi and T. Ibaraki, *Vehicle scheduling on a tree with release and handling
  times* (Proc. 4th ISAAC, LNCS 762, 1993, pp. 486-495)][karuno1993vehicle] (not read; unverified).
  Cited for NP-completeness of the problem.
* [H. Nagamochi, K. Mochizuki and T. Ibaraki, *Complexity of the single vehicle scheduling problem
  on graphs* (INFOR 35(4), 1997, pp. 256-276)][nagamochi1997complexity] (not read; unverified).
  Cited for strong NP-hardness on trees with symmetric travel times and zero handling times.
-/

namespace MetaMathlibExt.Complexity.NPComplete.VehicleSchedulingOnTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap

private abbrev Word := List Bool

/-! ### Part 1: NP-hardness by reduction from binary PARTITION -/

namespace Reduction

open MetaMathlibExt.Complexity.NPComplete.Partition

private def edgesOf (as : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range as.length).flatMap fun j =>
    [(0, 2 * as.getD j 0, 2 * as.getD j 0), (2 * j + 1, 0, 0)]

private def tasksOf (as : List ℕ) : List (ℕ × ℕ) :=
  let B := as.sum
  (3 * B, 5 * B + 1) ::
    (List.range as.length).flatMap fun j => [(0, 2 * as.getD j 0), (8 * B + 1, 0)]

private def inst (as : List ℕ) : VehicleSchedulingOnTreeInstance :=
  (edgesOf as, tasksOf as, 13 * as.sum + 1)

private theorem length_flatMap_pair {α : Type} (n : ℕ) (f g : ℕ → α) :
    ((List.range n).flatMap fun k => [f k, g k]).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

private theorem getElem?_flatMap_pair {α : Type} (n : ℕ) (f g : ℕ → α) (j : ℕ) (hj : j < n) :
    ((List.range n).flatMap fun k => [f k, g k])[2 * j]? = some (f j) ∧
    ((List.range n).flatMap fun k => [f k, g k])[2 * j + 1]? = some (g j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range n).flatMap fun k => [f k, g k]).length = 2 * n :=
      length_flatMap_pair n f g
    by_cases h : j < n
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact ih h
    · obtain rfl : j = n := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

private theorem length_edgesOf (as : List ℕ) : (edgesOf as).length = 2 * as.length :=
  length_flatMap_pair as.length _ _

private theorem length_tasksOf (as : List ℕ) : (tasksOf as).length = 2 * as.length + 1 := by
  simp [tasksOf]; omega

private theorem edgesOf_even (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    (edgesOf as).getD (2 * j) (0, 0, 0) = (0, 2 * as.getD j 0, 2 * as.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, edgesOf, (getElem?_flatMap_pair _ _ _ j hj).1]
  rfl

private theorem edgesOf_odd (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    (edgesOf as).getD (2 * j + 1) (0, 0, 0) = (2 * j + 1, 0, 0) := by
  rw [List.getD_eq_getElem?_getD, edgesOf, (getElem?_flatMap_pair _ _ _ j hj).2]
  rfl

private theorem inst_wellFormed (as : List ℕ) : WellFormed (inst as) := by
  refine ⟨fun k hk => ?_, ?_, by simp [inst]⟩
  · change k < (edgesOf as).length at hk
    rw [length_edgesOf] at hk
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · change ((edgesOf as).getD (2 * j) (0, 0, 0)).1 ≤ 2 * j
      rw [edgesOf_even as (by omega)]
      omega
    · change ((edgesOf as).getD (2 * j + 1) (0, 0, 0)).1 ≤ 2 * j + 1
      rw [edgesOf_odd as (by omega)]
  · change (tasksOf as).length = (edgesOf as).length + 1
    rw [length_tasksOf, length_edgesOf]

private theorem release_zero (as : List ℕ) : release (inst as) 0 = 3 * as.sum := rfl

private theorem handling_zero (as : List ℕ) : handling (inst as) 0 = 5 * as.sum + 1 := rfl

private theorem release_u (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    release (inst as) (2 * j + 1) = 0 := by
  simp only [release, inst, tasksOf, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [(getElem?_flatMap_pair _ _ _ j hj).1]
  rfl

private theorem handling_u (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    handling (inst as) (2 * j + 1) = 2 * as.getD j 0 := by
  simp only [handling, inst, tasksOf, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [(getElem?_flatMap_pair _ _ _ j hj).1]
  rfl

private theorem release_v (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    release (inst as) (2 * j + 2) = 8 * as.sum + 1 := by
  simp only [release, inst, tasksOf, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [(getElem?_flatMap_pair _ _ _ j hj).2]
  rfl

private theorem handling_v (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    handling (inst as) (2 * j + 2) = 0 := by
  simp only [handling, inst, tasksOf, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [(getElem?_flatMap_pair _ _ _ j hj).2]
  rfl

private theorem travel_zero_u (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    travel (inst as) 0 (2 * j + 1) = 2 * as.getD j 0 := by
  unfold travel inst
  dsimp only
  rw [Nat.add_sub_cancel, edgesOf_even as hj]
  simp

private theorem travel_u_zero (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    travel (inst as) (2 * j + 1) 0 = 2 * as.getD j 0 := by
  unfold travel inst
  dsimp only
  rw [Nat.add_sub_cancel, edgesOf_even as hj]
  simp

private theorem travel_u_v (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    travel (inst as) (2 * j + 1) (2 * j + 2) = 0 := by
  unfold travel inst
  dsimp only
  rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, edgesOf_odd as hj]
  simp

private theorem travel_v_u (as : List ℕ) {j : ℕ} (hj : j < as.length) :
    travel (inst as) (2 * j + 2) (2 * j + 1) = 0 := by
  unfold travel inst
  dsimp only
  rw [show 2 * j + 1 - 1 = 2 * j by omega, show 2 * j + 2 - 1 = 2 * j + 1 by omega,
    edgesOf_even as hj, edgesOf_odd as hj]
  simp

/-! #### Branch metric and walk lower bound -/

private def branch (v : ℕ) : Option ℕ :=
  if v = 0 then none else some ((v - 1) / 2)

private def arm (as : List ℕ) (v : ℕ) : ℕ :=
  if v = 0 then 0 else 2 * as.getD ((v - 1) / 2) 0

private def exitCost (as : List ℕ) (a b : ℕ) : ℕ :=
  if branch a = branch b then 0 else arm as a

private def enterCost (as : List ℕ) (a b : ℕ) : ℕ :=
  if branch a = branch b then 0 else arm as b

private def crossCost (as : List ℕ) (a b : ℕ) : ℕ :=
  exitCost as a b + enterCost as a b

private theorem branch_zero : branch 0 = none := rfl

private theorem branch_u (j : ℕ) : branch (2 * j + 1) = some j := by
  simp [branch]

private theorem branch_v (j : ℕ) : branch (2 * j + 2) = some j := by
  simp only [branch, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
  congr 1
  omega

private theorem arm_zero (as : List ℕ) : arm as 0 = 0 := rfl

private theorem arm_u (as : List ℕ) (j : ℕ) : arm as (2 * j + 1) = 2 * as.getD j 0 := by
  simp [arm]

private theorem arm_v (as : List ℕ) (j : ℕ) : arm as (2 * j + 2) = 2 * as.getD j 0 := by
  simp only [arm, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
  congr 2
  omega

private theorem arm_eq_of_branch_eq (as : List ℕ) {a b : ℕ} (h : branch a = branch b) :
    arm as a = arm as b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [arm, ha, hb]
  · simp [branch, ha, hb] at h
  · simp [branch, ha, hb] at h
  · simp only [branch, ha, hb, ↓reduceIte, Option.some.injEq] at h
    simp only [arm, ha, hb, ↓reduceIte, h]

private theorem crossCost_self (as : List ℕ) (a : ℕ) : crossCost as a a = 0 := by
  simp [crossCost, exitCost, enterCost]

private theorem crossCost_triangle (as : List ℕ) (a b c : ℕ) :
    crossCost as a c ≤ crossCost as a b + crossCost as b c := by
  unfold crossCost exitCost enterCost
  by_cases hac : branch a = branch c
  · simp [hac]
  · by_cases hab : branch a = branch b
    · have hbc : branch b ≠ branch c := fun h => hac (hab.trans h)
      rw [ite_eq_right hac, ite_eq_right hac, ite_eq_left hab, ite_eq_left hab,
        ite_eq_right hbc, ite_eq_right hbc, arm_eq_of_branch_eq as hab]
      omega
    · by_cases hbc : branch b = branch c
      · rw [ite_eq_right hac, ite_eq_right hac, ite_eq_right hab, ite_eq_right hab,
          ite_eq_left hbc, ite_eq_left hbc, arm_eq_of_branch_eq as hbc]
        omega
      · rw [ite_eq_right hac, ite_eq_right hac, ite_eq_right hab, ite_eq_right hab,
          ite_eq_right hbc, ite_eq_right hbc]
        omega

private theorem mem_edgePairs_iff (as : List ℕ) (a b : ℕ) :
    (a, b) ∈ ((inst as).1.mapIdx fun k e => (e.1, k + 1)) ↔
      (∃ j < as.length, a = 0 ∧ b = 2 * j + 1) ∨
      (∃ j < as.length, a = 2 * j + 1 ∧ b = 2 * j + 2) := by
  rw [List.mem_iff_getElem]
  simp only [List.length_mapIdx, List.getElem_mapIdx]
  constructor
  · rintro ⟨k, hk, he⟩
    have hkl : k < 2 * as.length := by simpa [inst, length_edgesOf] using hk
    have hget : (inst as).1[k] = (edgesOf as).getD k (0, 0, 0) :=
      (List.getD_eq_getElem (edgesOf as) (0, 0, 0) hk).symm
    rw [hget] at he
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      rw [edgesOf_even as (by omega)] at he
      exact ⟨j, by omega, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
    · right
      rw [edgesOf_odd as (by omega)] at he
      exact ⟨j, by omega, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩)
    · have hlt : 2 * j < (inst as).1.length := by simp [inst, length_edgesOf]; omega
      refine ⟨2 * j, hlt, ?_⟩
      change ((edgesOf as)[2 * j]'hlt |>.1, 2 * j + 1) = (0, 2 * j + 1)
      rw [← List.getD_eq_getElem (edgesOf as) (0, 0, 0) hlt, edgesOf_even as hj]
    · have hlt : 2 * j + 1 < (inst as).1.length := by simp [inst, length_edgesOf]; omega
      refine ⟨2 * j + 1, hlt, ?_⟩
      change ((edgesOf as)[2 * j + 1]'hlt |>.1, 2 * j + 1 + 1) = (2 * j + 1, 2 * j + 2)
      rw [← List.getD_eq_getElem (edgesOf as) (0, 0, 0) hlt, edgesOf_odd as hj]

private theorem adj_crossCost (as : List ℕ) {u v : Fin ((inst as).1.length + 1)}
    (h : (Graph (inst as)).Adj u v) :
    crossCost as u v ≤ travel (inst as) u v := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with hpair | hpair
  · rw [mem_edgePairs_iff] at hpair
    rcases hpair with ⟨j, hj, hu, hv⟩ | ⟨j, hj, hu, hv⟩
    · rw [hu, hv, travel_zero_u as hj]
      simp [crossCost, exitCost, enterCost, branch_zero, branch_u, arm_zero, arm_u]
    · rw [hu, hv, travel_u_v as hj]
      simp [crossCost, exitCost, enterCost, branch_u, branch_v]
  · rw [mem_edgePairs_iff] at hpair
    rcases hpair with ⟨j, hj, hv, hu⟩ | ⟨j, hj, hv, hu⟩
    · rw [hu, hv, travel_u_zero as hj]
      simp [crossCost, exitCost, enterCost, branch_zero, branch_u, arm_zero, arm_u]
    · rw [hu, hv, travel_v_u as hj]
      simp [crossCost, exitCost, enterCost, branch_u, branch_v]

private theorem pathTime_nil (i : VehicleSchedulingOnTreeInstance)
    {u : Fin (i.1.length + 1)} : pathTime i (SimpleGraph.Walk.nil (u := u)) = 0 := rfl

private theorem pathTime_cons (i : VehicleSchedulingOnTreeInstance)
    {u v w : Fin (i.1.length + 1)} (h : (Graph i).Adj u v) (p : (Graph i).Walk v w) :
    pathTime i (SimpleGraph.Walk.cons h p) = travel i u v + pathTime i p := rfl

private theorem crossCost_le_pathTime (as : List ℕ) {u v : Fin ((inst as).1.length + 1)}
    (p : (Graph (inst as)).Walk u v) : crossCost as u v ≤ pathTime (inst as) p := by
  induction p with
  | nil => simp [crossCost_self, pathTime_nil]
  | @cons a b c hab p ih =>
    have hstep := adj_crossCost as hab
    have htri := crossCost_triangle as a b c
    rw [pathTime_cons]
    omega

/-! #### Explicit tree paths attaining `crossCost` -/

private def uVert (as : List ℕ) (j : Fin as.length) : Fin ((inst as).1.length + 1) :=
  ⟨2 * j.val + 1, by simp [inst, length_edgesOf]⟩

private def vVert (as : List ℕ) (j : Fin as.length) : Fin ((inst as).1.length + 1) :=
  ⟨2 * j.val + 2, by simp [inst, length_edgesOf]; omega⟩

private theorem val_uVert (as : List ℕ) (j : Fin as.length) :
    (uVert as j).val = 2 * j.val + 1 := rfl

private theorem val_vVert (as : List ℕ) (j : Fin as.length) :
    (vVert as j).val = 2 * j.val + 2 := rfl

private theorem adj_zero_u (as : List ℕ) (j : Fin as.length) :
    (Graph (inst as)).Adj 0 (uVert as j) := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨by intro h; have := congrArg Fin.val h; simp [uVert] at this, .inl ?_⟩
  rw [mem_edgePairs_iff]
  exact .inl ⟨j.val, j.isLt, rfl, rfl⟩

private theorem adj_u_v (as : List ℕ) (j : Fin as.length) :
    (Graph (inst as)).Adj (uVert as j) (vVert as j) := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨by intro h; have := congrArg Fin.val h; simp [uVert, vVert] at this, .inl ?_⟩
  rw [mem_edgePairs_iff]
  exact .inr ⟨j.val, j.isLt, rfl, rfl⟩

private theorem vertex_cases (as : List ℕ) (x : Fin ((inst as).1.length + 1)) :
    x = 0 ∨ (∃ j : Fin as.length, x = uVert as j) ∨ (∃ j : Fin as.length, x = vVert as j) := by
  have hx : x.val < 2 * as.length + 1 := by simpa [inst, length_edgesOf] using x.isLt
  rcases Nat.eq_zero_or_pos x.val with h0 | hpos
  · exact .inl (Fin.ext h0)
  · rcases Nat.even_or_odd' (x.val - 1) with ⟨j, he | ho⟩
    · refine .inr (.inl ⟨⟨j, by omega⟩, Fin.ext ?_⟩)
      simp [uVert]; omega
    · refine .inr (.inr ⟨⟨j, by omega⟩, Fin.ext ?_⟩)
      simp [vVert]; omega

private theorem path_to_zero (as : List ℕ) (x : Fin ((inst as).1.length + 1)) :
    ∃ p : (Graph (inst as)).Walk x 0,
      p.IsPath ∧ pathTime (inst as) p = arm as x ∧
      ∀ z ∈ p.support, z = 0 ∨ branch z = branch x := by
  rcases vertex_cases as x with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨.nil, .nil, by simp [pathTime_nil, arm_zero], fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact .inl hz
  · refine ⟨.cons (adj_zero_u as j).symm .nil, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      change [uVert as j, 0].Nodup
      simp [Fin.ext_iff, uVert]
    · rw [pathTime_cons, pathTime_nil, add_zero]
      exact (travel_u_zero as j.isLt).trans (arm_u as j.val).symm
    · intro z hz
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact .inr rfl
      · exact .inl rfl
  · refine ⟨.cons (adj_u_v as j).symm (.cons (adj_zero_u as j).symm .nil), ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      change [vVert as j, uVert as j, 0].Nodup
      simp [Fin.ext_iff, uVert, vVert]
    · rw [pathTime_cons, pathTime_cons, pathTime_nil, add_zero]
      change travel (inst as) (2 * j.val + 2) (2 * j.val + 1) +
        travel (inst as) (2 * j.val + 1) 0 = arm as (2 * j.val + 2)
      rw [travel_v_u as j.isLt, travel_u_zero as j.isLt, zero_add, arm_v]
    · intro z hz
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact .inr rfl
      · exact .inr (by simp [uVert, vVert, branch_u, branch_v])
      · exact .inl rfl

private theorem path_from_zero (as : List ℕ) (y : Fin ((inst as).1.length + 1)) :
    ∃ p : (Graph (inst as)).Walk 0 y,
      p.IsPath ∧ pathTime (inst as) p = arm as y ∧
      ∀ z ∈ p.support, z = 0 ∨ branch z = branch y := by
  rcases vertex_cases as y with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine ⟨.nil, .nil, by simp [pathTime_nil, arm_zero], fun z hz => ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact .inl hz
  · refine ⟨.cons (adj_zero_u as j) .nil, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      change [0, uVert as j].Nodup
      simp [Fin.ext_iff, uVert]
    · rw [pathTime_cons, pathTime_nil, add_zero]
      exact (travel_zero_u as j.isLt).trans (arm_u as j.val).symm
    · intro z hz
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  · refine ⟨.cons (adj_zero_u as j) (.cons (adj_u_v as j) .nil), ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      change [0, uVert as j, vVert as j].Nodup
      simp [Fin.ext_iff, uVert, vVert]
    · rw [pathTime_cons, pathTime_cons, pathTime_nil, add_zero]
      change travel (inst as) 0 (2 * j.val + 1) +
        travel (inst as) (2 * j.val + 1) (2 * j.val + 2) = arm as (2 * j.val + 2)
      rw [travel_zero_u as j.isLt, travel_u_v as j.isLt, add_zero, arm_v]
    · intro z hz
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (by simp [uVert, vVert, branch_u, branch_v])
      · exact .inr rfl

private theorem pathTime_append (i : VehicleSchedulingOnTreeInstance)
    {u v w : Fin (i.1.length + 1)} (p : (Graph i).Walk u v) (q : (Graph i).Walk v w) :
    pathTime i (p.append q) = pathTime i p + pathTime i q := by
  simp [pathTime, SimpleGraph.Walk.darts_append]

private theorem exists_path_crossCost (as : List ℕ) (x y : Fin ((inst as).1.length + 1)) :
    ∃ p : (Graph (inst as)).Walk x y, p.IsPath ∧ pathTime (inst as) p = crossCost as x y := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨.nil, .nil, by simp [pathTime_nil, crossCost_self]⟩
  by_cases hbr : branch x = branch y
  · rcases vertex_cases as x with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases vertex_cases as y with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hxy rfl).elim
    · simp [uVert, branch_zero, branch_u] at hbr
    · simp [vVert, branch_zero, branch_v] at hbr
    · simp [uVert, branch_zero, branch_u] at hbr
    · have hjk : j = k := Fin.ext (Option.some.inj (by simpa [uVert, branch_u] using hbr))
      exact (hxy (congrArg _ hjk)).elim
    · have hjk : j = k := Fin.ext (Option.some.inj (by simpa [uVert, vVert, branch_u, branch_v]
        using hbr))
      subst hjk
      refine ⟨.cons (adj_u_v as j) .nil, ?_, ?_⟩
      · simp [SimpleGraph.Walk.isPath_def, hxy]
      · rw [pathTime_cons, pathTime_nil, add_zero]
        change travel (inst as) (2 * j.val + 1) (2 * j.val + 2) =
          crossCost as (2 * j.val + 1) (2 * j.val + 2)
        rw [travel_u_v as j.isLt]
        simp [crossCost, exitCost, enterCost, branch_u, branch_v]
    · simp [vVert, branch_zero, branch_v] at hbr
    · have hjk : j = k := Fin.ext (Option.some.inj (by simpa [uVert, vVert, branch_u, branch_v]
        using hbr))
      subst hjk
      refine ⟨.cons (adj_u_v as j).symm .nil, ?_, ?_⟩
      · simp [SimpleGraph.Walk.isPath_def, hxy]
      · rw [pathTime_cons, pathTime_nil, add_zero]
        change travel (inst as) (2 * j.val + 2) (2 * j.val + 1) =
          crossCost as (2 * j.val + 2) (2 * j.val + 1)
        rw [travel_v_u as j.isLt]
        simp [crossCost, exitCost, enterCost, branch_u, branch_v]
    · have hjk : j = k := Fin.ext (Option.some.inj (by simpa [vVert, branch_v] using hbr))
      exact (hxy (congrArg _ hjk)).elim
  · obtain ⟨p, hp, hpt, hps⟩ := path_to_zero as x
    obtain ⟨q, hq, hqt, hqs⟩ := path_from_zero as y
    refine ⟨p.append q, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hp.support_nodup, hq.support_nodup.tail, fun a ha b hb hab => ?_⟩
      subst hab
      have ha' := hps a ha
      have hb' := hqs a (List.mem_of_mem_tail hb)
      have hne0 : a ≠ 0 := by
        intro h0
        subst h0
        have hnd := hq.support_nodup
        cases q with
        | nil => simp at hb
        | cons _ _ => exact (List.nodup_cons.mp hnd).1 hb
      rcases ha' with h0 | ha'
      · exact hne0 h0
      · rcases hb' with h0 | hb'
        · exact hne0 h0
        · exact hbr (ha'.symm.trans hb')
    · rw [pathTime_append, hpt, hqt, crossCost, exitCost, enterCost,
        ite_eq_right hbr, ite_eq_right hbr]

/-! #### Soundness: feasible tree schedule yields a partition -/

private theorem sum_double_getD (as : List ℕ) :
    ∑ j : Fin as.length, 2 * as.getD j.val 0 = 2 * as.sum := by
  have htot : ∑ j : Fin as.length, as.getD j.val 0 = as.sum := by
    rw [← Fin.sum_univ_getElem]
    exact Finset.sum_congr rfl fun j _ => List.getD_eq_getElem _ _ j.isLt
  rw [← Finset.mul_sum, htot]

private theorem after_crossCost_lower (as : List ℕ) (m q : ℕ) (hqm : q ≤ m)
    (vert : ℕ → Fin ((inst as).1.length + 1)) (hq : vert q = 0) (hend : vert (m + 1) = 0)
    (hreach : ∀ j : Fin as.length, ∃ k ∈ Finset.Ico (q + 1) (m + 1),
      branch (vert k) = some j.val) :
    4 * as.sum ≤ ∑ k ∈ Finset.Ico q (m + 1), crossCost as (vert k) (vert (k + 1)) := by
  classical
  let grp (j : Fin as.length) : Finset ℕ :=
    (Finset.Ico (q + 1) (m + 1)).filter fun k => branch (vert k) = some j.val
  have hne (j : Fin as.length) : (grp j).Nonempty := by
    obtain ⟨k, hk, hbr⟩ := hreach j
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hbr⟩⟩
  have henter : 2 * as.sum ≤
      ∑ k ∈ Finset.Ico q (m + 1), enterCost as (vert k) (vert (k + 1)) := by
    let f (j : Fin as.length) : ℕ := (grp j).min' (hne j) - 1
    have hmem (j : Fin as.length) : (grp j).min' (hne j) ∈ grp j := Finset.min'_mem _ _
    have hge (j : Fin as.length) : q + 1 ≤ (grp j).min' (hne j) :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem j)).1).1
    have hlt (j : Fin as.length) : (grp j).min' (hne j) < m + 1 :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem j)).1).2
    have hbr (j : Fin as.length) : branch (vert (f j + 1)) = some j.val := by
      have : f j + 1 = (grp j).min' (hne j) := Nat.sub_add_cancel (by have := hge j; omega)
      rw [this]; exact (Finset.mem_filter.mp (hmem j)).2
    have hsub : Finset.univ.image f ⊆ Finset.Ico q (m + 1) := by
      intro k hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
      have := hge j; have := hlt j
      exact Finset.mem_Ico.mpr ⟨by change q ≤ (grp j).min' (hne j) - 1; omega,
        by change (grp j).min' (hne j) - 1 < m + 1; omega⟩
    have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin as.length)) := by
      intro j₁ _ j₂ _ he
      have h1 := hbr j₁; have h2 := hbr j₂
      rw [he] at h1
      exact Fin.ext (Option.some.inj (h1.symm.trans h2))
    have hval (j : Fin as.length) :
        enterCost as (vert (f j)) (vert (f j + 1)) = 2 * as.getD j.val 0 := by
      have hdiff : branch (vert (f j)) ≠ branch (vert (f j + 1)) := by
        rw [hbr j]
        by_cases h0 : f j = q
        · rw [h0, hq]; simp [branch_zero]
        · intro he
          have h0' : (grp j).min' (hne j) - 1 ≠ q := h0
          have hfge : q + 1 ≤ f j := by
            have := hge j; change q + 1 ≤ (grp j).min' (hne j) - 1; omega
          have hflt : f j < m + 1 := by
            have := hlt j; change (grp j).min' (hne j) - 1 < m + 1; omega
          have hfmem : f j ∈ grp j := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hfge, hflt⟩, he⟩
          have hmin := Finset.min'_le (grp j) (f j) hfmem
          have := hge j
          change (grp j).min' (hne j) ≤ (grp j).min' (hne j) - 1 at hmin
          omega
      rw [enterCost, ite_eq_right hdiff]
      have hbeq : branch (vert (f j + 1)) = branch (2 * j.val + 1) := by rw [hbr j, branch_u]
      rw [arm_eq_of_branch_eq as hbeq, arm_u]
    calc 2 * as.sum
        = ∑ j : Fin as.length, 2 * as.getD j.val 0 := (sum_double_getD as).symm
      _ = ∑ j : Fin as.length, enterCost as (vert (f j)) (vert (f j + 1)) :=
          Finset.sum_congr rfl fun j _ => (hval j).symm
      _ = ∑ k ∈ Finset.univ.image f, enterCost as (vert k) (vert (k + 1)) :=
          (Finset.sum_image (f := fun k => enterCost as (vert k) (vert (k + 1))) hinj).symm
      _ ≤ ∑ k ∈ Finset.Ico q (m + 1), enterCost as (vert k) (vert (k + 1)) :=
          Finset.sum_le_sum_of_subset hsub
  have hexit : 2 * as.sum ≤
      ∑ k ∈ Finset.Ico q (m + 1), exitCost as (vert k) (vert (k + 1)) := by
    let g (j : Fin as.length) : ℕ := (grp j).max' (hne j)
    have hmem (j : Fin as.length) : g j ∈ grp j := Finset.max'_mem _ _
    have hge (j : Fin as.length) : q + 1 ≤ g j :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem j)).1).1
    have hlt (j : Fin as.length) : g j < m + 1 :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem j)).1).2
    have hbr (j : Fin as.length) : branch (vert (g j)) = some j.val :=
      (Finset.mem_filter.mp (hmem j)).2
    have hsub : Finset.univ.image g ⊆ Finset.Ico q (m + 1) := by
      intro k hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
      have := hge j; have := hlt j
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn g ↑(Finset.univ : Finset (Fin as.length)) := by
      intro j₁ _ j₂ _ he
      have h1 := hbr j₁; have h2 := hbr j₂
      rw [he] at h1
      exact Fin.ext (Option.some.inj (h1.symm.trans h2))
    have hval (j : Fin as.length) :
        exitCost as (vert (g j)) (vert (g j + 1)) = 2 * as.getD j.val 0 := by
      have hdiff : branch (vert (g j)) ≠ branch (vert (g j + 1)) := by
        rw [hbr j]
        by_cases hlast : g j = m
        · rw [hlast, hend]; simp [branch_zero]
        · intro he
          have hgmem : g j + 1 ∈ grp j := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by have := hge j; omega, by have := hlt j; omega⟩, he.symm⟩
          have hmax := Finset.le_max' (grp j) (g j + 1) hgmem
          change g j + 1 ≤ g j at hmax
          omega
      rw [exitCost, ite_eq_right hdiff]
      have hbeq : branch (vert (g j)) = branch (2 * j.val + 1) := by rw [hbr j, branch_u]
      rw [arm_eq_of_branch_eq as hbeq, arm_u]
    calc 2 * as.sum
        = ∑ j : Fin as.length, 2 * as.getD j.val 0 := (sum_double_getD as).symm
      _ = ∑ j : Fin as.length, exitCost as (vert (g j)) (vert (g j + 1)) :=
          Finset.sum_congr rfl fun j _ => (hval j).symm
      _ = ∑ k ∈ Finset.univ.image g, exitCost as (vert k) (vert (k + 1)) :=
          (Finset.sum_image (f := fun k => exitCost as (vert k) (vert (k + 1))) hinj).symm
      _ ≤ ∑ k ∈ Finset.Ico q (m + 1), exitCost as (vert k) (vert (k + 1)) :=
          Finset.sum_le_sum_of_subset hsub
  have hsum : ∑ k ∈ Finset.Ico q (m + 1), crossCost as (vert k) (vert (k + 1)) =
      (∑ k ∈ Finset.Ico q (m + 1), exitCost as (vert k) (vert (k + 1))) +
      (∑ k ∈ Finset.Ico q (m + 1), enterCost as (vert k) (vert (k + 1))) :=
    Finset.sum_add_distrib
  omega

private theorem sound (as : List ℕ) (hf : VehicleSchedulingOnTreeFeasible (inst as)) :
    PartitionFeasible as := by
  classical
  obtain ⟨π, S, hrel, ⟨p0, -, hp0⟩, hstep, ⟨pL, -, hpL⟩⟩ := hf
  let m := (inst as).1.length
  let vert (k : ℕ) : Fin (m + 1) := if hk : k < m + 1 then π ⟨k, hk⟩ else 0
  have hvert_lt {k : ℕ} (hk : k < m + 1) : vert k = π ⟨k, hk⟩ := dite_eq_left hk
  have hvert_end : vert (m + 1) = 0 := dite_eq_right (by omega)
  have hc0 : crossCost as 0 (vert 0) ≤ S (vert 0) := by
    rw [hvert_lt (by omega)]
    exact (crossCost_le_pathTime as p0).trans hp0
  have hcstep {k : ℕ} (hk : k < m) :
      S (vert k) + handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1)) ≤
        S (vert (k + 1)) := by
    have hk0 : k < m + 1 := by omega
    have hk1 : k + 1 < m + 1 := by omega
    obtain ⟨p, -, hp⟩ := hstep ⟨k, hk0⟩ hk1
    rw [hvert_lt hk0, hvert_lt hk1]
    exact (Nat.add_le_add_left (crossCost_le_pathTime as p) _).trans hp
  have hcLast : S (vert m) + handling (inst as) (vert m) + crossCost as (vert m) (vert (m + 1)) ≤
      13 * as.sum + 1 := by
    rw [hvert_lt (by omega), hvert_end]
    have hfl : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hfl]
    exact (Nat.add_le_add_left (crossCost_le_pathTime as pL) _).trans hpL
  have htele (a b : ℕ) (hab : a ≤ b) (hb : b ≤ m) :
      S (vert a) + ∑ k ∈ Finset.Ico a b,
        (handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1))) ≤ S (vert b) := by
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      simp
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; simp
      · have ih' := ih (by omega) (by omega)
        rw [Finset.sum_Ico_succ_top (by omega)]
        have hs := hcstep (k := b) (by omega)
        omega
  have hmono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) : S (vert a) ≤ S (vert b) := by
    have := htele a b hab hb
    omega
  let q : ℕ := (π.symm 0).val
  have hqm : q ≤ m := Nat.lt_succ_iff.mp (π.symm 0).isLt
  have hvert_q : vert q = 0 := by
    rw [hvert_lt (by omega)]
    exact π.apply_symm_apply 0
  have hbefore : crossCost as 0 (vert 0) + ∑ k ∈ Finset.range q,
      (handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1))) ≤ S 0 := by
    have ht := htele 0 q (Nat.zero_le q) hqm
    rw [Nat.Ico_zero_eq_range, hvert_q] at ht
    omega
  have hafter : S 0 + handling (inst as) 0 +
      (∑ k ∈ Finset.Ico q (m + 1), crossCost as (vert k) (vert (k + 1))) +
      (∑ k ∈ Finset.Ico (q + 1) (m + 1), handling (inst as) (vert k)) ≤ 13 * as.sum + 1 := by
    have ht := htele q m hqm le_rfl
    rw [hvert_q] at ht
    have hsplit : ∑ k ∈ Finset.Ico q (m + 1),
        (handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1))) =
        (∑ k ∈ Finset.Ico q m,
          (handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1)))) +
        (handling (inst as) (vert m) + crossCost as (vert m) (vert (m + 1))) :=
      Finset.sum_Ico_succ_top (f := fun k =>
        handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1))) hqm
    have hsum_add : ∑ k ∈ Finset.Ico q (m + 1),
        (handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1))) =
        (∑ k ∈ Finset.Ico q (m + 1), handling (inst as) (vert k)) +
        (∑ k ∈ Finset.Ico q (m + 1), crossCost as (vert k) (vert (k + 1))) :=
      Finset.sum_add_distrib
    have hcons : ∑ k ∈ Finset.Ico q (m + 1), handling (inst as) (vert k) =
        handling (inst as) 0 + ∑ k ∈ Finset.Ico (q + 1) (m + 1), handling (inst as) (vert k) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), hvert_q]
      rfl
    omega
  have hv_after (j : Fin as.length) : q < (π.symm (vVert as j)).val := by
    by_contra hle
    push Not at hle
    have h1 := hrel (vVert as j)
    rw [show release (inst as) (vVert as j) = 8 * as.sum + 1 from release_v as j.isLt] at h1
    have h2 : S (vVert as j) ≤ S 0 := by
      have hm' := hmono hle hqm
      rw [hvert_lt (by omega), π.apply_symm_apply, hvert_q] at hm'
      exact hm'
    have h3 : handling (inst as) 0 = 5 * as.sum + 1 := handling_zero as
    omega
  let E : Finset (Fin as.length) := Finset.univ.filter fun j => (π.symm (uVert as j)).val < q
  let L : Finset (Fin as.length) := Finset.univ.filter fun j => ¬ (π.symm (uVert as j)).val < q
  let w (j : Fin as.length) : ℕ := 2 * as.getD j.val 0
  have hEL : ∑ j ∈ E, w j + ∑ j ∈ L, w j = 2 * as.sum := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_double_getD as
  have hpre_u {k : ℕ} (hk : k < q) : ∃ j ∈ E, vert k = uVert as j := by
    have hkm : k < m + 1 := by omega
    rcases vertex_cases as (vert k) with h0 | ⟨j, hj⟩ | ⟨j, hj⟩
    · have hkq : (⟨k, hkm⟩ : Fin (m + 1)) = π.symm 0 := by
        apply π.injective
        rw [π.apply_symm_apply, ← hvert_lt hkm, h0]
      have hv := congrArg Fin.val hkq
      change k = q at hv
      omega
    · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
      have hpos : π.symm (uVert as j) = ⟨k, hkm⟩ := by
        rw [← hj, hvert_lt hkm, π.symm_apply_apply]
      rw [hpos]; exact hk
    · have hpos : π.symm (vVert as j) = ⟨k, hkm⟩ := by
        rw [← hj, hvert_lt hkm, π.symm_apply_apply]
      have hva := hv_after j
      rw [hpos] at hva
      change q < k at hva
      omega
  have hpre_ne {k : ℕ} (hk : k < q) : branch (vert k) ≠ branch (vert (k + 1)) := by
    obtain ⟨j, -, hj⟩ := hpre_u hk
    rw [hj, uVert, branch_u]
    by_cases hkq : k + 1 = q
    · rw [hkq, hvert_q]; simp [branch_zero]
    · obtain ⟨j', -, hj'⟩ := hpre_u (k := k + 1) (by omega)
      rw [hj', uVert, branch_u]
      intro he
      have hjj' : j = j' := Fin.ext (Option.some.inj he)
      have hv_eq : vert k = vert (k + 1) := by rw [hj, hj', hjj']
      rw [hvert_lt (by omega), hvert_lt (by omega)] at hv_eq
      have heq := congrArg Fin.val (π.injective hv_eq)
      change k = k + 1 at heq
      omega
  have hpre_S0 : 3 * ∑ j ∈ E, w j ≤ S 0 := by
    let posU (j : Fin as.length) : ℕ := (π.symm (uVert as j)).val
    have hposU_img : E.image posU = Finset.range q := by
      ext k
      simp only [Finset.mem_image, Finset.mem_range, E, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hk
        obtain ⟨j, hjE, hj⟩ := hpre_u hk
        refine ⟨j, (Finset.mem_filter.mp hjE).2, ?_⟩
        have hkm : k < m + 1 := by omega
        have : π.symm (uVert as j) = ⟨k, hkm⟩ := by
          rw [← hj, hvert_lt hkm, π.symm_apply_apply]
        simpa [posU] using congrArg Fin.val this
    have hposU_inj : Set.InjOn posU ↑E := by
      intro j₁ _ j₂ _ he
      have := π.symm.injective (Fin.ext he)
      have := congrArg Fin.val this
      simp only [uVert] at this
      exact Fin.ext (by omega)
    have hbij : ∑ k ∈ Finset.range q, arm as (vert k) = ∑ j ∈ E, w j := by
      rw [← hposU_img, Finset.sum_image (f := fun k => arm as (vert k)) hposU_inj]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hvert_lt (π.symm _).isLt, π.apply_symm_apply, uVert, arm_u]
    have hhand : ∑ k ∈ Finset.range q, handling (inst as) (vert k) = ∑ j ∈ E, w j := by
      rw [← hbij]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, -, hj⟩ := hpre_u (Finset.mem_range.mp hk)
      rw [hj, uVert, handling_u as j.isLt, arm_u]
    have hexit : ∑ k ∈ Finset.range q, exitCost as (vert k) (vert (k + 1)) = ∑ j ∈ E, w j := by
      rw [← hbij]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [exitCost, hpre_ne (Finset.mem_range.mp hk)]
    have henter : ∑ j ∈ E, w j ≤ enterCost as 0 (vert 0) +
        ∑ k ∈ Finset.range q, enterCost as (vert k) (vert (k + 1)) := by
      cases hq0 : q with
      | zero => rw [← hbij, hq0]; simp
      | succ q' =>
        have hqpos : 0 < q := by omega
        have h0 : enterCost as 0 (vert 0) = arm as (vert 0) := by
          obtain ⟨j, -, hj⟩ := hpre_u hqpos
          simp [enterCost, hj, uVert, branch_zero, branch_u]
        have hshift : ∑ k ∈ Finset.range q', enterCost as (vert k) (vert (k + 1)) =
            ∑ k ∈ Finset.range q', arm as (vert (k + 1)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkq : k < q := by have := Finset.mem_range.mp hk; omega
          simp [enterCost, hpre_ne hkq]
        rw [← hbij, hq0, Finset.sum_range_succ', Finset.sum_range_succ, h0, hshift]
        omega
    have hsplit : ∑ k ∈ Finset.range q,
        (handling (inst as) (vert k) + crossCost as (vert k) (vert (k + 1))) =
        (∑ k ∈ Finset.range q, handling (inst as) (vert k)) +
        (∑ k ∈ Finset.range q, exitCost as (vert k) (vert (k + 1))) +
        (∑ k ∈ Finset.range q, enterCost as (vert k) (vert (k + 1))) := by
      simp only [crossCost, Finset.sum_add_distrib, add_assoc]
    have h0split : crossCost as 0 (vert 0) =
        exitCost as 0 (vert 0) + enterCost as 0 (vert 0) := rfl
    omega
  have hhand_L : ∑ j ∈ L, w j ≤ ∑ k ∈ Finset.Ico (q + 1) (m + 1), handling (inst as) (vert k) := by
    let f (j : Fin as.length) : ℕ := (π.symm (uVert as j)).val
    have hsub : L.image f ⊆ Finset.Ico (q + 1) (m + 1) := by
      intro k hk
      obtain ⟨j, hjL, rfl⟩ := Finset.mem_image.mp hk
      have hge : q ≤ (π.symm (uVert as j)).val := Nat.le_of_not_lt (Finset.mem_filter.mp hjL).2
      have hne : (π.symm (uVert as j)).val ≠ q := by
        intro he
        have : uVert as j = 0 := π.symm.injective (Fin.ext he)
        have := congrArg Fin.val this; simp [uVert] at this
      exact Finset.mem_Ico.mpr ⟨by change q + 1 ≤ (π.symm (uVert as j)).val; omega,
        (π.symm _).isLt⟩
    have hinj : Set.InjOn f ↑L := by
      intro j₁ _ j₂ _ he
      have := π.symm.injective (Fin.ext he)
      have := congrArg Fin.val this
      simp only [uVert] at this
      exact Fin.ext (by omega)
    calc ∑ j ∈ L, w j
        = ∑ j ∈ L, handling (inst as) (vert (f j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hvert_lt (π.symm _).isLt, π.apply_symm_apply, uVert, handling_u as j.isLt]
      _ = ∑ k ∈ L.image f, handling (inst as) (vert k) :=
          (Finset.sum_image (f := fun k => handling (inst as) (vert k)) hinj).symm
      _ ≤ ∑ k ∈ Finset.Ico (q + 1) (m + 1), handling (inst as) (vert k) :=
          Finset.sum_le_sum_of_subset hsub
  have hcross_after : 4 * as.sum ≤
      ∑ k ∈ Finset.Ico q (m + 1), crossCost as (vert k) (vert (k + 1)) := by
    refine after_crossCost_lower as m q hqm vert hvert_q hvert_end fun j => ?_
    refine ⟨(π.symm (vVert as j)).val, Finset.mem_Ico.mpr ⟨hv_after j, (π.symm _).isLt⟩, ?_⟩
    rw [hvert_lt (π.symm _).isLt, π.apply_symm_apply, vVert, branch_v]
  have hr0 : 3 * as.sum ≤ S 0 := by simpa [release_zero] using hrel 0
  have hh0 : handling (inst as) 0 = 5 * as.sum + 1 := handling_zero as
  have hWE : ∑ j ∈ E, w j = as.sum := by omega
  have hmap : (List.finRange as.length).map (fun j => as.getD j.val 0) = as := by
    apply List.ext_getElem
    · simp
    · intro k _ hk; simp
  obtain ⟨s, hs, hsum⟩ := (List.exists_sublist_map_sum_eq_iff (List.finRange as.length)
    (List.nodup_finRange _) (fun j => as.getD j.val 0) _).mpr
    ⟨E, fun j _ => List.mem_finRange j, rfl⟩
  rw [hmap] at hs
  refine ⟨s, hs, ?_⟩
  have hmul : ∑ j ∈ E, w j = 2 * ∑ j ∈ E, as.getD j.val 0 := by
    simp only [w, ← Finset.mul_sum]
  omega

/-! #### Completeness: a partition yields a feasible tree schedule -/

private def runEnd (as : List ℕ) (ord : List (Fin ((inst as).1.length + 1)))
    (t : ℕ) (prev : Fin ((inst as).1.length + 1)) : ℕ :=
  match ord with
  | [] => t + crossCost as prev 0
  | v :: rest =>
    let s := max (release (inst as) v) (t + crossCost as prev v)
    runEnd as rest (s + handling (inst as) v) v

private def startStep (as : List ℕ)
    (π : Fin ((inst as).1.length + 1) ≃ Fin ((inst as).1.length + 1)) : ℕ → ℕ
  | 0 => max (release (inst as) (π 0)) (crossCost as 0 (π 0))
  | k + 1 =>
    if h : k + 1 < (inst as).1.length + 1 then
      max (release (inst as) (π ⟨k + 1, h⟩))
        (startStep as π k + handling (inst as) (π ⟨k, by omega⟩) +
          crossCost as (π ⟨k, by omega⟩) (π ⟨k + 1, h⟩))
    else 0

private theorem runEnd_uList (as : List ℕ) (l : List (Fin as.length))
    (t : ℕ) (prev : Fin ((inst as).1.length + 1))
    (hprev : ∀ j ∈ l, branch prev ≠ branch (uVert as j)) (hnd : l.Nodup) :
    runEnd as (l.map (uVert as)) t prev =
      t + arm as prev + 3 * (l.map fun j => 2 * as.getD j.val 0).sum := by
  induction l generalizing t prev with
  | nil =>
    simp only [List.map_nil, runEnd, List.sum_nil, mul_zero, add_zero]
    by_cases h0 : prev = 0
    · subst h0; simp [crossCost_self, arm_zero]
    · have hne : branch prev ≠ branch 0 := by
        rcases vertex_cases as prev with h | ⟨j, hj⟩ | ⟨j, hj⟩
        · exact (h0 h).elim
        · rw [hj, uVert, branch_u, branch_zero]; simp
        · rw [hj, vVert, branch_v, branch_zero]; simp
      simp [crossCost, exitCost, enterCost, hne, arm_zero]
  | cons j l ih =>
    obtain ⟨hjnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne : branch prev ≠ branch (2 * j.val + 1) := hprev j (List.mem_cons_self ..)
    have hcross : crossCost as prev (2 * j.val + 1) = arm as prev + 2 * as.getD j.val 0 := by
      simp [crossCost, exitCost, enterCost, hne, arm_u]
    have hnext : ∀ k ∈ l, branch (uVert as j) ≠ branch (uVert as k) := by
      intro k hk he
      have : j = k := Fin.ext (Option.some.inj (by simpa [uVert, branch_u] using he))
      exact hjnot (this ▸ hk)
    simp only [List.map_cons, runEnd, val_uVert, release_u as j.isLt, Nat.zero_max, hcross,
      handling_u as j.isLt, ih _ _ hnext hnd', List.sum_cons]
    rw [show arm as (2 * j.val + 1) = 2 * as.getD j.val 0 from arm_u as j.val]
    omega

private theorem runEnd_append_zero (as : List ℕ) (pre post : List (Fin ((inst as).1.length + 1)))
    (t : ℕ) (prev : Fin ((inst as).1.length + 1)) :
    runEnd as (pre ++ 0 :: post) t prev =
      runEnd as post
        (max (release (inst as) 0) (runEnd as pre t prev) + handling (inst as) 0) 0 := by
  induction pre generalizing t prev with
  | nil => simp [runEnd]
  | cons v pre ih => simp [runEnd, ih]

private theorem runEnd_vList (as : List ℕ) (l : List (Fin as.length))
    (t : ℕ) (prev : Fin ((inst as).1.length + 1))
    (ht : 8 * as.sum + 1 ≤ t)
    (hprev : ∀ j ∈ l, branch prev ≠ branch (vVert as j)) (hnd : l.Nodup) :
    runEnd as (l.map (vVert as)) t prev =
      t + arm as prev + 2 * (l.map fun j => 2 * as.getD j.val 0).sum := by
  induction l generalizing t prev with
  | nil =>
    simp only [List.map_nil, runEnd, List.sum_nil, mul_zero, add_zero]
    by_cases h0 : prev = 0
    · subst h0; simp [crossCost_self, arm_zero]
    · have hne : branch prev ≠ branch 0 := by
        rcases vertex_cases as prev with h | ⟨j, hj⟩ | ⟨j, hj⟩
        · exact (h0 h).elim
        · rw [hj, uVert, branch_u, branch_zero]; simp
        · rw [hj, vVert, branch_v, branch_zero]; simp
      simp [crossCost, exitCost, enterCost, hne, arm_zero]
  | cons j l ih =>
    obtain ⟨hjnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hne : branch prev ≠ branch (2 * j.val + 2) := hprev j (List.mem_cons_self ..)
    have hcross : crossCost as prev (2 * j.val + 2) = arm as prev + 2 * as.getD j.val 0 := by
      simp [crossCost, exitCost, enterCost, hne, arm_v]
    have hnext : ∀ k ∈ l, branch (vVert as j) ≠ branch (vVert as k) := by
      intro k hk he
      have : j = k := Fin.ext (Option.some.inj (by simpa [vVert, branch_v] using he))
      exact hjnot (this ▸ hk)
    simp only [List.map_cons, runEnd, val_vVert, release_v as j.isLt, hcross,
      handling_v as j.isLt, add_zero, List.sum_cons]
    rw [max_eq_right (by omega : 8 * as.sum + 1 ≤ _), ih _ _ (by omega) hnext hnd']
    rw [val_vVert, arm_v]
    omega

private theorem runEnd_uv_append_v (as : List ℕ) (l e : List (Fin as.length))
    (t : ℕ) (ht : 8 * as.sum + 1 ≤ t) (hndl : l.Nodup) (hnde : e.Nodup)
    (hdisj : ∀ j ∈ l, j ∉ e) :
    runEnd as ((l.flatMap fun j => [uVert as j, vVert as j]) ++ e.map (vVert as)) t 0 =
      t + 3 * (l.map fun j => 2 * as.getD j.val 0).sum +
        2 * (e.map fun j => 2 * as.getD j.val 0).sum := by
  have aux (prev : Fin ((inst as).1.length + 1)) (t : ℕ) (ht : 8 * as.sum + 1 ≤ t)
      (hpl : ∀ j ∈ l, branch prev ≠ branch (uVert as j))
      (hpe : ∀ j ∈ e, branch prev ≠ branch (vVert as j)) :
      runEnd as ((l.flatMap fun j => [uVert as j, vVert as j]) ++ e.map (vVert as)) t prev =
        t + arm as prev + 3 * (l.map fun j => 2 * as.getD j.val 0).sum +
          2 * (e.map fun j => 2 * as.getD j.val 0).sum := by
    induction l generalizing t prev with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.map_nil, List.sum_nil, mul_zero, add_zero]
      exact runEnd_vList as e t prev ht hpe hnde
    | cons j l ih =>
      obtain ⟨hjnot, hnd'⟩ := List.nodup_cons.mp hndl
      have hne : branch prev ≠ branch (2 * j.val + 1) := hpl j (List.mem_cons_self ..)
      have hcross1 : crossCost as prev (2 * j.val + 1) = arm as prev + 2 * as.getD j.val 0 := by
        simp [crossCost, exitCost, enterCost, hne, arm_u]
      have hcross2 : crossCost as (2 * j.val + 1) (2 * j.val + 2) = 0 := by
        simp [crossCost, exitCost, enterCost, branch_u, branch_v]
      have hnextl : ∀ k ∈ l, branch (vVert as j) ≠ branch (uVert as k) := by
        intro k hk he
        have : j = k := Fin.ext (Option.some.inj (by simpa [uVert, vVert, branch_u, branch_v]
          using he))
        exact hjnot (this ▸ hk)
      have hnexte : ∀ k ∈ e, branch (vVert as j) ≠ branch (vVert as k) := by
        intro k hk he
        have : j = k := Fin.ext (Option.some.inj (by simpa [vVert, branch_v] using he))
        exact hdisj j (List.mem_cons_self ..) (this ▸ hk)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, runEnd, val_uVert, val_vVert,
        release_u as j.isLt, Nat.zero_max, hcross1, handling_u as j.isLt, hcross2, add_zero,
        release_v as j.isLt, handling_v as j.isLt, List.map_cons, List.sum_cons]
      rw [max_eq_right (by omega : 8 * as.sum + 1 ≤ _),
        ih hnd' (fun k hk => hdisj k (List.mem_cons_of_mem _ hk)) (vVert as j) _ (by omega)
          hnextl hnexte]
      rw [val_vVert, arm_v]
      omega
  simpa [arm_zero] using aux 0 t ht (fun j _ => by simp [uVert, branch_zero, branch_u])
    (fun j _ => by simp [vVert, branch_zero, branch_v])

private theorem nodup_uv_flatMap (as : List ℕ) (l : List (Fin as.length)) (hnd : l.Nodup) :
    (l.flatMap fun j => [uVert as j, vVert as j]).Nodup := by
  have hu_inj : Function.Injective (uVert as) := fun a b h => by
    have := congrArg Fin.val h; simp [uVert] at this; exact Fin.ext (by omega)
  have hv_inj : Function.Injective (vVert as) := fun a b h => by
    have := congrArg Fin.val h; simp [vVert] at this; exact Fin.ext (by omega)
  have hu_ne_v (a b : Fin as.length) : uVert as a ≠ vVert as b := fun h => by
    have := congrArg Fin.val h; simp [uVert, vVert] at this; omega
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, not_or, not_exists, not_and]
    refine ⟨⟨hu_ne_v j j, fun k hk => ⟨fun h => hj (hu_inj h ▸ hk), hu_ne_v j k⟩⟩,
      fun k hk => ⟨fun h => hu_ne_v k j h.symm, fun h => hj (hv_inj h ▸ hk)⟩, ih hnd'⟩

private theorem feasible_of_runEnd (as : List ℕ) (ord : List (Fin ((inst as).1.length + 1)))
    (hlen : ord.length = (inst as).1.length + 1) (hnd : ord.Nodup)
    (hK : runEnd as ord 0 0 ≤ (inst as).2.2) :
    VehicleSchedulingOnTreeFeasible (inst as) := by
  let n := (inst as).1.length + 1
  have hinj : Function.Injective (fun k : Fin n => ord[k.val]'(by omega)) := by
    intro a b hab
    exact Fin.ext (List.Nodup.getElem_inj_iff hnd |>.mp hab)
  let π : Fin n ≃ Fin n := Equiv.ofBijective (fun k => ord[k.val]'(by omega))
    (Finite.injective_iff_bijective.mp hinj)
  have hrem : ∀ (r k : ℕ) (hk : k < n) (hr : n - k = r + 1) (t : ℕ) (prev : Fin n),
      (k = 0 ∧ t = 0 ∧ prev = 0 ∨
        ∃ hk' : k - 1 < n, k ≥ 1 ∧ prev = π ⟨k - 1, hk'⟩ ∧
          t = startStep as π (k - 1) + handling (inst as) (π ⟨k - 1, hk'⟩)) →
      runEnd as (ord.drop k) t prev =
        startStep as π (n - 1) + handling (inst as) (π ⟨n - 1, by omega⟩) +
          crossCost as (π ⟨n - 1, by omega⟩) 0 := by
    intro r
    induction r with
    | zero =>
      intro k hk hr t prev hcond
      have hkn : k = n - 1 := by clear hcond; omega
      have hdrop : ord.drop k = [π ⟨k, hk⟩] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
        rfl
      rw [hdrop, runEnd, runEnd]
      have hs : max (release (inst as) (π ⟨k, hk⟩)) (t + crossCost as prev (π ⟨k, hk⟩)) =
          startStep as π k := by
        rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨hk', hk1, rfl, rfl⟩
        · simp [startStep]
        · cases k with
          | zero => omega
          | succ k' =>
            rw [startStep, dite_eq_left hk]
            rfl
      rw [hs]
      have hfin : (⟨k, hk⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hkn
      rw [hfin]
      congr 1; congr 1; exact congrArg (startStep as π) hkn
    | succ r ih =>
      intro k hk hr t prev hcond
      have hdrop : ord.drop k = π ⟨k, hk⟩ :: ord.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]; rfl
      rw [hdrop, runEnd]
      have hs : max (release (inst as) (π ⟨k, hk⟩)) (t + crossCost as prev (π ⟨k, hk⟩)) =
          startStep as π k := by
        rcases hcond with ⟨rfl, rfl, rfl⟩ | ⟨hk', hk1, rfl, rfl⟩
        · simp [startStep]
        · cases k with
          | zero => omega
          | succ k' =>
            rw [startStep, dite_eq_left hk]
            rfl
      rw [hs]
      have hk1 : k + 1 < n := by clear hcond hs; omega
      have hr1 : n - (k + 1) = r + 1 := by clear hcond hs; omega
      exact ih (k + 1) hk1 hr1 _ _ (.inr ⟨hk, by omega, rfl, rfl⟩)
  have hgo_end : startStep as π (n - 1) + handling (inst as) (π ⟨n - 1, by omega⟩) +
      crossCost as (π ⟨n - 1, by omega⟩) 0 = runEnd as ord 0 0 := by
    have := hrem (n - 1) 0 (by omega) (by omega) 0 0 (.inl ⟨rfl, rfl, rfl⟩)
    simpa using this.symm
  refine ⟨π, fun v => startStep as π (π.symm v).val, ?_, ?_, ?_, ?_⟩
  · intro v
    have hpi : π ⟨(π.symm v).val, (π.symm v).isLt⟩ = v := π.apply_symm_apply v
    dsimp only
    cases h : (π.symm v).val with
    | zero =>
      have h0 : π 0 = v := by simpa [h] using hpi
      rw [← h0, startStep]
      exact le_max_left _ _
    | succ k =>
      have hlt : k + 1 < n := h ▸ (π.symm v).isLt
      have hk : π ⟨k + 1, hlt⟩ = v := by simpa [h] using hpi
      rw [← hk, startStep, dite_eq_left hlt]
      exact le_max_left _ _
  · obtain ⟨p, hp, hpt⟩ := exists_path_crossCost as 0 (π 0)
    refine ⟨p, hp, ?_⟩
    dsimp only
    rw [π.symm_apply_apply, hpt, Fin.val_zero, startStep]
    exact le_max_right _ _
  · intro k hk
    obtain ⟨p, hp, hpt⟩ := exists_path_crossCost as (π k) (π ⟨k + 1, hk⟩)
    refine ⟨p, hp, ?_⟩
    dsimp only
    rw [π.symm_apply_apply, π.symm_apply_apply, hpt, startStep, dite_eq_left hk]
    exact le_max_right _ _
  · obtain ⟨p, hp, hpt⟩ := exists_path_crossCost as (π (Fin.last _)) 0
    refine ⟨p, hp, ?_⟩
    dsimp only
    rw [π.symm_apply_apply, hpt]
    have hlast : (Fin.last (inst as).1.length : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; simp [n]
    rw [hlast]
    simp only [Fin.val_zero]
    omega

private theorem complete (as : List ℕ) (hp : PartitionFeasible as) :
    VehicleSchedulingOnTreeFeasible (inst as) := by
  classical
  obtain ⟨s, hsub, hsum⟩ := hp
  have hmap : (List.finRange as.length).map (fun j => as.getD j.val 0) = as := by
    apply List.ext_getElem
    · simp
    · intro k _ hk; simp
  rw [← hmap] at hsub
  obtain ⟨E, -, hEsum⟩ := (List.exists_sublist_map_sum_eq_iff (List.finRange as.length)
    (List.nodup_finRange _) (fun j => as.getD j.val 0) s.sum).mp ⟨s, hsub, rfl⟩
  let eList := (List.finRange as.length).filter (· ∈ E)
  let lList := (List.finRange as.length).filter (· ∉ E)
  have hnde : eList.Nodup := (List.nodup_finRange _).filter _
  have hndl : lList.Nodup := (List.nodup_finRange _).filter _
  have hdisj : ∀ j ∈ lList, j ∉ eList := by
    intro j hj
    simp only [lList, eList, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hj ⊢
    exact hj
  have hsumE : (eList.map fun j => 2 * as.getD j.val 0).sum = as.sum := by
    have hto : eList.toFinset = E := by ext j; simp [eList]
    have h1 : (eList.map fun j => 2 * as.getD j.val 0).sum =
        ∑ j ∈ eList.toFinset, 2 * as.getD j.val 0 := (List.sum_toFinset _ hnde).symm
    rw [h1, hto, ← Finset.mul_sum, hEsum]
    omega
  have hsumAll : (eList.map fun j => 2 * as.getD j.val 0).sum +
      (lList.map fun j => 2 * as.getD j.val 0).sum = 2 * as.sum := by
    have h1 : (eList.map fun j => 2 * as.getD j.val 0).sum =
        ∑ j ∈ Finset.univ.filter (· ∈ E), 2 * as.getD j.val 0 := by
      rw [← List.sum_toFinset _ hnde]
      congr 1; ext j; simp [eList]
    have h2 : (lList.map fun j => 2 * as.getD j.val 0).sum =
        ∑ j ∈ Finset.univ.filter (· ∉ E), 2 * as.getD j.val 0 := by
      rw [← List.sum_toFinset _ hndl]
      congr 1; ext j; simp [lList]
    rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
    exact sum_double_getD as
  have hsumL : (lList.map fun j => 2 * as.getD j.val 0).sum = as.sum := by omega
  let ord := eList.map (uVert as) ++ 0 ::
    ((lList.flatMap fun j => [uVert as j, vVert as j]) ++ eList.map (vVert as))
  have hlenEL : eList.length + lList.length = as.length := by
    have h1 : eList.length = (Finset.univ.filter (· ∈ E)).card := by
      rw [← List.toFinset_card_of_nodup hnde]; congr 1; ext j; simp [eList]
    have h2 : lList.length = (Finset.univ.filter (· ∉ E)).card := by
      rw [← List.toFinset_card_of_nodup hndl]; congr 1; ext j; simp [lList]
    rw [h1, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hlen_flat : (lList.flatMap fun j => [uVert as j, vVert as j]).length = 2 * lList.length := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
  have hlen_ord : ord.length = (inst as).1.length + 1 := by
    have h1 : ord.length = eList.length + 1 +
        ((lList.flatMap fun j => [uVert as j, vVert as j]).length + eList.length) := by
      simp [ord]; omega
    rw [h1, hlen_flat, inst, length_edgesOf]
    omega
  have hu_inj : Function.Injective (uVert as) := fun a b h => by
    have := congrArg Fin.val h; simp [uVert] at this; exact Fin.ext (by omega)
  have hv_inj : Function.Injective (vVert as) := fun a b h => by
    have := congrArg Fin.val h; simp [vVert] at this; exact Fin.ext (by omega)
  have hu_ne_v (a b : Fin as.length) : uVert as a ≠ vVert as b := fun h => by
    have := congrArg Fin.val h; simp [uVert, vVert] at this; omega
  have hu_ne_0 (a : Fin as.length) : uVert as a ≠ 0 := fun h => by
    have := congrArg Fin.val h; simp [uVert] at this
  have hv_ne_0 (a : Fin as.length) : vVert as a ≠ 0 := fun h => by
    have := congrArg Fin.val h; simp [vVert] at this
  have hnd_uv := nodup_uv_flatMap as lList hndl
  have hnd_ord : ord.Nodup := by
    simp only [ord, List.nodup_append, List.nodup_cons, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_cons, List.not_mem_nil, or_false, not_or, not_exists, not_and]
    refine ⟨hnde.map hu_inj, ⟨⟨fun j _ => ⟨(hu_ne_0 j).symm, (hv_ne_0 j).symm⟩,
      fun j _ => hv_ne_0 j⟩, hnd_uv, hnde.map hv_inj, ?_⟩, ?_⟩
    · rintro x ⟨j, hj, hmem⟩ y ⟨k, hk, rfl⟩ rfl
      rcases hmem with h | h
      · exact hu_ne_v j k h.symm
      · exact hdisj j hj (hv_inj h.symm ▸ hk)
    · rintro x ⟨j, hj, rfl⟩ y hy rfl
      rcases hy with h0 | (⟨k, hk, hmem⟩ | ⟨k, -, he⟩)
      · exact hu_ne_0 j h0
      · rcases hmem with h | h
        · exact hdisj k hk (hu_inj h ▸ hj)
        · exact hu_ne_v j k h
      · exact hu_ne_v j k he.symm
  have hrun : runEnd as ord 0 0 = 13 * as.sum + 1 := by
    rw [show ord = eList.map (uVert as) ++ 0 ::
        ((lList.flatMap fun j => [uVert as j, vVert as j]) ++ eList.map (vVert as)) from rfl]
    rw [runEnd_append_zero]
    rw [runEnd_uList as eList 0 0 (fun j _ => by simp [uVert, branch_zero, branch_u]) hnde]
    rw [show arm as (0 : Fin ((inst as).1.length + 1)).val = 0 from rfl, hsumE,
      release_zero, handling_zero]
    have hmax : max (3 * as.sum) (0 + 0 + 3 * as.sum) = 3 * as.sum := by omega
    rw [hmax, runEnd_uv_append_v as lList eList _ (by omega) hndl hnde hdisj, hsumL, hsumE]
    omega
  exact feasible_of_runEnd as ord hlen_ord hnd_ord hrun.le

private theorem inst_feasible_iff (as : List ℕ) :
    VehicleSchedulingOnTreeFeasible (inst as) ↔ PartitionFeasible as :=
  ⟨sound as, complete as⟩

/-! #### Polynomial-time bitstring reduction -/

-- Convert a unary bit string `u` to the canonical binary encoding `encodeNat u.length`.
private theorem polyUnaryLen : IsPolyTime (fun u : Word => encodeNat u.length) := by
  have h := MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength.comp
    polyFirstFrame
  convert h using 2 with u
  simpa only [Function.comp_apply, List.append_nil] using
    (firstFrame_delimit (encodeNat u.length) []).symm

private def addEnc (a b : Word) : Word := encodeNat (decodeNat a + decodeNat b)

private def edgePairBits (u ws : Word) : Word :=
  let idx := encodeNat u.length
  let w := frameAt idx ws
  let p := addEnc (addEnc idx idx) [true]
  delimit (delimit [] ++ (delimit w ++ w)) ++ delimit (delimit p ++ (delimit [] ++ []))

private def taskPairBits (u c : Word) : Word :=
  let th := firstFrame c
  let ws := afterFrame c
  let w := frameAt (encodeNat u.length) ws
  delimit (delimit [] ++ w) ++ delimit (delimit th ++ [])

private def reducePart (x : Word) : Word :=
  if (undelimitBlocks x).isSome then
    let ss := Partition.reduceToSubsetSum x
    let B := firstFrame ss
    let ws := afterFrame ss
    let B2 := addEnc B B
    let B3 := addEnc B2 B
    let B5 := addEnc B3 B2
    let H := addEnc B5 [true]
    let B8 := addEnc B5 B3
    let TH := addEnc B8 [true]
    let K := addEnc (addEnc B8 B5) [true]
    let n := (frameMarks ws).length
    let edgesBits := (List.range n).flatMap fun i => edgePairBits (List.replicate i false) ws
    let taskTailBits := (List.range n).flatMap fun i =>
      taskPairBits (List.replicate i false) (delimit TH ++ ws)
    let tasksBits := delimit (delimit B3 ++ H) ++ taskTailBits
    delimit edgesBits ++ (delimit tasksBits ++ K)
  else []

private theorem polyReducePart : IsPolyTime reducePart := by
  have hss := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have hB := hss.comp polyFirstFrame
  have hws := hss.comp polyAfterFrame
  have hB2 := polyEncodeAdd hB hB
  have hB3 := polyEncodeAdd hB2 hB
  have hB5 := polyEncodeAdd hB3 hB2
  have hH := polyEncodeAdd hB5 (polyConst [true])
  have hB8 := polyEncodeAdd hB5 hB3
  have hTH := polyEncodeAdd hB8 (polyConst [true])
  have hK := polyEncodeAdd (polyEncodeAdd hB8 hB5) (polyConst [true])
  have hmarks : IsPolyTime (fun x => frameMarks (afterFrame (Partition.reduceToSubsetSum x))) :=
    hws.comp (polyScan marksStep (fun _ => []) false)
  have hedgeBody : IsPolyTime fun s => edgePairBits (firstFrame s) (afterFrame s) := by
    have hidx := polyFirstFrame.comp polyUnaryLen
    have hw := polyFrameAt hidx polyAfterFrame
    have hp := polyEncodeAdd (polyEncodeAdd hidx hidx) (polyConst [true])
    exact polyAppend
      ((polyPack (polyConst []) (polyPack hw hw)).comp polyDelimit)
      ((polyPack hp (polyPack (polyConst []) (polyConst []))).comp polyDelimit)
  have htaskBody : IsPolyTime fun s => taskPairBits (firstFrame s) (afterFrame s) := by
    have hidx := polyFirstFrame.comp polyUnaryLen
    have hth := polyAfterFrame.comp polyFirstFrame
    have hw := polyFrameAt hidx (polyAfterFrame.comp polyAfterFrame)
    exact polyAppend
      ((polyPack (polyConst []) hw).comp polyDelimit)
      ((polyPack hth (polyConst [])).comp polyDelimit)
  have hedges := polyTabulate hmarks hws hedgeBody
  have htaskTail := polyTabulate hmarks (polyPack hTH hws) htaskBody
  have htasks := polyPack (polyPack hB3 hH) htaskTail
  exact polyIte polyUndelimitBlocksIsSome (polyPack hedges (polyPack htasks hK)) (polyConst [])

private theorem bitEncode_flatMap {α β : Type} [BitstringEncoding β] (l : List α)
    (f : α → List β) : bitEncode (l.flatMap f) = l.flatMap (fun a => bitEncode (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((f a ++ l.flatMap f).map bitEncode).map delimit).flatten = _
    simp only [List.map_append, List.flatten_append, List.flatMap_cons]
    exact congrArg (bitEncode (f a) ++ ·) ih

private theorem reducePart_correct (x : Word) :
    Partition.partitionDec x = vehicleSchedulingOnTreeDec (reducePart x) := by
  classical
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hu : (undelimitBlocks x).isSome = false := by
      rw [decode_list_nat] at hx
      cases h : undelimitBlocks x <;> simp_all
    simp only [Partition.partitionDec, hx, reducePart, hu, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some as =>
    have hu : (undelimitBlocks x).isSome = true := by
      rw [decode_list_nat] at hx
      cases h : undelimitBlocks x <;> simp_all
    have hss : Partition.reduceToSubsetSum x =
        delimit (encodeNat as.sum) ++ bitEncode (as.map (· * 2)) := by
      simp only [Partition.reduceToSubsetSum, hx, Cslib.Complexity.Karp.encodeSS]
      congr 1
      change (as.map (· * 2)).flatMap (fun a => delimit (encodeNat a)) =
        (((as.map (· * 2)).map encodeNat).map delimit).flatten
      simp [List.flatMap_def, List.map_map, Function.comp_def]
    have hmarks : (frameMarks (bitEncode (as.map (· * 2)))).length = as.length := by
      change (frameMarks (((as.map (· * 2)).map encodeNat).map delimit).flatten).length = _
      rw [frameMarks_frames]
      simp
    have hframe (i : ℕ) (hi : i < as.length) :
        frameAt (encodeNat i) (bitEncode (as.map (· * 2))) = encodeNat (2 * as.getD i 0) := by
      have h1 : frameAt (encodeNat i) (bitEncode (as.map (· * 2))) =
          ((as.map (· * 2)).map encodeNat).getD i [] := by
        change frameAt (encodeNat i) ((((as.map (· * 2)).map encodeNat).map delimit).flatten) = _
        rw [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
      rw [h1, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_map,
        List.getD_eq_getElem _ _ hi, Nat.mul_comm]
    have hadd (a b : ℕ) : addEnc (encodeNat a) (encodeNat b) = encodeNat (a + b) := by
      simp [addEnc]
    have hadd1 (a : ℕ) : addEnc (encodeNat a) [true] = encodeNat (a + 1) := by
      simp [addEnc]; rfl
    have hedges : ((List.range as.length).flatMap fun i =>
        edgePairBits (List.replicate i false) (bitEncode (as.map (· * 2)))) =
        bitEncode (edgesOf as) := by
      rw [edgesOf, bitEncode_flatMap]
      refine List.flatMap_congr fun i hi => ?_
      have hi' : i < as.length := List.mem_range.mp hi
      simp only [edgePairBits, List.length_replicate, hframe i hi', hadd, hadd1,
        show i + i + 1 = 2 * i + 1 by omega]
      change _ = delimit (delimit [] ++ (delimit (encodeNat (2 * as.getD i 0)) ++
        encodeNat (2 * as.getD i 0))) ++ (delimit (delimit (encodeNat (2 * i + 1)) ++
          (delimit [] ++ [])) ++ [])
      simp only [List.append_nil]
    have htaskTail : ((List.range as.length).flatMap fun i =>
        taskPairBits (List.replicate i false)
          (delimit (encodeNat (8 * as.sum + 1)) ++ bitEncode (as.map (· * 2)))) =
        bitEncode ((List.range as.length).flatMap fun j =>
          [(0, 2 * as.getD j 0), (8 * as.sum + 1, 0)]) := by
      rw [bitEncode_flatMap]
      refine List.flatMap_congr fun i hi => ?_
      have hi' : i < as.length := List.mem_range.mp hi
      simp only [taskPairBits, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
        hframe i hi']
      change _ = delimit (delimit [] ++ encodeNat (2 * as.getD i 0)) ++
        (delimit (delimit (encodeNat (8 * as.sum + 1)) ++ []) ++ [])
      simp only [List.append_nil]
    have hred : reducePart x = bitEncode (inst as) := by
      simp only [reducePart, hu, ↓reduceIte, hss, firstFrame_delimit, afterFrame_delimit,
        hadd, hadd1, hmarks, hedges,
        show as.sum + as.sum + as.sum = 3 * as.sum by omega,
        show 3 * as.sum + (as.sum + as.sum) = 5 * as.sum by omega,
        show 5 * as.sum + 3 * as.sum = 8 * as.sum by omega,
        show 8 * as.sum + 5 * as.sum = 13 * as.sum by omega, htaskTail]
      rfl
    rw [hred, Partition.partitionDec, hx, vehicleSchedulingOnTreeDec, bitDecode_bitEncode]
    simp [inst_wellFormed, inst_feasible_iff]

private theorem hardness :
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP →
        Cslib.CookLevin.PolyManyOneRed L vehicleSchedulingOnTreeDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
    ⟨reducePart, polyReducePart, reducePart_correct⟩

end Reduction

/-! ### Part 2: Membership in NP -/

namespace Verification

private abbrev Stop := ℕ × ℕ × ℕ
private abbrev Leg := ℕ × ℕ × ℕ × ℕ × List Stop
private abbrev Cert := ℕ × List ℕ × List ℕ × List ℕ × List ℕ × Leg × List Leg × Leg

private theorem bitDecode_list_cons {α : Type} [BitstringEncoding α] {p xs : Word}
    {a : α} {as : List α} (hp : bitDecode p = some a) (hxs : bitDecode xs = some as) :
    bitDecode (delimit p ++ xs) = some (a :: as) := by
  rw [decode_list_delimit, hp, hxs]; rfl

private theorem bitDecode_list_snoc {α : Type} [BitstringEncoding α] {xs p : Word}
    {as : List α} {a : α} (hxs : bitDecode xs = some as) (hp : bitDecode p = some a) :
    bitDecode (xs ++ delimit p) = some (as ++ [a]) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hxs
  have he : xs ++ delimit p = ((bs ++ [p]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks (xs ++ delimit p)).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm,
    List.mapM_cons, hp, List.mapM_nil]
  rfl

private theorem bitDecode_prod_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : Word} {a : α} {b : β} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (x, y) => match bitDecode (α := α) x, bitDecode (α := β) y with
      | some a', some b' => some (a', b')
      | _, _ => none) = _
  simp [hp, hr]

/-! #### Raw bitstring verifier -/

private def dummyEdges (e : Word) : Word :=
  delimit (delimit [] ++ (delimit [] ++ [])) ++ e

private def checkStep (ctx s₁ s₂ : Word) : Bool :=
  let de := dummyEdges (firstFrame ctx)
  let n := afterFrame ctx
  let idx₁ := firstFrame s₁
  let a := firstFrame (afterFrame s₁)
  let t₁ := afterFrame (afterFrame s₁)
  let idx₂ := firstFrame s₂
  let b := firstFrame (afterFrame s₂)
  let t₂ := afterFrame (afterFrame s₂)
  let eb := frameAt b de
  let ea := frameAt a de
  decide (decodeNat idx₁ + 1 = decodeNat idx₂) &&
    decide (decodeNat a < decodeNat n) &&
    decide (decodeNat b < decodeNat n) &&
    ((decide (0 < decodeNat b) &&
        decide (decodeNat (firstFrame eb) = decodeNat a) &&
        decide (decodeNat t₁ + decodeNat (firstFrame (afterFrame eb)) = decodeNat t₂)) ||
     (decide (0 < decodeNat a) &&
        decide (decodeNat (firstFrame ea) = decodeNat b) &&
        decide (decodeNat t₁ + decodeNat (afterFrame (afterFrame ea)) = decodeNat t₂)))

private def checkDiffVertex (s₁ s₂ : Word) : Bool :=
  decide (decodeNat (firstFrame s₁) = decodeNat (firstFrame s₂)) ||
    !decide (decodeNat (firstFrame (afterFrame s₁)) = decodeNat (firstFrame (afterFrame s₂)))

private def checkLeg (ctx leg : Word) : Bool :=
  let n := afterFrame ctx
  let u := firstFrame leg
  let r₁ := afterFrame leg
  let v := firstFrame r₁
  let r₂ := afterFrame r₁
  let cost := firstFrame r₂
  let r₃ := afterFrame r₂
  let len := firstFrame r₃
  let mid := afterFrame r₃
  let sStart := delimit [] ++ (delimit u ++ [])
  let sEnd := delimit len ++ (delimit v ++ cost)
  let leftStops := delimit sStart ++ mid
  let rightStops := mid ++ delimit sEnd
  let allStops := delimit sStart ++ rightStops
  decide (decodeNat u < decodeNat n) && decide (decodeNat v < decodeNat n) &&
    ((decide (decodeNat u = decodeNat v) && decide (decodeNat cost = 0)) ||
      (all2 checkStep ctx leftStops rightStops &&
        allF (fun stops s₁ => allF checkDiffVertex s₁ stops) allStops allStops))

private def checkMidTime (stCtx leg : Word) : Bool :=
  let t := firstFrame stCtx
  let starts := afterFrame stCtx
  let u := firstFrame leg
  let r₁ := afterFrame leg
  let v := firstFrame r₁
  let cost := firstFrame (afterFrame r₁)
  let su := frameAt u starts
  let hu := afterFrame (frameAt u t)
  let sv := frameAt v starts
  !decide (decodeNat sv < decodeNat su + decodeNat hu + decodeNat cost)

private def verify (q : Word × Word) : Bool :=
  let x := q.1
  let w := q.2
  let e := firstFrame x
  let t := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let n := firstFrame w
  let w₁ := afterFrame w
  let seq := firstFrame w₁
  let w₂ := afterFrame w₁
  let ord := firstFrame w₂
  let w₃ := afterFrame w₂
  let inv := firstFrame w₃
  let w₄ := afterFrame w₃
  let starts := firstFrame w₄
  let w₅ := afterFrame w₄
  let leg0 := firstFrame w₅
  let w₆ := afterFrame w₅
  let midLegs := firstFrame w₆
  let legLast := afterFrame w₆
  let verts := delimit [] ++ seq
  let seqEnd := seq ++ delimit n
  let ctx := delimit e ++ n
  let stCtx := delimit t ++ starts
  let legsOut := midLegs ++ delimit legLast
  let legsIn := delimit leg0 ++ midLegs
  (bitDecode (α := VehicleSchedulingOnTreeInstance) x).isSome &&
    (bitDecode (α := Cert) w).isSome &&
    all2 (fun _ a b => decide (decodeNat a + 1 = decodeNat b)) [] verts seqEnd &&
    all2 (fun _ edge kp1 => decide (decodeNat (firstFrame edge) < decodeNat kp1)) [] e seq &&
    all2 (fun _ _ _ => true) [] verts t &&
    decide (0 < decodeNat K) &&
    all2 (fun c k u => decide (decodeNat u < decodeNat (firstFrame c)) &&
      decide (decodeNat (frameAt u (afterFrame c)) = decodeNat k)) (delimit n ++ inv) verts ord &&
    all2 (fun c v k => decide (decodeNat k < decodeNat (firstFrame c)) &&
      decide (decodeNat (frameAt k (afterFrame c)) = decodeNat v)) (delimit n ++ ord) verts inv &&
    all2 (fun _ task s => !decide (decodeNat s < decodeNat (firstFrame task))) [] t starts &&
    decide (decodeNat (firstFrame leg0) = 0) &&
    decide (decodeNat (firstFrame (afterFrame legLast)) = 0) &&
    all2 (fun _ leg u => decide (decodeNat (firstFrame leg) = decodeNat u)) [] legsOut ord &&
    all2 (fun _ leg v => decide (decodeNat (firstFrame (afterFrame leg)) = decodeNat v))
      [] legsIn ord &&
    !decide (decodeNat (frameAt (firstFrame (afterFrame leg0)) starts) <
      decodeNat (firstFrame (afterFrame (afterFrame leg0)))) &&
    allF checkMidTime stCtx midLegs &&
    !decide (decodeNat K <
      decodeNat (frameAt (firstFrame legLast) starts) +
        decodeNat (afterFrame (frameAt (firstFrame legLast) t)) +
        decodeNat (firstFrame (afterFrame (afterFrame legLast)))) &&
    checkLeg ctx leg0 &&
    allF checkLeg ctx midLegs &&
    checkLeg ctx legLast

/-! #### Polynomial time of the raw verifier -/

private theorem polyAddEq {a b c : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  simpa only [decode_encodeNat] using polyNatEq (polyEncodeAdd ha hb) hc

private theorem polyCheckStep : IsPolyTime fun s =>
    checkStep (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hctx := hF
  have hs1 := hA.comp hF
  have hs2 := hA.comp hA
  have hde := polyPack (polyConst (delimit [] ++ (delimit [] ++ []))) (hctx.comp hF)
  have hn := hctx.comp hA
  have hidx1 := hs1.comp hF
  have ha := (hs1.comp hA).comp hF
  have ht1 := (hs1.comp hA).comp hA
  have hidx2 := hs2.comp hF
  have hb := (hs2.comp hA).comp hF
  have ht2 := (hs2.comp hA).comp hA
  have heb := polyFrameAt hb hde
  have hea := polyFrameAt ha hde
  have h1 := polyAddEq hidx1 (polyConst [true]) hidx2
  simp only [show decodeNat [true] = 1 from rfl] at h1
  have hfwd := combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) hb) (polyNatEq (heb.comp hF) ha))
    (polyAddEq ht1 ((heb.comp hA).comp hF) ht2)
  have hbwd := combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) ha) (polyNatEq (hea.comp hF) hb))
    (polyAddEq ht1 ((hea.comp hA).comp hA) ht2)
  exact combine Bool.and
    (combine Bool.and (combine Bool.and h1 (polyNatLt ha hn)) (polyNatLt hb hn))
    (combine Bool.or hfwd hbwd)

private theorem polyCheckDiffVertex : IsPolyTime fun s =>
    checkDiffVertex (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
    (polyNotB (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF)))

private theorem polyCheckLeg : IsPolyTime fun s => checkLeg (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hctx := hF
  have hn := hctx.comp hA
  have hleg := hA
  have hu := hleg.comp hF
  have hr1 := hleg.comp hA
  have hv := hr1.comp hF
  have hr2 := hr1.comp hA
  have hcost := hr2.comp hF
  have hr3 := hr2.comp hA
  have hlen := hr3.comp hF
  have hmid := hr3.comp hA
  have hsStart := polyPack (polyConst []) (polyPack hu (polyConst []))
  have hsEnd := polyPack hlen (polyPack hv hcost)
  have hleft := polyPack hsStart hmid
  have hright := polyAppend hmid (hsEnd.comp polyDelimit)
  have hall := polyPack hsStart hright
  have hstep := polyAll2 polyCheckStep hctx hleft hright
  have hinner : IsPolyTime fun s => allF checkDiffVertex (afterFrame s) (firstFrame s) :=
    polyAllF polyCheckDiffVertex hA hF
  have hnodup := polyAllF (P := fun stops s₁ => allF checkDiffVertex s₁ stops) hinner hall hall
  have htriv := combine Bool.and (polyNatEq hu hv) (polyNatEq hcost (polyConst []))
  exact combine Bool.and (combine Bool.and (polyNatLt hu hn) (polyNatLt hv hn))
    (combine Bool.or htriv (combine Bool.and hstep hnodup))

private theorem polyCheckMidTime : IsPolyTime fun s =>
    checkMidTime (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ht := hF.comp hF
  have hstarts := hF.comp hA
  have hu := hA.comp hF
  have hr1 := hA.comp hA
  have hv := hr1.comp hF
  have hcost := (hr1.comp hA).comp hF
  have hsu := polyFrameAt hu hstarts
  have hhu := (polyFrameAt hu ht).comp hA
  have hsv := polyFrameAt hv hstarts
  have hsum := polyEncodeAdd (polyEncodeAdd hsu hhu) hcost
  have h := polyNotB (polyNatLt hsv hsum)
  convert h using 2 with s
  simp only [Function.comp_apply, checkMidTime, decode_encodeNat]

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have he := hx.comp hF
  have ht := (hx.comp hA).comp hF
  have hK := (hx.comp hA).comp hA
  have hn := hw.comp hF
  have hw1 := hw.comp hA; have hseq := hw1.comp hF
  have hw2 := hw1.comp hA; have hord := hw2.comp hF
  have hw3 := hw2.comp hA; have hinv := hw3.comp hF
  have hw4 := hw3.comp hA; have hstarts := hw4.comp hF
  have hw5 := hw4.comp hA; have hleg0 := hw5.comp hF
  have hw6 := hw5.comp hA; have hmidLegs := hw6.comp hF
  have hlegLast := hw6.comp hA
  have hverts := polyPack (polyConst []) hseq
  have hseqEnd := polyAppend hseq (hn.comp polyDelimit)
  have hctx := polyPack he hn
  have hstCtx := polyPack ht hstarts
  have hlegsOut := polyAppend hmidLegs (hlegLast.comp polyDelimit)
  have hlegsIn := polyPack hleg0 hmidLegs
  have hdecI : PolyDecodable VehicleSchedulingOnTreeInstance := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hdecC : PolyDecodable Cert := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc1Step := polyAddEq (hA.comp hF) (polyConst [true]) (hA.comp hA)
  simp only [show decodeNat [true] = 1 from rfl] at hc1Step
  have hc1 := polyAll2 (P := fun _ a b => decide (decodeNat a + 1 = decodeNat b))
    hc1Step (polyConst []) hverts hseqEnd
  have hc2 := polyAll2 (P := fun _ edge kp1 => decide (decodeNat (firstFrame edge) < decodeNat kp1))
    (polyNatLt ((hA.comp hF).comp hF) (hA.comp hA)) (polyConst []) he hseq
  have hc3 := polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) hverts ht
  have hc4 := polyNatLt (polyConst []) hK
  have hbijPred : IsPolyTime fun s =>
      decide (decodeNat (afterFrame (afterFrame s)) < decodeNat (firstFrame (firstFrame s))) &&
        decide (decodeNat (frameAt (afterFrame (afterFrame s)) (afterFrame (firstFrame s))) =
          decodeNat (firstFrame (afterFrame s))) :=
    combine Bool.and (polyNatLt (hA.comp hA) (hF.comp hF))
      (polyNatEq (polyFrameAt (hA.comp hA) (hF.comp hA)) (hA.comp hF))
  have hc5 := polyAll2
    (P := fun c k u => decide (decodeNat u < decodeNat (firstFrame c)) &&
      decide (decodeNat (frameAt u (afterFrame c)) = decodeNat k))
    hbijPred (polyPack hn hinv) hverts hord
  have hc6 := polyAll2
    (P := fun c v k => decide (decodeNat k < decodeNat (firstFrame c)) &&
      decide (decodeNat (frameAt k (afterFrame c)) = decodeNat v))
    hbijPred (polyPack hn hord) hverts hinv
  have hc7 := polyAll2
    (P := fun _ task s => !decide (decodeNat s < decodeNat (firstFrame task)))
    (polyNotB (polyNatLt (hA.comp hA) ((hA.comp hF).comp hF)))
    (polyConst []) ht hstarts
  have hc8 := polyNatEq (hleg0.comp hF) (polyConst [])
  have hc9 := polyNatEq ((hlegLast.comp hA).comp hF) (polyConst [])
  have hc10 := polyAll2 (P := fun _ leg u => decide (decodeNat (firstFrame leg) = decodeNat u))
    (polyNatEq ((hA.comp hF).comp hF) (hA.comp hA))
    (polyConst []) hlegsOut hord
  have hc11 := polyAll2
    (P := fun _ leg v => decide (decodeNat (firstFrame (afterFrame leg)) = decodeNat v))
    (polyNatEq (((hA.comp hF).comp hA).comp hF) (hA.comp hA))
    (polyConst []) hlegsIn hord
  have hc12 := polyNotB (polyNatLt (polyFrameAt ((hleg0.comp hA).comp hF) hstarts)
    (((hleg0.comp hA).comp hA).comp hF))
  have hc13 := polyAllF polyCheckMidTime hstCtx hmidLegs
  have hc14Sum := polyEncodeAdd
    (polyEncodeAdd (polyFrameAt (hlegLast.comp hF) hstarts)
      ((polyFrameAt (hlegLast.comp hF) ht).comp hA))
    (((hlegLast.comp hA).comp hA).comp hF)
  have hc14 := polyNotB (polyNatLt hK hc14Sum)
  simp only [decode_encodeNat] at hc14
  have hc15 := (polyPack hctx hleg0).comp polyCheckLeg
  have hc16 := polyAllF polyCheckLeg hctx hmidLegs
  have hc17 := (polyPack hctx hlegLast).comp polyCheckLeg
  have hall :=
    combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and
                  (combine Bool.and
                    (combine Bool.and
                      (combine Bool.and
                        (combine Bool.and
                          (combine Bool.and
                            (combine Bool.and
                              (combine Bool.and
                                (combine Bool.and
                                  (combine Bool.and
                                    (combine Bool.and
                                      (combine Bool.and (hdecI _ hx) (hdecC _ hw))
                                      hc1) hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9)
                      hc10) hc11) hc12) hc13) hc14) hc15) hc16) hc17
  refine polyFromRaw hall fun ⟨x, w⟩ => ?_
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rfl

/-! #### Mathematical characterization of `verify` on decoded inputs -/

private def StepRel (i : VehicleSchedulingOnTreeInstance) (s₁ s₂ : Stop) : Prop :=
  let n := i.1.length + 1
  s₁.1 + 1 = s₂.1 ∧ s₁.2.1 < n ∧ s₂.2.1 < n ∧
    ((0 < s₂.2.1 ∧ (i.1.getD (s₂.2.1 - 1) (0, 0, 0)).1 = s₁.2.1 ∧
        s₁.2.2 + (i.1.getD (s₂.2.1 - 1) (0, 0, 0)).2.1 = s₂.2.2) ∨
     (0 < s₁.2.1 ∧ (i.1.getD (s₁.2.1 - 1) (0, 0, 0)).1 = s₂.2.1 ∧
        s₁.2.2 + (i.1.getD (s₁.2.1 - 1) (0, 0, 0)).2.2 = s₂.2.2))

private def ValidLeg (i : VehicleSchedulingOnTreeInstance) (leg : Leg) : Prop :=
  let (u, v, cost, len, mid) := leg
  let n := i.1.length + 1
  let full := (0, u, 0) :: (mid ++ [(len, v, cost)])
  u < n ∧ v < n ∧
    ((u = v ∧ cost = 0) ∨
      (List.Forall₂ (StepRel i) ((0, u, 0) :: mid) (mid ++ [(len, v, cost)]) ∧
        ∀ s₁ ∈ full, ∀ s₂ ∈ full, s₁.1 = s₂.1 ∨ s₁.2.1 ≠ s₂.2.1))

private def Accept (i : VehicleSchedulingOnTreeInstance) (c : Cert) : Prop :=
  let (n, seq, ord, inv, starts, leg0, midLegs, legLast) := c
  List.Forall₂ (fun a b => a + 1 = b) (0 :: seq) (seq ++ [n]) ∧
    List.Forall₂ (fun e kp1 => e.1 < kp1) i.1 seq ∧
    (0 :: seq).length = i.2.1.length ∧
    0 < i.2.2 ∧
    List.Forall₂ (fun k u => u < n ∧ inv.getD u 0 = k) (0 :: seq) ord ∧
    List.Forall₂ (fun v k => k < n ∧ ord.getD k 0 = v) (0 :: seq) inv ∧
    List.Forall₂ (fun task s => task.1 ≤ s) i.2.1 starts ∧
    leg0.1 = 0 ∧
    legLast.2.1 = 0 ∧
    List.Forall₂ (fun leg u => leg.1 = u) (midLegs ++ [legLast]) ord ∧
    List.Forall₂ (fun leg v => leg.2.1 = v) (leg0 :: midLegs) ord ∧
    leg0.2.2.1 ≤ starts.getD leg0.2.1 0 ∧
    (∀ leg ∈ midLegs,
      starts.getD leg.1 0 + handling i leg.1 + leg.2.2.1 ≤ starts.getD leg.2.1 0) ∧
    starts.getD legLast.1 0 + handling i legLast.1 + legLast.2.2.1 ≤ i.2.2 ∧
    ValidLeg i leg0 ∧
    (∀ leg ∈ midLegs, ValidLeg i leg) ∧
    ValidLeg i legLast

private theorem all2_iff_forall₂ {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Word → Word → Word → Bool} {Q : α → β → Prop} [∀ a b, Decidable (Q a b)]
    {c xs ys : Word} {as : List α} {bs : List β}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (hPQ : ∀ x y a b, bitDecode x = some a → bitDecode y = some b →
      P c x y = decide (Q a b)) :
    all2 P c xs ys = true ↔ List.Forall₂ Q as bs := by
  rw [all2_decode hx hy hPQ, List.forall₂_iff_zip]
  simp [Prod.forall]

private theorem checkStep_iff {e nB s₁B s₂B : Word} {i : VehicleSchedulingOnTreeInstance}
    {s₁ s₂ : Stop} (he : bitDecode e = some i.1) (hn : decodeNat nB = i.1.length + 1)
    (h1 : bitDecode s₁B = some s₁) (h2 : bitDecode s₂B = some s₂) :
    checkStep (delimit e ++ nB) s₁B s₂B = true ↔ StepRel i s₁ s₂ := by
  have hde : bitDecode (dummyEdges e) = some ((0, 0, 0) :: i.1) :=
    bitDecode_list_cons (bitDecode_prod_delimit rfl (bitDecode_prod_delimit rfl rfl)) he
  obtain ⟨hi1, hr1⟩ := decode_pair_fields h1
  obtain ⟨ha, ht1⟩ := decode_pair_fields hr1
  obtain ⟨hi2, hr2⟩ := decode_pair_fields h2
  obtain ⟨hb, ht2⟩ := decode_pair_fields hr2
  simp only [checkStep, firstFrame_delimit, afterFrame_delimit, hn,
    Option.some.inj hi1, Option.some.inj ha, Option.some.inj ht1,
    Option.some.inj hi2, Option.some.inj hb, Option.some.inj ht2,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, StepRel, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hlt_a => and_congr_right fun hlt_b => ?_
  have hfb : bitDecode (frameAt (firstFrame (afterFrame s₂B)) (dummyEdges e)) =
      some (((0, 0, 0) :: i.1).getD s₂.2.1 (0, 0, 0)) := by
    have hlt' : decodeNat (firstFrame (afterFrame s₂B)) < ((0, 0, 0) :: i.1).length := by
      rw [Option.some.inj hb]; simpa using hlt_b
    have hf := frameAt_decode hde hlt'
    rw [← List.getD_eq_getElem _ (0, 0, 0) hlt', Option.some.inj hb] at hf
    exact hf
  have hfa : bitDecode (frameAt (firstFrame (afterFrame s₁B)) (dummyEdges e)) =
      some (((0, 0, 0) :: i.1).getD s₁.2.1 (0, 0, 0)) := by
    have hlt' : decodeNat (firstFrame (afterFrame s₁B)) < ((0, 0, 0) :: i.1).length := by
      rw [Option.some.inj ha]; simpa using hlt_a
    have hf := frameAt_decode hde hlt'
    rw [← List.getD_eq_getElem _ (0, 0, 0) hlt', Option.some.inj ha] at hf
    exact hf
  refine or_congr (and_congr_right fun hb0 => ?_) (and_congr_right fun ha0 => ?_)
  · have hgb : ((0, 0, 0) :: i.1).getD s₂.2.1 (0, 0, 0) = i.1.getD (s₂.2.1 - 1) (0, 0, 0) := by
      cases h : s₂.2.1 with
      | zero => rw [h] at hb0; omega
      | succ k => simp
    rw [hgb] at hfb
    obtain ⟨hfb1, hfbr⟩ := decode_pair_fields hfb
    obtain ⟨hfb2, -⟩ := decode_pair_fields hfbr
    rw [Option.some.inj hfb1, Option.some.inj hfb2]
    rfl
  · have hga : ((0, 0, 0) :: i.1).getD s₁.2.1 (0, 0, 0) = i.1.getD (s₁.2.1 - 1) (0, 0, 0) := by
      cases h : s₁.2.1 with
      | zero => rw [h] at ha0; omega
      | succ k => simp
    rw [hga] at hfa
    obtain ⟨hfa1, hfar⟩ := decode_pair_fields hfa
    obtain ⟨-, hfa3⟩ := decode_pair_fields hfar
    rw [Option.some.inj hfa1, Option.some.inj hfa3]
    rfl

private theorem checkLeg_iff {e nB legB : Word} {i : VehicleSchedulingOnTreeInstance} {leg : Leg}
    (he : bitDecode e = some i.1) (hn : decodeNat nB = i.1.length + 1)
    (hleg : bitDecode legB = some leg) :
    checkLeg (delimit e ++ nB) legB = true ↔ ValidLeg i leg := by
  classical
  obtain ⟨u, v, cost, len, mid⟩ := leg
  obtain ⟨hu, hr1⟩ := decode_pair_fields hleg
  obtain ⟨hv, hr2⟩ := decode_pair_fields hr1
  obtain ⟨hcost, hr3⟩ := decode_pair_fields hr2
  obtain ⟨hlen, hmid⟩ := decode_pair_fields hr3
  have hsStart : bitDecode (delimit [] ++ (delimit (firstFrame legB) ++ [])) =
      some ((0, u, 0) : Stop) :=
    bitDecode_prod_delimit rfl (bitDecode_prod_delimit hu rfl)
  have hsEnd : bitDecode (delimit (firstFrame (afterFrame (afterFrame (afterFrame legB)))) ++
      (delimit (firstFrame (afterFrame legB)) ++ firstFrame (afterFrame (afterFrame legB)))) =
      some ((len, v, cost) : Stop) :=
    bitDecode_prod_delimit hlen (bitDecode_prod_delimit hv hcost)
  have hleft : bitDecode (delimit (delimit [] ++ (delimit (firstFrame legB) ++ [])) ++
      afterFrame (afterFrame (afterFrame (afterFrame legB)))) = some ((0, u, 0) :: mid) :=
    bitDecode_list_cons hsStart hmid
  have hright : bitDecode (afterFrame (afterFrame (afterFrame (afterFrame legB))) ++
      delimit (delimit (firstFrame (afterFrame (afterFrame (afterFrame legB)))) ++
        (delimit (firstFrame (afterFrame legB)) ++ firstFrame (afterFrame (afterFrame legB))))) =
      some (mid ++ [(len, v, cost)]) :=
    bitDecode_list_snoc hmid hsEnd
  let full : List Stop := (0, u, 0) :: (mid ++ [(len, v, cost)])
  have hall : bitDecode (delimit (delimit [] ++ (delimit (firstFrame legB) ++ [])) ++
      (afterFrame (afterFrame (afterFrame (afterFrame legB))) ++
        delimit (delimit (firstFrame (afterFrame (afterFrame (afterFrame legB)))) ++
          (delimit (firstFrame (afterFrame legB)) ++ firstFrame (afterFrame (afterFrame legB)))))) =
      some full :=
    bitDecode_list_cons hsStart hright
  simp only [checkLeg, afterFrame_delimit, hn,
    Option.some.inj hu, Option.some.inj hv, Option.some.inj hcost,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ValidLeg, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr Iff.rfl (and_congr ?_ ?_)
  · exact all2_iff_forall₂ hleft hright fun _ _ _ _ h1 h2 =>
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact checkStep_iff he hn h1 h2)
  · rw [allF_decode hall (Q := fun s₁ =>
        full.all fun s₂ => decide (s₁.1 = s₂.1 ∨ s₁.2.1 ≠ s₂.2.1))]
    · simp only [List.all_eq_true, decide_eq_true_eq]; rfl
    · intro b s₁ hb
      obtain ⟨h1, hr⟩ := decode_pair_fields hb
      obtain ⟨hv1, -⟩ := decode_pair_fields hr
      rw [allF_decode hall (Q := fun s₂ => decide (s₁.1 = s₂.1 ∨ s₁.2.1 ≠ s₂.2.1))]
      intro b' s₂ hb'
      obtain ⟨h2, hr'⟩ := decode_pair_fields hb'
      obtain ⟨hv2, -⟩ := decode_pair_fields hr'
      simp [checkDiffVertex, Option.some.inj h1, Option.some.inj hv1,
        Option.some.inj h2, Option.some.inj hv2]

private theorem seq_eq_range_tail {a n : ℕ} {seq : List ℕ}
    (h : List.Forall₂ (fun x y => x + 1 = y) (a :: seq) (seq ++ [n])) :
    n = a + seq.length + 1 ∧ a :: seq = (List.range (seq.length + 1)).map (a + ·) := by
  induction seq generalizing a with
  | nil =>
    cases h with
    | cons hab _ => exact ⟨by simp; omega, by simp⟩
  | cons b seq ih =>
    cases h with
    | cons hab hrest =>
      obtain ⟨hn, hseq⟩ := ih hrest
      refine ⟨by simp; omega, ?_⟩
      change a :: b :: seq = (List.range (seq.length + 1 + 1)).map (a + ·)
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hseq]
      simp only [add_zero, List.cons.injEq, true_and]
      exact List.map_congr_left fun k _ => by dsimp; omega

private theorem decodeNat_frameAt {xs : Word} {l : List ℕ}
    (h : bitDecode (α := List ℕ) xs = some l) (j : Word) :
    decodeNat (frameAt j xs) = l.getD (decodeNat j) 0 := by
  by_cases hlt : decodeNat j < l.length
  · rw [List.getD_eq_getElem _ _ hlt]
    exact Option.some.inj (frameAt_decode h hlt)
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl : bs.length = l.length := (length_eq_of_mapM_eq_some _ hm).symm
    have hge : l.length ≤ decodeNat j := le_of_not_gt hlt
    simp only [frameAt, hb, List.getD_eq_default _ _ hge, List.getD_eq_default _ _ (hl ▸ hge)]
    rfl

private theorem decodeNat_afterFrame_frameAt {xs : Word} {l : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) xs = some l) (j : Word) :
    decodeNat (afterFrame (frameAt j xs)) = (l.getD (decodeNat j) (0, 0)).2 := by
  by_cases hlt : decodeNat j < l.length
  · rw [List.getD_eq_getElem _ _ hlt]
    exact Option.some.inj (decode_pair_fields (frameAt_decode h hlt)).2
  · obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl : bs.length = l.length := (length_eq_of_mapM_eq_some _ hm).symm
    have hge : l.length ≤ decodeNat j := le_of_not_gt hlt
    simp only [frameAt, hb, List.getD_eq_default _ _ hge, List.getD_eq_default _ _ (hl ▸ hge)]
    rfl

private theorem verify_iff {x w : Word} {i : VehicleSchedulingOnTreeInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Accept i c := by
  classical
  obtain ⟨e, t, K⟩ := i
  obtain ⟨n, seq, ord, inv, starts, leg0, midLegs, legLast⟩ := c
  obtain ⟨he, hxr⟩ := decode_pair_fields hx
  obtain ⟨ht, hK⟩ := decode_pair_fields hxr
  obtain ⟨hn, hw1⟩ := decode_pair_fields hw
  obtain ⟨hseq, hw2⟩ := decode_pair_fields hw1
  obtain ⟨hord, hw3⟩ := decode_pair_fields hw2
  obtain ⟨hinv, hw4⟩ := decode_pair_fields hw3
  obtain ⟨hstarts, hw5⟩ := decode_pair_fields hw4
  obtain ⟨hleg0, hw6⟩ := decode_pair_fields hw5
  obtain ⟨hmidLegs, hlegLast⟩ := decode_pair_fields hw6
  have hverts : bitDecode (delimit [] ++ firstFrame (afterFrame w)) = some (0 :: seq) :=
    bitDecode_list_cons rfl hseq
  have hseqEnd : bitDecode (firstFrame (afterFrame w) ++ delimit (firstFrame w)) =
      some (seq ++ [n]) := bitDecode_list_snoc hseq hn
  have hlegsOut : bitDecode (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame w)))))) ++ delimit (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame (afterFrame w)))))))) = some (midLegs ++ [legLast]) :=
    bitDecode_list_snoc hmidLegs hlegLast
  have hlegsIn : bitDecode (delimit (firstFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame w)))))) ++ firstFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame w))))))) = some (leg0 :: midLegs) :=
    bitDecode_list_cons hleg0 hmidLegs
  have hc1 : all2 (fun _ a b => decide (decodeNat a + 1 = decodeNat b)) []
      (delimit [] ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame w) ++ delimit (firstFrame w)) = true ↔
      List.Forall₂ (fun a b => a + 1 = b) (0 :: seq) (seq ++ [n]) :=
    all2_iff_forall₂ hverts hseqEnd fun _ _ _ _ ha hb => by
      simp [Option.some.inj ha, Option.some.inj hb]
  have hc2 : all2 (fun _ edge kp1 => decide (decodeNat (firstFrame edge) < decodeNat kp1)) []
      (firstFrame x) (firstFrame (afterFrame w)) = true ↔
      List.Forall₂ (fun edge kp1 => edge.1 < kp1) e seq :=
    all2_iff_forall₂ he hseq fun _ _ _ _ ha hb => by
      have ha1 := (decode_pair_fields ha).1
      simp [Option.some.inj ha1, Option.some.inj hb]
  have hc3 : all2 (fun _ _ _ => true) []
      (delimit [] ++ firstFrame (afterFrame w)) (firstFrame (afterFrame x)) = true ↔
      (0 :: seq).length = t.length := by
    rw [all2_decode hverts ht (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
    simp
  have hc5 : all2 (fun c k u => decide (decodeNat u < decodeNat (firstFrame c)) &&
      decide (decodeNat (frameAt u (afterFrame c)) = decodeNat k))
      (delimit (firstFrame w) ++ firstFrame (afterFrame (afterFrame (afterFrame w))))
      (delimit [] ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) = true ↔
      List.Forall₂ (fun k u => u < n ∧ inv.getD u 0 = k) (0 :: seq) ord :=
    all2_iff_forall₂ hverts hord fun _ _ _ _ ha hb => by
      simp [Option.some.inj hn, Option.some.inj ha, Option.some.inj hb,
        decodeNat_frameAt hinv]
  have hc6 : all2 (fun c v k => decide (decodeNat k < decodeNat (firstFrame c)) &&
      decide (decodeNat (frameAt k (afterFrame c)) = decodeNat v))
      (delimit (firstFrame w) ++ firstFrame (afterFrame (afterFrame w)))
      (delimit [] ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) = true ↔
      List.Forall₂ (fun v k => k < n ∧ ord.getD k 0 = v) (0 :: seq) inv :=
    all2_iff_forall₂ hverts hinv fun _ _ _ _ ha hb => by
      simp [Option.some.inj hn, Option.some.inj ha, Option.some.inj hb,
        decodeNat_frameAt hord]
  have hc7 : all2 (fun _ task s => !decide (decodeNat s < decodeNat (firstFrame task))) []
      (firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) = true ↔
      List.Forall₂ (fun task s => task.1 ≤ s) t starts :=
    all2_iff_forall₂ ht hstarts fun _ _ _ _ ha hb => by
      have ha1 := (decode_pair_fields ha).1
      rw [Bool.eq_iff_iff]
      simp [Option.some.inj ha1, Option.some.inj hb]
  have hc10 : all2 (fun _ leg u => decide (decodeNat (firstFrame leg) = decodeNat u)) [] _ _ =
      true ↔ List.Forall₂ (fun leg u => leg.1 = u) (midLegs ++ [legLast]) ord :=
    all2_iff_forall₂ hlegsOut hord fun _ _ _ _ ha hb => by
      have ha1 := (decode_pair_fields ha).1
      simp [Option.some.inj ha1, Option.some.inj hb]
  have hc11 : all2 (fun _ leg v =>
      decide (decodeNat (firstFrame (afterFrame leg)) = decodeNat v)) [] _ _ = true ↔
      List.Forall₂ (fun leg v => leg.2.1 = v) (leg0 :: midLegs) ord :=
    all2_iff_forall₂ hlegsIn hord fun _ _ _ _ ha hb => by
      have ha2 := (decode_pair_fields (decode_pair_fields ha).2).1
      simp [Option.some.inj ha2, Option.some.inj hb]
  have hleg0_u := (decode_pair_fields hleg0).1
  have hleg0_v := (decode_pair_fields (decode_pair_fields hleg0).2).1
  have hleg0_c := (decode_pair_fields (decode_pair_fields (decode_pair_fields hleg0).2).2).1
  have hlegL_u := (decode_pair_fields hlegLast).1
  have hlegL_v := (decode_pair_fields (decode_pair_fields hlegLast).2).1
  have hlegL_c := (decode_pair_fields (decode_pair_fields (decode_pair_fields hlegLast).2).2).1
  have hc13 : allF checkMidTime
      (delimit (firstFrame (afterFrame x)) ++
        firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))))) =
      true ↔ ∀ leg ∈ midLegs,
        starts.getD leg.1 0 + handling (e, t, K) leg.1 + leg.2.2.1 ≤ starts.getD leg.2.1 0 := by
    rw [allF_decode hmidLegs (Q := fun leg =>
        decide (starts.getD leg.1 0 + handling (e, t, K) leg.1 + leg.2.2.1 ≤
          starts.getD leg.2.1 0))]
    · simp
    · intro b leg hb
      have hbu := (decode_pair_fields hb).1
      have hbv := (decode_pair_fields (decode_pair_fields hb).2).1
      have hbc := (decode_pair_fields (decode_pair_fields (decode_pair_fields hb).2).2).1
      rw [Bool.eq_iff_iff]
      simp [checkMidTime, decodeNat_frameAt hstarts, decodeNat_afterFrame_frameAt ht,
        Option.some.inj hbu, Option.some.inj hbv, Option.some.inj hbc, handling]
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, hc1, hc2, hc3, hc5,
    hc6, hc7, hc10, hc11, hc13, decodeNat_frameAt hstarts, decodeNat_afterFrame_frameAt ht,
    Option.some.inj hK, Option.some.inj hleg0_u, Option.some.inj hleg0_v, Option.some.inj hleg0_c,
    Option.some.inj hlegL_u, Option.some.inj hlegL_v, Option.some.inj hlegL_c,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_lt, Accept, handling,
    and_assoc]
  refine and_congr_right fun hseqR => and_congr_right fun hwfE =>
    and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have hn_eq : decodeNat (firstFrame w) = e.length + 1 := by
    rw [Option.some.inj hn]
    have := (seq_eq_range_tail hseqR).1
    have := hwfE.length_eq
    omega
  refine and_congr (checkLeg_iff he hn_eq hleg0) (and_congr ?_ (checkLeg_iff he hn_eq hlegLast))
  rw [allF_decode hmidLegs (Q := fun leg => decide (ValidLeg (e, t, K) leg))]
  · simp
  · intro b leg hb
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact checkLeg_iff he hn_eq hb)

/-! #### Soundness of the certificate -/

private theorem stepRel_walk {i : VehicleSchedulingOnTreeInstance} (hwf : WellFormed i)
    {s₁ s₂ : Stop} (h : StepRel i s₁ s₂) :
    ∃ (ha : s₁.2.1 < i.1.length + 1) (hb : s₂.2.1 < i.1.length + 1),
      (Graph i).Adj ⟨s₁.2.1, ha⟩ ⟨s₂.2.1, hb⟩ ∧
      s₁.2.2 + travel i s₁.2.1 s₂.2.1 = s₂.2.2 := by
  obtain ⟨-, ha, hb, hfwd | hbwd⟩ := h
  · obtain ⟨hb0, hp, ht⟩ := hfwd
    have hlt : s₂.2.1 - 1 < i.1.length := by omega
    have hle : s₁.2.1 ≤ s₂.2.1 - 1 := hp ▸ hwf.1 (s₂.2.1 - 1) hlt
    have hne : (⟨s₁.2.1, ha⟩ : Fin (i.1.length + 1)) ≠ ⟨s₂.2.1, hb⟩ := fun he => by
      have hv := congrArg Fin.val he; change s₁.2.1 = s₂.2.1 at hv; omega
    refine ⟨ha, hb, ?_, ?_⟩
    · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨hne, .inl ?_⟩
      rw [List.mem_iff_getElem]
      refine ⟨s₂.2.1 - 1, by simpa using hlt, ?_⟩
      simp only [List.getElem_mapIdx, Prod.mk.injEq]
      refine ⟨?_, by omega⟩
      rw [← List.getD_eq_getElem _ (0, 0, 0) hlt, hp]
    · simp only [travel, hb0, hp, and_self, ↓reduceIte, ht]
  · obtain ⟨ha0, hp, ht⟩ := hbwd
    have hlt : s₁.2.1 - 1 < i.1.length := by omega
    have hle : s₂.2.1 ≤ s₁.2.1 - 1 := hp ▸ hwf.1 (s₁.2.1 - 1) hlt
    have hne : (⟨s₁.2.1, ha⟩ : Fin (i.1.length + 1)) ≠ ⟨s₂.2.1, hb⟩ := fun he => by
      have hv := congrArg Fin.val he; change s₁.2.1 = s₂.2.1 at hv; omega
    refine ⟨ha, hb, ?_, ?_⟩
    · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      refine ⟨hne, .inr ?_⟩
      rw [List.mem_iff_getElem]
      refine ⟨s₁.2.1 - 1, by simpa using hlt, ?_⟩
      simp only [List.getElem_mapIdx, Prod.mk.injEq]
      refine ⟨?_, by omega⟩
      rw [← List.getD_eq_getElem _ (0, 0, 0) hlt, hp]
    · have hnotfwd : ¬ (0 < s₂.2.1 ∧ (i.1.getD (s₂.2.1 - 1) (0, 0, 0)).1 = s₁.2.1) := by
        rintro ⟨hb0, hpb⟩
        have := hwf.1 (s₂.2.1 - 1) (by omega)
        omega
      simp only [travel, hnotfwd, ↓reduceIte, ht]

private theorem chain_walk {i : VehicleSchedulingOnTreeInstance} (hwf : WellFormed i)
    (mid : List Stop) (s₀ sE : Stop)
    (h : List.Forall₂ (StepRel i) (s₀ :: mid) (mid ++ [sE])) :
    ∃ (ha : s₀.2.1 < i.1.length + 1) (hb : sE.2.1 < i.1.length + 1)
      (p : (Graph i).Walk ⟨s₀.2.1, ha⟩ ⟨sE.2.1, hb⟩),
      s₀.2.2 + pathTime i p = sE.2.2 ∧
      p.support.map Fin.val = (s₀ :: (mid ++ [sE])).map (fun s => s.2.1) ∧
      ((s₀ :: (mid ++ [sE])).map Prod.fst).Nodup := by
  induction mid generalizing s₀ with
  | nil =>
    cases h with
    | cons h1 _ =>
      obtain ⟨ha, hb, hadj, ht⟩ := stepRel_walk hwf h1
      refine ⟨ha, hb, .cons hadj .nil, ?_, ?_, ?_⟩
      · simp [pathTime, ht]
      · simp
      · have hidx : s₀.1 + 1 = sE.1 := h1.1
        simp [show s₀.1 ≠ sE.1 by omega]
  | cons s₁ mid ih =>
    cases h with
    | cons hstep hrest =>
      obtain ⟨ha, hc, hadj, ht⟩ := stepRel_walk hwf hstep
      obtain ⟨hc', hb, p, hpt, hsupp, hnd⟩ := ih s₁ hrest
      have hcc : (⟨s₁.2.1, hc⟩ : Fin (i.1.length + 1)) = ⟨s₁.2.1, hc'⟩ := rfl
      rw [hcc] at hadj
      refine ⟨ha, hb, .cons hadj p, ?_, ?_, ?_⟩
      · change s₀.2.2 + (travel i s₀.2.1 s₁.2.1 + pathTime i p) = sE.2.2
        omega
      · simp [hsupp]
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        have hgt : ∀ s ∈ s₁ :: (mid ++ [sE]), s₁.1 ≤ s.1 := by
          clear ih hcc hadj ht hpt hsupp hnd hstep ha hc hc' hb p
          induction mid generalizing s₁ with
          | nil =>
            cases hrest with
            | cons hr _ =>
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact le_rfl
              · rw [List.mem_singleton.mp hs]; have hr1 : s₁.1 + 1 = sE.1 := hr.1; omega
          | cons s₂ mid ih2 =>
            cases hrest with
            | cons hr1 hr2 =>
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact le_rfl
              · have := ih2 s₂ hr2 s hs
                have h12 : s₁.1 + 1 = s₂.1 := hr1.1
                omega
        intro hmem
        obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hmem
        have := hgt s hs
        have h01 : s₀.1 + 1 = s₁.1 := hstep.1
        omega

private theorem walk_cast {i : VehicleSchedulingOnTreeInstance}
    {u u' v v' : Fin (i.1.length + 1)} (hu : u = u') (hv : v = v')
    (p : (Graph i).Walk u v) :
    ∃ q : (Graph i).Walk u' v', (q.IsPath ↔ p.IsPath) ∧ pathTime i q = pathTime i p := by
  subst hu hv; exact ⟨p, Iff.rfl, rfl⟩

private theorem nodup_map_of_nodup_key {α β γ : Type} (l : List α) (f : α → β) (g : α → γ)
    (hf : (l.map f).Nodup) (h : ∀ x ∈ l, ∀ y ∈ l, f x = f y ∨ g x ≠ g y) :
    (l.map g).Nodup := by
  rw [List.nodup_iff_injective_get] at hf ⊢
  intro i j hij
  simp only [List.get_eq_getElem, List.getElem_map] at hij
  have hi : i.val < l.length := by simpa using i.isLt
  have hj : j.val < l.length := by simpa using j.isLt
  rcases h l[i.val] (List.getElem_mem hi) l[j.val] (List.getElem_mem hj) with he | hne
  · have hfe : (l.map f).get ⟨i.val, by simpa using hi⟩ =
        (l.map f).get ⟨j.val, by simpa using hj⟩ := by simp [he]
    have := congrArg Fin.val (hf hfe)
    exact Fin.ext this
  · exact (hne hij).elim

private theorem validLeg_sound {i : VehicleSchedulingOnTreeInstance} (hwf : WellFormed i)
    {leg : Leg} (h : ValidLeg i leg) :
    ∃ (hu : leg.1 < i.1.length + 1) (hv : leg.2.1 < i.1.length + 1)
      (p : (Graph i).Walk ⟨leg.1, hu⟩ ⟨leg.2.1, hv⟩),
      p.IsPath ∧ pathTime i p = leg.2.2.1 := by
  obtain ⟨u, v, cost, len, mid⟩ := leg
  obtain ⟨hu, hv, ⟨rfl, rfl⟩ | ⟨hchain, hdiff⟩⟩ := h
  · exact ⟨hu, hv, .nil, .nil, rfl⟩
  · obtain ⟨hu', hv', p, hpt, hsupp, hnd⟩ := chain_walk hwf mid (0, u, 0) (len, v, cost) hchain
    refine ⟨hu', hv', p, ?_, by simpa using hpt⟩
    rw [SimpleGraph.Walk.isPath_def]
    have hnodup_val : (p.support.map Fin.val).Nodup := by
      rw [hsupp]
      exact nodup_map_of_nodup_key _ Prod.fst (fun s => s.2.1) hnd hdiff
    exact List.Nodup.of_map Fin.val hnodup_val

private theorem accept_sound {i : VehicleSchedulingOnTreeInstance} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ VehicleSchedulingOnTreeFeasible i := by
  obtain ⟨n, seq, ord, inv, starts, leg0, midLegs, legLast⟩ := c
  obtain ⟨hseqR, hwfE, hlenT, hK, hbij1, hbij2, hrel, hleg0u, hlegLv, hlegsOut, hlegsIn,
    ht0, htMid, htL, hv0, hvMid, hvL⟩ := h
  obtain ⟨hn_eq, hverts_eq⟩ := seq_eq_range_tail hseqR
  have hseq_len : seq.length = i.1.length := hwfE.length_eq.symm
  have hn_val : n = i.1.length + 1 := by omega
  have hverts_range : 0 :: seq = List.range (i.1.length + 1) := by
    rw [hverts_eq, hseq_len]
    simp
  have hwf : WellFormed i := by
    refine ⟨fun k hk => ?_, ?_, hK⟩
    · have hk' : k < seq.length := by omega
      have hrelk := List.forall₂_iff_get.mp hwfE |>.2 k hk hk'
      have hseqk : seq[k] = k + 1 := by
        have hget := congrArg (fun l => l[k + 1]?) hverts_range
        rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hk',
          List.getElem?_range (by omega)] at hget
        exact Option.some.inj hget
      rw [List.getD_eq_getElem _ _ hk]
      simp only [List.get_eq_getElem] at hrelk
      omega
    · simp [hseq_len] at hlenT
      exact hlenT.symm
  have hord_len : ord.length = i.1.length + 1 := by
    have := hbij1.length_eq; simp [hseq_len] at this; exact this.symm
  have hinv_len : inv.length = i.1.length + 1 := by
    have := hbij2.length_eq; simp [hseq_len] at this; exact this.symm
  have hstarts_len : starts.length = i.1.length + 1 := by
    have := hrel.length_eq; rw [hwf.2.1] at this; exact this.symm
  have hord_lt (k : Fin (i.1.length + 1)) : k.val < ord.length := by rw [hord_len]; exact k.isLt
  have hinv_lt (v : Fin (i.1.length + 1)) : v.val < inv.length := by rw [hinv_len]; exact v.isLt
  have hord_prop (k : Fin (i.1.length + 1)) :
      ord[k.val]'(hord_lt k) < i.1.length + 1 ∧
        inv.getD (ord[k.val]'(hord_lt k)) 0 = k.val := by
    have hk : k.val < (0 :: seq).length := by simp [hseq_len]; omega
    have h1 := (List.forall₂_iff_get.mp hbij1).2 k.val hk (hord_lt k)
    have hvk : (0 :: seq)[k.val]'hk = k.val := by
      have hq := congrArg (fun l => l[k.val]?) hverts_range
      rw [List.getElem?_eq_getElem hk, List.getElem?_range k.isLt] at hq
      exact Option.some.inj hq
    simp only [List.get_eq_getElem, hvk, hn_val] at h1
    exact h1
  have hinv_prop (v : Fin (i.1.length + 1)) :
      inv[v.val]'(hinv_lt v) < i.1.length + 1 ∧
        ord.getD (inv[v.val]'(hinv_lt v)) 0 = v.val := by
    have hv : v.val < (0 :: seq).length := by simp [hseq_len]; omega
    have h1 := (List.forall₂_iff_get.mp hbij2).2 v.val hv (hinv_lt v)
    have hvv : (0 :: seq)[v.val]'hv = v.val := by
      have hq := congrArg (fun l => l[v.val]?) hverts_range
      rw [List.getElem?_eq_getElem hv, List.getElem?_range v.isLt] at hq
      exact Option.some.inj hq
    simp only [List.get_eq_getElem, hvv, hn_val] at h1
    exact h1
  let π : Fin (i.1.length + 1) ≃ Fin (i.1.length + 1) :=
    { toFun := fun k => ⟨ord[k.val]'(hord_lt k), (hord_prop k).1⟩
      invFun := fun v => ⟨inv[v.val]'(hinv_lt v), (hinv_prop v).1⟩
      left_inv := fun k => Fin.ext (by
        have hlt : ord[k.val]'(hord_lt k) < inv.length := by rw [hinv_len]; exact (hord_prop k).1
        have h2 := (hord_prop k).2
        rwa [List.getD_eq_getElem _ _ hlt] at h2)
      right_inv := fun v => Fin.ext (by
        have hlt : inv[v.val]'(hinv_lt v) < ord.length := by rw [hord_len]; exact (hinv_prop v).1
        have h2 := (hinv_prop v).2
        rwa [List.getD_eq_getElem _ _ hlt] at h2) }
  let S (v : Fin (i.1.length + 1)) : ℕ := starts.getD v.val 0
  have hmid_len : midLegs.length = i.1.length := by
    have := hlegsIn.length_eq
    simp only [List.length_cons, hord_len, Nat.add_right_cancel_iff] at this
    exact this
  refine ⟨hwf, π, S, ?_, ?_, ?_, ?_⟩
  · intro v
    have h1 := (List.forall₂_iff_get.mp hrel).2 v.val (by rw [hwf.2.1]; exact v.isLt) (by omega)
    simp only [List.get_eq_getElem] at h1
    change (i.2.1.getD v.val (0, 0)).1 ≤ starts.getD v.val 0
    rw [List.getD_eq_getElem _ _ (by rw [hwf.2.1]; exact v.isLt),
      List.getD_eq_getElem _ _ (by omega)]
    exact h1
  · obtain ⟨hu, hv, p, hp, hpt⟩ := validLeg_sound hwf hv0
    have hleg0v : leg0.2.1 = (π 0).val := by
      have h1 := (List.forall₂_iff_get.mp hlegsIn).2 0 (by simp) (by omega)
      simpa [π] using h1
    obtain ⟨q, hqp, hqt⟩ := walk_cast (u' := 0) (v' := π 0) (Fin.ext hleg0u) (Fin.ext hleg0v) p
    exact ⟨q, hqp.mpr hp, by rw [hqt, hpt]; simpa [S, hleg0v] using ht0⟩
  · intro k hk
    have hk_mid : k.val < midLegs.length := by omega
    let leg := midLegs[k.val]'hk_mid
    obtain ⟨hu, hv, p, hp, hpt⟩ := validLeg_sound hwf (hvMid leg (List.getElem_mem hk_mid))
    have hlu : leg.1 = (π k).val := by
      have h1 := (List.forall₂_iff_get.mp hlegsOut).2 k.val (by simp [hmid_len]; omega) (by omega)
      simp only [List.get_eq_getElem, List.getElem_append_left hk_mid] at h1
      exact h1
    have hlv : leg.2.1 = (π ⟨k.val + 1, hk⟩).val := by
      have h1 := (List.forall₂_iff_get.mp hlegsIn).2 (k.val + 1)
        (by simp [hmid_len]; omega) (by omega)
      simpa [leg, π] using h1
    obtain ⟨q, hqp, hqt⟩ := walk_cast (u' := π k) (v' := π ⟨k.val + 1, hk⟩)
      (Fin.ext hlu) (Fin.ext hlv) p
    refine ⟨q, hqp.mpr hp, ?_⟩
    rw [hqt, hpt]
    have ht := htMid leg (List.getElem_mem hk_mid)
    simpa [S, hlu, hlv] using ht
  · obtain ⟨hu, hv, p, hp, hpt⟩ := validLeg_sound hwf hvL
    have hlu : legLast.1 = (π (Fin.last i.1.length)).val := by
      have h1 := (List.forall₂_iff_get.mp hlegsOut).2 i.1.length
        (by simp [hmid_len]) (by omega)
      simp only [List.get_eq_getElem] at h1
      rw [List.getElem_append_right (by omega)] at h1
      simp only [hmid_len, Nat.sub_self, List.getElem_cons_zero] at h1
      exact h1
    obtain ⟨q, hqp, hqt⟩ := walk_cast (u' := π (Fin.last i.1.length)) (v' := 0)
      (Fin.ext hlu) (Fin.ext hlegLv) p
    refine ⟨q, hqp.mpr hp, ?_⟩
    rw [hqt, hpt]
    simpa [S, hlu] using htL

/-! #### Completeness and polynomial certificate size bound -/

private def stopBound {R : Type} [Semiring R] (M : R) : R :=
  5 * M + 2

private def legBound {R : Type} [Semiring R] (M : R) : R :=
  8 * M + 4 + M * (2 * stopBound M + 1)

private def certBound {R : Type} [Semiring R] (M : R) : R :=
  2 * M + 1 + 4 * (2 * (M * (2 * M + 1)) + 1) +
    (2 * legBound M + 1) + (2 * (M * (2 * legBound M + 1)) + 1) + legBound M

private theorem encode_list_budget {α : Type} [BitstringEncoding α] {l : List α} {n b : ℕ}
    (hn : l.length ≤ n) (hb : ∀ a ∈ l, (bitEncode a).length ≤ b) :
    (bitEncode l).length ≤ n * (2 * b + 1) := by
  induction l generalizing n with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have ha := hb a (List.mem_cons_self ..)
      have ht := ih (n := n) (by simpa using hn) fun x hx => hb x (List.mem_cons_of_mem _ hx)
      change (delimit (bitEncode a) ++ bitEncode l).length ≤ (n + 1) * (2 * b + 1)
      have hmul : (n + 1) * (2 * b + 1) = n * (2 * b + 1) + (2 * b + 1) := Nat.succ_mul n _
      rw [List.length_append, length_delimit, hmul]
      omega

private theorem record_walk {i : VehicleSchedulingOnTreeInstance} (hwf : WellFormed i)
    {M : ℕ} (hn : i.1.length + 1 ≤ M) {u v : Fin (i.1.length + 1)}
    (p : (Graph i).Walk u v) (hp : p.IsPath) (hcost : (pathTime i p).size ≤ M) :
    ∃ leg : Leg, leg.1 = u.val ∧ leg.2.1 = v.val ∧ leg.2.2.1 = pathTime i p ∧
      ValidLeg i leg ∧ (bitEncode leg).length ≤ legBound M := by
  have hstep_rel {a b : Fin (i.1.length + 1)} (hadj : (Graph i).Adj a b) (idx t : ℕ) :
      StepRel i (idx, a.val, t) (idx + 1, b.val, t + travel i a.val b.val) := by
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    refine ⟨rfl, a.isLt, b.isLt, ?_⟩
    rcases hadj.2 with hmem | hmem
    · rw [List.mem_iff_getElem] at hmem
      obtain ⟨k, hk, hpair⟩ := hmem
      simp only [List.length_mapIdx, List.getElem_mapIdx, Prod.mk.injEq] at hk hpair
      have hpa : (i.1.getD (b.val - 1) (0, 0, 0)).1 = a.val := by
        rw [show b.val - 1 = k by omega, List.getD_eq_getElem _ _ hk, hpair.1]
      have hb0 : 0 < b.val := by omega
      left
      refine ⟨hb0, hpa, ?_⟩
      simp only [travel, hb0, hpa, and_self, ↓reduceIte]
    · rw [List.mem_iff_getElem] at hmem
      obtain ⟨k, hk, hpair⟩ := hmem
      simp only [List.length_mapIdx, List.getElem_mapIdx, Prod.mk.injEq] at hk hpair
      have hpb : (i.1.getD (a.val - 1) (0, 0, 0)).1 = b.val := by
        rw [show a.val - 1 = k by omega, List.getD_eq_getElem _ _ hk, hpair.1]
      have ha0 : 0 < a.val := by omega
      have hnotfwd : ¬ (0 < b.val ∧ (i.1.getD (b.val - 1) (0, 0, 0)).1 = a.val) := by
        rintro ⟨hb0, hpa'⟩
        have h1 := hwf.1 (b.val - 1) (by omega)
        have h2 := hwf.1 (a.val - 1) (by omega)
        omega
      right
      refine ⟨ha0, hpb, ?_⟩
      simp only [travel, hnotfwd, ↓reduceIte]
  -- Build the interior stops of a nonempty walk `q` from index `idx` and cumulative time `t`.
  have build : ∀ {a b : Fin (i.1.length + 1)} (q : (Graph i).Walk a b) (idx t : ℕ),
      q.length ≠ 0 →
      ∃ mid : List Stop,
        List.Forall₂ (StepRel i) ((idx, a.val, t) :: mid)
          (mid ++ [(idx + q.length, b.val, t + pathTime i q)]) ∧
        ((idx, a.val, t) :: (mid ++ [(idx + q.length, b.val, t + pathTime i q)])).map
          (fun s => s.2.1) = q.support.map Fin.val ∧
        ((idx, a.val, t) :: (mid ++ [(idx + q.length, b.val, t + pathTime i q)])).map
          Prod.fst = (List.range (q.length + 1)).map (idx + ·) ∧
        mid.length + 1 = q.length ∧
        ∀ s ∈ mid, s.1 ≤ idx + q.length ∧ s.2.1 < i.1.length + 1 ∧ s.2.2 ≤ t + pathTime i q := by
    intro a b q
    induction q with
    | nil => intro _ _ h; exact (h rfl).elim
    | @cons a c b hadj q ih =>
      intro idx t _
      cases q with
      | nil =>
        refine ⟨[], ?_, ?_, ?_, rfl, by simp⟩
        · simpa [pathTime] using hstep_rel hadj idx t
        · simp
        · simp [List.range_succ]
      | @cons _ d _ hadj' q' =>
        obtain ⟨mid', hch', hsupp', hidx', hlen', hbd'⟩ :=
          ih (idx + 1) (t + travel i a.val c.val) (by simp)
        let s₁ : Stop := (idx + 1, c.val, t + travel i a.val c.val)
        have hpt : t + travel i a.val c.val + pathTime i (SimpleGraph.Walk.cons hadj' q') =
            t + pathTime i (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj' q')) := by
          simp [pathTime]; omega
        have hlen_eq : idx + 1 + (SimpleGraph.Walk.cons hadj' q').length =
            idx + (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hadj' q')).length := by
          simp; omega
        rw [hpt, hlen_eq] at hch' hsupp' hidx' hbd'
        refine ⟨s₁ :: mid', List.Forall₂.cons (hstep_rel hadj idx t) hch', ?_, ?_, ?_, ?_⟩
        · simpa [s₁] using hsupp'
        · change idx :: ((idx + 1, c.val, t + travel i a.val c.val) ::
              (mid' ++ [(idx + (SimpleGraph.Walk.cons hadj
                (SimpleGraph.Walk.cons hadj' q')).length, b.val,
                t + pathTime i (SimpleGraph.Walk.cons hadj
                  (SimpleGraph.Walk.cons hadj' q')))])).map Prod.fst = _
          rw [hidx']
          change idx :: (List.range ((SimpleGraph.Walk.cons hadj' q').length + 1)).map
            (idx + 1 + ·) =
            (List.range ((SimpleGraph.Walk.cons hadj' q').length + 2)).map (idx + ·)
          symm
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [add_zero, List.cons.injEq, true_and]
          exact List.map_congr_left fun k _ => by dsimp; omega
        · simp only [List.length_cons, SimpleGraph.Walk.length_cons] at hlen' ⊢; omega
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs
          · refine ⟨by simp [s₁], c.isLt, ?_⟩
            change t + travel i a.val c.val ≤
              t + (travel i a.val c.val + pathTime i (SimpleGraph.Walk.cons hadj' q'))
            omega
          · exact hbd' s hs
  cases hp_len : p.length with
  | zero =>
    have huv : u = v := SimpleGraph.Walk.eq_of_length_eq_zero hp_len
    subst huv
    have hpt0 : pathTime i p = 0 := by
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp_len
    let leg : Leg := (u.val, u.val, 0, 0, [])
    refine ⟨leg, rfl, rfl, hpt0.symm, ⟨u.isLt, u.isLt, .inl ⟨rfl, rfl⟩⟩, ?_⟩
    have hus : u.val.size ≤ M := Nat.size_le.mpr ((u.isLt.trans_le hn).trans Nat.lt_two_pow_self)
    change (delimit (bitEncode u.val) ++ (delimit (bitEncode u.val) ++
      (delimit (bitEncode 0) ++ (delimit (bitEncode 0) ++ bitEncode ([] : List Stop))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      Nat.size_zero, legBound, stopBound]
    change 2 * u.val.size + 1 + (2 * u.val.size + 1 + (2 * 0 + 1 + (2 * 0 + 1 + 0))) ≤ _
    omega
  | succ L =>
    obtain ⟨mid, hch, hsupp, hidx, hmlen, hbd⟩ := build p 0 0 (by omega)
    simp only [Nat.zero_add] at hch hsupp hidx hbd
    let leg : Leg := (u.val, v.val, pathTime i p, p.length, mid)
    have hplen : p.length < i.1.length + 1 := by simpa using hp.length_lt
    have hvalid : ValidLeg i leg := by
      refine ⟨u.isLt, v.isLt, .inr ⟨hch, ?_⟩⟩
      let full : List Stop := (0, u.val, 0) :: (mid ++ [(p.length, v.val, pathTime i p)])
      have hnd_v : (full.map fun s => s.2.1).Nodup := by
        rw [hsupp]
        exact hp.support_nodup.map Fin.val_injective
      intro s₁ hs₁ s₂ hs₂
      by_cases h12 : s₁ = s₂
      · exact .inl (congrArg Prod.fst h12)
      · obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp (show s₁ ∈ full from hs₁)
        obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp (show s₂ ∈ full from hs₂)
        have hkne : k₁ ≠ k₂ := fun h => h12 (by subst h; rfl)
        right
        intro heq
        have hget : (full.map fun s => s.2.1)[k₁]'(by simpa using hk₁) =
            (full.map fun s => s.2.1)[k₂]'(by simpa using hk₂) := by simpa using heq
        exact hkne ((List.Nodup.getElem_inj_iff hnd_v).mp hget)
    have hsize : (bitEncode leg).length ≤ legBound M := by
      have hus : u.val.size ≤ M := Nat.size_le.mpr ((u.isLt.trans_le hn).trans Nat.lt_two_pow_self)
      have hvs : v.val.size ≤ M := Nat.size_le.mpr ((v.isLt.trans_le hn).trans Nat.lt_two_pow_self)
      have hls : p.length.size ≤ M :=
        Nat.size_le.mpr ((hplen.trans_le hn).trans Nat.lt_two_pow_self)
      have hmid_enc : (bitEncode mid).length ≤ M * (2 * stopBound M + 1) := by
        apply encode_list_budget (by omega : mid.length ≤ M)
        intro s hs
        obtain ⟨h1, h2, h3⟩ := hbd s hs
        have hs1 : s.1.size ≤ M :=
          Nat.size_le.mpr (((h1.trans_lt hplen).trans_le hn).trans Nat.lt_two_pow_self)
        have hs2 : s.2.1.size ≤ M := Nat.size_le.mpr ((h2.trans_le hn).trans Nat.lt_two_pow_self)
        have hs3 : s.2.2.size ≤ M := (Nat.size_le_size h3).trans hcost
        change (delimit (bitEncode s.1) ++ (delimit (bitEncode s.2.1) ++ bitEncode s.2.2)).length ≤
          stopBound M
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
          stopBound]
        omega
      change (delimit (bitEncode u.val) ++ (delimit (bitEncode v.val) ++
        (delimit (bitEncode (pathTime i p)) ++ (delimit (bitEncode p.length) ++
          bitEncode mid)))).length ≤ legBound M
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        legBound]
      omega
    exact ⟨leg, rfl, rfl, rfl, hvalid, hsize⟩

private theorem complete {x : Word} {i : VehicleSchedulingOnTreeInstance}
    (hx : bitDecode x = some i) (hwf : WellFormed i) (hf : VehicleSchedulingOnTreeFeasible i) :
    ∃ c : Cert, Accept i c ∧ (bitEncode c).length ≤ certBound (x.length + 1) := by
  classical
  let M := x.length + 1
  have hm_le : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hn_le : i.1.length + 1 ≤ M := by omega
  have hK_size : i.2.2.size ≤ M := by
    obtain ⟨eb, r, hxe, -, hr⟩ := decoded_pair_parts hx
    obtain ⟨tb, kb, hre, -, hkb⟩ := decoded_pair_parts hr
    have hnorm := Cslib.Complexity.FramedCNF.length_normalizeNat_le kb
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] at hnorm
    have hkeq : decodeNat kb = i.2.2 := Option.some.inj hkb
    rw [hkeq] at hnorm
    have hxl : x.length = (delimit eb).length + (delimit tb).length + kb.length := by
      rw [hxe, hre, List.length_append, List.length_append]; omega
    have hle1 := length_delimit eb
    have hle2 := length_delimit tb
    change i.2.2.size ≤ x.length + 1
    omega
  obtain ⟨π, S, hrel, ⟨p0, hp0, hpt0⟩, hsteps, ⟨pL, hpL, hptL⟩⟩ := hf
  have hS_mono (a b : ℕ) (hab : a ≤ b) (hb : b < i.1.length + 1) :
      S (π ⟨a, by omega⟩) ≤ S (π ⟨b, hb⟩) := by
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · obtain ⟨_, -, hst⟩ := hsteps ⟨b, by omega⟩ hb
        have hst' : S (π ⟨b, by omega⟩) ≤ S (π ⟨b + 1, hb⟩) :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hst)
        exact (ih (by omega) (by omega)).trans hst'
  have hS_le_K (v : Fin (i.1.length + 1)) : S v ≤ i.2.2 := by
    have h1 := hS_mono (π.symm v).val i.1.length (by omega) (by omega)
    rw [Fin.eta, π.apply_symm_apply] at h1
    have hfl : (⟨i.1.length, by omega⟩ : Fin (i.1.length + 1)) = Fin.last _ := rfl
    rw [hfl] at h1
    omega
  obtain ⟨leg0, h0u, h0v, h0c, h0ok, h0sz⟩ := record_walk hwf hn_le p0 hp0
    ((Nat.size_le_size (hpt0.trans (hS_le_K _))).trans hK_size)
  obtain ⟨legL, hLu, hLv, hLc, hLok, hLsz⟩ := record_walk hwf hn_le pL hpL
    ((Nat.size_le_size (by omega : pathTime i pL ≤ i.2.2)).trans hK_size)
  have hmid_each (k : Fin i.1.length) :
      ∃ leg : Leg, leg.1 = (π ⟨k.val, by omega⟩).val ∧
        leg.2.1 = (π ⟨k.val + 1, by omega⟩).val ∧
        S (π ⟨k.val, by omega⟩) + handling i (π ⟨k.val, by omega⟩) + leg.2.2.1 ≤
          S (π ⟨k.val + 1, by omega⟩) ∧
        ValidLeg i leg ∧ (bitEncode leg).length ≤ legBound M := by
    have hk0 : k.val < i.1.length + 1 := by omega
    have hk1 : k.val + 1 < i.1.length + 1 := by omega
    obtain ⟨p, hp, hpt⟩ := hsteps ⟨k.val, hk0⟩ hk1
    have hpt' : S (π ⟨k.val, hk0⟩) + handling i (π ⟨k.val, hk0⟩) + pathTime i p ≤
        S (π ⟨k.val + 1, hk1⟩) := hpt
    obtain ⟨leg, hu, hv, hc, hok, hsz⟩ := record_walk hwf hn_le p hp
      ((Nat.size_le_size (by have := hS_le_K (π ⟨k.val + 1, hk1⟩); omega)).trans hK_size)
    exact ⟨leg, hu, hv, hc ▸ hpt', hok, hsz⟩
  choose fMid hfMid using hmid_each
  let midLegs : List Leg := List.ofFn fMid
  let n := i.1.length + 1
  let seq : List ℕ := (List.range i.1.length).map (· + 1)
  let ord : List ℕ := List.ofFn fun k : Fin n => (π k).val
  let inv : List ℕ := List.ofFn fun v : Fin n => (π.symm v).val
  let starts : List ℕ := List.ofFn fun v : Fin n => S v
  have hverts_eq : 0 :: seq = List.range n := by
    simp only [seq, n, List.range_succ_eq_map]
  have hseq_end : seq ++ [n] = (List.range n).map (· + 1) := by
    simp only [seq, n, List.range_succ, List.map_append, List.map_singleton]
  let c : Cert := (n, seq, ord, inv, starts, leg0, midLegs, legL)
  have hacc : Accept i c := by
    refine ⟨?_, ?_, ?_, hwf.2.2, ?_, ?_, ?_, h0u, hLv, ?_, ?_, ?_, ?_, ?_, h0ok, ?_, hLok⟩
    · rw [hverts_eq, hseq_end, List.forall₂_iff_get]
      refine ⟨by simp, fun k hk1 hk2 => by simp⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp [seq], fun k hk1 hk2 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, seq]
      have := hwf.1 k hk1
      rw [List.getD_eq_getElem _ _ hk1] at this
      omega
    · simp [seq, hwf.2.1]
    · rw [hverts_eq, List.forall₂_iff_get]
      refine ⟨by simp only [List.length_range, ord, List.length_ofFn, n], fun k hk1 hk2 => ?_⟩
      have hkn : k < i.1.length + 1 := by simpa only [List.length_range, n] using hk1
      simp only [List.get_eq_getElem, List.getElem_range, List.getElem_ofFn, ord]
      refine ⟨(π ⟨k, hkn⟩).isLt, ?_⟩
      have hlt : (π ⟨k, hkn⟩).val < inv.length := by
        simp only [inv, List.length_ofFn]; exact (π ⟨k, hkn⟩).isLt
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [inv, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    · rw [hverts_eq, List.forall₂_iff_get]
      refine ⟨by simp only [List.length_range, inv, List.length_ofFn, n], fun k hk1 hk2 => ?_⟩
      have hkn : k < i.1.length + 1 := by simpa only [List.length_range, n] using hk1
      simp only [List.get_eq_getElem, List.getElem_range, List.getElem_ofFn, inv]
      refine ⟨(π.symm ⟨k, hkn⟩).isLt, ?_⟩
      have hlt : (π.symm ⟨k, hkn⟩).val < ord.length := by
        simp only [ord, List.length_ofFn]; exact (π.symm ⟨k, hkn⟩).isLt
      rw [List.getD_eq_getElem _ _ hlt]
      simp only [ord, List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply]
    · rw [List.forall₂_iff_get]
      refine ⟨by simp only [starts, List.length_ofFn, n, hwf.2.1], fun k hk1 hk2 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, starts]
      have h1 := hrel ⟨k, by rw [hwf.2.1] at hk1; exact hk1⟩
      rw [release, List.getD_eq_getElem _ _ hk1] at h1
      exact h1
    · rw [List.forall₂_iff_get]
      refine ⟨by simp [midLegs, ord, n], fun k hk1 hk2 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, ord]
      by_cases hkm : k < i.1.length
      · rw [List.getElem_append_left (by simp [midLegs, hkm]), List.getElem_ofFn]
        exact (hfMid ⟨k, hkm⟩).1
      · have hke : k = i.1.length := by simp [ord, n] at hk2; omega
        rw [List.getElem_append_right (by simp [midLegs]; omega)]
        simp only [midLegs, List.length_ofFn, hke, Nat.sub_self, List.getElem_cons_zero]
        exact hLu
    · rw [List.forall₂_iff_get]
      refine ⟨by simp [midLegs, ord, n], fun k hk1 hk2 => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, ord]
      cases k with
      | zero => exact h0v
      | succ k =>
        simp only [List.getElem_cons_succ, midLegs, List.getElem_ofFn]
        exact (hfMid ⟨k, by simp [ord, n] at hk2; omega⟩).2.1
    · rw [h0v, h0c, List.getD_eq_getElem _ _
        (by simp only [starts, List.length_ofFn]; exact (π 0).isLt)]
      simpa only [starts, List.getElem_ofFn, Fin.eta] using hpt0
    · intro leg hleg
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hleg
      obtain ⟨hu, hv, ht, -, -⟩ := hfMid k
      rw [hu, hv,
        List.getD_eq_getElem _ _ (by simp only [starts, List.length_ofFn]; exact (π _).isLt),
        List.getD_eq_getElem _ _ (by simp only [starts, List.length_ofFn]; exact (π _).isLt)]
      simpa only [starts, List.getElem_ofFn, Fin.eta] using ht
    · rw [hLu, hLc,
        List.getD_eq_getElem _ _ (by simp only [starts, List.length_ofFn]; exact (π _).isLt)]
      simpa only [starts, List.getElem_ofFn, Fin.eta] using hptL
    · intro leg hleg
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hleg
      exact (hfMid k).2.2.2.1
  have hlen_c : (bitEncode c).length ≤ certBound M := by
    have hns : n.size ≤ M := Nat.size_le.mpr (hn_le.trans_lt Nat.lt_two_pow_self)
    have hseq_sz : (bitEncode seq).length ≤ M * (2 * M + 1) :=
      (list_nat_encode_length_le seq M fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        have := List.mem_range.mp hk
        exact Nat.size_le.mpr ((by omega : k + 1 ≤ M).trans_lt Nat.lt_two_pow_self)).trans
        (Nat.mul_le_mul_right _ (by simp [seq]; omega))
    have hord_sz : (bitEncode ord).length ≤ M * (2 * M + 1) :=
      (bounded_nat_list_encode_length_le ord M (by simp [ord, n]; omega) fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        exact (π k).isLt.trans_le hn_le)
    have hinv_sz : (bitEncode inv).length ≤ M * (2 * M + 1) :=
      (bounded_nat_list_encode_length_le inv M (by simp [inv, n]; omega) fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        exact (π.symm k).isLt.trans_le hn_le)
    have hstarts_sz : (bitEncode starts).length ≤ M * (2 * M + 1) :=
      (list_nat_encode_length_le starts M fun a ha => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
        exact (Nat.size_le_size (hS_le_K v)).trans hK_size).trans
        (Nat.mul_le_mul_right _ (by simp [starts, n]; omega))
    have hmid_sz : (bitEncode midLegs).length ≤ M * (2 * legBound M + 1) :=
      encode_list_budget (by simp [midLegs]; omega) fun leg hleg => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hleg
        exact (hfMid k).2.2.2.2
    change (delimit (bitEncode n) ++ (delimit (bitEncode seq) ++ (delimit (bitEncode ord) ++
      (delimit (bitEncode inv) ++ (delimit (bitEncode starts) ++ (delimit (bitEncode leg0) ++
        (delimit (bitEncode midLegs) ++ bitEncode legL))))))).length ≤ certBound M
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, certBound]
    omega
  exact ⟨c, hacc, hlen_c⟩

private theorem membership : vehicleSchedulingOnTreeDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  classical
  refine ⟨certBound (Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := VehicleSchedulingOnTreeInstance) x with
  | none =>
    simp [vehicleSchedulingOnTreeDec, verify, hx]
  | some i =>
    simp only [vehicleSchedulingOnTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨c, hacc, hlen⟩ := complete hx hwf hf
      refine ⟨bitEncode c, ?_, (verify_iff hx (bitDecode_bitEncode c)).mpr hacc⟩
      simpa [certBound, legBound, stopBound] using hlen
    · rintro ⟨w, -, hv⟩
      have hdec : (bitDecode (α := Cert) w).isSome = true := by
        unfold verify at hv
        simp only [Bool.and_eq_true] at hv
        exact hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      obtain ⟨c, hw⟩ := Option.isSome_iff_exists.mp hdec
      exact accept_sound ((verify_iff hx hw).mp hv)

end Verification

/-- **VEHICLE SCHEDULING ON TREE is NP-complete.** Source: Crescenzi and Kann, MINIMUM VEHICLE
SCHEDULING ON TREE, citing Karuno, Nagamochi and Ibaraki (1993); strongly NP-hard already with
symmetric travel times and zero handling times, Nagamochi, Mochizuki and Ibaraki (1997). -/
public theorem vehicleSchedulingOnTree_npComplete :
    vehicleSchedulingOnTreeDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L vehicleSchedulingOnTreeDec :=
  ⟨Verification.membership, Reduction.hardness⟩

end MetaMathlibExt.Complexity.NPComplete.VehicleSchedulingOnTree
