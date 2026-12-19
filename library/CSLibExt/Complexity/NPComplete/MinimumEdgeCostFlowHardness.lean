/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowDefs

import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to MINIMUM EDGE-COST FLOW

This module proves `satDec_polyManyOneRed_minimumEdgeCostFlow` in namespace
`MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow`: SAT has a polynomial-time many-one
reduction to MINIMUM EDGE-COST FLOW. It establishes only the reduction; membership in NP remains
wanted as `minimumEdgeCostFlow_mem_NP` in
`WantedExt.Complexity.NPComplete.MinimumEdgeCostFlowWanted`.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND32]
MINIMUM EDGE-COST FLOW (p. 214) (not read; unverified), citing S. Even and D. S. Johnson (1977,
unpublished) (not read; unverified).

The reduction is derived here. It composes the library's polynomial-time many-one reductions from
SAT through CLIQUE, INDEPENDENT-SET and VERTEX-COVER to SUBSET-SUM
(`CSLibExt.Computability.Complexity.Karp.CliqueComplete`,
`CSLibExt.Computability.Complexity.Karp.SubsetSumComplete`) with a reduction from SUBSET-SUM to
MINIMUM EDGE-COST FLOW:

* If the target `t` is `0`, the empty sublist witnesses a yes-instance, so the reduction emits the
  fixed yes-instance `(2, [(0, 1, 1, 1)], 0, 1, 1, 1)`.
* If `t > 0`, let `ps` be the sublist of positive entries of `as`, of length `r`. The output
  network has `r + 2` vertices (`s = 0`, `t' = 1`, and one intermediate vertex `j + 2` for each
  `j < r`), requirement `R = t`, price bound `B = t`, and for each `j < r` two arcs:
  `(0, j + 2)` of capacity `ps[j]` and price `ps[j]`, and `(j + 2, 1)` of capacity `ps[j]` and
  price `0`.

Every arc entering `j + 2` comes from `0` and every arc leaving `j + 2` goes to `1`, so flow
conservation gives `f 0 (j + 2) = f (j + 2) 1 ≤ ps[j]`. Letting `S` be the indices with
`f 0 (j + 2) ≠ 0`, the requirement and price bound squeeze
`t ≤ ∑ j ∈ S, f 0 (j + 2) ≤ ∑ j ∈ S, ps[j] ≤ t`, forcing an exact sublist sum `t`; conversely, a
sublist summing to `t` sends `ps[j]` units along `0 → j + 2 → 1` for each selected index `j`.

An explicit seven-stack Boolean `TM2` transducer (`FlowMachine.prog`) computes the total bitstring
map `emitFlow` on every bitstring in quadratic time (`Host.isPolyTime_reduction`), reusing
`ClosestBinarySucc.carry` to maintain the binary vertex counter. On every canonical SUBSET-SUM
input `encodeSS as t` (including every output of `reduceSS` and its fallback), `emitFlow` outputs
the canonical encoding `bitEncode (fromSubsetSum as t)` (`emitFlow_encodeSS`); on malformed inputs
outside the image of `encodeSS`, it still halts in quadratic time but may copy a noncanonical
numeric payload rather than producing a canonical encoding.
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (delimit_eq bitEncode_eq_flatMap)

/-! ### Combinatorial reduction from SUBSET-SUM -/

section Combinatorics

/-- Fixed well-formed yes-instance used when the SUBSET-SUM target is `0`. -/
private abbrev yesInst : MinimumEdgeCostFlowInstance := (2, [(0, 1, 1, 1)], 0, 1, 1, 1)

private theorem wellFormed_yesInst : WellFormed yesInst := by
  unfold WellFormed arcs
  decide

private theorem feasible_yesInst : MinimumEdgeCostFlowFeasible yesInst := by
  refine ⟨by decide, by decide, fun u v => if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then 1 else 0,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun _ _ => Nat.cast_nonneg _
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [capacity]
  · intro v hs ht
    fin_cases v <;> simp_all
  · simp
  · simp [Fin.sum_univ_two, price]

/-- Two-hop parallel arcs `(0, v + j, ps[j], ps[j])` and `(v + j, 1, ps[j], 0)` for `ps`. -/
private def mkArcs : ℕ → List ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | _, [] => []
  | v, a :: rest => (0, v, a, a) :: (v, 1, a, 0) :: mkArcs (v + 1) rest

/-- MINIMUM EDGE-COST FLOW instance for positive items `ps` and positive target `t`. -/
private abbrev flowOfPos (ps : List ℕ) (t : ℕ) : MinimumEdgeCostFlowInstance :=
  (ps.length + 2, mkArcs 2 ps, 0, 1, t, t)

/-- Reduction from a SUBSET-SUM instance `(as, t)` to MINIMUM EDGE-COST FLOW. -/
private def fromSubsetSum (as : List ℕ) (t : ℕ) : MinimumEdgeCostFlowInstance :=
  if t = 0 then yesInst else flowOfPos (as.filter (· ≠ 0)) t

private theorem mkArcs_props (v : ℕ) (hv : 2 ≤ v) (ps : List ℕ) (hpos : ∀ a ∈ ps, 0 < a) :
    ((mkArcs v ps).map fun a => (a.1, a.2.1)).Nodup ∧
      (∀ e ∈ (mkArcs v ps).map fun a => (a.1, a.2.1),
        (e.1 = 0 ∧ v ≤ e.2 ∧ e.2 < v + ps.length) ∨
        (v ≤ e.1 ∧ e.1 < v + ps.length ∧ e.2 = 1)) ∧
      (∀ a ∈ mkArcs v ps, 0 < a.2.2.1) := by
  induction ps generalizing v with
  | nil => simp [mkArcs]
  | cons a rest ih =>
    have ha : 0 < a := hpos a (by simp)
    have hrest : ∀ b ∈ rest, 0 < b := fun b hb => hpos b (List.mem_cons_of_mem a hb)
    obtain ⟨hnodup, hmem, hcap⟩ := ih (v + 1) (by omega) hrest
    refine ⟨?_, ?_, ?_⟩
    · simp only [mkArcs, List.map_cons, List.nodup_cons, List.mem_cons, Prod.mk.injEq, not_or]
      refine ⟨⟨by omega, fun h => ?_⟩, fun h => ?_, hnodup⟩
      · rcases hmem _ h with ⟨-, h1, -⟩ | ⟨-, -, h2⟩ <;> omega
      · rcases hmem _ h with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega
    · intro e he
      simp only [mkArcs, List.map_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact Or.inl ⟨rfl, le_rfl, by simp⟩
      · exact Or.inr ⟨le_rfl, by simp, rfl⟩
      · rcases hmem e he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1, by omega, by simp; omega⟩
        · exact Or.inr ⟨by omega, by simp; omega, h3⟩
    · intro b hb
      simp only [mkArcs, List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact ha
      · exact ha
      · exact hcap b hb

private theorem wellFormed_flowOfPos {ps : List ℕ} {t : ℕ}
    (hpos : ∀ a ∈ ps, 0 < a) (ht : 0 < t) : WellFormed (flowOfPos ps t) := by
  obtain ⟨hnodup, hmem, hcap⟩ := mkArcs_props 2 le_rfl ps hpos
  unfold WellFormed arcs flowOfPos
  dsimp only
  refine ⟨⟨hnodup, fun e he => ?_⟩, hcap, by omega, by omega, by omega, ht, ht⟩
  rcases hmem e he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩

private theorem find?_mkArcs (v : ℕ) (hv : 2 ≤ v) (ps : List ℕ) (u w : ℕ) :
    ((mkArcs v ps).find? fun a => a.1 = u ∧ a.2.1 = w) =
      if h : u = 0 ∧ v ≤ w ∧ w < v + ps.length then
        some (0, w, ps[w - v]'(by omega), ps[w - v]'(by omega))
      else if h' : w = 1 ∧ v ≤ u ∧ u < v + ps.length then
        some (u, 1, ps[u - v]'(by omega), 0)
      else none := by
  induction ps generalizing v with
  | nil =>
    simp only [mkArcs, List.find?_nil, List.length_nil]
    split_ifs <;> first | rfl | omega
  | cons a rest ih =>
    simp only [mkArcs, List.find?_cons]
    by_cases h1 : (0 = u ∧ v = w)
    · obtain ⟨rfl, rfl⟩ := h1
      have hcond : (0 : ℕ) = 0 ∧ v ≤ v ∧ v < v + (a :: rest).length := by simp
      rw [decide_eq_true ⟨rfl, rfl⟩, dite_eq_left hcond]
      simp
    · rw [decide_eq_false h1]
      by_cases h2 : (v = u ∧ 1 = w)
      · obtain ⟨rfl, rfl⟩ := h2
        have hc1 : ¬ (v = 0 ∧ v ≤ 1 ∧ 1 < v + (a :: rest).length) := by omega
        have hc2 : (1 : ℕ) = 1 ∧ v ≤ v ∧ v < v + (a :: rest).length := by simp
        rw [decide_eq_true ⟨rfl, rfl⟩, dite_eq_right hc1, dite_eq_left hc2]
        simp
      · rw [decide_eq_false h2, ih (v + 1) (by omega)]
        by_cases hu : u = 0 ∧ v + 1 ≤ w ∧ w < v + 1 + rest.length
        · have hu' : u = 0 ∧ v ≤ w ∧ w < v + (a :: rest).length := by simp; omega
          rw [dite_eq_left hu, dite_eq_left hu']
          have hsub : w - v = (w - (v + 1)) + 1 := by omega
          simp [hsub]
        · rw [dite_eq_right hu]
          have hu' : ¬ (u = 0 ∧ v ≤ w ∧ w < v + (a :: rest).length) := by
            intro h; apply hu; simp at h; omega
          rw [dite_eq_right hu']
          by_cases hw : w = 1 ∧ v + 1 ≤ u ∧ u < v + 1 + rest.length
          · have hw' : w = 1 ∧ v ≤ u ∧ u < v + (a :: rest).length := by simp; omega
            rw [dite_eq_left hw, dite_eq_left hw']
            have hsub : u - v = (u - (v + 1)) + 1 := by omega
            simp [hsub]
          · rw [dite_eq_right hw]
            have hw' : ¬ (w = 1 ∧ v ≤ u ∧ u < v + (a :: rest).length) := by
              intro h; apply hw; simp at h; omega
            rw [dite_eq_right hw']

private theorem capacity_flowOfPos (ps : List ℕ) (t u w : ℕ) :
    capacity (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) u w =
      if h : u = 0 ∧ 2 ≤ w ∧ w < ps.length + 2 then ps[w - 2]'(by omega)
      else if h' : w = 1 ∧ 2 ≤ u ∧ u < ps.length + 2 then ps[u - 2]'(by omega)
      else 0 := by
  unfold capacity
  dsimp only
  rw [find?_mkArcs 2 le_rfl ps u w]
  split_ifs with h1 h2 h3 <;> first | rfl | omega

private theorem price_flowOfPos (ps : List ℕ) (t u w : ℕ) :
    price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) u w =
      if h : u = 0 ∧ 2 ≤ w ∧ w < ps.length + 2 then ps[w - 2]'(by omega) else 0 := by
  unfold price
  dsimp only
  rw [find?_mkArcs 2 le_rfl ps u w]
  split_ifs with h1 h2 <;> first | rfl | omega

private theorem feasible_flowOfPos_iff {ps : List ℕ} {t : ℕ} :
    MinimumEdgeCostFlowFeasible (flowOfPos ps t) ↔
      ∃ S : Finset (Fin ps.length), ∑ j ∈ S, ps[j] = t := by
  have sum_fin_add_two : ∀ {α : Type} [AddCommMonoid α] (g : Fin (ps.length + 2) → α),
      ∑ u : Fin (ps.length + 2), g u =
        g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + ∑ j : Fin ps.length, g ⟨j.1 + 2, by omega⟩ := by
    intro α _ g
    have h : ∑ u : Fin (ps.length + 2), g u =
        g 0 + (g (Fin.succ 0) + ∑ j : Fin ps.length, g j.succ.succ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [h, ← add_assoc]
    rfl
  unfold MinimumEdgeCostFlowFeasible flowOfPos
  dsimp only
  constructor
  · rintro ⟨hs, ht, f, ⟨-, hcap, hcons⟩, hR, hB⟩
    have hcapN : ∀ u w : Fin (ps.length + 2),
        f u w ≤ capacity (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) u w := fun u w =>
      Nat.cast_le.mp (hcap u w)
    have hzero_in : ∀ (j : Fin ps.length) (u : Fin (ps.length + 2)),
        u ≠ ⟨0, by omega⟩ → f u ⟨j.1 + 2, by omega⟩ = 0 := by
      intro j u hu
      have hc := hcapN u ⟨j.1 + 2, by omega⟩
      have hu0 : (u : ℕ) ≠ 0 := fun h => hu (Fin.ext h)
      rw [capacity_flowOfPos] at hc
      simp only [hu0, false_and, ↓reduceDIte, show ¬ j.1 + 2 = 1 by omega] at hc
      omega
    have hzero_out : ∀ (j : Fin ps.length) (w : Fin (ps.length + 2)),
        w ≠ ⟨1, by omega⟩ → f ⟨j.1 + 2, by omega⟩ w = 0 := by
      intro j w hw
      have hc := hcapN ⟨j.1 + 2, by omega⟩ w
      have hw1 : (w : ℕ) ≠ 1 := fun h => hw (Fin.ext h)
      rw [capacity_flowOfPos] at hc
      simp only [show ¬ j.1 + 2 = 0 by omega, false_and, ↓reduceDIte, hw1] at hc
      omega
    have hflow_eq : ∀ j : Fin ps.length,
        f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = f ⟨j.1 + 2, by omega⟩ ⟨1, by omega⟩ := by
      intro j
      have hcj := hcons ⟨j.1 + 2, by omega⟩
        (by intro h; have := congrArg Fin.val h; change j.1 + 2 = 0 at this; omega)
        (by intro h; have := congrArg Fin.val h; change j.1 + 2 = 1 at this; omega)
      have hl : (∑ u : Fin (ps.length + 2), (f u ⟨j.1 + 2, by omega⟩ : ℝ)) =
          (f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ : ℝ) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro u _ hu; rw [hzero_in j u hu]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hr : (∑ w : Fin (ps.length + 2), (f ⟨j.1 + 2, by omega⟩ w : ℝ)) =
          (f ⟨j.1 + 2, by omega⟩ ⟨1, by omega⟩ : ℝ) := by
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · intro w _ hw; rw [hzero_out j w hw]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hl, hr] at hcj
      exact Nat.cast_injective hcj
    have hout1 : ∀ w : Fin (ps.length + 2), f ⟨1, by omega⟩ w = 0 := by
      intro w
      have hc := hcapN ⟨1, by omega⟩ w
      rw [capacity_flowOfPos] at hc
      simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ (2 : ℕ) ≤ 1 by omega, false_and,
        and_false, ↓reduceDIte] at hc
      omega
    have hf01 : f ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      have hc := hcapN ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [capacity_flowOfPos] at hc
      have h1 : ¬ ((0 : ℕ) = 0 ∧ 2 ≤ 1 ∧ 1 < ps.length + 2) := by omega
      have h2 : ¬ ((1 : ℕ) = 1 ∧ 2 ≤ 0 ∧ 0 < ps.length + 2) := by omega
      rw [dite_eq_right h1, dite_eq_right h2] at hc
      omega
    have hf11 : f ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := hout1 ⟨1, by omega⟩
    let S : Finset (Fin ps.length) :=
      Finset.univ.filter fun j => f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ ≠ 0
    have ht_le : t ≤ ∑ j ∈ S, ps[j] := by
      have hout_sum : (∑ w : Fin (ps.length + 2), (f ⟨1, by omega⟩ w : ℝ)) = 0 :=
        Finset.sum_eq_zero fun w _ => by rw [hout1 w]; simp
      have hin_sum : (∑ u : Fin (ps.length + 2), (f u ⟨1, by omega⟩ : ℝ)) =
          ((∑ j : Fin ps.length, f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ : ℕ) : ℝ) := by
        rw [sum_fin_add_two, hf01, hf11, Nat.cast_zero, add_zero, zero_add, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => congrArg Nat.cast (hflow_eq j).symm
      rw [hout_sum, hin_sum, sub_zero] at hR
      have hR' : t ≤ ∑ j : Fin ps.length, f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ :=
        Nat.cast_le.mp hR
      refine le_trans hR' ?_
      rw [← Finset.sum_filter_ne_zero (s := Finset.univ)]
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := hcapN ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩
      rw [capacity_flowOfPos] at hc
      have hcond : (0 : ℕ) = 0 ∧ 2 ≤ j.1 + 2 ∧ j.1 + 2 < ps.length + 2 := ⟨rfl, by omega, by omega⟩
      rw [dite_eq_left hcond] at hc
      simpa using hc
    have hS_le : ∑ j ∈ S, ps[j] ≤ t := by
      have hstep1 : ∑ j ∈ S, ps[j] =
          ∑ j : Fin ps.length,
            if f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = 0 then 0
            else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) 0 (j.1 + 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [price_flowOfPos]
        have hcond : (0 : ℕ) = 0 ∧ 2 ≤ j.1 + 2 ∧ j.1 + 2 < ps.length + 2 :=
          ⟨rfl, by omega, by omega⟩
        rw [dite_eq_left hcond]
        by_cases hfz : f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = 0
        · rw [ite_eq_right (not_not.mpr hfz), ite_eq_left hfz]
        · rw [ite_eq_left hfz, ite_eq_right hfz]; simp
      have hstep2 : (∑ j : Fin ps.length,
            if f ⟨0, by omega⟩ ⟨j.1 + 2, by omega⟩ = 0 then 0
            else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) 0 (j.1 + 2)) ≤
          ∑ v : Fin (ps.length + 2),
            if f ⟨0, by omega⟩ v = 0 then 0
            else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) 0 v := by
        rw [sum_fin_add_two]
        dsimp only
        omega
      have hstep3 : (∑ v : Fin (ps.length + 2),
            if f ⟨0, by omega⟩ v = 0 then 0
            else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) 0 v) ≤
          ∑ u : Fin (ps.length + 2), ∑ v : Fin (ps.length + 2),
            if f u v = 0 then 0 else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) u v :=
        Finset.single_le_sum (f := fun u : Fin (ps.length + 2) =>
          ∑ v : Fin (ps.length + 2),
            if f u v = 0 then 0 else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) u v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (ps.length + 2)))
      exact le_trans (hstep1 ▸ hstep2) (le_trans hstep3 hB)
    exact ⟨S, le_antisymm hS_le ht_le⟩
  · rintro ⟨S, hS⟩
    let f : Fin (ps.length + 2) → Fin (ps.length + 2) → ℕ := fun u v =>
      if (u : ℕ) = 0 then
        if hv : 2 ≤ (v : ℕ) then
          if ⟨(v : ℕ) - 2, by omega⟩ ∈ S then ps[(v : ℕ) - 2]'(by omega) else 0
        else 0
      else if (v : ℕ) = 1 then
        if hu : 2 ≤ (u : ℕ) then
          if ⟨(u : ℕ) - 2, by omega⟩ ∈ S then ps[(u : ℕ) - 2]'(by omega) else 0
        else 0
      else 0
    refine ⟨by omega, by omega, f, ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_⟩, ?_, ?_⟩
    · intro u v
      dsimp only
      exact_mod_cast (by
        rw [capacity_flowOfPos]
        dsimp only [f]
        split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega)
    · intro v hv0 hv1
      have h0 : (v : ℕ) ≠ 0 := fun h => hv0 (Fin.ext h)
      have h1 : (v : ℕ) ≠ 1 := fun h => hv1 (Fin.ext h)
      have hv2 : 2 ≤ (v : ℕ) := by omega
      have hin : (∑ u : Fin (ps.length + 2), (f u v : ℝ)) = (f ⟨0, by omega⟩ v : ℝ) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro u _ hu
          have hu0 : (u : ℕ) ≠ 0 := fun h => hu (Fin.ext h)
          have hfv : f u v = 0 := by
            dsimp only [f]
            rw [ite_eq_right hu0, ite_eq_right h1]
          rw [hfv, Nat.cast_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hout : (∑ w : Fin (ps.length + 2), (f v w : ℝ)) = (f v ⟨1, by omega⟩ : ℝ) := by
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · intro w _ hw
          have hw1 : (w : ℕ) ≠ 1 := fun h => hw (Fin.ext h)
          have hfv : f v w = 0 := by
            dsimp only [f]
            rw [ite_eq_right h0, ite_eq_right hw1]
          rw [hfv, Nat.cast_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hin, hout]
      dsimp only [f]
      rw [ite_eq_left rfl, ite_eq_right h0, ite_eq_left rfl, dite_eq_left hv2]
    · have hout1 : (∑ w : Fin (ps.length + 2), (f ⟨1, by omega⟩ w : ℝ)) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          have hfw : f ⟨1, by omega⟩ w = 0 := by
            dsimp only [f]
            rw [ite_eq_right (by decide)]
            split_ifs <;> omega
          rw [hfw, Nat.cast_zero]
      have hin1 : (∑ u : Fin (ps.length + 2), (f u ⟨1, by omega⟩ : ℝ)) = (t : ℝ) := by
        rw [sum_fin_add_two]
        have h0 : f ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
          dsimp only [f]
          rw [ite_eq_left rfl, dite_eq_right (by omega)]
        have h1 : f ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := by
          dsimp only [f]
          rw [ite_eq_right (by decide), ite_eq_left rfl, dite_eq_right (by omega)]
        rw [h0, h1, Nat.cast_zero, add_zero, zero_add]
        have hsum : (∑ j : Fin ps.length, (f ⟨j.1 + 2, by omega⟩ ⟨1, by omega⟩ : ℝ)) =
            ((∑ j ∈ S, ps[j] : ℕ) : ℝ) := by
          have hflt : (∑ j ∈ S, (ps[j] : ℝ)) =
              ∑ j : Fin ps.length, if j ∈ S then (ps[j] : ℝ) else 0 := by
            rw [← Finset.sum_filter (s := Finset.univ)]
            simp
          rw [Nat.cast_sum, hflt]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [f]
          rw [ite_eq_right (by omega), ite_eq_left rfl, dite_eq_left (by omega)]
          simp only [Nat.add_sub_cancel]
          split_ifs <;> simp
        rw [hsum, hS]
      rw [hout1, hin1, sub_zero]
    · have hprice : (∑ u : Fin (ps.length + 2), ∑ v : Fin (ps.length + 2),
          if f u v = 0 then 0 else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) u v) ≤
          ∑ j ∈ S, ps[j] := by
        rw [sum_fin_add_two]
        have hrest : ∀ u : Fin (ps.length + 2), (u : ℕ) ≠ 0 →
            (∑ v : Fin (ps.length + 2),
              if f u v = 0 then 0 else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) u v) = 0 := by
          intro u hu
          refine Finset.sum_eq_zero fun v _ => ?_
          rw [price_flowOfPos]
          simp [hu]
        have h1 : (∑ v : Fin (ps.length + 2),
            if f ⟨1, by omega⟩ v = 0 then 0
            else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) 1 v) = 0 :=
          hrest ⟨1, by omega⟩ (by simp)
        have h2 : (∑ j : Fin ps.length, ∑ v : Fin (ps.length + 2),
            if f ⟨j.1 + 2, by omega⟩ v = 0 then 0
            else price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) (j.1 + 2) v) = 0 :=
          Finset.sum_eq_zero fun j _ => hrest ⟨j.1 + 2, by omega⟩ (by dsimp; omega)
        rw [h1, h2, add_zero, add_zero, sum_fin_add_two]
        have hp0 : price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) 0 0 = 0 := by
          rw [price_flowOfPos]; simp
        have hp1 : price (ps.length + 2, mkArcs 2 ps, 0, 1, t, t) 0 1 = 0 := by
          rw [price_flowOfPos]; simp
        simp only [hp0, hp1, ite_self, add_zero, zero_add]
        have hflt : (∑ j ∈ S, ps[j]) = ∑ j : Fin ps.length, if j ∈ S then ps[j] else 0 := by
          rw [← Finset.sum_filter (s := Finset.univ)]
          simp
        rw [hflt]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [price_flowOfPos]
        have hcond : (0 : ℕ) = 0 ∧ 2 ≤ j.1 + 2 ∧ j.1 + 2 < ps.length + 2 :=
          ⟨rfl, by omega, by omega⟩
        rw [dite_eq_left hcond]
        simp only [f, ↓reduceIte, show 2 ≤ j.1 + 2 by omega, ↓reduceDIte, Nat.add_sub_cancel]
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte]; split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
        · simp only [hj, ↓reduceIte, le_rfl]
      exact hprice.trans (le_of_eq hS)

private theorem fromSubsetSum_iff (as : List ℕ) (t : ℕ) :
    (WellFormed (fromSubsetSum as t) ∧ MinimumEdgeCostFlowFeasible (fromSubsetSum as t)) ↔
      ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  by_cases ht : t = 0
  · subst ht
    simp only [fromSubsetSum, ↓reduceIte]
    exact ⟨fun _ => ⟨[], List.nil_sublist as, rfl⟩,
      fun _ => ⟨wellFormed_yesInst, feasible_yesInst⟩⟩
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht
    let ps := as.filter (· ≠ 0)
    have hpos : ∀ a ∈ ps, 0 < a := fun a ha =>
      Nat.pos_of_ne_zero (by simpa [ps] using (List.mem_filter.mp ha).2)
    have hwf : WellFormed (flowOfPos ps t) := wellFormed_flowOfPos hpos htpos
    have hstep : (WellFormed (fromSubsetSum as t) ∧
        MinimumEdgeCostFlowFeasible (fromSubsetSum as t)) ↔
        ∃ S : Finset (Fin ps.length), ∑ j ∈ S, ps[j] = t := by
      simp only [fromSubsetSum, ht, ↓reduceIte]
      change (WellFormed (flowOfPos ps t) ∧ MinimumEdgeCostFlowFeasible (flowOfPos ps t)) ↔ _
      rw [and_iff_right hwf, feasible_flowOfPos_iff]
    rw [hstep]
    have hsub : (∃ S : Finset (Fin ps.length), ∑ j ∈ S, ps[j] = t) ↔
        ∃ l : List ℕ, l.Sublist ps ∧ l.sum = t := by
      have hmap : (List.finRange ps.length).map ps.get = ps := by
        rw [← List.ofFn_eq_map, List.ofFn_get]
      have h := List.exists_sublist_map_sum_eq_iff (List.finRange ps.length)
        (List.nodup_finRange ps.length) ps.get t
      rw [hmap] at h
      rw [h]
      simp [List.mem_finRange]
    rw [hsub]
    constructor
    · rintro ⟨l, hl, hs⟩
      exact ⟨l, hl.trans List.filter_sublist, hs⟩
    · rintro ⟨l, hl, hs⟩
      have hsum : ∀ m : List ℕ, (m.filter (· ≠ 0)).sum = m.sum := fun m => by
        induction m with
        | nil => rfl
        | cons a m ih =>
          cases a with
          | zero =>
            rw [List.filter_cons_of_neg (by decide), ih, List.sum_cons, zero_add]
          | succ n =>
            rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ 0))
              (decide_eq_true (Nat.succ_ne_zero n)), List.sum_cons, List.sum_cons, ih]
      exact ⟨l.filter (· ≠ 0), hl.filter _, (hsum l).trans hs⟩

end Combinatorics

/-! ### Bitstring layout of the output instance -/

section BitLayout

private def wd3 (b : Bool) : List Bool := [true, true, true, true, true, true, true, b]
private def wd2 (b : Bool) : List Bool := [true, true, true, b]
private def wdDel (b : Bool) : List Bool := [b, true]

private def d2 (l : List Bool) : List Bool := l.flatMap wd2

private def d3 (l : List Bool) : List Bool := l.flatMap wd3

private def pairOut (vBits aBits : List Bool) : List Bool :=
  [true, true, true, false] ++ d3 vBits ++ [true, true, true, false] ++ d3 aBits ++
    [true, true, true, false] ++ d2 aBits ++ [true, false] ++
    d3 vBits ++
    [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true,
      false] ++
    d3 aBits ++ [true, true, true, false, true, false]

private theorem pairOut_length (vBits aBits : List Bool) :
    (pairOut vBits aBits).length = 16 * vBits.length + 20 * aBits.length + 36 := by
  simp only [pairOut, d2, d3, wd2, wd3, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private theorem dbl_delimit_pair (v a : ℕ) :
    (delimit (bitEncode ((0, v, a, a) : ℕ × ℕ × ℕ × ℕ))).flatMap (fun b => [true, b]) ++
      (delimit (bitEncode ((v, 1, a, 0) : ℕ × ℕ × ℕ × ℕ))).flatMap (fun b => [true, b]) =
      pairOut (encodeNat v) (encodeNat a) := by
  have h1 : bitEncode ((0, v, a, a) : ℕ × ℕ × ℕ × ℕ) =
      [false] ++ delimit (encodeNat v) ++ delimit (encodeNat a) ++ encodeNat a := by
    change delimit (bitEncode (0 : ℕ)) ++ (delimit (bitEncode v) ++
      (delimit (bitEncode a) ++ bitEncode a)) = _
    simp [encodeNat, encodeNum, delimit, List.append_assoc]
  have h2 : bitEncode ((v, 1, a, 0) : ℕ × ℕ × ℕ × ℕ) =
      delimit (encodeNat v) ++ [true, true, false] ++ delimit (encodeNat a) := by
    change delimit (bitEncode v) ++ (delimit (bitEncode (1 : ℕ)) ++
      (delimit (bitEncode a) ++ bitEncode (0 : ℕ))) = _
    simp [encodeNat, encodeNum, encodePosNum, delimit, List.append_assoc]
  rw [h1, h2]
  simp only [delimit_eq, List.flatMap_append, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    pairOut, d2, d3]
  rfl

/-- Pure recursion matching the machine's item loop on arbitrary parsed bit payloads. -/
private def pairsOut : List Bool → List (List Bool) → List Bool × List Bool
  | vBits, [] => (vBits, [])
  | vBits, [] :: ps => pairsOut vBits ps
  | vBits, (b :: p) :: ps =>
      let res := pairsOut (ClosestBinarySucc.incBits vBits) ps
      (res.1, pairOut vBits (b :: p) ++ res.2)

private theorem pairsOut_encodeNat (v : ℕ) (as : List ℕ) :
    pairsOut (encodeNat v) (as.map encodeNat) =
      (encodeNat (v + (as.filter (· ≠ 0)).length),
        (bitEncode (mkArcs v (as.filter (· ≠ 0)))).flatMap fun b => [true, b]) := by
  induction as generalizing v with
  | nil => simp [pairsOut, mkArcs, bitEncode_eq_flatMap]
  | cons a rest ih =>
    by_cases ha : a = 0
    · subst ha
      simpa [pairsOut, encodeNat, encodeNum] using ih v
    · have hne : encodeNat a ≠ [] := by
        intro h
        have hl : (encodeNat a).length = 0 := by rw [h]; rfl
        rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at hl
        exact ha (Nat.size_eq_zero.mp hl)
      obtain ⟨b, p, hbp⟩ := List.exists_cons_of_ne_nil hne
      have hinc : ClosestBinarySucc.incBits (encodeNat v) = encodeNat (v + 1) :=
        ClosestBinarySucc.incBits_encodeNat v
      have hstep := ih (v + 1)
      rw [List.map_cons, hbp, pairsOut, ← hbp, hinc, hstep,
        List.filter_cons_of_pos (p := fun x => decide (x ≠ 0)) (decide_eq_true ha)]
      simp only [List.length_cons, mkArcs, bitEncode_eq_flatMap, List.flatMap_cons,
        List.flatMap_append]
      refine Prod.ext (by dsimp only; congr 1; omega) ?_
      dsimp only
      rw [← List.append_assoc, dbl_delimit_pair]

private theorem bitEncode_flowOfPos (as : List ℕ) {t : ℕ} (ht : t ≠ 0) :
    let res := pairsOut (encodeNat 2) (as.map encodeNat)
    delimit res.1 ++ res.2 ++ [false, false, true, true, false] ++
      delimit (encodeNat t) ++ encodeNat t =
      bitEncode (fromSubsetSum as t) := by
  have hp := pairsOut_encodeNat 2 as
  dsimp only
  rw [hp]
  simp only [fromSubsetSum, ht, ↓reduceIte]
  change _ = delimit (bitEncode ((as.filter (· ≠ 0)).length + 2)) ++
    (delimit (bitEncode (mkArcs 2 (as.filter (· ≠ 0)))) ++
      (delimit (bitEncode (0 : ℕ)) ++ (delimit (bitEncode (1 : ℕ)) ++
        (delimit (bitEncode t) ++ bitEncode t))))
  have h0 : encodeNat 0 = [] := rfl
  have h1 : encodeNat 1 = [true] := rfl
  simp only [MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
  rw [Nat.add_comm 2 (as.filter (· ≠ 0)).length, delimit_eq (bitEncode (mkArcs 2 _)), h0, h1]
  simp only [delimit, List.append_assoc, List.cons_append, List.nil_append]

end BitLayout

/-! ### Frame parsing and total bitstring reduction -/

section FrameParse

/-- Read one self-delimiting frame from any bitstring; total on malformed inputs. -/
private def parseFrame : List Bool → List Bool × List Bool
  | true :: b :: rest =>
      let res := parseFrame rest
      (b :: res.1, res.2)
  | [true] => ([false], [])
  | false :: rest => ([], rest)
  | [] => ([], [])

private theorem parseFrame_delimit (p rest : List Bool) :
    parseFrame (delimit p ++ rest) = (p, rest) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, parseFrame, ih]

private theorem parseFrame_length_le (x : List Bool) :
    (parseFrame x).1.length + (parseFrame x).2.length ≤ x.length := by
  induction x using parseFrame.induct with
  | case1 b rest ih => simp only [parseFrame, List.length_cons] at ih ⊢; omega
  | case2 => decide
  | case3 rest => simp [parseFrame]
  | case4 => decide

private theorem parseFrame_snd_lt {x : List Bool} (hx : x ≠ []) :
    (parseFrame x).2.length < x.length := by
  cases x with
  | nil => exact absurd rfl hx
  | cons c rest =>
    cases c with
    | false => simp [parseFrame]
    | true =>
      cases rest with
      | nil => simp [parseFrame]
      | cons b rest =>
        have h := parseFrame_length_le rest
        simp only [parseFrame, List.length_cons]
        omega

/-- Repeatedly split a raw bitstring into payloads using `parseFrame`. -/
private def parseItems : List Bool → List (List Bool)
  | [] => []
  | b :: xs => (parseFrame (b :: xs)).1 :: parseItems (parseFrame (b :: xs)).2
termination_by x => x.length
decreasing_by exact parseFrame_snd_lt (by simp)

private theorem parseItems_nil : parseItems [] = [] := by
  rw [parseItems]

private theorem parseItems_cons (b : Bool) (x : List Bool) :
    parseItems (b :: x) = (parseFrame (b :: x)).1 :: parseItems (parseFrame (b :: x)).2 := by
  rw [parseItems]

private theorem parseItems_encodeNat (as : List ℕ) :
    parseItems (as.flatMap fun a => delimit (encodeNat a)) = as.map encodeNat := by
  induction as with
  | nil => exact parseItems_nil
  | cons a rest ih =>
    have hne : delimit (encodeNat a) ++ (rest.flatMap fun a => delimit (encodeNat a)) ≠ [] := by
      cases encodeNat a <;> simp [delimit]
    obtain ⟨b, xs, hxs⟩ := List.exists_cons_of_ne_nil hne
    rw [List.flatMap_cons, hxs, parseItems_cons, ← hxs, parseFrame_delimit, ih, List.map_cons]

/-- Total bitstring map computed by the transducer on every input; produces the canonical encoding
`bitEncode (fromSubsetSum as t)` on canonical `encodeSS as t` inputs. -/
private def emitFlow (x : List Bool) : List Bool :=
  let res := parseFrame x
  match res.1 with
  | [] => bitEncode yesInst
  | _ :: _ =>
      let out := pairsOut (encodeNat 2) (parseItems res.2)
      delimit out.1 ++ out.2 ++ [false, false, true, true, false] ++ delimit res.1 ++ res.1

private theorem emitFlow_encodeSS (as : List ℕ) (t : ℕ) :
    emitFlow (encodeSS as t) = bitEncode (fromSubsetSum as t) := by
  unfold emitFlow encodeSS
  rw [parseFrame_delimit]
  dsimp only
  rw [parseItems_encodeNat]
  by_cases ht : t = 0
  · subst ht
    simp [encodeNat, encodeNum, fromSubsetSum]
  · have hne : encodeNat t ≠ [] := by
      intro h
      have hl : (encodeNat t).length = 0 := by rw [h]; rfl
      rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at hl
      exact ht (Nat.size_eq_zero.mp hl)
    obtain ⟨b, p, hbp⟩ := List.exists_cons_of_ne_nil hne
    rw [hbp]
    simpa [hbp] using bitEncode_flowOfPos as ht

end FrameParse

/-! ### Seven-stack Boolean transducer -/

namespace FlowMachine

open Turing Function MetaMathlibExt.TM2Program Cslib.Complexity.ClosestValidityTools
  Cslib.Complexity.ClosestBinarySucc

private inductive K | X | A | A2 | V | V2 | R | O
  deriving DecidableEq

private instance instFintypeK : Fintype K where
  elems := ⟨↑[K.X, .A, .A2, .V, .V2, .R, .O], by decide⟩
  complete k := by cases k <;> decide

private abbrev Γ : K → Type := fun _ => Bool

private inductive Lab
  | target | chkT | yes | tRaw | tZero | tDel | stEnd | initV
  | item | rdItem | chkA | revA
  | a1p0 | a1v | a1p1 | a1a1 | a1rev | a1p2 | a1a2 | a1p3
  | a2vRev | a2aRev | a2v | a2p1 | a2a | a2p2
  | incRev | incC | incB
  | endLoop | nRev | nZero | nBits | done
  deriving DecidableEq

private instance instFintypeLab : Fintype Lab where
  elems := ⟨↑[Lab.target, .chkT, .yes, .tRaw, .tZero, .tDel, .stEnd, .initV,
    .item, .rdItem, .chkA, .revA,
    .a1p0, .a1v, .a1p1, .a1a1, .a1rev, .a1p2, .a1a2, .a1p3,
    .a2vRev, .a2aRev, .a2v, .a2p1, .a2a, .a2p2,
    .incRev, .incC, .incB,
    .endLoop, .nRev, .nZero, .nBits, .done], by decide⟩
  complete l := by cases l <;> decide

/-- Pop bits from `a`, optionally reversing a copy onto `b` and pushing `wd c` onto `o` for each
popped bit `c`. -/
private def expandBits (a : K) (copy : Option K) (o : K) (wd : Bool → List Bool) (self next : Lab) :
    TM2.Stmt Γ Lab Bool :=
  let step (c : Bool) : TM2.Stmt Γ Lab Bool :=
    match copy with
    | none => pushList o (wd c) (.goto fun _ => self)
    | some b => .push b (fun _ => c) <| pushList o (wd c) (.goto fun _ => self)
  .peek a (fun _ x => x.isNone) <| .branch id (.goto fun _ => next) <|
    .pop a (fun _ x => x.getD false) <| .branch id (step true) (step false)

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .target =>
    .pop .X (fun _ o => o.getD false) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .push .A id <| .push .A2 id <| .goto fun _ => .target)
      (.goto fun _ => .chkT)
  | .chkT =>
    .peek .A (fun _ o => o.isNone) <| .branch id (.goto fun _ => .yes) (.goto fun _ => .tRaw)
  | .yes => emitR .O (bitEncode yesInst) .done
  | .tRaw => moveB .A2 .O some id .tRaw .tZero
  | .tZero => emit .O [false] .tDel
  | .tDel => expandBits .A none .O wdDel .tDel .stEnd
  | .stEnd => emitR .O [false, false, true, true, false] .initV
  | .initV => emitR .V [false, true] .item
  | .item =>
    .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .endLoop) (.goto fun _ => .rdItem)
  | .rdItem =>
    .pop .X (fun _ o => o.getD false) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .push .A id <| .goto fun _ => .rdItem)
      (.goto fun _ => .chkA)
  | .chkA =>
    .peek .A (fun _ o => o.isNone) <| .branch id (.goto fun _ => .item) (.goto fun _ => .revA)
  | .revA => moveB .A .A2 some id .revA .a1p0
  | .a1p0 => emit .R [true, true, true, false] .a1v
  | .a1v => expandBits .V (some .V2) .R wd3 .a1v .a1p1
  | .a1p1 => emit .R [true, true, true, false] .a1a1
  | .a1a1 => expandBits .A2 (some .A) .R wd3 .a1a1 .a1rev
  | .a1rev => moveB .A .A2 some id .a1rev .a1p2
  | .a1p2 => emit .R [true, true, true, false] .a1a2
  | .a1a2 => expandBits .A2 (some .A) .R wd2 .a1a2 .a1p3
  | .a1p3 => emit .R [true, false] .a2vRev
  | .a2vRev => moveB .V2 .V some id .a2vRev .a2aRev
  | .a2aRev => moveB .A .A2 some id .a2aRev .a2v
  | .a2v => expandBits .V (some .V2) .R wd3 .a2v .a2p1
  | .a2p1 => emit .R [true, true, true, false, true, true, true, true, true, true, true, true,
      true, true, true, false] .a2a
  | .a2a => expandBits .A2 none .R wd3 .a2a .a2p2
  | .a2p2 => emit .R [true, true, true, false, true, false] .incRev
  | .incRev => moveB .V2 .V some id .incRev .incC
  | .incC => carry .V .V2 .incC .incB
  | .incB => moveB .V2 .V some id .incB .item
  | .endLoop => moveB .R .O some id .endLoop .nRev
  | .nRev => moveB .V .V2 some id .nRev .nZero
  | .nZero => emit .O [false] .nBits
  | .nBits => expandBits .V2 none .O wdDel .nBits .done
  | .done => .halt

private def st (x a a2 v v2 r o : List Bool) : ∀ k, List (Γ k)
  | .X => x | .A => a | .A2 => a2 | .V => v | .V2 => v2 | .R => r | .O => o

private theorem expandBits_none_run {a o : K} {wd : Bool → List Bool} {self next : Lab}
    (hM : prog self = expandBits a none o wd self next) (hao : a ≠ o) :
    ∀ (L : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S a = L →
      ∃ v', Run prog (L.length + 1) ⟨some self, v, S⟩
        ⟨some next, v', update (update S a []) o ((L.flatMap wd).reverse ++ S o)⟩ := by
  intro L
  induction L with
  | nil =>
    intro v S hS
    refine ⟨true, Run.single ?_⟩
    have h₁ : update S a [] = S := by rw [← hS, update_eq_self]
    simp [hM, expandBits, TM2.stepAux, hS, h₁]
  | cons b L ih =>
    intro v S hS
    let S₁ := update (update S a L) o ((wd b).reverse ++ S o)
    obtain ⟨v', hr⟩ := ih b S₁ (by simp [S₁, hao])
    have hstep : TM2.step prog ⟨some self, v, S⟩ = some ⟨some self, b, S₁⟩ := by
      cases b <;> simp [TM2.step, hM, expandBits, TM2.stepAux, hS, stepAux_pushList, S₁,
        update_of_ne hao.symm]
    have hres : update (update S₁ a []) o ((L.flatMap wd).reverse ++ S₁ o) =
        update (update S a []) o (((b :: L).flatMap wd).reverse ++ S o) := by
      funext k
      by_cases hko : k = o
      · subst hko
        simp [S₁, List.flatMap_cons, List.reverse_append, List.append_assoc]
      · by_cases hka : k = a
        · subst hka; simp [S₁, hko]
        · simp [S₁, hko, hka]
    exact ⟨v', hres ▸ Run.head hstep hr⟩

private theorem expandBits_some_run {a b o : K} {wd : Bool → List Bool} {self next : Lab}
    (hM : prog self = expandBits a (some b) o wd self next)
    (hab : a ≠ b) (hao : a ≠ o) (hbo : b ≠ o) :
    ∀ (L : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S a = L →
      ∃ v', Run prog (L.length + 1) ⟨some self, v, S⟩
        ⟨some next, v',
          update (update (update S a []) b (L.reverse ++ S b)) o
            ((L.flatMap wd).reverse ++ S o)⟩ := by
  intro L
  induction L with
  | nil =>
    intro v S hS
    refine ⟨true, Run.single ?_⟩
    have h₁ : update S a [] = S := by rw [← hS, update_eq_self]
    simp [hM, expandBits, TM2.stepAux, hS, h₁]
  | cons c L ih =>
    intro v S hS
    let S₁ := update (update (update S a L) b (c :: S b)) o ((wd c).reverse ++ S o)
    obtain ⟨v', hr⟩ := ih c S₁ (by simp [S₁, hab, hao])
    have hstep : TM2.step prog ⟨some self, v, S⟩ = some ⟨some self, c, S₁⟩ := by
      cases c <;> simp [TM2.step, hM, expandBits, TM2.stepAux, hS, stepAux_pushList, S₁,
        update_of_ne hab.symm, update_of_ne hao.symm, update_of_ne hbo.symm]
    have hres : update (update (update S₁ a []) b (L.reverse ++ S₁ b)) o
          ((L.flatMap wd).reverse ++ S₁ o) =
        update (update (update S a []) b ((c :: L).reverse ++ S b)) o
          (((c :: L).flatMap wd).reverse ++ S o) := by
      funext k
      by_cases hko : k = o
      · subst hko
        simp [S₁, List.flatMap_cons, List.reverse_append, List.append_assoc]
      · by_cases hkb : k = b
        · subst hkb
          simp [S₁, hko, List.reverse_cons, List.append_assoc]
        · by_cases hka : k = a
          · subst hka; simp [S₁, hko, hkb]
          · simp [S₁, hko, hkb, hka]
    exact ⟨v', hres ▸ Run.head hstep hr⟩

private theorem target_run (x : List Bool) :
    ∀ (a a2 v v2 r o : List Bool) (s : Bool),
      Run prog ((parseFrame x).1.length + 1)
        ⟨some .target, s, st x a a2 v v2 r o⟩
        ⟨some .chkT, false, st (parseFrame x).2 ((parseFrame x).1.reverse ++ a)
          ((parseFrame x).1.reverse ++ a2) v v2 r o⟩ := by
  induction x using parseFrame.induct with
  | case1 b rest ih =>
    intro a a2 v v2 r o s
    have hstep : TM2.step prog ⟨some .target, s, st (true :: b :: rest) a a2 v v2 r o⟩ =
        some ⟨some .target, b, st rest (b :: a) (b :: a2) v v2 r o⟩ := by
      simp only [TM2.step, Option.some.injEq]
      refine congrArg (TM2.Cfg.mk (some Lab.target) b) ?_
      funext k; cases k <;> rfl
    have h := Run.head hstep (ih (b :: a) (b :: a2) v v2 r o b)
    simpa [parseFrame, List.reverse_cons, List.append_assoc] using h
  | case2 =>
    intro a a2 v v2 r o s
    have h1 : TM2.step prog ⟨some .target, s, st [true] a a2 v v2 r o⟩ =
        some ⟨some .target, false, st [] (false :: a) (false :: a2) v v2 r o⟩ := by
      simp only [TM2.step, Option.some.injEq]
      refine congrArg (TM2.Cfg.mk (some Lab.target) false) ?_
      funext k; cases k <;> rfl
    have h2 : Run prog 1 ⟨some .target, false, st [] (false :: a) (false :: a2) v v2 r o⟩
        ⟨some .chkT, false, st [] (false :: a) (false :: a2) v v2 r o⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st]
    simpa [parseFrame] using Run.head h1 h2
  | case3 rest =>
    intro a a2 v v2 r o s
    apply Run.single
    refine congrArg (TM2.Cfg.mk (some Lab.chkT) false) ?_
    funext k; cases k <;> rfl
  | case4 =>
    intro a a2 v v2 r o s
    apply Run.single
    simp [prog, TM2.stepAux, st, parseFrame]

private theorem rdItem_run (x : List Bool) :
    ∀ (a v v2 r o : List Bool) (s : Bool),
      Run prog ((parseFrame x).1.length + 1)
        ⟨some .rdItem, s, st x a [] v v2 r o⟩
        ⟨some .chkA, false, st (parseFrame x).2 ((parseFrame x).1.reverse ++ a) [] v v2 r o⟩ := by
  induction x using parseFrame.induct with
  | case1 b rest ih =>
    intro a v v2 r o s
    have hstep : TM2.step prog ⟨some .rdItem, s, st (true :: b :: rest) a [] v v2 r o⟩ =
        some ⟨some .rdItem, b, st rest (b :: a) [] v v2 r o⟩ := by
      simp only [TM2.step, Option.some.injEq]
      refine congrArg (TM2.Cfg.mk (some Lab.rdItem) b) ?_
      funext k; cases k <;> rfl
    have h := Run.head hstep (ih (b :: a) v v2 r o b)
    simpa [parseFrame, List.reverse_cons, List.append_assoc] using h
  | case2 =>
    intro a v v2 r o s
    have h1 : TM2.step prog ⟨some .rdItem, s, st [true] a [] v v2 r o⟩ =
        some ⟨some .rdItem, false, st [] (false :: a) [] v v2 r o⟩ := by
      simp only [TM2.step, Option.some.injEq]
      refine congrArg (TM2.Cfg.mk (some Lab.rdItem) false) ?_
      funext k; cases k <;> rfl
    have h2 : Run prog 1 ⟨some .rdItem, false, st [] (false :: a) [] v v2 r o⟩
        ⟨some .chkA, false, st [] (false :: a) [] v v2 r o⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st]
    simpa [parseFrame] using Run.head h1 h2
  | case3 rest =>
    intro a v v2 r o s
    apply Run.single
    refine congrArg (TM2.Cfg.mk (some Lab.chkA) false) ?_
    funext k; cases k <;> rfl
  | case4 =>
    intro a v v2 r o s
    apply Run.single
    simp [prog, TM2.stepAux, st, parseFrame]

private theorem emit_pair_run (rest p vBits r o : List Bool) (s : Bool) :
    ∃ s', RunLe prog (6 * p.length + 6 * vBits.length + 18)
      ⟨some .revA, s, st rest p.reverse [] vBits [] r o⟩
      ⟨some .item, s', st rest [] [] (incBits vBits) [] ((pairOut vBits p).reverse ++ r) o⟩ := by
  obtain ⟨s1, h1⟩ := move_run (M := prog) (a := K.A) (b := K.A2) (self := .revA) (next := .a1p0)
    rfl (by decide) (st rest p.reverse [] vBits [] r o) s
  have e1 : update (update (st rest p.reverse [] vBits [] r o) K.A []) K.A2
      ((st rest p.reverse [] vBits [] r o K.A).reverse ++ st rest p.reverse [] vBits [] r o K.A2) =
      st rest [] p vBits [] r o := by funext k; cases k <;> simp [st]
  rw [e1] at h1
  set r1 := [true, true, true, false].reverse ++ r
  have h2 := (emit_run (M := prog) (self := Lab.a1p0) (next := .a1v) (k := K.R)
    (xs := [true, true, true, false]) rfl s1 (st rest [] p vBits [] r o)).le le_rfl
  have e2 : update (st rest [] p vBits [] r o) K.R
      ([true, true, true, false].reverse ++ st rest [] p vBits [] r o K.R) =
      st rest [] p vBits [] r1 o := by funext k; cases k <;> rfl
  rw [e2] at h2
  obtain ⟨s3, h3⟩ := expandBits_some_run (a := K.V) (b := K.V2) (o := K.R) (wd := wd3)
    (self := .a1v) (next := .a1p1) rfl (by decide) (by decide) (by decide)
    vBits s1 (st rest [] p vBits [] r1 o) rfl
  set r3 := (d3 vBits).reverse ++ r1
  have e3 : update (update (update (st rest [] p vBits [] r1 o) K.V []) K.V2
      (vBits.reverse ++ st rest [] p vBits [] r1 o K.V2)) K.R
      ((vBits.flatMap wd3).reverse ++ st rest [] p vBits [] r1 o K.R) =
      st rest [] p [] vBits.reverse r3 o := by
    funext k; cases k <;> simp [st, r3, d3]
  rw [e3] at h3
  set r4 := [true, true, true, false].reverse ++ r3
  have h4 := (emit_run (M := prog) (self := Lab.a1p1) (next := .a1a1) (k := K.R)
    (xs := [true, true, true, false]) rfl s3 (st rest [] p [] vBits.reverse r3 o)).le le_rfl
  have e4 : update (st rest [] p [] vBits.reverse r3 o) K.R
      ([true, true, true, false].reverse ++ st rest [] p [] vBits.reverse r3 o K.R) =
      st rest [] p [] vBits.reverse r4 o := by funext k; cases k <;> rfl
  rw [e4] at h4
  obtain ⟨s5, h5⟩ := expandBits_some_run (a := K.A2) (b := K.A) (o := K.R) (wd := wd3)
    (self := .a1a1) (next := .a1rev) rfl (by decide) (by decide) (by decide)
    p s3 (st rest [] p [] vBits.reverse r4 o) rfl
  set r5 := (d3 p).reverse ++ r4
  have e5 : update (update (update (st rest [] p [] vBits.reverse r4 o) K.A2 []) K.A
      (p.reverse ++ st rest [] p [] vBits.reverse r4 o K.A)) K.R
      ((p.flatMap wd3).reverse ++ st rest [] p [] vBits.reverse r4 o K.R) =
      st rest p.reverse [] [] vBits.reverse r5 o := by
    funext k; cases k <;> simp [st, r5, d3]
  rw [e5] at h5
  obtain ⟨s6, h6⟩ := move_run (M := prog) (a := K.A) (b := K.A2) (self := .a1rev) (next := .a1p2)
    rfl (by decide) (st rest p.reverse [] [] vBits.reverse r5 o) s5
  have e6 : update (update (st rest p.reverse [] [] vBits.reverse r5 o) K.A []) K.A2
      ((st rest p.reverse [] [] vBits.reverse r5 o K.A).reverse ++
        st rest p.reverse [] [] vBits.reverse r5 o K.A2) =
      st rest [] p [] vBits.reverse r5 o := by funext k; cases k <;> simp [st]
  rw [e6] at h6
  set r7 := [true, true, true, false].reverse ++ r5
  have h7 := (emit_run (M := prog) (self := Lab.a1p2) (next := .a1a2) (k := K.R)
    (xs := [true, true, true, false]) rfl s6 (st rest [] p [] vBits.reverse r5 o)).le le_rfl
  have e7 : update (st rest [] p [] vBits.reverse r5 o) K.R
      ([true, true, true, false].reverse ++ st rest [] p [] vBits.reverse r5 o K.R) =
      st rest [] p [] vBits.reverse r7 o := by funext k; cases k <;> rfl
  rw [e7] at h7
  obtain ⟨s8, h8⟩ := expandBits_some_run (a := K.A2) (b := K.A) (o := K.R) (wd := wd2)
    (self := .a1a2) (next := .a1p3) rfl (by decide) (by decide) (by decide)
    p s6 (st rest [] p [] vBits.reverse r7 o) rfl
  set r8 := (d2 p).reverse ++ r7
  have e8 : update (update (update (st rest [] p [] vBits.reverse r7 o) K.A2 []) K.A
      (p.reverse ++ st rest [] p [] vBits.reverse r7 o K.A)) K.R
      ((p.flatMap wd2).reverse ++ st rest [] p [] vBits.reverse r7 o K.R) =
      st rest p.reverse [] [] vBits.reverse r8 o := by
    funext k; cases k <;> simp [st, r8, d2]
  rw [e8] at h8
  set r9 := [true, false].reverse ++ r8
  have h9 := (emit_run (M := prog) (self := Lab.a1p3) (next := .a2vRev) (k := K.R)
    (xs := [true, false]) rfl s8 (st rest p.reverse [] [] vBits.reverse r8 o)).le le_rfl
  have e9 : update (st rest p.reverse [] [] vBits.reverse r8 o) K.R
      ([true, false].reverse ++ st rest p.reverse [] [] vBits.reverse r8 o K.R) =
      st rest p.reverse [] [] vBits.reverse r9 o := by funext k; cases k <;> rfl
  rw [e9] at h9
  obtain ⟨s10, h10⟩ := move_run (M := prog) (a := K.V2) (b := K.V) (self := .a2vRev)
    (next := .a2aRev) rfl (by decide) (st rest p.reverse [] [] vBits.reverse r9 o) s8
  have e10 : update (update (st rest p.reverse [] [] vBits.reverse r9 o) K.V2 []) K.V
      ((st rest p.reverse [] [] vBits.reverse r9 o K.V2).reverse ++
        st rest p.reverse [] [] vBits.reverse r9 o K.V) =
      st rest p.reverse [] vBits [] r9 o := by funext k; cases k <;> simp [st]
  rw [e10] at h10
  obtain ⟨s11, h11⟩ := move_run (M := prog) (a := K.A) (b := K.A2) (self := .a2aRev)
    (next := .a2v) rfl (by decide) (st rest p.reverse [] vBits [] r9 o) s10
  have e11 : update (update (st rest p.reverse [] vBits [] r9 o) K.A []) K.A2
      ((st rest p.reverse [] vBits [] r9 o K.A).reverse ++
        st rest p.reverse [] vBits [] r9 o K.A2) =
      st rest [] p vBits [] r9 o := by funext k; cases k <;> simp [st]
  rw [e11] at h11
  obtain ⟨s12, h12⟩ := expandBits_some_run (a := K.V) (b := K.V2) (o := K.R) (wd := wd3)
    (self := .a2v) (next := .a2p1) rfl (by decide) (by decide) (by decide)
    vBits s11 (st rest [] p vBits [] r9 o) rfl
  set r12 := (d3 vBits).reverse ++ r9
  have e12 : update (update (update (st rest [] p vBits [] r9 o) K.V []) K.V2
      (vBits.reverse ++ st rest [] p vBits [] r9 o K.V2)) K.R
      ((vBits.flatMap wd3).reverse ++ st rest [] p vBits [] r9 o K.R) =
      st rest [] p [] vBits.reverse r12 o := by
    funext k; cases k <;> simp [st, r12, d3]
  rw [e12] at h12
  let mid : List Bool := [true, true, true, false, true, true, true, true, true, true, true, true,
    true, true, true, false]
  set r13 := mid.reverse ++ r12
  have h13 := (emit_run (M := prog) (self := Lab.a2p1) (next := .a2a) (k := K.R)
    (xs := mid) rfl s12 (st rest [] p [] vBits.reverse r12 o)).le le_rfl
  have e13 : update (st rest [] p [] vBits.reverse r12 o) K.R
      (mid.reverse ++ st rest [] p [] vBits.reverse r12 o K.R) =
      st rest [] p [] vBits.reverse r13 o := by funext k; cases k <;> rfl
  rw [e13] at h13
  obtain ⟨s14, h14⟩ := expandBits_none_run (a := K.A2) (o := K.R) (wd := wd3)
    (self := .a2a) (next := .a2p2) rfl (by decide) p s12 (st rest [] p [] vBits.reverse r13 o) rfl
  set r14 := (d3 p).reverse ++ r13
  have e14 : update (update (st rest [] p [] vBits.reverse r13 o) K.A2 []) K.R
      ((p.flatMap wd3).reverse ++ st rest [] p [] vBits.reverse r13 o K.R) =
      st rest [] [] [] vBits.reverse r14 o := by
    funext k; cases k <;> simp [st, r14, d3]
  rw [e14] at h14
  set r15 := [true, true, true, false, true, false].reverse ++ r14
  have h15 := (emit_run (M := prog) (self := Lab.a2p2) (next := .incRev) (k := K.R)
    (xs := [true, true, true, false, true, false]) rfl s14
    (st rest [] [] [] vBits.reverse r14 o)).le le_rfl
  have e15 : update (st rest [] [] [] vBits.reverse r14 o) K.R
      ([true, true, true, false, true, false].reverse ++
        st rest [] [] [] vBits.reverse r14 o K.R) =
      st rest [] [] [] vBits.reverse r15 o := by funext k; cases k <;> rfl
  rw [e15] at h15
  obtain ⟨s16, h16⟩ := move_run (M := prog) (a := K.V2) (b := K.V) (self := .incRev)
    (next := .incC) rfl (by decide) (st rest [] [] [] vBits.reverse r15 o) s14
  have e16 : update (update (st rest [] [] [] vBits.reverse r15 o) K.V2 []) K.V
      ((st rest [] [] [] vBits.reverse r15 o K.V2).reverse ++
        st rest [] [] [] vBits.reverse r15 o K.V) =
      st rest [] [] vBits [] r15 o := by funext k; cases k <;> simp [st]
  rw [e16] at h16
  obtain ⟨s17, h17⟩ := run_bits (M := prog) (a := K.V) (t := K.V2) (self := .incC)
    (back := .incB) (next := .item) rfl rfl (by decide)
    (st rest [] [] vBits [] r15 o) s16 rfl
  have hr15 : r15 = (pairOut vBits p).reverse ++ r := by
    simp only [r15, r14, r13, r12, r9, r8, r7, r5, r4, r3, r1, mid, pairOut, List.reverse_append,
      List.append_assoc]
  have e17 : update (st rest [] [] vBits [] r15 o) K.V
      (incBits (st rest [] [] vBits [] r15 o K.V)) =
      st rest [] [] (incBits vBits) [] ((pairOut vBits p).reverse ++ r) o := by
    funext k; cases k <;> simp [st, hr15]
  rw [e17] at h17
  have hall :=
    (((((((((((((((h1.trans h2).trans (h3.le le_rfl)).trans h4).trans (h5.le le_rfl)).trans
      h6).trans h7).trans (h8.le le_rfl)).trans h9).trans h10).trans h11).trans
      (h12.le le_rfl)).trans h13).trans (h14.le le_rfl)).trans h15).trans h16).trans h17
  refine ⟨s17, hall.mono ?_⟩
  simp only [st, List.length_reverse]
  omega

private theorem incBits_length_le (p : List Bool) : (incBits p).length ≤ p.length + 1 := by
  induction p with
  | nil => decide
  | cons b p ih =>
    cases b with
    | false => simp [incBits]
    | true => simp [incBits]; omega

private theorem items_run :
    ∀ (n : ℕ) (x vBits r o : List Bool) (s : Bool), x.length ≤ n →
      let out := pairsOut vBits (parseItems x)
      out.1.length ≤ vBits.length + x.length ∧
        out.2.length ≤ x.length * (16 * (vBits.length + x.length) + 56) ∧
        ∃ s', RunLe prog (1 + x.length * (6 * (vBits.length + x.length) + 28))
          ⟨some .item, s, st x [] [] vBits [] r o⟩
          ⟨some .endLoop, s', st [] [] [] out.1 [] (out.2.reverse ++ r) o⟩
  | 0, x, vBits, r, o, s, hx => by
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨by simp [parseItems_nil, pairsOut], by simp [parseItems_nil, pairsOut], true, ?_⟩
    have h0 : Run prog 1 ⟨some .item, s, st [] [] [] vBits [] r o⟩
        ⟨some .endLoop, true, st [] [] [] vBits [] r o⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st]
    simpa [parseItems_nil, pairsOut] using h0.le le_rfl
  | n + 1, x, vBits, r, o, s, hx => by
    cases x with
    | nil =>
      refine ⟨by simp [parseItems_nil, pairsOut], by simp [parseItems_nil, pairsOut], true, ?_⟩
      have h0 : Run prog 1 ⟨some .item, s, st [] [] [] vBits [] r o⟩
          ⟨some .endLoop, true, st [] [] [] vBits [] r o⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st]
      simpa [parseItems_nil, pairsOut] using h0.le le_rfl
    | cons b xs =>
      let p := (parseFrame (b :: xs)).1
      let rest := (parseFrame (b :: xs)).2
      have hlen : p.length + rest.length ≤ (b :: xs).length := parseFrame_length_le (b :: xs)
      have hlt : rest.length < (b :: xs).length := parseFrame_snd_lt (by simp)
      have hitem : Run prog 1 ⟨some .item, s, st (b :: xs) [] [] vBits [] r o⟩
          ⟨some .rdItem, false, st (b :: xs) [] [] vBits [] r o⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st]
      have hrd := rdItem_run (b :: xs) [] vBits [] r o false
      simp only [List.append_nil] at hrd
      cases hp : p with
      | nil =>
        have hchk : Run prog 1 ⟨some .chkA, false, st rest [] [] vBits [] r o⟩
            ⟨some .item, true, st rest [] [] vBits [] r o⟩ := by
          apply Run.single
          simp [prog, TM2.stepAux, st]
        obtain ⟨hvLen, haLen, s', hrec⟩ := items_run n rest vBits r o true (by omega)
        have hout : pairsOut vBits (parseItems (b :: xs)) = pairsOut vBits (parseItems rest) := by
          rw [parseItems_cons]
          change pairsOut vBits (p :: parseItems rest) = _
          rw [hp, pairsOut]
        rw [hout]
        refine ⟨by omega, ?_, s', ?_⟩
        · have hm : vBits.length + rest.length ≤ vBits.length + (b :: xs).length := by omega
          nlinarith
        · have hpre := ((hitem.trans (by simpa [p, rest, hp] using hrd)).trans hchk).le le_rfl
          have htot := hpre.trans hrec
          refine htot.mono ?_
          have hm : vBits.length + rest.length ≤ vBits.length + (b :: xs).length := by omega
          have hd : rest.length + 1 ≤ (b :: xs).length := by omega
          nlinarith
      | cons c p' =>
        have hchk : Run prog 1 ⟨some .chkA, false, st rest (c :: p').reverse [] vBits [] r o⟩
            ⟨some .revA, false, st rest (c :: p').reverse [] vBits [] r o⟩ := by
          apply Run.single
          have hne : (c :: p').reverse ≠ [] := by simp
          cases hrev : (c :: p').reverse with
          | nil => exact absurd hrev hne
          | cons d ds => simp [prog, TM2.stepAux, st]
        obtain ⟨s1, hpair⟩ := emit_pair_run rest (c :: p') vBits r o false
        obtain ⟨hvLen, haLen, s', hrec⟩ :=
          items_run n rest (incBits vBits) ((pairOut vBits (c :: p')).reverse ++ r) o s1 (by omega)
        have hout : pairsOut vBits (parseItems (b :: xs)) =
            let res := pairsOut (incBits vBits) (parseItems rest)
            (res.1, pairOut vBits (c :: p') ++ res.2) := by
          rw [parseItems_cons]
          change pairsOut vBits (p :: parseItems rest) = _
          rw [hp, pairsOut]
        rw [hout]
        dsimp only
        have hinc : (incBits vBits).length ≤ vBits.length + 1 := incBits_length_le vBits
        have hm : (incBits vBits).length + rest.length ≤ vBits.length + (b :: xs).length := by omega
        have hp_len : (c :: p').length + rest.length ≤ (b :: xs).length := by
          simpa [hp] using hlen
        refine ⟨by omega, ?_, s', ?_⟩
        · have hpl := pairOut_length vBits (c :: p')
          simp only [List.length_append, hpl]
          nlinarith
        · have hpre := ((hitem.trans (by simpa [p, rest, hp] using hrd)).trans hchk).le le_rfl
          have htot := (hpre.trans hpair).trans hrec
          have hrev : ((pairsOut (incBits vBits) (parseItems rest)).2.reverse ++
              ((pairOut vBits (c :: p')).reverse ++ r)) =
              (pairOut vBits (c :: p') ++
                (pairsOut (incBits vBits) (parseItems rest)).2).reverse ++ r := by
            simp [List.reverse_append, List.append_assoc]
          rw [hrev] at htot
          refine htot.mono ?_
          have hmul : rest.length * (6 * ((incBits vBits).length + rest.length) + 28) ≤
              rest.length * (6 * (vBits.length + (b :: xs).length) + 28) :=
            Nat.mul_le_mul_left _ (by omega)
          simp only [List.length_cons] at hp_len hmul ⊢
          nlinarith

private theorem run_all (x : List Bool) :
    ∃ s S, RunLe prog (200 * (x.length + 1) ^ 2)
      ⟨some .target, false, update (fun _ => []) .X x⟩
      ⟨some .done, s, S⟩ ∧ S .O = emitFlow x := by
  have hstart : update (fun _ => ([] : List Bool)) K.X x = st x [] [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hstart]
  let tBits := (parseFrame x).1
  let rest := (parseFrame x).2
  have hlen : tBits.length + rest.length ≤ x.length := parseFrame_length_le x
  have h1 := target_run x [] [] [] [] [] [] false
  simp only [List.append_nil] at h1
  cases ht : tBits with
  | nil =>
    have h2 : Run prog 1 ⟨some .chkT, false, st rest [] [] [] [] [] []⟩
        ⟨some .yes, true, st rest [] [] [] [] [] []⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st]
    have h3 := emitR_run (M := prog) (self := Lab.yes) (next := .done) (k := K.O)
      (ys := bitEncode yesInst) rfl true (st rest [] [] [] [] [] [])
    have htot := (((h1.trans (by simpa [tBits, rest, ht] using h2)).trans h3).le le_rfl)
    refine ⟨true, _, htot.mono ?_, ?_⟩
    · simp only [show (parseFrame x).1 = [] from ht, List.length_nil]
      nlinarith
    · simp [emitFlow, show (parseFrame x).1 = [] from ht, st]
  | cons b p =>
    have h2 : Run prog 1 ⟨some .chkT, false, st rest (b :: p).reverse (b :: p).reverse [] [] [] []⟩
        ⟨some .tRaw, false, st rest (b :: p).reverse (b :: p).reverse [] [] [] []⟩ := by
      apply Run.single
      have hne : (b :: p).reverse ≠ [] := by simp
      cases hrev : (b :: p).reverse with
      | nil => exact absurd hrev hne
      | cons d ds => simp [prog, TM2.stepAux, st]
    obtain ⟨s3, h3⟩ := move_run (M := prog) (a := K.A2) (b := K.O) (self := .tRaw) (next := .tZero)
      rfl (by decide) (st rest (b :: p).reverse (b :: p).reverse [] [] [] []) false
    have e3 : update (update (st rest (b :: p).reverse (b :: p).reverse [] [] [] []) K.A2 []) K.O
        ((st rest (b :: p).reverse (b :: p).reverse [] [] [] [] K.A2).reverse ++
          st rest (b :: p).reverse (b :: p).reverse [] [] [] [] K.O) =
        st rest (b :: p).reverse [] [] [] [] (b :: p) := by funext k; cases k <;> simp [st]
    rw [e3] at h3
    have h4 := (emit_run (M := prog) (self := Lab.tZero) (next := .tDel) (k := K.O)
      (xs := [false]) rfl s3 (st rest (b :: p).reverse [] [] [] [] (b :: p))).le le_rfl
    have e4 : update (st rest (b :: p).reverse [] [] [] [] (b :: p)) K.O
        ([false].reverse ++ st rest (b :: p).reverse [] [] [] [] (b :: p) K.O) =
        st rest (b :: p).reverse [] [] [] [] ([false] ++ (b :: p)) := by funext k; cases k <;> rfl
    rw [e4] at h4
    obtain ⟨s5, h5⟩ := expandBits_none_run (a := K.A) (o := K.O) (wd := wdDel)
      (self := .tDel) (next := .stEnd) rfl (by decide) (b :: p).reverse s3
      (st rest (b :: p).reverse [] [] [] [] ([false] ++ (b :: p))) rfl
    have hdelT : ((b :: p).reverse.flatMap wdDel).reverse ++ ([false] ++ (b :: p)) =
        delimit (b :: p) ++ (b :: p) := by
      rw [List.reverse_flatMap, List.reverse_reverse, delimit_eq, List.append_assoc]
      rfl
    have e5 : update (update (st rest (b :: p).reverse [] [] [] [] ([false] ++ (b :: p))) K.A [])
        K.O (((b :: p).reverse.flatMap wdDel).reverse ++
          st rest (b :: p).reverse [] [] [] [] ([false] ++ (b :: p)) K.O) =
        st rest [] [] [] [] [] (delimit (b :: p) ++ (b :: p)) := by
      funext k
      cases k <;> try rfl
      exact hdelT
    rw [e5] at h5
    set suf := [false, false, true, true, false] ++ delimit (b :: p) ++ (b :: p)
    have h6 := (emitR_run (M := prog) (self := Lab.stEnd) (next := .initV) (k := K.O)
      (ys := [false, false, true, true, false]) rfl s5
      (st rest [] [] [] [] [] (delimit (b :: p) ++ (b :: p)))).le le_rfl
    have e6 : update (st rest [] [] [] [] [] (delimit (b :: p) ++ (b :: p))) K.O
        ([false, false, true, true, false] ++
          st rest [] [] [] [] [] (delimit (b :: p) ++ (b :: p)) K.O) =
        st rest [] [] [] [] [] suf := by funext k; cases k <;> simp [st, suf, List.append_assoc]
    rw [e6] at h6
    have h7 := (emitR_run (M := prog) (self := Lab.initV) (next := .item) (k := K.V)
      (ys := [false, true]) rfl s5 (st rest [] [] [] [] [] suf)).le le_rfl
    have h2enc : encodeNat 2 = [false, true] := rfl
    have e7 : update (st rest [] [] [] [] [] suf) K.V
        ([false, true] ++ st rest [] [] [] [] [] suf K.V) =
        st rest [] [] (encodeNat 2) [] [] suf := by
      funext k; cases k <;> simp [st, h2enc]
    rw [e7] at h7
    obtain ⟨hvLen, haLen, s8, h8⟩ := items_run rest.length rest (encodeNat 2) [] suf s5 le_rfl
    set vEnd := (pairsOut (encodeNat 2) (parseItems rest)).1
    set arcOut := (pairsOut (encodeNat 2) (parseItems rest)).2
    simp only [List.append_nil] at h8
    obtain ⟨s9, h9⟩ := move_run (M := prog) (a := K.R) (b := K.O) (self := .endLoop)
      (next := .nRev) rfl (by decide) (st [] [] [] vEnd [] arcOut.reverse suf) s8
    have e9 : update (update (st [] [] [] vEnd [] arcOut.reverse suf) K.R []) K.O
        ((st [] [] [] vEnd [] arcOut.reverse suf K.R).reverse ++
          st [] [] [] vEnd [] arcOut.reverse suf K.O) =
        st [] [] [] vEnd [] [] (arcOut ++ suf) := by funext k; cases k <;> simp [st]
    rw [e9] at h9
    obtain ⟨s10, h10⟩ := move_run (M := prog) (a := K.V) (b := K.V2) (self := .nRev)
      (next := .nZero) rfl (by decide) (st [] [] [] vEnd [] [] (arcOut ++ suf)) s9
    have e10 : update (update (st [] [] [] vEnd [] [] (arcOut ++ suf)) K.V []) K.V2
        ((st [] [] [] vEnd [] [] (arcOut ++ suf) K.V).reverse ++
          st [] [] [] vEnd [] [] (arcOut ++ suf) K.V2) =
        st [] [] [] [] vEnd.reverse [] (arcOut ++ suf) := by funext k; cases k <;> simp [st]
    rw [e10] at h10
    have h11 := (emit_run (M := prog) (self := Lab.nZero) (next := .nBits) (k := K.O)
      (xs := [false]) rfl s10 (st [] [] [] [] vEnd.reverse [] (arcOut ++ suf))).le le_rfl
    have e11 : update (st [] [] [] [] vEnd.reverse [] (arcOut ++ suf)) K.O
        ([false].reverse ++ st [] [] [] [] vEnd.reverse [] (arcOut ++ suf) K.O) =
        st [] [] [] [] vEnd.reverse [] ([false] ++ (arcOut ++ suf)) := by
      funext k; cases k <;> rfl
    rw [e11] at h11
    obtain ⟨s12, h12⟩ := expandBits_none_run (a := K.V2) (o := K.O) (wd := wdDel)
      (self := .nBits) (next := .done) rfl (by decide) vEnd.reverse s10
      (st [] [] [] [] vEnd.reverse [] ([false] ++ (arcOut ++ suf))) rfl
    have hdelN : (vEnd.reverse.flatMap wdDel).reverse ++ ([false] ++ (arcOut ++ suf)) =
        delimit vEnd ++ arcOut ++ suf := by
      rw [List.reverse_flatMap, List.reverse_reverse, delimit_eq, List.append_assoc,
        List.append_assoc]
      rfl
    have hpre := (((((((((h1.trans (by simpa [tBits, rest, ht] using h2)).le le_rfl).trans
      h3).trans h4).trans (h5.le le_rfl)).trans h6).trans h7).trans h8).trans h9).trans h10
    have htot := (hpre.trans h11).trans (h12.le le_rfl)
    refine ⟨s12, _, htot.mono ?_, ?_⟩
    · have hlen' : p.length + 1 + rest.length ≤ x.length := by
        simpa [tBits, ht, List.length_cons] using hlen
      have htb : (parseFrame x).1.length = p.length + 1 := by
        change tBits.length = _; rw [ht]; rfl
      simp only [st, List.length_reverse, h2enc, List.length_cons, List.length_nil] at hvLen haLen ⊢
      nlinarith
    · change (vEnd.reverse.flatMap wdDel).reverse ++ ([false] ++ (arcOut ++ suf)) = emitFlow x
      rw [hdelN]
      simp only [emitFlow, show (parseFrame x).1 = b :: p from ht, vEnd, arcOut, suf, rest,
        List.append_assoc]

private abbrev flowComp : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := [.X, .A, .A2, .V, .V2, .R, .O]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem isPolyTime_emitFlow : IsPolyTime emitFlow :=
  Host.isPolyTime_reduction (c := flowComp) (cX := K.X) (cO := K.O) (gX := id)
    (start := Lab.target) (done := Lab.done) (Equiv.refl Bool) emitFlow
    (Polynomial.C 200 * (Polynomial.X + 1) ^ 2) rfl fun x => by
      obtain ⟨s, S, hr, ho⟩ := run_all x
      refine ⟨s, S, ?_, ?_⟩
      · simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add] using hr
      · simpa [Equiv.refl_symm] using ho

end FlowMachine

/-! ### Assembly -/

/-- **SAT reduces to MINIMUM EDGE-COST FLOW.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND32] (Even and Johnson, 1977,
unpublished). -/
public theorem satDec_polyManyOneRed_minimumEdgeCostFlow :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumEdgeCostFlowDec := by
  refine ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ?_
  refine ⟨emitFlow ∘ reduceSS, isPolyTime_reduceSS.comp FlowMachine.isPolyTime_emitFlow, ?_⟩
  intro x
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS x, Function.comp_apply]
  have hss_valid : ∃ as t, reduceSS x = encodeSS as t := by
    unfold reduceSS
    cases decodeKG x with
    | none => exact ⟨[], 1, rfl⟩
    | some q =>
      rcases q with ⟨k, n, bits⟩
      dsimp only
      split_ifs
      · exact ⟨_, _, rfl⟩
      · exact ⟨[], 1, rfl⟩
  obtain ⟨as, t, hss⟩ := hss_valid
  rw [hss, emitFlow_encodeSS, Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true]
  simp [minimumEdgeCostFlowDec, bitDecode_bitEncode, fromSubsetSum_iff]

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow
