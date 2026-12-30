/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMOpenShopThreeMachinesDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Order.Interval.Set.Disjoint

/-!
# SAT reduces to MPM OPEN SHOP WITH THREE MACHINES

We reduce via binary PARTITION using the two-window method of `PrecedenceMultiprocessorScheduling`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines

open MPMFlowShopThreeMachines (MPMFlowShopInstance WellFormed MPMWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BitstringEncoding Partition

-- A single stage may use machines 0 and 1. The bound must be positive even for zero total work.
private def oneStage (p : ℕ × List ℕ) : MPMFlowShopInstance :=
  ((1, p.2.map (fun a => [a]), if p.1 = 0 then 1 else p.1), [[0, 1]])

private theorem wellFormed_oneStage (b : ℕ) (ds : List ℕ) : WellFormed (oneStage (b, ds)) := by
  simp [WellFormed, MPMWellFormed, FlowShopScheduling.WellFormed, oneStage]
  split <;> omega

private theorem feasible_oneStage {b : ℕ} {ds : List ℕ} (ht : ds.sum = 2 * b) :
    MPMOpenShopThreeMachinesFeasible (oneStage (b, ds)) ↔
      ∃ s : List ℕ, s.Sublist ds ∧ s.sum = b := by
  let J := Fin (ds.map (fun d => [d])).length
  have bound (i : J) : i.val < ds.length := by simpa using i.isLt
  have duration (i : J) : ((ds.map (fun d => [d])).get i).getD 0 0 = ds.getD i.val 0 := by
    rw [List.getD_eq_getElem ds 0 (bound i), List.get_eq_getElem, List.getElem_map]
    rfl
  -- Specialize eligibility, disjointness and completion to the unique stage.
  simp only [MPMOpenShopThreeMachinesFeasible, oneStage, IsMPMOpenShopSchedule,
    completionTime, Finset.sup_le_iff, List.length_singleton, Fin.forall_fin_one,
    Fin.val_zero, duration, ← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    Prod.mk.injEq, and_true, ne_eq, not_true_eq_false, false_implies]
  constructor
  · rintro ⟨σ, a, ⟨ha, -, hd⟩, he⟩
    by_cases hb : b = 0
    · exact ⟨[], List.nil_sublist _, hb.symm⟩
    have finish (i : J) : σ i 0 + ds.getD i.val 0 ≤ b := by
      simpa only [ite_eq_right hb] using he i (Finset.mem_univ _)
    -- Concatenate the machines' timelines. An empty interval may lie inside another
    -- interval, so move all zero-duration jobs to the origin before applying separation.
    let start (i : J) := if ds.getD i.val 0 = 0 then 0 else
      if a i 0 = 0 then σ i 0 else b + σ i 0
    have window (i : J) : (start i + ds.getD i.val 0 ≤ b ∨ b ≤ start i) ∧
        start i + ds.getD i.val 0 ≤ b + b := by
      have := finish i
      unfold start
      split_ifs <;> omega
    have separate (i j : J) (hij : i ≠ j) :
        start i + ds.getD i.val 0 ≤ start j ∨ start j + ds.getD j.val 0 ≤ start i := by
      have hi := finish i
      have hj := finish j
      have mi : (a i 0).val ∈ [0, 1] := ha i
      have mj : (a j 0).val ∈ [0, 1] := ha j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mi mj
      have h := hd i j hij
      unfold start
      split_ifs <;> omega
    let job (i : ℕ) (hi : i < ds.length) : J := ⟨i, by simpa using hi⟩
    refine FlowShop.sublist_of_two_windows (r := b) ht
      (fun i => if hi : i < ds.length then start (job i hi) else 0) ?_ ?_ ?_
    · intro i hi
      rw [dite_eq_left hi]
      exact (window (job i hi)).1
    · intro i hi
      rw [dite_eq_left hi]
      exact (window (job i hi)).2
    · intro i hi j hj hij
      rw [dite_eq_left hi, dite_eq_left hj]
      exact separate (job i hi) (job j hj) (fun h => hij.ne (congrArg Fin.val h))
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨t, -, window, separate⟩ := FlowShop.placeSublist hs (l := 0) (r := b) (b := b)
      (d := b + b) le_rfl (by omega) (by omega)
    -- Shift the second window back by b and run it on machine 1.
    let u (i : J) := t.getD i.val 0
    refine ⟨fun i _ => if u i < b then u i else u i - b,
      fun i _ => if u i < b then 0 else 1, ⟨?_, fun _ => trivial, ?_⟩, ?_⟩
    · intro i
      dsimp only
      split <;> decide
    · intro i j hij hm
      dsimp only at hm ⊢
      have h : u i + ds.getD i.val 0 ≤ u j ∨ u j + ds.getD j.val 0 ≤ u i := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact separate i (bound i) j (bound j) h
        · exact (separate j (bound j) i (bound i) h).symm
      split_ifs at hm ⊢ <;> omega
    · intro i _
      have h := window i (bound i)
      dsimp only [u]
      split_ifs <;> omega

private theorem poly_oneStage : PolyRaw oneStage := by
  have hj : PolyRaw (fun p : ℕ × List ℕ => p.2.map (fun a => [a])) :=
    PolyRaw.listMap (f := fun _ a => [a]) PolyRaw.snd PolyRaw.snd.singleton
  have ht : PolyRaw (fun p : ℕ × List ℕ => if p.1 = 0 then 1 else p.1) := by
    have hz : PolyRaw (fun p : ℕ × List ℕ => decide (p.1 = 0)) :=
      (PolyRaw.fst.pair (PolyRaw.const 0)).comp PolyRaw.natEq
    simpa using hz.ite (PolyRaw.const 1) PolyRaw.fst
  exact ((PolyRaw.const 1).pair (hj.pair ht)).pair (PolyRaw.const [[0, 1]])

/-- **SAT reduces to MPM OPEN SHOP WITH THREE MACHINES (OMPM3||C_max).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Gonzalez and Sahni (1976) (abstract; $O3||C_{\max}$, the
special case $\mu_j = \{M_j\}$); Brucker and Knust's classification. -/
public theorem satDec_polyManyOneRed_mpmOpenShopThreeMachines :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmOpenShopThreeMachinesDec := by
  refine (partition_npComplete.2 _ cook_levin_SAT_np_complete.1).trans ?_
  -- The PARTITION membership map already encodes the sum paired with the doubled lengths.
  obtain ⟨f, hf, henc⟩ := poly_oneStage
  have valid := polyDecodable_list polyDecodable_nat (fun x => x) PolyRaw.id.isPolyTime
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hf)
    (KeyTheorems.PHCollapse.polyConst []), ?_⟩
  intro x
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have bad : mpmOpenShopThreeMachinesDec [] = false := rfl
    simp [partitionDec, hx, bad]
  | some xs =>
    have ht : (xs.map (· * 2)).sum = 2 * xs.sum := by
      simpa [mul_comm] using List.sum_map_mul_right xs id 2
    have he : f (Cslib.Complexity.Karp.encodeSS (xs.map (· * 2)) xs.sum) =
        bitEncode (oneStage (xs.sum, xs.map (· * 2))) := by
      rw [← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS]
      exact henc (xs.sum, xs.map (· * 2))
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, hx, Option.isSome_some, ite_true, Function.comp_apply,
      reduceToSubsetSum, he, mpmOpenShopThreeMachinesDec, bitDecode_bitEncode,
      decide_eq_true_eq, wellFormed_oneStage, true_and, feasible_oneStage ht,
      feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopThreeMachines
