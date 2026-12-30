/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuotientCutMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to QUOTIENT CUT

QUOTIENT CUT asks whether a graph with vertex weights and edge costs has a cut whose two sides have
positive weight and whose cost is at most `K` times the smaller of these weights. This module proves
`satDec_polyManyOneRed_quotientCut`: SAT reduces to QUOTIENT CUT by a polynomial-time many-one
reduction.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuotientCut

open BitstringEncoding Finset
open BBalancedCut (weight cutCost)
open Cslib.Complexity.PolynomialEncoding

-- The construction. Let `xs` be a list of sum `2 * S`. The vertices `0` and `1` are hubs of weight
-- `S + 1`, joined by an edge of cost `1`. The entry of `xs` at position `i` gives the vertex
-- `i + 2`, whose weight is the entry and which is joined to each hub by an edge whose cost is also
-- the entry. The bound is `K = 1`.
--
-- If both hubs are on one side of a cut, the cut costs twice the weight of the other side, which is
-- too much unless that side has weight `0`. If the cut separates the hubs, it costs `2 * S + 1`,
-- half the total weight, wherever the other vertices are. So a cut qualifies exactly when it
-- separates the hubs and the entries on each side sum to `S`.

-- The edges between the hub `h` and the vertices of the entries.
private def spokes (xs : List ℕ) (h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range xs.length).map fun i => (h, i + 2, xs.getD i 0)

private def twoHubs (S : ℕ) (xs : List ℕ) : QuotientCutInstance :=
  (xs.length + 2, (S + 1) :: (S + 1) :: xs, (0, 1, 1) :: (spokes xs 0 ++ spokes xs 1), 1)

private theorem wellFormed_twoHubs (S : ℕ) (xs : List ℕ) : WellFormed (twoHubs S xs) := by
  -- The endpoints of an edge increase, and the second one determines the cost.
  have edge : ∀ e ∈ (twoHubs S xs).2.2.1, e.1 < e.2.1 ∧ e.2.1 < xs.length + 2 ∧
      e.2.2 = (1 :: xs).getD (e.2.1 - 1) 0 := by
    simp only [twoHubs, spokes, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
    rintro _ (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> simp [*]
  have nodup (h : ℕ) : (spokes xs h).Nodup :=
    List.nodup_range.map fun i j hij => by simpa using congrArg (fun e => e.2.1) hij
  refine ⟨rfl, ?_, fun e he => ?_, fun e₁ h₁ e₂ h₂ h => ?_, one_pos, le_rfl, one_pos⟩
  · refine List.nodup_cons.mpr ⟨by simp [spokes], (nodup 0).append (nodup 1) fun e h₀ h₁ => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h₀
    simp [spokes] at h₁
  · obtain ⟨hl, hr, -⟩ := edge e he
    exact ⟨hl.trans hr, hr, hl.ne⟩
  · obtain ⟨l₁, -, c₁⟩ := edge e₁ h₁
    obtain ⟨l₂, -, c₂⟩ := edge e₂ h₂
    have hu : e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 := by omega
    exact Prod.ext hu.1 (Prod.ext hu.2 (by rw [c₁, c₂, hu.2]))

/-! ### Cuts of the graph -/

-- The total weight of the entries whose vertices satisfy `q`.
private def entryWeight (xs : List ℕ) (q : ℕ → Prop) [DecidablePred q] : ℕ :=
  ∑ i ∈ range xs.length with q (i + 2), xs.getD i 0

private theorem weight_twoHubs (S : ℕ) (xs : List ℕ) (q : ℕ → Prop) [DecidablePred q] :
    weight (toBBalancedCut (twoHubs S xs)) {v ∈ range (xs.length + 2) | q v} =
      entryWeight xs q + (if q 1 then S + 1 else 0) + if q 0 then S + 1 else 0 := by
  simp [weight, toBBalancedCut, twoHubs, entryWeight, sum_filter, sum_range_succ']

private theorem cost_spokes (xs : List ℕ) (C : Finset ℕ) (h : ℕ) :
    (((spokes xs h).filter fun e => decide (e.1 ∈ C) ≠ decide (e.2.1 ∈ C)).map fun e => e.2.2).sum =
      entryWeight xs fun v => decide (h ∈ C) ≠ decide (v ∈ C) := by
  rw [spokes, List.filter_map, List.map_map]
  rfl

private theorem cut_iff {S : ℕ} {xs : List ℕ} (hS : xs.sum = 2 * S) {C : Finset ℕ}
    (hC : ∀ v ∈ C, v < xs.length + 2) :
    let i := toBBalancedCut (twoHubs S xs)
    let m := min (weight i C) (weight i (range (xs.length + 2) \ C))
    0 < m ∧ cutCost i C ≤ 1 * m ↔ (0 ∈ C ↔ 1 ∉ C) ∧ entryWeight xs (· ∈ C) = S := by
  intro i m
  have total : entryWeight xs (· ∈ C) + entryWeight xs (· ∉ C) = 2 * S := by
    rw [entryWeight, entryWeight, sum_filter_add_sum_filter_not, ← hS, ← List.toFinset_range,
      List.sum_toFinset _ List.nodup_range, Cslib.Complexity.Karp.EmitClique.map_getD_range]
  have inside := weight_twoHubs S xs (· ∈ C)
  rw [show ({v ∈ range (xs.length + 2) | v ∈ C} : Finset ℕ) = C by ext v; simpa using hC v]
    at inside
  have outside := weight_twoHubs S xs (· ∉ C)
  rw [← sdiff_eq_filter] at outside
  have cost : cutCost i C = (if 0 ∈ C ↔ 1 ∈ C then 0 else 1) +
      ((entryWeight xs fun v => decide (0 ∈ C) ≠ decide (v ∈ C)) +
        entryWeight xs fun v => decide (1 ∈ C) ≠ decide (v ∈ C)) := by
    rw [← cost_spokes, ← cost_spokes, ← List.sum_append, ← List.map_append, ← List.filter_append]
    by_cases h : 0 ∈ C ↔ 1 ∈ C <;> simp [i, cutCost, toBBalancedCut, twoHubs, h]
  simp only [m, i, inside, outside, cost]
  by_cases h₀ : 0 ∈ C <;> by_cases h₁ : 1 ∈ C <;> simp [h₀, h₁] <;> omega

private theorem feasible_twoHubs {S : ℕ} {xs : List ℕ} (hS : xs.sum = 2 * S) :
    QuotientCutFeasible (twoHubs S xs) ↔ ∃ s : List ℕ, s.Sublist xs ∧ s.sum = S := by
  -- Sublists are sets of positions, so equal entries stay distinct.
  have positions := List.exists_sublist_map_sum_eq_iff (List.range xs.length) List.nodup_range
    (fun i => xs.getD i 0) S
  simp only [Cslib.Complexity.Karp.EmitClique.map_getD_range, List.mem_range] at positions
  rw [positions]
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨{i ∈ range xs.length | i + 2 ∈ C}, by simp +contextual, ((cut_iff hS hC).mp h).2⟩
  · rintro ⟨T, hT, hs⟩
    have hC : ∀ v ∈ insert 0 (T.image (· + 2)), v < xs.length + 2 := by simpa using hT
    refine ⟨_, hC, (cut_iff hS hC).mpr ⟨by simp, ?_⟩⟩
    rw [← hs, entryWeight]
    congr 1
    ext i
    simpa using hT i

/-! ### The reduction from PARTITION -/

-- Doubling the entries of a list makes its sum even.
private def ofPartition (as : List ℕ) : QuotientCutInstance :=
  twoHubs as.sum (as.map (· * 2))

private theorem ofPartition_correct (as : List ℕ) :
    WellFormed (ofPartition as) ∧ QuotientCutFeasible (ofPartition as) ↔
      Partition.PartitionFeasible as := by
  have hS : (as.map (· * 2)).sum = 2 * as.sum := by
    simpa [mul_comm] using List.sum_map_mul_right as id 2
  rw [ofPartition, and_iff_right (wellFormed_twoHubs _ _), feasible_twoHubs hS,
    Partition.feasible_iff_doubled_sublist]

private theorem poly_ofPartition : PolyRaw ofPartition := by
  -- The reduction from PARTITION to SUBSET SUM writes the sum and the doubled entries.
  have both : PolyRaw fun as : List ℕ => (as.sum, as.map (· * 2)) :=
    ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum, fun as => by
      simp only [Partition.reduceToSubsetSum, bitDecode_bitEncode,
        ← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS]
      rfl⟩
  have hubs : PolyRaw fun p : ℕ × List ℕ => twoHubs p.1 p.2 := by
    unfold twoHubs spokes
    fun_prop
  exact both.comp hubs

-- A bit string that does not decode to a list goes to a malformed instance, with bound `0`.
private def fromPartition (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim (0, [], [], 0) ofPartition)

private theorem fromPartition_correct (x : List Bool) :
    Partition.partitionDec x = quotientCutDec (fromPartition x) := by
  rw [Partition.partitionDec, quotientCutDec, fromPartition, bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none => simp [WellFormed, BBalancedCut.WellFormed, toBBalancedCut]
  | some as => exact decide_eq_decide.mpr (ofPartition_correct as).symm

/-- **SAT reduces to QUOTIENT CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM QUOTIENT CUT; Park and Phillips
(1993). -/
public theorem satDec_polyManyOneRed_quotientCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quotientCutDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fromPartition, (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
      (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) poly_ofPartition _).comp
      KeyTheorems.PHCollapse.polyEncode, fromPartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.QuotientCut
