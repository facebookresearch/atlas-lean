/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to B-BALANCED CUT

The definitions are from `WantedExt.Complexity.NPComplete.BBalancedCutWanted`.
We reduce PARTITION to a graph with one vertex per list position, the original weights, no edges,
`b = 1/2` and `K = 1`. The two sides must then have equal total weight. On raw strings we copy the
entire input into the weight field, so malformed framing is rejected by the target decoder itself.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BBalancedCut

@[expose] public section

/-- An instance: the vertex count `n`, the vertex weights, the edges `(u, v, c(e))`, the balance
`b = p / q` as `(p, q)`, and the bound `K`. -/
abbrev BBalancedCutInstance := ℕ × List ℕ × List (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: one weight per vertex; every edge joins two different
vertices below `n`, with at most one edge per unordered pair; `0 < b ≤ 1/2`; and `0 < K`. -/
def WellFormed (i : BBalancedCutInstance) : Prop :=
  i.2.1.length = i.1 ∧ i.2.2.1.Nodup ∧
    (∀ e ∈ i.2.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
    (∀ e1 ∈ i.2.2.1, ∀ e2 ∈ i.2.2.1,
      (e1.1 = e2.1 ∧ e1.2.1 = e2.2.1 ∨ e1.1 = e2.2.1 ∧ e1.2.1 = e2.1) → e1 = e2) ∧
    0 < i.2.2.2.1.1 ∧ 2 * i.2.2.2.1.1 ≤ i.2.2.2.1.2 ∧ 0 < i.2.2.2.2

/-- The total weight `w(S)` of a set `S` of vertices. -/
def weight (i : BBalancedCutInstance) (S : Finset ℕ) : ℕ :=
  ∑ v ∈ S, i.2.1.getD v 0

/-- The weight of the cut `C`: the total cost of the edges with exactly one endpoint in `C`. -/
def cutCost (i : BBalancedCutInstance) (C : Finset ℕ) : ℕ :=
  ((i.2.2.1.filter fun e => decide (e.1 ∈ C) ≠ decide (e.2.1 ∈ C)).map fun e => e.2.2).sum

/-- There is a cut `C ⊆ V` with `min {w(C), w(V − C)} ≥ b · w(V)` and weight at most `K`. -/
def BBalancedCutFeasible (i : BBalancedCutInstance) : Prop :=
  ∃ C : Finset ℕ, (∀ v ∈ C, v < i.1) ∧
    i.2.2.2.1.1 * weight i (Finset.range i.1) ≤
      i.2.2.2.1.2 * min (weight i C) (weight i (Finset.range i.1 \ C)) ∧
    cutCost i C ≤ i.2.2.2.2

open Classical in
/-- B-BALANCED CUT as a decision problem over bitstrings. -/
noncomputable def bBalancedCutDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BBalancedCutInstance) x with
  | some i => decide (WellFormed i ∧ BBalancedCutFeasible i)
  | none => false

end

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding StreamScan
open BitstringEncoding

private def ofPartition (ws : List ℕ) : BBalancedCutInstance :=
  (ws.length, ws, [], (1, 2), 1)

-- Selecting positions, not values, allows repeated and zero weights.
private theorem feasible_ofPartition (ws : List ℕ) :
    Partition.PartitionFeasible ws ↔ BBalancedCutFeasible (ofPartition ws) := by
  have cuts (z : ℕ) : (∃ s : List ℕ, s.Sublist ws ∧ s.sum = z) ↔
      ∃ C : Finset ℕ, (∀ v ∈ C, v < ws.length) ∧ weight (ofPartition ws) C = z := by
    simpa only [weight, ofPartition, Karp.EmitClique.map_getD_range, List.mem_range] using
      List.exists_sublist_map_sum_eq_iff (List.range ws.length) List.nodup_range
        (fun v => ws.getD v 0) z
  have total : weight (ofPartition ws) (Finset.range ws.length) = ws.sum := by
    simpa only [weight, ofPartition, List.toFinset_range, Karp.EmitClique.map_getD_range] using
      List.sum_toFinset (fun v => ws.getD v 0) (List.nodup_range (n := ws.length))
  have balance (C : Finset ℕ) (hC : ∀ v ∈ C, v < ws.length) :
      1 * weight (ofPartition ws) (Finset.range ws.length) ≤
        2 * min (weight (ofPartition ws) C) (weight (ofPartition ws) (Finset.range ws.length \ C)) ↔
      weight (ofPartition ws) C * 2 = ws.sum := by
    have hsub : C ⊆ Finset.range ws.length := fun v hv => Finset.mem_range.mpr (hC v hv)
    have hsum : weight (ofPartition ws) (Finset.range ws.length \ C) +
        weight (ofPartition ws) C = ws.sum :=
      (Finset.sum_sdiff (f := fun v => ws.getD v 0) hsub).trans total
    omega
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨C, hC, hw⟩ := (cuts s.sum).mp ⟨s, hs, rfl⟩
    exact ⟨C, hC, (balance C hC).mpr (by rwa [hw]), Nat.zero_le _⟩
  · rintro ⟨C, hC, hbal, -⟩
    obtain ⟨s, hs, hw⟩ := (cuts _).mpr ⟨C, hC, rfl⟩
    exact ⟨s, hs, by rw [hw]; exact (balance C hC).mp hbal⟩

-- Each complete weight frame contributes one mark to the vertex count. Only the first two
-- fields vary; the suffix (no edges, balance 1/2, bound 1) is the same as for the empty list.
private def cutString (x : List Bool) : List Bool :=
  delimit (bitEncode (marks [true] x).length) ++ (delimit x ++ bitEncode (ofPartition []).2.2)

private theorem decode_cutString (x : List Bool) :
    bitDecode (α := BBalancedCutInstance) (cutString x) =
      (bitDecode (α := List ℕ) x).map ofPartition := by
  unfold cutString
  rw [Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, bitDecode_bitEncode]
  rw [Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, bitDecode_bitEncode, Option.map_some, decode_list_nat]
  cases h : undelimitBlocks x with
  | none => rfl
  | some bs =>
    have count : (marks [true] x).length = bs.length := by
      rw [blocks_decode_sound h, marks_frames, List.flatten_replicate_singleton,
        List.length_replicate]
    simp only [count, Option.map_some, Option.bind_some, ofPartition, List.length_map]

private theorem poly_cutString : IsPolyTime cutString := by
  have hmarks : IsPolyTime (marks [true]) := polyBlocks _ _ _
  -- Feed one counter symbol per mark to the public unary-to-binary converter.
  have hlen : IsPolyTime (fun u : List Bool => bitEncode u.length) := by
    refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
      (gX := fun _ => Karp.EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl fun u => ?_
    obtain ⟨v, S, hrun, hout, -⟩ := UnaryNat.run_raw u.length [] false
      (Function.update (fun _ => []) .A (u.map fun _ => Karp.EmitSS.U))
      (by simp [TM2Program.cnt]) rfl rfl rfl rfl
    refine ⟨v, S, ?_, ?_⟩
    · simpa using hrun
    · simpa using hout
  exact polyAppend ((hmarks.comp hlen).comp polyDelimit)
    (polyAppend polyDelimit (KeyTheorems.PHCollapse.polyConst _))

/-- **SAT reduces to B-BALANCED CUT.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM B-BALANCED CUT; Garey, Johnson
and Stockmeyer (1976); Bui and Jones (1992). -/
public theorem satDec_polyManyOneRed_bBalancedCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bBalancedCutDec := by
  refine PolyManyOneRed.trans (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP)
    ⟨cutString, poly_cutString, fun x => ?_⟩
  simp only [Partition.partitionDec, bBalancedCutDec, decode_cutString]
  cases bitDecode (α := List ℕ) x with
  | none => rfl
  | some ws =>
    have hw : WellFormed (ofPartition ws) := by simp [WellFormed, ofPartition]
    exact decide_eq_decide.mpr ((feasible_ofPartition ws).trans (and_iff_right hw).symm)

end MetaMathlibExt.Complexity.NPComplete.BBalancedCut
