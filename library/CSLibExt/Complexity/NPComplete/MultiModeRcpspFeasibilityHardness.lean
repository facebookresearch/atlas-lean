/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiModeRcpspFeasibilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to multi-mode RCPSP feasibility

Reduce via binary PARTITION. Use the PARTITION membership machine to obtain the original
sum and the doubled weights. Each activity charges its doubled weight to one of two resources,
each with capacity the original sum. Since total demand equals total capacity, any feasible
assignment fills both resources exactly. Positions, not distinct weights, select the sublist.

The encoding step must copy each weight into both modes. It iterates over framed weights,
using three layers of framing around the unread input to pay for the two nested copies.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)

private def modes (a : ℕ) : List (List ℕ) := [[a, 0], [0, a]]

private def project (ws : List ℕ) (t : ℕ) : MultiModeRcpspFeasibilityInstance :=
  (2, ws.map modes, [t, t])

private theorem feasible_iff (ws : List ℕ) (t : ℕ) (ht : ws.sum = t * 2) :
    MultiModeRcpspFeasibilityFeasible (project ws t) ↔
      ∃ s : List ℕ, s.Sublist ws ∧ s.sum = t := by
  let rows := ws.map modes
  let w (j : Fin rows.length) := ws.get (Fin.cast (List.length_map (f := modes)) j)
  have row (j : Fin rows.length) : rows.get j = modes (w j) := by simp [rows, w]
  have recover : (List.finRange rows.length).map w = ws := by
    apply List.ext_getElem
    · simp [rows]
    · intro i hi hi'
      simp [w]
  have total : ∑ j, w j = t * 2 := by rw [Fin.sum_univ_def, recover, ht]
  have sub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange rows.length) w t
  rw [recover] at sub
  rw [sub]
  -- The load on resource zero is a sublist sum; the two loads add to twice the budget.
  have loads (μ : Fin rows.length → ℕ) (hμ : ∀ j, μ j < 2) :
      (∀ k < 2, ∑ j, ((rows.get j).getD (μ j) []).getD k 0 ≤ [t, t].getD k 0) ↔
        ∑ j ∈ Finset.univ.filter (fun j => μ j = 0), w j = t := by
    let load (k : ℕ) := ∑ j, ((rows.get j).getD (μ j) []).getD k 0
    have choice (j) : μ j = 0 ∨ μ j = 1 := by have := hμ j; omega
    have first : load 0 = ∑ j ∈ Finset.univ.filter (fun j => μ j = 0), w j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rw [row]
      rcases choice j with e | e <;> rw [e] <;> rfl
    have both : load 0 + load 1 = t * 2 := by
      unfold load
      rw [← Finset.sum_add_distrib, ← total]
      apply Finset.sum_congr rfl
      intro j _
      rw [row]
      rcases choice j with e | e <;> simp [e, modes, List.getD]
    rw [← first]
    constructor
    · intro h
      have h₀ : load 0 ≤ t := h 0 (by decide)
      have h₁ : load 1 ≤ t := h 1 (by decide)
      omega
    · intro h k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exact h.le
      · change load 1 ≤ t
        omega
  change (∃ μ : Fin rows.length → ℕ, (∀ j, μ j < (rows.get j).length) ∧ _) ↔ _
  have len (j : Fin rows.length) : (rows.get j).length = 2 := by rw [row]; rfl
  simp only [len, List.mem_finRange, implies_true, true_and]
  constructor
  · rintro ⟨μ, hμ, h⟩
    exact ⟨_, (loads μ hμ).mp h⟩
  · rintro ⟨S, hS⟩
    let μ (j : Fin rows.length) : ℕ := if j ∈ S then 0 else 1
    have hμ (j) : μ j < 2 := by unfold μ; split <;> decide
    refine ⟨μ, hμ, (loads μ hμ).mpr ?_⟩
    simpa [μ] using hS

private theorem project_correct (as : List ℕ) :
    multiModeRcpspFeasibilityDec (bitEncode (project (as.map (· * 2)) as.sum)) = true ↔
      Partition.PartitionFeasible as := by
  have wf : WellFormed (project (as.map (· * 2)) as.sum) := by
    simp [WellFormed, project, modes]
  have ht : (as.map (· * 2)).sum = as.sum * 2 := by
    simpa using List.sum_map_mul_right as id 2
  simp only [multiModeRcpspFeasibilityDec, bitDecode_bitEncode, decide_eq_true_eq, wf, true_and,
    feasible_iff _ _ ht, Partition.feasible_iff_doubled_sublist]

/-! ### Writing the activities -/

-- The payload `p` already encodes the doubled weight. A zero consumption has empty payload.
private def activity (p : Bits) : Bits :=
  delimit (delimit (delimit p ++ delimit []) ++ delimit (delimit [] ++ delimit p))

private def state (input output : Bits) : Bits :=
  delimit (delimit (delimit input)) ++ output

private def unread (s : Bits) : Bits := firstFrame (firstFrame (firstFrame s))

private def advance (s : Bits) : Bits :=
  let xs := unread s
  if xs.isEmpty then s else state (afterFrame xs) (afterFrame s ++ activity (firstFrame xs))

-- For a payload of length n, the input accounts for at least 8 · 2n bits, even on
-- malformed states. The activity takes 16n + 21 bits; the three new frame terminators
-- add 7 more. Encoding this bit list costs 3 bits per bit, so growth is at most 3 · 28.
private theorem advance_bound (s : Bits) :
    (bitEncode (advance s)).length ≤ (bitEncode s).length + 84 := by
  rw [length_bitEncode_bits, length_bitEncode_bits]
  have h₁ := length_frames s
  have h₂ := length_frames (firstFrame s)
  have h₃ := length_frames (firstFrame (firstFrame s))
  have h₄ := length_frames (unread s)
  simp only [advance]
  split
  · omega
  · simp only [state, activity, List.length_append, length_delimit, List.length_nil]
    unfold unread at *
    omega

private theorem poly_advance : IsPolyTime advance := by
  have input := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  have p := input.comp polyFirstFrame
  have left := polyPack p (polyConst (delimit []))
  have right := polyPack (polyConst []) (p.comp polyDelimit)
  have row := (polyPack left (right.comp polyDelimit)).comp polyDelimit
  have rest := ((input.comp polyAfterFrame).comp polyDelimit).comp polyDelimit
  exact polyIte (input.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack rest (polyAppend polyAfterFrame row))

private theorem advance_all (ws : List ℕ) (out : Bits) (n : ℕ) (hn : ws.length ≤ n) :
    advance^[n] (state (bitEncode ws) out) = state [] (out ++ bitEncode (ws.map modes)) := by
  have read (xs ys : Bits) : unread (state xs ys) = xs := by
    have one (p : Bits) : firstFrame (delimit p) = p := by
      simpa using firstFrame_delimit p []
    simp [unread, state, one]
  induction ws generalizing out n with
  | nil =>
    have stop : advance (state [] out) = state [] out := by simp [advance, read]
    simpa only [List.map_nil, show bitEncode ([] : List ℕ) = [] from rfl,
      show bitEncode ([] : List (List (List ℕ))) = [] from rfl, List.append_nil] using
      Function.iterate_fixed stop n
  | cons a ws ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have step : advance (state (bitEncode (a :: ws)) out) =
          state (bitEncode ws) (out ++ delimit (bitEncode (modes a))) := by
        have ne : (delimit (bitEncode a) ++ bitEncode ws).isEmpty = false := by
          simp [List.isEmpty_eq_false_iff, List.ne_nil_iff_length_pos]
        rw [advance, read, bitEncode_cons]
        simp only [ne, Bool.false_eq_true, ↓reduceIte, afterFrame_delimit, firstFrame_delimit]
        unfold state
        rw [afterFrame_delimit]
        simp only [activity, modes, bitEncode_cons, show bitEncode (0 : ℕ) = [] from rfl,
          show bitEncode ([] : List ℕ) = [] from rfl,
          show bitEncode ([] : List (List ℕ)) = [] from rfl, List.append_nil]
      rw [Function.iterate_succ_apply, step, ih _ _ (by simpa using hn), List.map_cons,
        bitEncode_cons, List.append_assoc]

private def activities (xs : Bits) : Bits :=
  let s := state xs []
  afterFrame (advance^[(bitEncode s).length + 1] s)

private theorem activities_encode (ws : List ℕ) :
    activities (bitEncode ws) = bitEncode (ws.map modes) := by
  have size : ws.length ≤ (bitEncode ws).length := by
    simpa only [List.length_map] using! length_le_length_flatten_delimit (ws.map bitEncode)
  have hn : ws.length ≤ (bitEncode (state (bitEncode ws) [])).length + 1 := by
    rw [length_bitEncode_bits]
    simp only [state, List.length_append, length_delimit, List.length_nil]
    omega
  simp only [activities, advance_all ws [] _ hn]
  rw [state, afterFrame_delimit, List.nil_append]

/-! ### The reduction on arbitrary bit strings -/

-- `reduceToSubsetSum` provides the capacity in its first frame. Reject framing failures
-- separately: its fallback SUBSET-SUM instance has no items and a positive target, which
-- would give a feasible project with no activities.
private def reducePartition (x : Bits) : Bits :=
  let y := Partition.reduceToSubsetSum x
  let cap := delimit (firstFrame y)
  if (bitDecode (α := List ℕ) x).isSome then
    delimit (bitEncode (2 : ℕ)) ++ (delimit (activities (afterFrame y)) ++ (cap ++ cap))
  else []

private theorem poly_reducePartition : IsPolyTime reducePartition := by
  have init := polyPack (polyDelimit.comp polyDelimit) (polyConst [])
  have acts : IsPolyTime activities :=
    (init.comp (poly_advance.iterate 84 advance_bound)).comp polyAfterFrame
  have y := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have cap := (y.comp polyFirstFrame).comp polyDelimit
  have valid := polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime _⟩
  exact polyIte valid (polyPack (polyConst (bitEncode (2 : ℕ)))
    (polyPack ((y.comp polyAfterFrame).comp acts) (polyAppend cap cap))) (polyConst [])

private theorem reducePartition_correct (x : Bits) :
    Partition.partitionDec x = multiModeRcpspFeasibilityDec (reducePartition x) := by
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have bad : bitDecode (α := MultiModeRcpspFeasibilityInstance) [] = none := rfl
    simp [Partition.partitionDec, reducePartition, hx, multiModeRcpspFeasibilityDec, bad]
  | some as =>
    have code : Partition.reduceToSubsetSum x =
        delimit (bitEncode as.sum) ++ bitEncode (as.map (· * 2)) := by
      rw [Partition.reduceToSubsetSum, hx, bitEncode_eq_flatMap]
      rfl
    have out : reducePartition x = bitEncode (project (as.map (· * 2)) as.sum) := by
      simp only [reducePartition, hx, Option.isSome_some, ↓reduceIte, code, firstFrame_delimit,
        afterFrame_delimit, activities_encode]
      change _ = delimit (bitEncode (2 : ℕ)) ++
        (delimit (bitEncode ((as.map (· * 2)).map modes)) ++ bitEncode [as.sum, as.sum])
      simp only [bitEncode_cons, show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil]
    rw [out, Bool.eq_iff_iff, project_correct]
    simp [Partition.partitionDec, hx]

/-- **SAT reduces to MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kolisch and Drexl (1997); Hartmann (2001). -/
public theorem satDec_polyManyOneRed_multiModeRcpspFeasibility :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiModeRcpspFeasibilityDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reducePartition, poly_reducePartition, reducePartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility
