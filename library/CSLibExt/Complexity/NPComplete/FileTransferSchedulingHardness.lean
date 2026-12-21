/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FileTransferSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MultiprocessorScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.BinPacking
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to FILE TRANSFER SCHEDULING

This module proves `satDec_polyManyOneRed_fileTransferScheduling`: SAT (`Cslib.CookLevin.satDec`)
reduces to FILE TRANSFER SCHEDULING (`fileTransferSchedulingDec`) by a polynomial-time many-one
reduction that preserves the decision on every bit string.

## Proof outline

The reduction is derived here by reducing from BIN PACKING (`BinPacking.binPackingDec`), whose
NP-hardness is already established (`BinPacking.binPacking_npComplete`), via the two-vertex
embedding of MULTIPROCESSOR SCHEDULING:

1. Given positive file lengths `l₁, …, lₙ`, a port bound `k > 0`, and a makespan bound `B > 0`,
   the two-vertex FILE TRANSFER SCHEDULING instance `(2, [(0, 1, l₁), …, (0, 1, lₙ)], [k, k], B)`
   is well formed and is feasible if and only if the MULTIPROCESSOR SCHEDULING instance
   `(ls, k, B)` is feasible: every file is incident to both vertices `0` and `1`, and each vertex
   has `k` ports. By `MultiprocessorScheduling.feasible_iff_binPackingFeasible`, this holds if and
   only if `BinPacking.BinPackingFeasible (ls, B, k)`.
2. For `k > 0`, removing zero-size items from a BIN PACKING instance preserves feasibility, so
   positive lengths are obtained by filtering out empty payloads.
3. Degenerate cases (`k = 0`, all-zero item lists with `k > 0`, or `B = 0` with a positive item)
   and malformed bit strings are routed to either the canonical well-formed yes-instance
   `(2, [], [1, 1], 1)` or the undecodable empty bit string `[]`.
4. All bit-level operations (field splitting, frame validity checks, empty-frame removal, file
   tuple wrapping, and branching) are composed from `StreamScan`, `FrameLoop`, and
   `PHCollapse.polyConst`, yielding a polynomial-time map `toFileTransfer`.

The reduction is derived here: it proves the theorem directly from
`BinPacking.binPacking_npComplete` and `MultiprocessorScheduling.feasible_iff_binPackingFeasible`.

## References

* E. G. Coffman, Jr., M. R. Garey, D. S. Johnson and A. S. LaPaugh, "Scheduling file transfers",
  SIAM Journal on Computing 14(3) (1985), 744-780, doi:10.1137/0214054 (not read; unverified).
* P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem MINIMUM FILE
  TRANSFER SCHEDULING (not read; unverified).
* S. Nakano and T. Nishizeki, "Scheduling file transfers under port and channel constraints",
  ISA '91 Algorithms, Lecture Notes in Computer Science 557 (1991), 43-51,
  doi:10.1007/3-540-54945-5_48, Section 1 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingInstance BinPackingFeasible)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorScheduling
  (MultiprocessorSchedulingFeasible running taskLength feasible_iff_binPackingFeasible)
open MetaMathlibExt.Complexity.NPComplete.EqualCardinalityPartition (frames decodeNat_pos_iff)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIsEmpty polyIte)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-! ### Two-vertex embedding of multiprocessor scheduling and bin packing -/

-- Two vertices `0` and `1`, each with `k` ports, with one file `(0, 1, l)` per length `l` and
-- makespan bound `B`.
private abbrev twoVertex (ls : List ℕ) (k B : ℕ) : FileTransferSchedulingInstance :=
  (2, ls.map fun l => (0, 1, l), [k, k], B)

private theorem wellFormed_twoVertex {ls : List ℕ} {k B : ℕ}
    (hls : ∀ l ∈ ls, 0 < l) (hk : 0 < k) (hB : 0 < B) :
    WellFormed (twoVertex ls k B) := by
  refine ⟨?_, rfl, ?_, hB⟩
  · intro e he
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    exact ⟨Nat.zero_lt_two, Nat.one_lt_two, Nat.zero_ne_one, hls l hl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hk

private theorem feasible_twoVertex_iff (ls : List ℕ) (k B : ℕ) :
    FileTransferSchedulingFeasible (twoVertex ls k B) ↔
      MultiprocessorSchedulingFeasible (ls, k, B) := by
  let castFin : Fin (ls.map fun l => (0, 1, l)).length ≃ Fin ls.length :=
    finCongr (List.length_map _)
  have hlen (e : Fin (ls.map fun l => (0, 1, l)).length) :
      (ls.map fun l => (0, 1, l))[e].2.2 = taskLength (ls, k, B) (castFin e) := by
    simp [taskLength, castFin]
  have hlen' (t : Fin ls.length) :
      (ls.map fun l => (0, 1, l))[castFin.symm t].2.2 = taskLength (ls, k, B) t := by
    simpa using hlen (castFin.symm t)
  have hends (e : Fin (ls.map fun l => (0, 1, l)).length) :
      (ls.map fun l => (0, 1, l))[e].1 = 0 ∧ (ls.map fun l => (0, 1, l))[e].2.1 = 1 := by
    simp
  constructor
  · rintro ⟨s, hK, hport⟩
    refine ⟨fun t => s (castFin.symm t), fun u => ?_, fun t => ?_⟩
    · have hp :
          (Finset.univ.filter fun e : Fin (ls.map fun l => (0, 1, l)).length =>
            ((ls.map fun l => (0, 1, l))[e].1 = 0 ∨ (ls.map fun l => (0, 1, l))[e].2.1 = 0) ∧
              s e ≤ u ∧ u < s e + (ls.map fun l => (0, 1, l))[e].2.2).card ≤ k :=
        hport 0 Nat.zero_lt_two u
      have hcard :
          (running (ls, k, B) (fun t => s (castFin.symm t)) u).card =
            (Finset.univ.filter fun e : Fin (ls.map fun l => (0, 1, l)).length =>
              ((ls.map fun l => (0, 1, l))[e].1 = 0 ∨ (ls.map fun l => (0, 1, l))[e].2.1 = 0) ∧
                s e ≤ u ∧ u < s e + (ls.map fun l => (0, 1, l))[e].2.2).card := by
        refine Finset.card_bij (fun t _ => castFin.symm t) ?_ ?_ ?_
        · intro t ht
          have ht' := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inl (hends _).1, ht'.1, ?_⟩
          rw [hlen']
          exact ht'.2
        · intro a _ b _ h
          exact castFin.symm.injective h
        · intro e he
          have he' := (Finset.mem_filter.mp he).2
          refine ⟨castFin e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · simpa using he'.2.1
          · dsimp only
            rw [Equiv.symm_apply_apply, ← hlen e]
            exact he'.2.2
      rw [hcard]
      exact hp
    · have hk := hK (castFin.symm t)
      rwa [hlen'] at hk
  · rintro ⟨σ, hrun, hend⟩
    refine ⟨fun e => σ (castFin e), fun e => ?_, fun v hv u => ?_⟩
    · rw [hlen e]
      exact hend (castFin e)
    · have hv' : v < 2 := hv
      have hget : ([k, k] : List ℕ).getD v 0 = k := by
        interval_cases v <;> rfl
      have hcard :
          (Finset.univ.filter fun e : Fin (ls.map fun l => (0, 1, l)).length =>
            ((ls.map fun l => (0, 1, l))[e].1 = v ∨ (ls.map fun l => (0, 1, l))[e].2.1 = v) ∧
              σ (castFin e) ≤ u ∧ u < σ (castFin e) + (ls.map fun l => (0, 1, l))[e].2.2).card =
            (running (ls, k, B) σ u).card := by
        refine Finset.card_bij (fun e _ => castFin e) ?_ ?_ ?_
        · intro e he
          have he' := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2.1, ?_⟩
          rw [← hlen e]
          exact he'.2.2
        · intro a _ b _ h
          exact castFin.injective h
        · intro t ht
          have ht' := (Finset.mem_filter.mp ht).2
          have hor : (ls.map fun l => (0, 1, l))[castFin.symm t].1 = v ∨
              (ls.map fun l => (0, 1, l))[castFin.symm t].2.1 = v := by
            rw [(hends _).1, (hends _).2]
            omega
          refine ⟨castFin.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hor, ?_, ?_⟩, by simp⟩
          · simpa using ht'.1
          · rw [Equiv.apply_symm_apply, hlen' t]
            exact ht'.2
      change (Finset.univ.filter fun e : Fin (ls.map fun l => (0, 1, l)).length =>
        ((ls.map fun l => (0, 1, l))[e].1 = v ∨ (ls.map fun l => (0, 1, l))[e].2.1 = v) ∧
          σ (castFin e) ≤ u ∧ u < σ (castFin e) + (ls.map fun l => (0, 1, l))[e].2.2).card ≤
        ([k, k] : List ℕ).getD v 0
      rw [hcard, hget]
      exact hrun u

-- Removing zero entries from each bin preserves feasibility when `k > 0`.
private theorem binPackingFeasible_filter_nonzero (ls : List ℕ) (B : ℕ) {k : ℕ} (hk : 0 < k) :
    BinPackingFeasible (ls.filter (fun n => !decide (n = 0)), B, k) ↔
      BinPackingFeasible (ls, B, k) := by
  constructor
  · rintro ⟨bins, hlen, hperm, hcap⟩
    cases bins with
    | nil => simp at hlen; omega
    | cons b bs =>
      let zeros := ls.filter (fun n => decide (n = 0))
      have hzeros : zeros.sum = 0 :=
        List.sum_eq_zero fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      refine ⟨(zeros ++ b) :: bs, by simpa using hlen, ?_, ?_⟩
      · simp only [List.flatten_cons, List.append_assoc]
        exact (hperm.append_left zeros).trans (List.filter_append_perm (fun n => decide (n = 0)) ls)
      · intro bin hbin
        simp only [List.mem_cons] at hbin
        rcases hbin with rfl | hmem
        · rw [List.sum_append, hzeros, zero_add]
          exact hcap b (by simp)
        · exact hcap bin (List.mem_cons_of_mem b hmem)
  · rintro ⟨bins, hlen, hperm, hcap⟩
    refine ⟨bins.map (List.filter (fun n => !decide (n = 0))), by simpa using hlen, ?_, ?_⟩
    · rw [← List.filter_flatten]
      exact hperm.filter _
    · intro bin hbin
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbin
      exact ((List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _).trans (hcap b hb)

-- Degenerate cases of `BinPackingFeasible`.
private theorem binPackingFeasible_zero_bins (ls : List ℕ) (B : ℕ) :
    BinPackingFeasible (ls, B, 0) ↔ ls = [] := by
  constructor
  · rintro ⟨bins, hlen, hperm, -⟩
    cases bins with
    | nil => exact (List.perm_nil.mp hperm.symm)
    | cons _ _ => simp at hlen
  · rintro rfl
    exact ⟨[], rfl, .rfl, by simp⟩

private theorem binPackingFeasible_of_all_zero (ls : List ℕ) (B : ℕ) {k : ℕ} (hk : 0 < k)
    (hz : ls.filter (fun n => !decide (n = 0)) = []) :
    BinPackingFeasible (ls, B, k) := by
  have hall : ∀ a ∈ ls, a = 0 := by
    intro a ha
    by_contra hne
    have hmem : a ∈ ls.filter (fun n => !decide (n = 0)) :=
      List.mem_filter.mpr ⟨ha, by simp [hne]⟩
    rw [hz] at hmem
    cases hmem
  refine ⟨ls :: List.replicate (k - 1) [], by simp; omega, ?_, ?_⟩
  · simp
  · intro bin hbin
    simp only [List.mem_cons] at hbin
    rcases hbin with rfl | hrep
    · rw [List.sum_eq_zero hall]
      exact Nat.zero_le B
    · rw [List.eq_of_mem_replicate hrep]
      exact Nat.zero_le B

private theorem not_binPackingFeasible_zero_cap {ls : List ℕ} {k : ℕ}
    (hne : ls.filter (fun n => !decide (n = 0)) ≠ []) :
    ¬ BinPackingFeasible (ls, 0, k) := by
  rintro ⟨bins, -, hperm, hcap⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hals, hane⟩ := List.mem_filter.mp ha
  have hane' : a ≠ 0 := by simpa using hane
  have hmem : a ∈ bins.flatten := hperm.mem_iff.mpr hals
  obtain ⟨bin, hbin, hab⟩ := List.mem_flatten.mp hmem
  have hle : a ≤ bin.sum := List.le_sum_of_mem hab
  have hzero : bin.sum ≤ 0 := hcap bin hbin
  omega

/-! ### Fixed yes-instance and bit-level scans -/

-- A well-formed feasible instance with two vertices, no files, one port each, and makespan `1`.
private abbrev yesInst : FileTransferSchedulingInstance := (2, [], [1, 1], 1)

private def yesBits : List Bool := bitEncode yesInst

private theorem fileTransferSchedulingDec_yesBits :
    fileTransferSchedulingDec yesBits = true := by
  have hw : WellFormed yesInst := by unfold WellFormed; decide
  have hf : FileTransferSchedulingFeasible yesInst :=
    ⟨Fin.elim0, fun e => e.elim0, fun _ _ _ => by simp⟩
  simp [fileTransferSchedulingDec, yesBits, bitDecode_bitEncode, hw, hf]

private theorem fileTransferSchedulingDec_nil :
    fileTransferSchedulingDec [] = false := rfl

-- Finite-state scan that drops every empty frame (`delimit [] = [false]`) from a frame sequence.
private def dropEmptyStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [])
  | 0, true => (1, [true])
  | 1, b => (2, [b])
  | 2, true => (1, [true])
  | 2, false => (0, [false])

private def dropEmptyFrames : List Bool → List Bool :=
  scan dropEmptyStep (fun _ => []) 0

private theorem dropEmptyFrames_inside (q r : List Bool) :
    scan dropEmptyStep (fun _ => []) 2 (delimit q ++ r) = delimit q ++ dropEmptyFrames r := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    simp [delimit, scan, dropEmptyStep, ih]

private theorem dropEmptyFrames_frame (p r : List Bool) :
    dropEmptyFrames (delimit p ++ r) =
      (if p.isEmpty then [] else delimit p) ++ dropEmptyFrames r := by
  cases p with
  | nil => rfl
  | cons b q =>
    simp [dropEmptyFrames, delimit, scan, dropEmptyStep, dropEmptyFrames_inside]

private theorem dropEmptyFrames_frames (ps : List (List Bool)) :
    dropEmptyFrames (frames ps) = frames (ps.filter fun p => !p.isEmpty) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change dropEmptyFrames (delimit p ++ frames ps) = _
    rw [dropEmptyFrames_frame, ih]
    cases p <;> rfl

-- Finite-state scan that wraps each framed length payload `p` as a framed file
-- `(0, 1, decodeNat p)`.
private def filePrefix : List Bool := [true, false, true, true, true, true, true, false]

private def wrapFiles : List Bool → List Bool :=
  blocks filePrefix (fun b => [true, b]) (fun _ => [false])

private theorem delimit_file_prefix (p : List Bool) :
    delimit ([false, true, true, false] ++ p) = filePrefix ++ delimit p := by
  simp [filePrefix, delimit]

private theorem bitDecode_file_payload (p : List Bool) :
    bitDecode (α := ℕ × ℕ × ℕ) ([false, true, true, false] ++ p) = some (0, 1, decodeNat p) := by
  have h : [false, true, true, false] ++ p = delimit [] ++ (delimit [true] ++ p) := rfl
  rw [h, bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some]
  rw [bitDecode_prod_eq, undelimit_delimit]
  rfl

private theorem wrapFiles_frame (p r : List Bool) :
    wrapFiles (delimit p ++ r) = delimit ([false, true, true, false] ++ p) ++ wrapFiles r := by
  unfold wrapFiles
  rw [blocks_frame, delimit_file_prefix, Cslib.Complexity.DenseSAT.Converter.delimit_eq p]
  simp only [List.append_assoc]

private theorem bitDecode_wrapFiles_frames (ps : List (List Bool)) :
    bitDecode (α := List (ℕ × ℕ × ℕ)) (wrapFiles (frames ps)) =
      some (ps.map fun p => (0, 1, decodeNat p)) := by
  induction ps with
  | nil =>
    simp only [frames, List.map_nil, List.flatten_nil, wrapFiles, blocks_nil]
    rfl
  | cons p ps ih =>
    change bitDecode (α := List (ℕ × ℕ × ℕ)) (wrapFiles (delimit p ++ frames ps)) = _
    rw [wrapFiles_frame, decode_list_delimit, bitDecode_file_payload, ih]
    rfl

private theorem bitDecode_twoPorts (kBits : List Bool) :
    bitDecode (α := List ℕ) (delimit kBits ++ delimit kBits) =
      some [decodeNat kBits, decodeNat kBits] := by
  rw [decode_list_delimit]
  have h2 : bitDecode (α := List ℕ) (delimit kBits) = some [decodeNat kBits] := by
    have h := decode_list_delimit (α := ℕ) kBits []
    simp only [List.append_nil] at h
    rw [h]
    rfl
  rw [h2]
  rfl

private theorem bitDecode_main (ps : List (List Bool)) (bBits kBits : List Bool) :
    bitDecode (α := FileTransferSchedulingInstance)
      (delimit (encodeNat 2) ++
        (delimit (wrapFiles (frames ps)) ++
          (delimit (delimit kBits ++ delimit kBits) ++ bBits))) =
      some (twoVertex (ps.map decodeNat) (decodeNat kBits) (decodeNat bBits)) := by
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some]
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, bitDecode_wrapFiles_frames]
  rw [bitDecode_prod_eq, undelimit_delimit]
  simp only [Option.bind_some, bitDecode_twoPorts]
  change some (decodeNat (encodeNat 2), ps.map fun p => (0, 1, decodeNat p),
      [decodeNat kBits, decodeNat kBits], decodeNat bBits) = _
  rw [decode_encodeNat]
  simp [List.map_map, Function.comp_def]

/-! ### The polynomial-time reduction from BIN PACKING -/

private def capBits (x : List Bool) : List Bool := field true false (field false true x)

private def binsBits (x : List Bool) : List Bool := field false true (field false true x)

private def valid (x : List Bool) : Bool :=
  ((undelimit x).isSome && (undelimit (field false true x)).isSome) &&
    (undelimitBlocks (field true false x)).isSome

private def mainInstance (x : List Bool) : List Bool :=
  delimit (encodeNat 2) ++
    (delimit (wrapFiles (dropEmptyFrames (field true false x))) ++
      (delimit (delimit (binsBits x) ++ delimit (binsBits x)) ++ capBits x))

private def toFileTransfer (x : List Bool) : List Bool :=
  if valid x then
    if (binsBits x).isEmpty then
      if (field true false x).isEmpty then yesBits else []
    else if (dropEmptyFrames (field true false x)).isEmpty then
      yesBits
    else if (capBits x).isEmpty then
      []
    else
      mainInstance x
  else
    []

private theorem isPolyTime_toFileTransfer : IsPolyTime toFileTransfer := by
  have hA : IsPolyTime (field true false) := polyField true false
  have hR : IsPolyTime (field false true) := polyField false true
  have hB : IsPolyTime capBits := hR.comp (polyField true false)
  have hK : IsPolyTime binsBits := hR.comp (polyField false true)
  have hdrop : IsPolyTime fun x => dropEmptyFrames (field true false x) :=
    hA.comp (polyScan dropEmptyStep (fun _ => []) 0)
  have hvalid : IsPolyTime valid :=
    IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and polyUndelimitIsSome (hR.comp polyUndelimitIsSome))
      (hA.comp polyUndelimitBlocksIsSome)
  have hmain : IsPolyTime mainInstance :=
    polyAppend (polyConst (delimit (encodeNat 2)))
      (polyAppend ((hdrop.comp (polyBlocks filePrefix _ _)).comp polyDelimit)
        (polyAppend ((polyAppend (hK.comp polyDelimit) (hK.comp polyDelimit)).comp polyDelimit) hB))
  exact polyIte hvalid
    (polyIte (hK.comp polyIsEmpty)
      (polyIte (hA.comp polyIsEmpty) (polyConst yesBits) (polyConst []))
      (polyIte (hdrop.comp polyIsEmpty) (polyConst yesBits)
        (polyIte (hB.comp polyIsEmpty) (polyConst []) hmain)))
    (polyConst [])

private theorem frames_eq_nil_iff (ps : List (List Bool)) :
    frames ps = [] ↔ ps = [] := by
  cases ps with
  | nil => simp [frames]
  | cons p ps =>
    change delimit p ++ frames ps = [] ↔ _
    cases p <;> simp [delimit]

private theorem map_decodeNat_filter (ps : List (List Bool)) :
    (ps.filter fun p => !p.isEmpty).map decodeNat =
      (ps.map decodeNat).filter fun n => !decide (n = 0) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | nil =>
      change (ps.filter fun p => !p.isEmpty).map decodeNat =
        ((0 : ℕ) :: ps.map decodeNat).filter fun n => !decide (n = 0)
      simpa using ih
    | cons b q =>
      have hpos : decodeNat (b :: q) ≠ 0 :=
        Nat.ne_of_gt ((decodeNat_pos_iff (b :: q)).mpr (List.cons_ne_nil b q))
      simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons,
        decide_eq_false hpos, ih]

private theorem binPackingDec_eq (x : List Bool) :
    BinPacking.binPackingDec x = fileTransferSchedulingDec (toFileTransfer x) := by
  classical
  cases hval : valid x with
  | false =>
    have hrhs : fileTransferSchedulingDec (toFileTransfer x) = false := by
      rw [toFileTransfer, hval]
      rfl
    rw [hrhs]
    unfold BinPacking.binPackingDec
    cases h1 : undelimit x with
    | none =>
      rw [bitDecode_prod_eq, h1]
      rfl
    | some pr1 =>
      obtain ⟨A, R⟩ := pr1
      have hx : x = delimit A ++ R := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h1
      have hA : field true false x = A := by simp [hx, field_delimit]
      have hR : field false true x = R := by simp [hx, field_delimit]
      cases h2 : undelimit R with
      | none =>
        rw [bitDecode_prod_eq, h1]
        simp only [Option.bind_some]
        cases bitDecode (α := List ℕ) A with
        | none => rfl
        | some ls =>
          rw [bitDecode_prod_eq, h2]
          rfl
      | some pr2 =>
        have h3 : (undelimitBlocks A).isSome = false := by
          simp only [valid, h1, hR, h2, hA, Option.isSome_some, Bool.true_and] at hval
          exact hval
        have h3' : undelimitBlocks A = none := by
          cases h : undelimitBlocks A with
          | none => rfl
          | some _ => simp [h] at h3
        rw [bitDecode_prod_eq, h1]
        simp only [Option.bind_some, decode_list_nat, h3']
        rfl
  | true =>
    have h1 : (undelimit x).isSome = true := by
      simp only [valid, Bool.and_eq_true] at hval
      exact hval.1.1
    have h2 : (undelimit (field false true x)).isSome = true := by
      simp only [valid, Bool.and_eq_true] at hval
      exact hval.1.2
    have h3 : (undelimitBlocks (field true false x)).isSome = true := by
      simp only [valid, Bool.and_eq_true] at hval
      exact hval.2
    obtain ⟨⟨A, R⟩, hu1⟩ := Option.isSome_iff_exists.mp h1
    have hx : x = delimit A ++ R := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu1
    have hA : field true false x = A := by simp [hx, field_delimit]
    have hR : field false true x = R := by simp [hx, field_delimit]
    rw [hR] at h2
    obtain ⟨⟨bBits, kBits⟩, hu2⟩ := Option.isSome_iff_exists.mp h2
    have hR' : R = delimit bBits ++ kBits := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu2
    rw [hA] at h3
    obtain ⟨ps, hu3⟩ := Option.isSome_iff_exists.mp h3
    have hA' : A = frames ps := blocks_decode_sound hu3
    have hB : capBits x = bBits := by simp [capBits, hR, hR', field_delimit]
    have hK : binsBits x = kBits := by simp [binsBits, hR, hR', field_delimit]
    have hdec : bitDecode (α := BinPackingInstance) x =
        some (ps.map decodeNat, decodeNat bBits, decodeNat kBits) := by
      rw [hx, hR', bitDecode_prod_eq, undelimit_delimit]
      simp only [Option.bind_some, decode_list_nat, hu3, Option.map_some]
      rw [bitDecode_prod_eq, undelimit_delimit]
      rfl
    have hdrop : dropEmptyFrames (field true false x) =
        frames (ps.filter fun p => !p.isEmpty) := by
      rw [hA, hA', dropEmptyFrames_frames]
    rw [BinPacking.binPackingDec, hdec, toFileTransfer, hval]
    simp only [↓reduceIte, hK, hB, hdrop]
    cases hkEmpty : kBits.isEmpty with
    | true =>
      have hk0 : kBits = [] := List.isEmpty_iff.mp hkEmpty
      simp only [↓reduceIte, hk0, hA, hA']
      cases hpsEmpty : (frames ps).isEmpty with
      | true =>
        have hps0 : ps = [] := (frames_eq_nil_iff ps).mp (List.isEmpty_iff.mp hpsEmpty)
        simp only [↓reduceIte, hps0, List.map_nil, fileTransferSchedulingDec_yesBits]
        change decide (BinPackingFeasible ([], decodeNat bBits, 0)) = true
        simp [binPackingFeasible_zero_bins]
      | false =>
        have hpsNe : ps ≠ [] := fun h => by simp [h, frames] at hpsEmpty
        have hmapNe : ps.map decodeNat ≠ [] := by simp [hpsNe]
        simp only [Bool.false_eq_true, ↓reduceIte, fileTransferSchedulingDec_nil]
        change decide (BinPackingFeasible (ps.map decodeNat, decodeNat bBits, 0)) = false
        simp [binPackingFeasible_zero_bins, hmapNe]
    | false =>
      have hkNe : kBits ≠ [] := fun h => by simp [h] at hkEmpty
      have hkPos : 0 < decodeNat kBits := (decodeNat_pos_iff kBits).mpr hkNe
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hdEmpty : (frames (ps.filter fun p => !p.isEmpty)).isEmpty with
      | true =>
        have hf0 : ps.filter (fun p => !p.isEmpty) = [] :=
          (frames_eq_nil_iff _).mp (List.isEmpty_iff.mp hdEmpty)
        have hfilt0 : (ps.map decodeNat).filter (fun n => !decide (n = 0)) = [] := by
          rw [← map_decodeNat_filter, hf0]; rfl
        simp [fileTransferSchedulingDec_yesBits,
          binPackingFeasible_of_all_zero _ _ hkPos hfilt0]
      | false =>
        have hfNe : ps.filter (fun p => !p.isEmpty) ≠ [] := fun h => by
          simp [h, frames] at hdEmpty
        have hfiltNe : (ps.map decodeNat).filter (fun n => !decide (n = 0)) ≠ [] := by
          rw [← map_decodeNat_filter]
          simpa using hfNe
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hbEmpty : bBits.isEmpty with
        | true =>
          have hb0 : bBits = [] := List.isEmpty_iff.mp hbEmpty
          simp only [↓reduceIte, hb0, fileTransferSchedulingDec_nil]
          change decide (BinPackingFeasible (ps.map decodeNat, 0, decodeNat kBits)) = false
          rw [decide_eq_false_iff_not]
          exact not_binPackingFeasible_zero_cap hfiltNe
        | false =>
          have hbNe : bBits ≠ [] := fun h => by simp [h] at hbEmpty
          have hbPos : 0 < decodeNat bBits := (decodeNat_pos_iff bBits).mpr hbNe
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmainEq : mainInstance x =
              delimit (encodeNat 2) ++
                (delimit (wrapFiles (frames (ps.filter fun p => !p.isEmpty))) ++
                  (delimit (delimit kBits ++ delimit kBits) ++ bBits)) := by
            rw [mainInstance, hdrop, hK, hB]
          rw [hmainEq, fileTransferSchedulingDec, bitDecode_main]
          have hlsPos : ∀ l ∈ (ps.filter fun p => !p.isEmpty).map decodeNat, 0 < l := by
            intro l hl
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
            have hpNe : p ≠ [] := by
              have h := (List.mem_filter.mp hp).2
              cases p <;> simp at h ⊢
            exact (decodeNat_pos_iff p).mpr hpNe
          have hwf : WellFormed (twoVertex ((ps.filter fun p => !p.isEmpty).map decodeNat)
              (decodeNat kBits) (decodeNat bBits)) :=
            wellFormed_twoVertex hlsPos hkPos hbPos
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, and_iff_right hwf,
            feasible_twoVertex_iff, feasible_iff_binPackingFeasible _ _ hkPos,
            map_decodeNat_filter, binPackingFeasible_filter_nonzero _ _ hkPos]

/-- **SAT reduces to FILE TRANSFER SCHEDULING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Coffman, Garey, Johnson and LaPaugh (1985); Crescenzi and
Kann, MINIMUM FILE TRANSFER SCHEDULING. -/
public theorem satDec_polyManyOneRed_fileTransferScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fileTransferSchedulingDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (BinPacking.binPacking_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1)
    ⟨toFileTransfer, isPolyTime_toFileTransfer, binPackingDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.FileTransferScheduling
