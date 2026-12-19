/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (`1|p-batch;b<n|L_max`)

This module proves `satDec_polyManyOneRed_boundedParallelBatchingMaxLateness`: a polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`) to binary-coded BOUNDED PARALLEL-BATCHING
MAXIMUM LATENESS (`boundedParallelBatchingMaxLatenessDec`).

The reduction composes the library's reduction from SAT to binary PARTITION
(`MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete`) with a reduction from
PARTITION to `1|p-batch;b<n|L_max` derived here.

For a nonempty PARTITION list `a₀, …, aₙ₋₁` with sum `S`, set `L = (5 * S).size`,
`M_i = 2^(L + 2 * i)`, `M_sum = ∑_{i < n} M_i`, `D₁ = M_sum + 3 * S`, and
`D₂ = 2 * M_sum + 5 * S`. The constructed instance has batch capacity `b = 2`, lateness bound
`K = 0`, and `4n` jobs: for each `i < n`, one early job `(M_i + 2 * a_i, D₁)` and three late jobs
`(M_i + 4 * a_i, D₂)`, `(M_i, D₂)`, `(M_i, D₂)`. Because `2 * ∑_{j < i} M_j + 5 * S < M_i`, any
feasible schedule pairs the four jobs of each index `i` into two batches of two, either pairing the
early job with `M_i + 4 * a_i` (early length `M_i + 4 * a_i`, sum `2 * M_i + 4 * a_i`) or with
`M_i` (early length `M_i + 2 * a_i`, sum `2 * M_i + 6 * a_i`). The two due dates enforce
`2 * ∑_{i ∈ I} a_i ≤ S` and `S ≤ 2 * ∑_{i ∈ I} a_i` simultaneously. The empty list maps to a fixed
yes-instance and undecodable bit strings map to the empty bit string.

On bit strings, `Partition.reduceToSubsetSum` supplies `S` and `2 * a_i`, finite-state scans and
`ZipXor.isPolyTime_zipWith_xor` assemble `D₁` and `D₂` without carries, and a seven-stack `TM2`
machine writes each of the four `n`-job blocks in quadratic time.

Source: reduction from binary PARTITION derived here, for the NP-hardness of
`1|p-batch;b<n|L_max` cited to P. Brucker, A. Gladky, H. Hoogeveen, M. Y. Kovalyov, C. N. Potts,
T. Tautenhahn and S. L. van de Velde, "Scheduling a batching machine", Journal of Scheduling 1
(1998), 31-54, doi:10.1002/(SICI)1099-1425(199806)1:1<31::AID-JOS4>3.0.CO;2-R (not read;
unverified), and P. Brucker and S. Knust, *Complexity results for scheduling problems*, class
`bat_p`, entry `1|p-batch;b<n|L_max` (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness

open BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc batchLength IsBatchSequence
    completion)
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition
open MetaMathlibExt.TM2Program Computability Turing Function
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.ZipXor
open Cslib.Complexity.Karp

/-! ### Arithmetic and combinatorial reduction from PARTITION -/

private def scale (L i : ℕ) : ℕ := 2 ^ (L + 2 * i)

private def mSum (L n : ℕ) : ℕ := ∑ i ∈ Finset.range n, scale L i

private def dEarly (as : List ℕ) : ℕ :=
  mSum (5 * as.sum).size as.length + 3 * as.sum

private def dLate (as : List ℕ) : ℕ :=
  2 * mSum (5 * as.sum).size as.length + 5 * as.sum

private def jobsOf (L d : ℕ) (ws : List ℕ) : List (ℕ × ℕ) :=
  ws.mapIdx fun i w => (scale L i + w, d)

private def jobsE (as : List ℕ) : List (ℕ × ℕ) :=
  jobsOf (5 * as.sum).size (dEarly as) (as.map (· * 2))

private def jobsH (as : List ℕ) : List (ℕ × ℕ) :=
  jobsOf (5 * as.sum).size (dLate as) (as.map (· * 4))

private def jobsU (as : List ℕ) : List (ℕ × ℕ) :=
  jobsOf (5 * as.sum).size (dLate as) (List.replicate as.length 0)

private def redJobs (as : List ℕ) : List (ℕ × ℕ) :=
  jobsE as ++ jobsH as ++ jobsU as ++ jobsU as

private def redInst (as : List ℕ) : BoundedParallelBatchingReleaseCompletionInstance :=
  (2, redJobs as, 0)

private def yesInst : BoundedParallelBatchingReleaseCompletionInstance :=
  (1, [(1, 1), (1, 2)], 0)

private theorem length_jobsOf (L d : ℕ) (ws : List ℕ) :
    (jobsOf L d ws).length = ws.length := by
  simp [jobsOf]

private theorem numJobs_redInst (as : List ℕ) :
    numJobs (redInst as) = 4 * as.length := by
  simp only [numJobs, redInst, redJobs, jobsE, jobsH, jobsU, List.length_append,
    length_jobsOf, List.length_map, List.length_replicate]
  omega

private theorem getElem_jobsOf {L d : ℕ} {ws : List ℕ} {i : ℕ} (hi : i < (jobsOf L d ws).length) :
    (jobsOf L d ws)[i] = (scale L i + ws[i]'(by simpa [jobsOf] using hi), d) := by
  simp [jobsOf]

private theorem redInst_wellFormed {as : List ℕ} (has : as ≠ []) :
    WellFormed (redInst as) := by
  have hpos : 0 < as.length := List.length_pos_of_ne_nil has
  refine ⟨by simp [redInst], by rw [numJobs_redInst]; change 2 < 4 * as.length; omega, ?_⟩
  intro job hjob
  have hjobsOf : ∀ {L d : ℕ} {ws : List ℕ} {p : ℕ × ℕ}, p ∈ jobsOf L d ws → 0 < p.1 := by
    intro L d ws p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    rw [getElem_jobsOf hi]
    have : 0 < scale L i := Nat.two_pow_pos _
    omega
  simp only [redInst, redJobs, List.mem_append] at hjob
  rcases hjob with ((h | h) | h) | h <;> exact hjobsOf h

private def idxE (as : List ℕ) (i : Fin as.length) : Fin (numJobs (redInst as)) :=
  ⟨i.1, by rw [numJobs_redInst]; omega⟩

private def idxH (as : List ℕ) (i : Fin as.length) : Fin (numJobs (redInst as)) :=
  ⟨as.length + i.1, by rw [numJobs_redInst]; omega⟩

private def idxU (as : List ℕ) (i : Fin as.length) : Fin (numJobs (redInst as)) :=
  ⟨2 * as.length + i.1, by rw [numJobs_redInst]; omega⟩

private def idxV (as : List ℕ) (i : Fin as.length) : Fin (numJobs (redInst as)) :=
  ⟨3 * as.length + i.1, by rw [numJobs_redInst]; omega⟩

private theorem get_redJobs_E (as : List ℕ) (i : Fin as.length) :
    (redJobs as).get (idxE as i) = (scale (5 * as.sum).size i.1 + as[i] * 2, dEarly as) := by
  have hlenE : (jobsE as).length = as.length := by simp [jobsE, length_jobsOf]
  have h1 : i.1 < (jobsE as ++ jobsH as ++ jobsU as).length := by
    simp [jobsE, jobsH, jobsU, length_jobsOf]; omega
  have h2 : i.1 < (jobsE as ++ jobsH as).length := by
    simp [jobsE, jobsH, length_jobsOf]; omega
  have h3 : i.1 < (jobsE as).length := by omega
  change (jobsE as ++ jobsH as ++ jobsU as ++ jobsU as)[i.1]'(by
    simp [jobsE, jobsH, jobsU, length_jobsOf]; omega) = _
  rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_append_left h3]
  simp only [jobsE, getElem_jobsOf, List.getElem_map]
  rfl

private theorem get_redJobs_H (as : List ℕ) (i : Fin as.length) :
    (redJobs as).get (idxH as i) = (scale (5 * as.sum).size i.1 + as[i] * 4, dLate as) := by
  have hlenE : (jobsE as).length = as.length := by simp [jobsE, length_jobsOf]
  have h1 : as.length + i.1 < (jobsE as ++ jobsH as ++ jobsU as).length := by
    simp [jobsE, jobsH, jobsU, length_jobsOf]; omega
  have h2 : as.length + i.1 < (jobsE as ++ jobsH as).length := by
    simp [jobsE, jobsH, length_jobsOf]
  change (jobsE as ++ jobsH as ++ jobsU as ++ jobsU as)[as.length + i.1]'(by
    simp [jobsE, jobsH, jobsU, length_jobsOf]; omega) = _
  rw [List.getElem_append_left h1, List.getElem_append_left h2,
    List.getElem_append_right (by omega)]
  have hi : as.length + i.1 - (jobsE as).length = i.1 := by omega
  simp only [hi, jobsH, getElem_jobsOf, List.getElem_map]
  rfl

private theorem get_redJobs_U (as : List ℕ) (i : Fin as.length) :
    (redJobs as).get (idxU as i) = (scale (5 * as.sum).size i.1, dLate as) := by
  have hlenE : (jobsE as).length = as.length := by simp [jobsE, length_jobsOf]
  have hlenH : (jobsH as).length = as.length := by simp [jobsH, length_jobsOf]
  have h1 : 2 * as.length + i.1 < (jobsE as ++ jobsH as ++ jobsU as).length := by
    simp [jobsE, jobsH, jobsU, length_jobsOf]; omega
  change (jobsE as ++ jobsH as ++ jobsU as ++ jobsU as)[2 * as.length + i.1]'(by
    simp [jobsE, jobsH, jobsU, length_jobsOf]; omega) = _
  rw [List.getElem_append_left h1,
    List.getElem_append_right (by simp [hlenE, hlenH]; omega)]
  have hi : 2 * as.length + i.1 - (jobsE as ++ jobsH as).length = i.1 := by
    simp [hlenE, hlenH]; omega
  simp only [hi, jobsU, getElem_jobsOf, List.getElem_replicate, Nat.add_zero]

private theorem get_redJobs_V (as : List ℕ) (i : Fin as.length) :
    (redJobs as).get (idxV as i) = (scale (5 * as.sum).size i.1, dLate as) := by
  have hlenE : (jobsE as).length = as.length := by simp [jobsE, length_jobsOf]
  have hlenH : (jobsH as).length = as.length := by simp [jobsH, length_jobsOf]
  have hlenU : (jobsU as).length = as.length := by simp [jobsU, length_jobsOf]
  change (jobsE as ++ jobsH as ++ jobsU as ++ jobsU as)[3 * as.length + i.1]'(by
    simp [jobsE, jobsH, jobsU, length_jobsOf]; omega) = _
  rw [List.getElem_append_right (by simp [hlenE, hlenH, hlenU]; omega)]
  have hi : 3 * as.length + i.1 - (jobsE as ++ jobsH as ++ jobsU as).length = i.1 := by
    simp [hlenE, hlenH, hlenU]; omega
  simp only [hi]
  simp only [jobsU, getElem_jobsOf, List.getElem_replicate, Nat.add_zero]

private theorem proc_E (as : List ℕ) (i : Fin as.length) :
    proc (redInst as) (idxE as i) = scale (5 * as.sum).size i.1 + as[i] * 2 := by
  simp [proc, redInst, get_redJobs_E]

private theorem proc_H (as : List ℕ) (i : Fin as.length) :
    proc (redInst as) (idxH as i) = scale (5 * as.sum).size i.1 + as[i] * 4 := by
  simp [proc, redInst, get_redJobs_H]

private theorem proc_U (as : List ℕ) (i : Fin as.length) :
    proc (redInst as) (idxU as i) = scale (5 * as.sum).size i.1 := by
  simp [proc, redInst, get_redJobs_U]

private theorem proc_V (as : List ℕ) (i : Fin as.length) :
    proc (redInst as) (idxV as i) = scale (5 * as.sum).size i.1 := by
  simp [proc, redInst, get_redJobs_V]

private theorem due_E (as : List ℕ) (i : Fin as.length) :
    dueDate (redInst as) (idxE as i) = dEarly as := by
  simp [dueDate, redInst, get_redJobs_E]

private theorem due_H (as : List ℕ) (i : Fin as.length) :
    dueDate (redInst as) (idxH as i) = dLate as := by
  simp [dueDate, redInst, get_redJobs_H]

private theorem due_U (as : List ℕ) (i : Fin as.length) :
    dueDate (redInst as) (idxU as i) = dLate as := by
  simp [dueDate, redInst, get_redJobs_U]

private theorem due_V (as : List ℕ) (i : Fin as.length) :
    dueDate (redInst as) (idxV as i) = dLate as := by
  simp [dueDate, redInst, get_redJobs_V]

private theorem partitionFeasible_iff_finset (as : List ℕ) :
    PartitionFeasible as ↔
      ∃ I : Finset (Fin as.length), (∑ i ∈ I, as[i]) * 2 = as.sum := by
  have hmap : (List.finRange as.length).map (fun i => as[i]) = as := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  constructor
  · rintro ⟨s, hs, hsum⟩
    rw [← hmap] at hs
    obtain ⟨I, _, hI⟩ := (List.exists_sublist_map_sum_eq_iff (List.finRange as.length)
      (List.nodup_finRange _) (fun i => as[i]) s.sum).mp ⟨s, hs, rfl⟩
    exact ⟨I, by rw [hI, hsum]⟩
  · rintro ⟨I, hI⟩
    obtain ⟨s, hs, hsum⟩ := (List.exists_sublist_map_sum_eq_iff (List.finRange as.length)
      (List.nodup_finRange _) (fun i => as[i]) (∑ i ∈ I, as[i])).mpr
      ⟨I, fun j _ => List.mem_finRange j, rfl⟩
    exact ⟨s, hmap ▸ hs, by rw [hsum, hI]⟩

private theorem sum_scale_lt (L i : ℕ) :
    3 * ∑ j ∈ Finset.range i, scale L j + scale L 0 = scale L i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hstep : scale L (i + 1) = 4 * scale L i := by
      simp only [scale]
      rw [show L + 2 * (i + 1) = (L + 2 * i) + 2 by omega, pow_add]
      ring
    omega

private theorem sum_scale_bound (as : List ℕ) (i : ℕ) :
    2 * ∑ j ∈ Finset.range i, scale (5 * as.sum).size j + 5 * as.sum <
      scale (5 * as.sum).size i := by
  have h5 : 5 * as.sum < scale (5 * as.sum).size 0 := by
    simpa [scale] using Nat.size_le.mp (le_refl (5 * as.sum).size)
  have hgeom := sum_scale_lt (5 * as.sum).size i
  have hge : scale (5 * as.sum).size 0 ≤ scale (5 * as.sum).size i := by
    simpa [scale] using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (5 * as.sum).size + 0 ≤
      (5 * as.sum).size + 2 * i)
  omega

private theorem sum_batchLength_le_max {n : ℕ} {p : Fin n → ℕ}
    {B : Fin n → ℕ} {S : ℕ → ℕ} (hseq : IsBatchSequence p B S)
    {K : Finset ℕ} (hne : K.Nonempty) (hK : ∀ k ∈ K, ∃ j : Fin n, B j = k) :
    ∑ k ∈ K, batchLength p B k ≤ S (K.max' hne) + batchLength p B (K.max' hne) := by
  induction hcard : K.card using Nat.strong_induction_on generalizing K with
  | _ c ih =>
    set m := K.max' hne
    have hm : m ∈ K := Finset.max'_mem K hne
    let K' := K.erase m
    have hsplit : ∑ k ∈ K, batchLength p B k =
        (∑ k ∈ K', batchLength p B k) + batchLength p B m := by
      rw [← Finset.add_sum_erase _ _ hm, add_comm]
    rw [hsplit]
    by_cases hne' : K'.Nonempty
    · have hcard' : K'.card < c := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hm
      have hsub : ∀ k ∈ K', ∃ j : Fin n, B j = k := fun k hk => hK k (Finset.mem_of_mem_erase hk)
      have hih := ih K'.card hcard' hne' hsub rfl
      set m' := K'.max' hne'
      have hm' : m' ∈ K' := Finset.max'_mem K' hne'
      have hm'K : m' ∈ K := Finset.mem_of_mem_erase hm'
      have hlt : m' < m :=
        lt_of_le_of_ne (Finset.le_max' K m' hm'K) (Finset.ne_of_mem_erase hm')
      obtain ⟨j', hj'⟩ := hK m' hm'K
      obtain ⟨j, hj⟩ := hK m hm
      have hstep := hseq j' j (by omega)
      rw [hj', hj] at hstep
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne', Finset.sum_empty, Nat.zero_add]
      omega

private theorem sum_batchLength_le_of_isBatchSequence {n : ℕ} {p : Fin n → ℕ}
    {B : Fin n → ℕ} {S : ℕ → ℕ} (hseq : IsBatchSequence p B S)
    {K : Finset ℕ} {D : ℕ}
    (hK : ∀ k ∈ K, ∃ j : Fin n, B j = k ∧ completion p B S j ≤ D) :
    ∑ k ∈ K, batchLength p B k ≤ D := by
  by_cases hne : K.Nonempty
  · have h1 := sum_batchLength_le_max hseq hne fun k hk => by
      obtain ⟨j, hj, _⟩ := hK k hk
      exact ⟨j, hj⟩
    obtain ⟨j, hj, hcomp⟩ := hK (K.max' hne) (Finset.max'_mem K hne)
    rw [completion, hj] at hcomp
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le D

private theorem redInst_feasible_of_partition (as : List ℕ) (hpart : PartitionFeasible as) :
    BoundedParallelBatchingMaxLatenessFeasible (redInst as) := by
  set n := as.length with hn_def
  set L := (5 * as.sum).size with hL_def
  obtain ⟨I, hI⟩ := (partitionFeasible_iff_finset as).mp hpart
  let B : Fin (numJobs (redInst as)) → ℕ := fun j =>
    if h1 : j.1 < n then j.1
    else if h2 : j.1 < 2 * n then
      if ⟨j.1 - n, by omega⟩ ∈ I then j.1 - n else j.1
    else if h3 : j.1 < 3 * n then
      if ⟨j.1 - 2 * n, by omega⟩ ∈ I then j.1 - n else j.1 - 2 * n
    else j.1 - 2 * n
  let S : ℕ → ℕ := fun k => ∑ r ∈ Finset.range k, batchLength (proc (redInst as)) B r
  have hBE (i : Fin n) : B (idxE as i) = i.1 := by
    simp [B, idxE, i.2]
  have hBH (i : Fin n) : B (idxH as i) = if i ∈ I then i.1 else n + i.1 := by
    have h1 : ¬ n + i.1 < n := by omega
    have h2 : n + i.1 < 2 * n := by omega
    have hsub : (⟨n + i.1 - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    dsimp only [B, idxH]
    rw [dite_eq_right h1, dite_eq_left h2, hsub]
    split_ifs <;> omega
  have hBU (i : Fin n) : B (idxU as i) = if i ∈ I then n + i.1 else i.1 := by
    have h1 : ¬ 2 * n + i.1 < n := by omega
    have h2 : ¬ 2 * n + i.1 < 2 * n := by omega
    have h3 : 2 * n + i.1 < 3 * n := by omega
    have hsub : (⟨2 * n + i.1 - 2 * n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    dsimp only [B, idxU]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3, hsub]
    split_ifs <;> omega
  have hBV (i : Fin n) : B (idxV as i) = n + i.1 := by
    have h1 : ¬ 3 * n + i.1 < n := by omega
    have h2 : ¬ 3 * n + i.1 < 2 * n := by omega
    have h3 : ¬ 3 * n + i.1 < 3 * n := by omega
    dsimp only [B, idxV]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
    omega
  have hfiber_early (i : Fin n) :
      Finset.univ.filter (fun j => B j = i.1) =
        {idxE as i, if i ∈ I then idxH as i else idxU as i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hjlt : j.1 < 4 * n := by rw [← numJobs_redInst]; exact j.2
    constructor
    · intro hBj
      by_cases h1 : j.1 < n
      · left
        exact Fin.ext (by simp only [B, h1, ↓reduceDIte] at hBj; simpa [idxE] using hBj)
      · by_cases h2 : j.1 < 2 * n
        · right
          have hsub : j.1 - n < n := by omega
          simp only [B, h1, h2, ↓reduceDIte] at hBj
          by_cases hmem : (⟨j.1 - n, hsub⟩ : Fin n) ∈ I
          · rw [ite_eq_left hmem] at hBj
            have heq : (⟨j.1 - n, hsub⟩ : Fin n) = i := Fin.ext hBj
            subst heq
            rw [ite_eq_left hmem]
            exact Fin.ext (by dsimp [idxH]; omega)
          · rw [ite_eq_right hmem] at hBj
            omega
        · by_cases h3 : j.1 < 3 * n
          · right
            have hsub : j.1 - 2 * n < n := by omega
            simp only [B, h1, h2, h3, ↓reduceDIte] at hBj
            by_cases hmem : (⟨j.1 - 2 * n, hsub⟩ : Fin n) ∈ I
            · rw [ite_eq_left hmem] at hBj
              omega
            · rw [ite_eq_right hmem] at hBj
              have heq : (⟨j.1 - 2 * n, hsub⟩ : Fin n) = i := Fin.ext hBj
              subst heq
              rw [ite_eq_right hmem]
              exact Fin.ext (by dsimp [idxU]; omega)
          · simp only [B, h1, h2, h3, ↓reduceDIte] at hBj
            omega
    · rintro (rfl | rfl)
      · exact hBE i
      · split_ifs with hmem
        · rw [hBH i, ite_eq_left hmem]
        · rw [hBU i, ite_eq_right hmem]
  have hfiber_late (i : Fin n) :
      Finset.univ.filter (fun j => B j = n + i.1) =
        {idxV as i, if i ∈ I then idxU as i else idxH as i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hjlt : j.1 < 4 * n := by rw [← numJobs_redInst]; exact j.2
    constructor
    · intro hBj
      by_cases h1 : j.1 < n
      · simp only [B, h1, ↓reduceDIte] at hBj; omega
      · by_cases h2 : j.1 < 2 * n
        · right
          have hsub : j.1 - n < n := by omega
          simp only [B, h1, h2, ↓reduceDIte] at hBj
          by_cases hmem : (⟨j.1 - n, hsub⟩ : Fin n) ∈ I
          · rw [ite_eq_left hmem] at hBj; omega
          · rw [ite_eq_right hmem] at hBj
            have heq : (⟨j.1 - n, hsub⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
            subst heq
            rw [ite_eq_right hmem]
            exact Fin.ext (by dsimp [idxH]; omega)
        · by_cases h3 : j.1 < 3 * n
          · right
            have hsub : j.1 - 2 * n < n := by omega
            simp only [B, h1, h2, h3, ↓reduceDIte] at hBj
            by_cases hmem : (⟨j.1 - 2 * n, hsub⟩ : Fin n) ∈ I
            · rw [ite_eq_left hmem] at hBj
              have heq : (⟨j.1 - 2 * n, hsub⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
              subst heq
              rw [ite_eq_left hmem]
              exact Fin.ext (by dsimp [idxU]; omega)
            · rw [ite_eq_right hmem] at hBj; omega
          · left
            simp only [B, h1, h2, h3, ↓reduceDIte] at hBj
            exact Fin.ext (by dsimp [idxV]; omega)
    · rintro (rfl | rfl)
      · exact hBV i
      · split_ifs with hmem
        · rw [hBU i, ite_eq_left hmem]
        · rw [hBH i, ite_eq_right hmem]
  have hB_lt (j : Fin (numJobs (redInst as))) : B j < 2 * n := by
    have hjlt : j.1 < 4 * n := by rw [← numJobs_redInst]; exact j.2
    simp only [B]
    split_ifs <;> omega
  have hlen_early (i : Fin n) :
      batchLength (proc (redInst as)) B i.1 =
        scale L i.1 + if i ∈ I then as[i] * 4 else as[i] * 2 := by
    unfold batchLength
    rw [hfiber_early i, Finset.sup_insert, Finset.sup_singleton]
    split_ifs with hmem
    · rw [proc_E, proc_H]; exact max_eq_right (by omega)
    · rw [proc_E, proc_U]; exact max_eq_left (by omega)
  have hlen_late (i : Fin n) :
      batchLength (proc (redInst as)) B (n + i.1) =
        scale L i.1 + if i ∈ I then 0 else as[i] * 4 := by
    unfold batchLength
    rw [hfiber_late i, Finset.sup_insert, Finset.sup_singleton]
    split_ifs with hmem
    · rw [proc_V, proc_U]; simp [hL_def]
    · rw [proc_V, proc_H]; exact max_eq_right (by omega)
  have hsum_early : ∑ r ∈ Finset.range n, batchLength (proc (redInst as)) B r = dEarly as := by
    rw [Finset.sum_range]
    simp_rw [hlen_early, Finset.sum_add_distrib]
    have hm : ∑ i : Fin n, scale L i.1 = mSum L n := (Finset.sum_range (scale L)).symm
    have h1 : (∑ i : Fin n, if i ∈ I then as[i] * 4 else as[i] * 2) =
        (∑ i : Fin n, as[i] * 2) + ∑ i ∈ I, as[i] * 2 := by
      have hI2 : ∑ i ∈ I, as[i] * 2 = ∑ i : Fin n, if i ∈ I then as[i] * 2 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hI2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> omega
    have h2 : ∑ i : Fin n, as[i] * 2 = as.sum * 2 := by
      rw [← Finset.sum_mul]
      exact congrArg (· * 2) (Fin.sum_univ_getElem as)
    have h3 : ∑ i ∈ I, as[i] * 2 = as.sum := by
      rw [← Finset.sum_mul, hI]
    rw [hm, h1, h2, h3, dEarly, ← hL_def, ← hn_def]
    omega
  have hsum_late : ∑ r ∈ Finset.range (2 * n), batchLength (proc (redInst as)) B r = dLate as := by
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, hsum_early, Finset.sum_range]
    simp_rw [hlen_late, Finset.sum_add_distrib]
    have hm : ∑ i : Fin n, scale L i.1 = mSum L n := (Finset.sum_range (scale L)).symm
    have h1 : (∑ i : Fin n, if i ∈ I then 0 else as[i] * 4) +
        (∑ i ∈ I, as[i] * 4) = ∑ i : Fin n, as[i] * 4 := by
      have hI4 : ∑ i ∈ I, as[i] * 4 = ∑ i : Fin n, if i ∈ I then as[i] * 4 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hI4, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> omega
    have h2 : ∑ i : Fin n, as[i] * 4 = as.sum * 4 := by
      rw [← Finset.sum_mul]
      exact congrArg (· * 4) (Fin.sum_univ_getElem as)
    have h3 : ∑ i ∈ I, as[i] * 4 = as.sum * 2 := by
      rw [← Finset.sum_mul]
      omega
    have hm_eq : mSum L as.length = mSum L n := congrArg (mSum L) hn_def.symm
    rw [hm, dEarly, dLate, ← hL_def, hm_eq]
    omega
  refine ⟨B, S, ?_, ?_, ?_⟩
  · intro j j' hlt
    change (∑ r ∈ Finset.range (B j), _) + batchLength (proc (redInst as)) B (B j) ≤
      ∑ r ∈ Finset.range (B j'), _
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
  · intro k
    by_cases hk1 : k < n
    · rw [hfiber_early ⟨k, hk1⟩]
      exact Finset.card_le_two
    · by_cases hk2 : k < 2 * n
      · have hkn : n + (k - n) = k := by omega
        rw [← hkn, hfiber_late ⟨k - n, by omega⟩]
        exact Finset.card_le_two
      · rw [Finset.filter_false_of_mem fun j _ => by have := hB_lt j; omega]
        simp
  · intro j
    rw [completion]
    change (∑ r ∈ Finset.range (B j), _) + batchLength (proc (redInst as)) B (B j) ≤
      dueDate (redInst as) j + 0
    rw [Nat.add_zero, ← Finset.sum_range_succ]
    have hjlt : j.1 < 4 * n := by rw [← numJobs_redInst]; exact j.2
    by_cases h1 : j.1 < n
    · have hj : j = idxE as ⟨j.1, h1⟩ := Fin.ext rfl
      rw [hj, hBE, due_E, ← hsum_early]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    · have hdue : dueDate (redInst as) j = dLate as := by
        by_cases h2 : j.1 < 2 * n
        · have hj : j = idxH as ⟨j.1 - n, by omega⟩ := Fin.ext (by simp [idxH]; omega)
          rw [hj, due_H]
        · by_cases h3 : j.1 < 3 * n
          · have hj : j = idxU as ⟨j.1 - 2 * n, by omega⟩ := Fin.ext (by simp [idxU]; omega)
            rw [hj, due_U]
          · have hj : j = idxV as ⟨j.1 - 3 * n, by omega⟩ := Fin.ext (by simp [idxV]; omega)
            rw [hj, due_V]
      rw [hdue, ← hsum_late]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (hB_lt j))

private theorem partition_of_redInst_feasible (as : List ℕ)
    (hfeas : BoundedParallelBatchingMaxLatenessFeasible (redInst as)) :
    PartitionFeasible as := by
  obtain ⟨B, S, hseq, hcap, hdue⟩ := hfeas
  simp only [redInst] at hcap
  set n := as.length with hn_def
  set L := (5 * as.sum).size with hL_def
  let p := proc (redInst as)
  let G : Fin n → Finset (Fin (numJobs (redInst as))) := fun i =>
    {idxE as i, idxH as i, idxU as i, idxV as i}
  let K : Fin n → Finset ℕ := fun i => (G i).image B
  have hG_card (i : Fin n) : (G i).card = 4 := by
    have h1 : idxE as i ≠ idxH as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxE, idxH] at this; omega
    have h2 : idxE as i ≠ idxU as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxE, idxU] at this; omega
    have h3 : idxE as i ≠ idxV as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxE, idxV] at this; omega
    have h4 : idxH as i ≠ idxU as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxH, idxU] at this; omega
    have h5 : idxH as i ≠ idxV as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxH, idxV] at this; omega
    have h6 : idxU as i ≠ idxV as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxU, idxV] at this; omega
    simp [G, h1, h2, h3, h4, h5, h6]
  have hG_disj {i j : Fin n} (hij : i ≠ j) : Disjoint (G i) (G j) := by
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    have hval : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases hxi with rfl | rfl | rfl | rfl <;>
      rcases hxj with h | h | h | h <;>
      (have := congrArg Fin.val h; dsimp only [idxE, idxH, idxU, idxV] at this; omega)
  have hG_proc (i : Fin n) (x : Fin (numJobs (redInst as))) (hx : x ∈ G i) :
      scale L i.1 ≤ p x := by
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [show p _ = _ from proc_E as i, ← hL_def]; omega
    · rw [show p _ = _ from proc_H as i, ← hL_def]; omega
    · rw [show p _ = _ from proc_U as i, ← hL_def]
    · rw [show p _ = _ from proc_V as i, ← hL_def]
  have hK_len (i : Fin n) (k : ℕ) (hk : k ∈ K i) : scale L i.1 ≤ batchLength p B k := by
    obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hk
    exact (hG_proc i x hxG).trans (Finset.le_sup (f := p) (by simp))
  have hdue_le_late (j : Fin (numJobs (redInst as))) :
      dueDate (redInst as) j ≤ dLate as := by
    have hjlt : j.1 < 4 * n := by rw [← numJobs_redInst]; exact j.2
    by_cases h1 : j.1 < n
    · have hj : j = idxE as ⟨j.1, h1⟩ := Fin.ext rfl
      rw [hj, due_E, dEarly, dLate]; omega
    · by_cases h2 : j.1 < 2 * n
      · have hj : j = idxH as ⟨j.1 - n, by omega⟩ := Fin.ext (by simp [idxH]; omega)
        rw [hj, due_H]
      · by_cases h3 : j.1 < 3 * n
        · have hj : j = idxU as ⟨j.1 - 2 * n, by omega⟩ := Fin.ext (by simp [idxU]; omega)
          rw [hj, due_U]
        · have hj : j = idxV as ⟨j.1 - 3 * n, by omega⟩ := Fin.ext (by simp [idxV]; omega)
          rw [hj, due_V]
  have htotal : ∀ M : Finset ℕ, (∀ k ∈ M, ∃ j, B j = k) →
      ∑ k ∈ M, batchLength p B k ≤ dLate as := by
    intro M hM
    refine sum_batchLength_le_of_isBatchSequence hseq fun k hk => ?_
    obtain ⟨j, hj⟩ := hM k hk
    exact ⟨j, hj, (hdue j).trans (by simpa [redInst] using hdue_le_late j)⟩
  have hK_card_ge (i : Fin n) : 2 ≤ (K i).card := by
    have h4 : (G i).card ≤ ∑ k ∈ K i, (Finset.univ.filter fun x => B x = k).card := by
      have hsub : G i ⊆ (K i).biUnion (fun k => Finset.univ.filter fun x => B x = k) := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨B x, Finset.mem_image_of_mem B hx, by simp⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcapSum : ∑ k ∈ K i, (Finset.univ.filter fun x => B x = k).card ≤ (K i).card * 2 := by
      calc ∑ k ∈ K i, (Finset.univ.filter fun x => B x = k).card
          ≤ ∑ _k ∈ K i, 2 := Finset.sum_le_sum fun k _ => hcap k
        _ = (K i).card * 2 := by simp
    rw [hG_card] at h4
    omega
  have hind : ∀ m ≤ n, ∀ i : Fin n, n - m ≤ i.1 →
      (K i).card = 2 ∧ ∀ k ∈ K i, Finset.univ.filter (fun x => B x = k) ⊆ G i := by
    intro m
    induction m with
    | zero =>
      intro _ i hi
      omega
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      set t := n - (m + 1)
      have ht : t < n := by omega
      have hstep : (K ⟨t, ht⟩).card = 2 ∧
          ∀ k ∈ K ⟨t, ht⟩, Finset.univ.filter (fun x => B x = k) ⊆ G ⟨t, ht⟩ := by
        let hiSet : Finset (Fin n) := Finset.univ.filter fun j => t < j.1
        have hhi_disj : Set.PairwiseDisjoint (hiSet : Set (Fin n)) K := by
          intro a ha b hb hab
          change Disjoint (K a) (K b)
          rw [Finset.disjoint_left]
          intro k hka hkb
          have hsubA := (hprev a (by simp only [Finset.mem_coe, hiSet, Finset.mem_filter,
            Finset.mem_univ, true_and] at ha; omega)).2 k hka
          obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hkb
          have hxA : x ∈ G a := hsubA (by simp)
          exact Finset.disjoint_left.mp (hG_disj hab) hxA hxB
        have hdisj_t : Disjoint (K ⟨t, ht⟩) (hiSet.biUnion K) := by
          rw [Finset.disjoint_left]
          intro k hkt hku
          obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hku
          have hjt : t < j.1 := by simpa [hiSet] using hj
          have hsubJ := (hprev j (by omega)).2 k hkj
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hkt
          have hxJ : x ∈ G j := hsubJ (by simp)
          exact Finset.disjoint_left.mp
            (hG_disj (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
            hxT hxJ
        have hsum_hi : ∑ j ∈ hiSet, 2 * scale L j.1 ≤
            ∑ k ∈ hiSet.biUnion K, batchLength p B k := by
          rw [Finset.sum_biUnion hhi_disj]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjt : t < j.1 := by simpa [hiSet] using hj
          have hcardJ := (hprev j (by omega)).1
          calc 2 * scale L j.1 = ∑ _k ∈ K j, scale L j.1 := by rw [Finset.sum_const, hcardJ]; simp
            _ ≤ ∑ k ∈ K j, batchLength p B k := Finset.sum_le_sum fun k hk => hK_len j k hk
        have hsum_t : (K ⟨t, ht⟩).card * scale L t ≤
            ∑ k ∈ K ⟨t, ht⟩, batchLength p B k := by
          calc (K ⟨t, ht⟩).card * scale L t = ∑ _k ∈ K ⟨t, ht⟩, scale L t := by simp
            _ ≤ ∑ k ∈ K ⟨t, ht⟩, batchLength p B k :=
              Finset.sum_le_sum fun k hk => hK_len ⟨t, ht⟩ k hk
        have hmem_union : ∀ k ∈ K ⟨t, ht⟩ ∪ hiSet.biUnion K, ∃ j, B j = k := by
          intro k hk
          rcases Finset.mem_union.mp hk with hkt | hku
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hkt; exact ⟨x, rfl⟩
          · obtain ⟨j, _, hkj⟩ := Finset.mem_biUnion.mp hku
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hkj; exact ⟨x, rfl⟩
        have hbound := htotal (K ⟨t, ht⟩ ∪ hiSet.biUnion K) hmem_union
        rw [Finset.sum_union hdisj_t] at hbound
        have hsplitM : mSum L n =
            (∑ j ∈ Finset.range t, scale L j) + scale L t + ∑ j ∈ hiSet, scale L j.1 := by
          have h1 : mSum L n = ∑ j : Fin n, scale L j.1 := Finset.sum_range (scale L)
          rw [h1]
          have hpart1 : (Finset.univ : Finset (Fin n)) =
              (Finset.univ.filter fun j : Fin n => j.1 < t) ∪
              ({⟨t, ht⟩} ∪ hiSet) := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              hiSet, true_and, true_iff]
            rcases lt_trichotomy j.1 t with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr h)
          have hd1 :
              Disjoint (Finset.univ.filter fun j : Fin n => j.1 < t) ({⟨t, ht⟩} ∪ hiSet) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, hiSet] at hj1 hj2
            rcases hj2 with rfl | hgt <;> (dsimp at *; omega)
          have hd2 : Disjoint ({⟨t, ht⟩} : Finset (Fin n)) hiSet := by
            simp [hiSet]
          rw [hpart1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
          have hlo : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < t), scale L j.1 =
              ∑ j ∈ Finset.range t, scale L j := by
            refine Finset.sum_nbij (fun j => j.1) ?_ ?_ ?_ ?_
            · intro j hj; simpa using hj
            · intro a _ b _ hab; exact Fin.ext hab
            · intro r hr
              have hrt : r < t := Finset.mem_range.mp hr
              exact ⟨⟨r, by omega⟩, by simp [hrt], rfl⟩
            · intro _ _; rfl
          rw [hlo, add_assoc]
        have hsum_hi_eq : ∑ j ∈ hiSet, 2 * scale L j.1 = 2 * ∑ j ∈ hiSet, scale L j.1 := by
          rw [Finset.mul_sum]
        have hstrict := sum_scale_bound as t
        rw [← hL_def] at hstrict
        have hcard_le : (K ⟨t, ht⟩).card ≤ 2 := by
          by_contra hgt
          have hge3 : 3 ≤ (K ⟨t, ht⟩).card := by omega
          have h3 : 3 * scale L t ≤ (K ⟨t, ht⟩).card * scale L t :=
            Nat.mul_le_mul_right _ hge3
          rw [dLate, ← hL_def, ← hn_def, hsplitM] at hbound
          omega
        have hcard_eq : (K ⟨t, ht⟩).card = 2 := le_antisymm hcard_le (hK_card_ge ⟨t, ht⟩)
        refine ⟨hcard_eq, fun k hk => ?_⟩
        have hsum_eq : ∑ k' ∈ K ⟨t, ht⟩, ((G ⟨t, ht⟩).filter fun x => B x = k').card = 4 := by
          rw [← Finset.card_biUnion]
          · convert hG_card ⟨t, ht⟩
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun ⟨_, _, hx, _⟩ => hx,
              fun hx => ⟨B x, Finset.mem_image_of_mem B hx, hx, rfl⟩⟩
          · intro a _ b _ hab
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hxa hxb
            simp only [Finset.mem_filter] at hxa hxb
            exact hab (hxa.2.symm.trans hxb.2)
        have hle_fiber (k' : ℕ) :
            ((G ⟨t, ht⟩).filter fun x => B x = k').card ≤
              (Finset.univ.filter fun x => B x = k').card :=
          Finset.card_le_card fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        have hsum_le : ∑ k' ∈ K ⟨t, ht⟩, (Finset.univ.filter fun x => B x = k').card ≤ 4 := by
          calc ∑ k' ∈ K ⟨t, ht⟩, (Finset.univ.filter fun x => B x = k').card
              ≤ ∑ _k' ∈ K ⟨t, ht⟩, 2 := Finset.sum_le_sum fun k' _ => hcap k'
            _ = 4 := by simp [hcard_eq]
        have hcard_fiber_eq :
            ((G ⟨t, ht⟩).filter fun x => B x = k).card =
              (Finset.univ.filter fun x => B x = k).card := by
          by_contra hne
          have hlt : ((G ⟨t, ht⟩).filter fun x => B x = k).card <
              (Finset.univ.filter fun x => B x = k).card :=
            lt_of_le_of_ne (hle_fiber k) hne
          have hsum_lt := Finset.sum_lt_sum (fun k' _ => hle_fiber k') ⟨k, hk, hlt⟩
          omega
        have heq := Finset.eq_of_subset_of_card_le
          (fun x hx => by simp [(Finset.mem_filter.mp hx).2] :
            (G ⟨t, ht⟩).filter (fun x => B x = k) ⊆ Finset.univ.filter (fun x => B x = k))
          (le_of_eq hcard_fiber_eq.symm)
        intro x hx
        rw [← heq] at hx
        exact (Finset.mem_filter.mp hx).1
      intro i hi
      by_cases heq : i.1 = t
      · have : i = ⟨t, ht⟩ := Fin.ext heq
        simpa [this] using hstep
      · exact hprev i (by omega)
  have hall (i : Fin n) : (K i).card = 2 ∧
      ∀ k ∈ K i, Finset.univ.filter (fun x => B x = k) ⊆ G i :=
    hind n le_rfl i (by omega)
  have hK_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) K := by
    intro a _ b _ hab
    change Disjoint (K a) (K b)
    rw [Finset.disjoint_left]
    intro k hka hkb
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hkb
    have hxA : x ∈ G a := (hall a).2 (B x) hka (by simp)
    exact Finset.disjoint_left.mp (hG_disj hab) hxA hxB
  have hfiber_card2 (i : Fin n) (k : ℕ) (hk : k ∈ K i) :
      (Finset.univ.filter fun x => B x = k).card = 2 := by
    have hsum_eq : ∑ k' ∈ K i, (Finset.univ.filter fun x => B x = k').card = 4 := by
      rw [← Finset.card_biUnion]
      · convert hG_card i
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k', hk', hBx⟩ => (hall i).2 k' hk' (by simp [hBx]),
          fun hx => ⟨B x, Finset.mem_image_of_mem B hx, rfl⟩⟩
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_filter] at hxa hxb
        exact hab (hxa.2.symm.trans hxb.2)
    by_contra hne
    have hlt : (Finset.univ.filter fun x => B x = k).card < 2 := lt_of_le_of_ne (hcap k) hne
    have hsum_lt : ∑ k' ∈ K i, (Finset.univ.filter fun x => B x = k').card <
        ∑ _k' ∈ K i, 2 :=
      Finset.sum_lt_sum (fun k' _ => hcap k') ⟨k, hk, hlt⟩
    rw [hsum_eq, Finset.sum_const, (hall i).1] at hsum_lt
    simp at hsum_lt
  let I : Finset (Fin n) := Finset.univ.filter fun i => B (idxH as i) = B (idxE as i)
  have hcase_in (i : Fin n) (hi : i ∈ I) :
      batchLength p B (B (idxE as i)) = scale L i.1 + as[i] * 4 ∧
      ∑ k ∈ K i, batchLength p B k = 2 * scale L i.1 + as[i] * 4 := by
    have hHE : B (idxH as i) = B (idxE as i) := by simpa [I] using hi
    have hkE : B (idxE as i) ∈ K i := Finset.mem_image_of_mem B (by simp [G])
    have hneEH : idxE as i ≠ idxH as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxE, idxH] at this; omega
    have hF1 : Finset.univ.filter (fun x => B x = B (idxE as i)) = {idxE as i, idxH as i} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hHE]
      · rw [hfiber_card2 i _ hkE, Finset.card_pair hneEH]
    have hU_ne : B (idxU as i) ≠ B (idxE as i) := by
      intro h
      have hx : idxU as i ∈ ({idxE as i, idxH as i} : Finset _) := by rw [← hF1]; simp [h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h1 | h1 <;>
        (have := congrArg Fin.val h1; dsimp [idxE, idxH, idxU] at this; omega)
    have hV_ne : B (idxV as i) ≠ B (idxE as i) := by
      intro h
      have hx : idxV as i ∈ ({idxE as i, idxH as i} : Finset _) := by rw [← hF1]; simp [h]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h1 | h1 <;>
        (have := congrArg Fin.val h1; dsimp [idxE, idxH, idxV] at this; omega)
    have hKi_eq : K i = {B (idxE as i), B (idxU as i)} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_image_of_mem B (by simp [G])
      · rw [(hall i).1, Finset.card_pair hU_ne.symm]
    have hVU : B (idxV as i) = B (idxU as i) := by
      have hm : B (idxV as i) ∈ K i := Finset.mem_image_of_mem B (by simp [G])
      rw [hKi_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hV_ne
    have hneUV : idxU as i ≠ idxV as i := by
      intro h; have := congrArg Fin.val h; dsimp [idxU, idxV] at this; omega
    have hF2 : Finset.univ.filter (fun x => B x = B (idxU as i)) = {idxU as i, idxV as i} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hVU]
      · rw [hfiber_card2 i _ (Finset.mem_image_of_mem B (by simp [G])), Finset.card_pair hneUV]
    have hL1 : batchLength p B (B (idxE as i)) = scale L i.1 + as[i] * 4 := by
      unfold batchLength
      rw [hF1, Finset.sup_insert, Finset.sup_singleton]
      rw [show p _ = _ from proc_E as i, show p _ = _ from proc_H as i, ← hL_def]
      exact max_eq_right (by omega)
    have hL2 : batchLength p B (B (idxU as i)) = scale L i.1 := by
      unfold batchLength
      rw [hF2, Finset.sup_insert, Finset.sup_singleton]
      rw [show p _ = _ from proc_U as i, show p _ = _ from proc_V as i, ← hL_def]
      simp
    refine ⟨hL1, ?_⟩
    rw [hKi_eq, Finset.sum_pair hU_ne.symm, hL1, hL2]
    omega
  have hcase_out (i : Fin n) (hi : i ∉ I) :
      batchLength p B (B (idxE as i)) = scale L i.1 + as[i] * 2 ∧
      ∑ k ∈ K i, batchLength p B k = 2 * scale L i.1 + as[i] * 6 := by
    have hHE : B (idxH as i) ≠ B (idxE as i) := by simpa [I] using hi
    have hkE : B (idxE as i) ∈ K i := Finset.mem_image_of_mem B (by simp [G])
    have hkH : B (idxH as i) ∈ K i := Finset.mem_image_of_mem B (by simp [G])
    have hKi_eq : K i = {B (idxE as i), B (idxH as i)} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      · rw [(hall i).1, Finset.card_pair hHE.symm]
    have hL1 : batchLength p B (B (idxE as i)) = scale L i.1 + as[i] * 2 := by
      apply le_antisymm
      · unfold batchLength
        rw [Finset.sup_le_iff]
        intro x hx
        have hxG : x ∈ G i := (hall i).2 _ hkE hx
        have hBx : B x = B (idxE as i) := (Finset.mem_filter.mp hx).2
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hxG
        rcases hxG with rfl | rfl | rfl | rfl
        · rw [show p _ = _ from proc_E as i, ← hL_def]
        · exact absurd hBx hHE
        · rw [show p _ = _ from proc_U as i, ← hL_def]; omega
        · rw [show p _ = _ from proc_V as i, ← hL_def]; omega
      · have heq : scale L i.1 + as[i] * 2 = p (idxE as i) := by
          rw [show p _ = _ from proc_E as i, ← hL_def]
        exact heq.le.trans (Finset.le_sup (f := p) (b := idxE as i) (by simp))
    have hL2 : batchLength p B (B (idxH as i)) = scale L i.1 + as[i] * 4 := by
      apply le_antisymm
      · unfold batchLength
        rw [Finset.sup_le_iff]
        intro x hx
        have hxG : x ∈ G i := (hall i).2 _ hkH hx
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hxG
        rcases hxG with rfl | rfl | rfl | rfl
        · rw [show p _ = _ from proc_E as i, ← hL_def]; omega
        · rw [show p _ = _ from proc_H as i, ← hL_def]
        · rw [show p _ = _ from proc_U as i, ← hL_def]; omega
        · rw [show p _ = _ from proc_V as i, ← hL_def]; omega
      · have heq : scale L i.1 + as[i] * 4 = p (idxH as i) := by
          rw [show p _ = _ from proc_H as i, ← hL_def]
        exact heq.le.trans (Finset.le_sup (f := p) (b := idxH as i) (by simp))
    refine ⟨hL1, ?_⟩
    rw [hKi_eq, Finset.sum_pair hHE.symm, hL1, hL2]
    omega
  have hinjE : Set.InjOn (fun i : Fin n => B (idxE as i))
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro a _ b _ hab
    dsimp only at hab
    by_contra hne
    have hka : B (idxE as a) ∈ K a := Finset.mem_image_of_mem B (by simp [G])
    have hkb : B (idxE as a) ∈ K b := hab ▸ Finset.mem_image_of_mem B (by simp [G])
    exact Finset.disjoint_left.mp (hK_disj (Finset.mem_univ a) (Finset.mem_univ b) hne) hka hkb
  have hboundE : ∑ i : Fin n, batchLength p B (B (idxE as i)) ≤ dEarly as := by
    rw [← Finset.sum_image hinjE]
    refine sum_batchLength_le_of_isBatchSequence hseq fun k hk => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨idxE as i, rfl, ?_⟩
    have := hdue (idxE as i)
    rw [due_E] at this
    exact this.trans (by simp [redInst])
  have hboundAll : ∑ i : Fin n, ∑ k ∈ K i, batchLength p B k ≤ dLate as := by
    rw [← Finset.sum_biUnion hK_disj]
    refine htotal _ fun k hk => ?_
    obtain ⟨i, _, hki⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hki
    exact ⟨x, rfl⟩
  have hsumE_eq : ∑ i : Fin n, batchLength p B (B (idxE as i)) =
      mSum L n + as.sum * 2 + (∑ i ∈ I, as[i]) * 2 := by
    have hpt (i : Fin n) : batchLength p B (B (idxE as i)) =
        scale L i.1 + as[i] * 2 + if i ∈ I then as[i] * 2 else 0 := by
      by_cases hi : i ∈ I
      · rw [(hcase_in i hi).1, ite_eq_left hi]; omega
      · rw [(hcase_out i hi).1, ite_eq_right hi]; omega
    simp_rw [hpt, Finset.sum_add_distrib]
    have hm : ∑ i : Fin n, scale L i.1 = mSum L n := (Finset.sum_range (scale L)).symm
    have h2 : ∑ i : Fin n, as[i] * 2 = as.sum * 2 := by
      rw [← Finset.sum_mul]
      exact congrArg (· * 2) (Fin.sum_univ_getElem as)
    have h3 : (∑ i : Fin n, if i ∈ I then as[i] * 2 else 0) = (∑ i ∈ I, as[i]) * 2 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
    rw [hm, h2, h3]
  have hsumAll_eq : (∑ i : Fin n, ∑ k ∈ K i, batchLength p B k) + (∑ i ∈ I, as[i]) * 2 =
      2 * mSum L n + as.sum * 6 := by
    have hpt (i : Fin n) : (∑ k ∈ K i, batchLength p B k) + (if i ∈ I then as[i] * 2 else 0) =
        2 * scale L i.1 + as[i] * 6 := by
      by_cases hi : i ∈ I
      · rw [(hcase_in i hi).2, ite_eq_left hi]; omega
      · rw [(hcase_out i hi).2, ite_eq_right hi]; omega
    have h3 : (∑ i : Fin n, if i ∈ I then as[i] * 2 else 0) = (∑ i ∈ I, as[i]) * 2 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
    have hsum6 : ∑ i : Fin n, as[i] * 6 = as.sum * 6 := by
      rw [← Finset.sum_mul]
      exact congrArg (· * 6) (Fin.sum_univ_getElem as)
    rw [← h3, ← Finset.sum_add_distrib]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, (Finset.sum_range (scale L)).symm, hsum6]
    rfl
  have hm_eq : mSum L as.length = mSum L n := congrArg (mSum L) hn_def.symm
  rw [hsumE_eq, dEarly, ← hL_def, hm_eq] at hboundE
  rw [dLate, ← hL_def, hm_eq] at hboundAll
  have hI_eq : (∑ i ∈ I, as[i]) * 2 = as.sum := by omega
  exact (partitionFeasible_iff_finset as).mpr ⟨I, hI_eq⟩

private theorem redInst_feasible_iff (as : List ℕ) :
    BoundedParallelBatchingMaxLatenessFeasible (redInst as) ↔ PartitionFeasible as :=
  ⟨partition_of_redInst_feasible as, redInst_feasible_of_partition as⟩

private theorem yesInst_wellFormed_and_feasible :
    WellFormed yesInst ∧ BoundedParallelBatchingMaxLatenessFeasible yesInst := by
  refine ⟨by unfold WellFormed yesInst; decide, ?_⟩
  refine ⟨fun j => j.1, fun k => k, by unfold IsBatchSequence yesInst; decide, fun k => ?_,
    by unfold yesInst; decide⟩
  by_cases hk : k < 2
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by have hj : j.1 < 2 := j.2; dsimp only; omega]
    simp

/-! ### Binary bit-list representations without carries -/

private def altern : ℕ → List Bool
  | 0 => []
  | 1 => [true]
  | n + 2 => true :: false :: altern (n + 1)

private theorem bitsVal_altern (n : ℕ) :
    TM2Recursive.bitsVal (altern n) = ∑ i ∈ Finset.range n, 4 ^ i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [altern, EmitSS.bitsVal_cons, EmitSS.bitsVal_nil]
    | succ n =>
      rw [altern, EmitSS.bitsVal_cons, EmitSS.bitsVal_cons, ih,
        Finset.sum_range_succ' (f := fun i => 4 ^ i) (n + 1)]
      simp only [pow_zero, Bool.toNat_true, Bool.toNat_false, Nat.zero_add]
      have h4 : ∑ k ∈ Finset.range (n + 1), 4 ^ (k + 1) =
          4 * ∑ k ∈ Finset.range (n + 1), 4 ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [h4]
      ring

private theorem altern_getLast {n : ℕ} (hn : 0 < n) :
    (altern n).getLast? ≠ some false := by
  have h : ∀ m, (altern (m + 1)).getLast? = some true := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hne : altern (m + 1) ≠ [] := by cases m <;> simp [altern]
      rw [altern, List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne]
      exact ih
  cases n with
  | zero => omega
  | succ m => rw [h m]; decide

private theorem encodeNat_scale_add (L i w : ℕ)
    (hw : (encodeNat w).length ≤ L + 2 * i) :
    encodeNat (scale L i + w) =
      encodeNat w ++ List.replicate (L + 2 * i - (encodeNat w).length) false ++ [true] := by
  let l := encodeNat w ++ List.replicate (L + 2 * i - (encodeNat w).length) false ++ [true]
  have hlast : l.getLast? ≠ some false := by
    simp [l]
  have hval : TM2Recursive.bitsVal l = scale L i + w := by
    simp only [l, EmitSS.bitsVal_append, TM2Recursive.bitsVal_encodeNat,
      EmitSS.bitsVal_eq_zero (fun _ hb => List.eq_of_mem_replicate hb),
      EmitSS.bitsVal_cons, EmitSS.bitsVal_nil, Bool.toNat_true,
      List.length_append, List.length_replicate, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    rw [show (encodeNat w).length + (L + 2 * i - (encodeNat w).length) = L + 2 * i by omega]
    simp only [scale]
    omega
  rw [← hval]
  exact EmitSS.encodeNat_bitsVal l hlast

private theorem encodeNat_mSum_add (L n y : ℕ) (hn : 0 < n)
    (hy : (encodeNat y).length ≤ L) :
    encodeNat (mSum L n + y) =
      encodeNat y ++ List.replicate (L - (encodeNat y).length) false ++ altern n := by
  let l := encodeNat y ++ List.replicate (L - (encodeNat y).length) false ++ altern n
  have hne : altern n ≠ [] := by cases n with | zero => omega | succ m => cases m <;> simp [altern]
  have hlast : l.getLast? ≠ some false := by
    simp only [l, List.getLast?_append_of_ne_nil _ hne]
    exact altern_getLast hn
  have hm : 2 ^ L * ∑ i ∈ Finset.range n, 4 ^ i = mSum L n := by
    rw [mSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [scale, pow_add, show (4 : ℕ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; rfl]
  have hval : TM2Recursive.bitsVal l = mSum L n + y := by
    simp only [l, EmitSS.bitsVal_append, TM2Recursive.bitsVal_encodeNat,
      EmitSS.bitsVal_eq_zero (fun _ hb => List.eq_of_mem_replicate hb),
      bitsVal_altern, List.length_append, List.length_replicate, Nat.mul_zero, Nat.add_zero]
    rw [show (encodeNat y).length + (L - (encodeNat y).length) = L by omega, hm, add_comm]
  rw [← hval]
  exact EmitSS.encodeNat_bitsVal l hlast

private theorem encodeNat_two_mSum_add (L n y : ℕ) (hn : 0 < n)
    (hy : (encodeNat y).length ≤ L + 1) :
    encodeNat (2 * mSum L n + y) =
      encodeNat y ++ List.replicate (L + 1 - (encodeNat y).length) false ++ altern n := by
  have hm : mSum (L + 1) n = 2 * mSum L n := by
    simp only [mSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [scale]
    rw [show L + 1 + 2 * i = (L + 2 * i) + 1 by omega, pow_succ, mul_comm]
  rw [← hm]
  exact encodeNat_mSum_add (L + 1) n y hn hy

private theorem zipWith_xor_overlay (a z tail : List Bool) (ha : a.length ≤ z.length)
    (hz : ∀ b ∈ z, b = false) :
    List.zipWith xor (a ++ List.replicate (z ++ tail).length false) (z ++ tail) =
      a ++ List.replicate (z.length - a.length) false ++ tail := by
  induction a generalizing z with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.sub_zero]
    have hrep : z = List.replicate z.length false := List.eq_replicate_iff.mpr ⟨rfl, hz⟩
    rw [← hrep]
    generalize h : z ++ tail = l
    clear h hrep hz ha z tail
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.replicate_succ, ih]
  | cons x a ih =>
    cases z with
    | nil => simp at ha
    | cons b z =>
      have hb : b = false := hz b (List.mem_cons_self ..)
      have hz' : ∀ c ∈ z, c = false := fun c hc => hz c (List.mem_cons_of_mem _ hc)
      simp only [List.length_cons] at ha ⊢
      have ha' : a.length ≤ z.length := by omega
      simp only [List.cons_append, List.zipWith_cons_cons, hb, Bool.xor_false,
        show z.length + 1 - (a.length + 1) = z.length - a.length by omega]
      congr 1
      rw [List.length_cons, List.replicate_succ]
      have hzip : ∀ (u v : List Bool), u.length ≥ v.length →
          List.zipWith xor (u ++ [false]) v = List.zipWith xor u v := by
        intro u v huv
        induction u generalizing v with
        | nil =>
          cases v with
          | nil => rfl
          | cons _ _ => simp at huv
        | cons c u ihu =>
          cases v with
          | nil => rfl
          | cons d v =>
            simp only [List.cons_append, List.zipWith_cons_cons]
            congr 1
            exact ihu v (by simp at huv; omega)
      have hrew : a ++ false :: List.replicate (z ++ tail).length false =
          (a ++ List.replicate (z ++ tail).length false) ++ [false] := by
        rw [List.append_assoc]
        congr 1
        exact List.replicate_succ.symm.trans List.replicate_succ'
      rw [hrew, hzip _ _ (by simp)]
      exact ih z ha' hz'

/-! ### Seven-stack machine emitting one `n`-job block in quadratic time -/

private def padZip : List Bool → List Bool → List Bool
  | [], [] => []
  | [], _ :: zs => false :: padZip [] zs
  | a :: ws, _ :: zs => a :: padZip ws zs
  | _ :: _, [] => []

private theorem padZip_eq (w z : List Bool) :
    padZip w z = w.take z.length ++ List.replicate (z.length - w.length) false := by
  induction w generalizing z with
  | nil =>
    induction z with
    | nil => rfl
    | cons _ z ih => simp [padZip, List.replicate_succ, ih]
  | cons a w ih =>
    cases z with
    | nil => simp [padZip]
    | cons _ z => simp [padZip, ih]

private def mkJobsLoop : List Bool → List Bool → List Bool → List Bool
  | ws, z, d =>
    match h : undelimit ws with
    | none => []
    | some (w, ws') =>
      have : ws'.length < ws.length := by
        have he := congrArg List.length ((Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h)
        simp only [List.length_append, length_delimit] at he
        omega
      delimit (delimit (padZip w z ++ [true]) ++ d) ++ mkJobsLoop ws' (false :: false :: z) d
termination_by ws => ws.length

private def mkJobsRaw (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (ws, r1) =>
    match undelimit r1 with
    | none => []
    | some (z, d) => mkJobsLoop ws z d

private theorem mkJobsLoop_of_none {ws z d : List Bool} (h : undelimit ws = none) :
    mkJobsLoop ws z d = [] := by
  rw [mkJobsLoop]
  split
  · rfl
  · rename_i w ws' heq
    rw [h] at heq
    cases heq

private theorem mkJobsLoop_of_some {ws w ws' z d : List Bool}
    (h : undelimit ws = some (w, ws')) :
    mkJobsLoop ws z d =
      delimit (delimit (padZip w z ++ [true]) ++ d) ++
        mkJobsLoop ws' (false :: false :: z) d := by
  rw [mkJobsLoop]
  split
  · rename_i heq
    rw [h] at heq
    cases heq
  · rename_i w₁ ws₁ heq
    rw [h] at heq
    injection heq with hp
    injection hp with hw hws
    subst hw; subst hws; rfl

private theorem mkJobsLoop_length_le (d : List Bool) (ws z : List Bool) :
    (mkJobsLoop ws z d).length ≤
      ws.length * (8 * ws.length + 4 * z.length + 2 * d.length + 7) := by
  induction hwl : ws.length using Nat.strong_induction_on generalizing ws z with
  | _ m ih =>
    cases hu : undelimit ws with
    | none =>
      rw [mkJobsLoop_of_none hu]
      simp
    | some p =>
      obtain ⟨w, ws'⟩ := p
      rw [mkJobsLoop_of_some hu]
      have hws_eq := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have hlw : ws.length = 2 * w.length + 1 + ws'.length := by
        rw [hws_eq, List.length_append, length_delimit]
      have hrec := ih ws'.length (by omega) ws' (false :: false :: z) rfl
      have hpad : (padZip w z).length = z.length := by
        rw [padZip_eq, List.length_append, List.length_take, List.length_replicate]; omega
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
        hpad] at hrec ⊢
      rw [← hwl]
      nlinarith

private theorem mkJobsLoop_frames (L d : ℕ) (ws : List ℕ) (i : ℕ)
    (hws : ∀ j (hj : j < ws.length), (encodeNat ws[j]).length ≤ L + 2 * (i + j)) :
    mkJobsLoop (bitEncode ws) (List.replicate (L + 2 * i) false) (encodeNat d) =
      bitEncode (ws.mapIdx fun j w => (scale L (i + j) + w, d)) := by
  induction ws generalizing i with
  | nil =>
    exact mkJobsLoop_of_none rfl
  | cons a ws ih =>
    have ha : (encodeNat a).length ≤ L + 2 * i := hws 0 (by simp)
    have hws' : ∀ j (hj : j < ws.length), (encodeNat ws[j]).length ≤ L + 2 * ((i + 1) + j) := by
      intro j hj
      have := hws (j + 1) (by simpa using Nat.succ_lt_succ hj)
      simpa [show i + (j + 1) = (i + 1) + j by omega] using this
    have hbit : bitEncode (a :: ws) = delimit (encodeNat a) ++ bitEncode ws := rfl
    rw [hbit, mkJobsLoop_of_some (undelimit_delimit _ _)]
    simp only [padZip_eq, List.length_replicate, List.take_of_length_le ha,
      ← encodeNat_scale_add L i a ha]
    have hrep : false :: false :: List.replicate (L + 2 * i) false =
        List.replicate (L + 2 * (i + 1)) false := by
      rw [show L + 2 * (i + 1) = (L + 2 * i) + 2 by omega, List.replicate_succ, List.replicate_succ]
    rw [hrep, ih (i + 1) hws']
    change delimit (bitEncode (scale L i + a, d)) ++
      bitEncode (ws.mapIdx fun j w => (scale L (i + 1 + j) + w, d)) =
      bitEncode ((a :: ws).mapIdx fun j w => (scale L (i + j) + w, d))
    have hidx : ((a :: ws).mapIdx fun j w => (scale L (i + j) + w, d)) =
        (scale L i + a, d) :: (ws.mapIdx fun j w => (scale L (i + 1 + j) + w, d)) := by
      simp only [List.mapIdx_cons, Nat.add_zero]
      congr 1
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp [show i + (j + 1) = i + 1 + j by omega]
    rw [hidx]
    rfl

private theorem mkJobsRaw_eq (ws z d : List Bool) :
    mkJobsRaw (delimit ws ++ delimit z ++ d) = mkJobsLoop ws z d := by
  simp [mkJobsRaw, List.append_assoc, undelimit_delimit]

private inductive JStk | inp | tmp | ws | z | w | out | fin
  deriving DecidableEq

private instance instFintypeJStk : Fintype JStk where
  elems := ⟨↑[JStk.inp, .tmp, .ws, .z, .w, .out, .fin], by decide⟩
  complete k := by cases k <;> decide

private inductive JLab
  | readWs | revWs | readZ | revZ | loop | readW | revW
  | zip | clearW | restZ | mid | emitD | restD | close | finish | done
  deriving DecidableEq

private instance instFintypeJLab : Fintype JLab where
  elems := ⟨↑[JLab.readWs, .revWs, .readZ, .revZ, .loop, .readW, .revW,
    .zip, .clearW, .restZ, .mid, .emitD, .restD, .close, .finish, .done], by decide⟩
  complete l := by cases l <;> decide

private def jProg : JLab → TM2.Stmt (fun _ : JStk => Bool) JLab Bool
  | .readWs => FramedCNF.Block.read .inp .tmp some id .readWs .revWs .finish
  | .revWs => moveB .tmp .ws some id .revWs .readZ
  | .readZ => FramedCNF.Block.read .inp .tmp some id .readZ .revZ .finish
  | .revZ => moveB .tmp .z some id .revZ .loop
  | .loop => .peek .ws (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .readW) (.goto fun _ => .finish)
  | .readW => FramedCNF.Block.read .ws .tmp some id .readW .revW .finish
  | .revW => moveB .tmp .w some id .revW .zip
  | .zip => .peek .z (fun _ o => o.isSome) <| .branch id
      (.pop .z (fun _ o => o.getD false) <| .push .tmp id <|
        .peek .w (fun _ o => o.isSome) <| .branch id
          (.pop .w (fun _ o => o.getD false) <|
            .push .out (fun _ => true) <| .push .out (fun _ => true) <|
            .push .out (fun _ => true) <| .push .out id <| .goto fun _ => .zip)
          (.push .out (fun _ => true) <| .push .out (fun _ => true) <|
            .push .out (fun _ => true) <| .push .out (fun _ => false) <| .goto fun _ => .zip))
      (.goto fun _ => .clearW)
  | .clearW => .peek .w (fun _ o => o.isSome) <|
      .branch id (.pop .w (fun _ _ => false) <| .goto fun _ => .clearW) (.goto fun _ => .restZ)
  | .restZ => moveB .tmp .z some id .restZ .mid
  | .mid =>
      .push .z (fun _ => false) <| .push .z (fun _ => false) <|
      .push .out (fun _ => true) <| .push .out (fun _ => true) <|
      .push .out (fun _ => true) <| .push .out (fun _ => true) <|
      .push .out (fun _ => true) <| .push .out (fun _ => false) <|
      .goto fun _ => .emitD
  | .emitD => .peek .inp (fun _ o => o.isSome) <| .branch id
      (.pop .inp (fun _ o => o.getD false) <| .push .tmp id <|
        .push .out (fun _ => true) <| .push .out id <| .goto fun _ => .emitD)
      (.goto fun _ => .restD)
  | .restD => moveB .tmp .inp some id .restD .close
  | .close => .push .out (fun _ => false) <| .goto fun _ => .loop
  | .finish => moveB .out .fin some id .finish .done
  | .done => .halt

private def jSt (inp tmp ws z w out fin : List Bool) : JStk → List Bool
  | .inp => inp
  | .tmp => tmp
  | .ws => ws
  | .z => z
  | .w => w
  | .out => out
  | .fin => fin

private theorem jSt_up_inp (inp tmp ws z w out fin l : List Bool) :
    update (jSt inp tmp ws z w out fin) .inp l = jSt l tmp ws z w out fin := by
  funext k; cases k <;> rfl

private theorem jSt_up_tmp (inp tmp ws z w out fin l : List Bool) :
    update (jSt inp tmp ws z w out fin) .tmp l = jSt inp l ws z w out fin := by
  funext k; cases k <;> rfl

private theorem jSt_up_ws (inp tmp ws z w out fin l : List Bool) :
    update (jSt inp tmp ws z w out fin) .ws l = jSt inp tmp l z w out fin := by
  funext k; cases k <;> rfl

private theorem jSt_up_z (inp tmp ws z w out fin l : List Bool) :
    update (jSt inp tmp ws z w out fin) .z l = jSt inp tmp ws l w out fin := by
  funext k; cases k <;> rfl

private theorem jSt_up_w (inp tmp ws z w out fin l : List Bool) :
    update (jSt inp tmp ws z w out fin) .w l = jSt inp tmp ws z l out fin := by
  funext k; cases k <;> rfl

private theorem jSt_up_out (inp tmp ws z w out fin l : List Bool) :
    update (jSt inp tmp ws z w out fin) .out l = jSt inp tmp ws z w l fin := by
  funext k; cases k <;> rfl

private theorem delimit_delimit_append (p d : List Bool) :
    delimit (delimit p ++ d) =
      p.flatMap (fun b => [true, true, true, b]) ++ [true, false] ++
      d.flatMap (fun b => [true, b]) ++ [false] := by
  rw [delimit_append, DenseSAT.Converter.delimit_eq p, DenseSAT.Converter.delimit_eq d,
    List.flatMap_append]
  have h2 : (p.flatMap fun b => [true, b]).flatMap (fun b => [true, b]) =
      p.flatMap fun b => [true, true, true, b] := by
    induction p with
    | nil => rfl
    | cons b p ih => simp [ih]
  rw [h2]
  simp [List.append_assoc]

private theorem zip_run (d ws : List Bool) :
    ∀ (z w tmp out : List Bool) (v : Bool), ∃ v' w',
      w'.length ≤ w.length ∧
      Run jProg (z.length + 1) ⟨some .zip, v, jSt d tmp ws z w out []⟩
        ⟨some .clearW, v', jSt d (z.reverse ++ tmp) ws [] w'
          (((padZip w z).flatMap (fun b => [true, true, true, b])).reverse ++ out) []⟩ := by
  intro z
  induction z with
  | nil =>
    intro w tmp out v
    refine ⟨false, w, le_rfl, Run.single ?_⟩
    cases w <;> simp [jProg, TM2.stepAux, jSt, padZip]
  | cons bz z ih =>
    intro w tmp out v
    cases w with
    | nil =>
      have h1 : Run jProg 1 ⟨some .zip, v, jSt d tmp ws (bz :: z) [] out []⟩
          ⟨some .zip, false, jSt d (bz :: tmp) ws z []
            (false :: true :: true :: true :: out) []⟩ :=
        Run.single (by simp [jProg, TM2.stepAux, jSt, jSt_up_z, jSt_up_tmp, jSt_up_out])
      obtain ⟨v', w', hw', h2⟩ := ih [] (bz :: tmp) (false :: true :: true :: true :: out) false
      refine ⟨v', w', hw', ?_⟩
      have h := (h1.trans h2).of_eq
        (by simp only [List.length_cons]; omega : 1 + (z.length + 1) = (bz :: z).length + 1)
      simpa [padZip, List.reverse_cons, List.append_assoc] using h
    | cons bw w =>
      have h1 : Run jProg 1 ⟨some .zip, v, jSt d tmp ws (bz :: z) (bw :: w) out []⟩
          ⟨some .zip, bw, jSt d (bz :: tmp) ws z w
            (bw :: true :: true :: true :: out) []⟩ :=
        Run.single (by simp [jProg, TM2.stepAux, jSt, jSt_up_z, jSt_up_tmp, jSt_up_w, jSt_up_out])
      obtain ⟨v', w', hw', h2⟩ := ih w (bz :: tmp) (bw :: true :: true :: true :: out) bw
      refine ⟨v', w', le_trans hw' (Nat.le_succ _), ?_⟩
      have h := (h1.trans h2).of_eq
        (by simp only [List.length_cons]; omega : 1 + (z.length + 1) = (bz :: z).length + 1)
      simpa [padZip, List.reverse_cons, List.append_assoc] using h

private theorem clearW_run (d tmp ws z out : List Bool) :
    ∀ (w : List Bool) (v : Bool), ∃ v',
      Run jProg (w.length + 1) ⟨some .clearW, v, jSt d tmp ws z w out []⟩
        ⟨some .restZ, v', jSt d tmp ws z [] out []⟩ := by
  intro w
  induction w with
  | nil =>
    intro v
    exact ⟨false, Run.single (by simp [jProg, TM2.stepAux, jSt])⟩
  | cons bw w ih =>
    intro v
    have h1 : Run jProg 1 ⟨some .clearW, v, jSt d tmp ws z (bw :: w) out []⟩
        ⟨some .clearW, false, jSt d tmp ws z w out []⟩ :=
      Run.single (by simp [jProg, TM2.stepAux, jSt, jSt_up_w])
    obtain ⟨v', h2⟩ := ih false
    exact ⟨v', (h1.trans h2).of_eq
      (by simp only [List.length_cons]; omega : 1 + (w.length + 1) = (bw :: w).length + 1)⟩

private theorem emitD_run (ws z : List Bool) :
    ∀ (d tmp out : List Bool) (v : Bool), ∃ v',
      Run jProg (d.length + 1) ⟨some .emitD, v, jSt d tmp ws z [] out []⟩
        ⟨some .restD, v', jSt [] (d.reverse ++ tmp) ws z []
          ((d.flatMap (fun b => [true, b])).reverse ++ out) []⟩ := by
  intro d
  induction d with
  | nil =>
    intro tmp out v
    exact ⟨false, Run.single (by simp [jProg, TM2.stepAux, jSt])⟩
  | cons bd d ih =>
    intro tmp out v
    have h1 : Run jProg 1 ⟨some .emitD, v, jSt (bd :: d) tmp ws z [] out []⟩
        ⟨some .emitD, bd, jSt d (bd :: tmp) ws z [] (bd :: true :: out) []⟩ :=
      Run.single (by simp [jProg, TM2.stepAux, jSt, jSt_up_inp, jSt_up_tmp, jSt_up_out])
    obtain ⟨v', h2⟩ := ih (bd :: tmp) (bd :: true :: out) bd
    refine ⟨v', ?_⟩
    have h := (h1.trans h2).of_eq
      (by simp only [List.length_cons]; omega : 1 + (d.length + 1) = (bd :: d).length + 1)
    simpa [List.reverse_cons, List.append_assoc] using h

private theorem moveB_jSt {a b : JStk} {self next : JLab}
    (hM : jProg self = moveB a b some id self next) (hab : a ≠ b)
    (p : List Bool) (v : Bool) (S : JStk → List Bool) (ha : S a = p) :
    ∃ v' S', Run jProg (p.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧
      S' a = [] ∧ S' b = p.reverse ++ S b ∧ ∀ k, k ≠ a → k ≠ b → S' k = S k := by
  obtain ⟨v', S', hrun, h1, h2, hk⟩ := moveB_run hM hab p p [] v S (by simpa using ha)
    (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  exact ⟨v', S', hrun, h1, by simpa using h2, hk⟩

private theorem loop_run (d : List Bool) :
    ∀ (ws z out : List Bool) (v : Bool), ∃ v' S',
      RunLe jProg (ws.length * (12 * ws.length + 4 * z.length + 2 * d.length + 16) + 2)
        ⟨some .loop, v, jSt d [] ws z [] out []⟩
        ⟨some .finish, v', S'⟩ ∧
      S' .out = (mkJobsLoop ws z d).reverse ++ out ∧ S' .fin = [] := by
  intro ws
  induction hlen : ws.length using Nat.strong_induction_on generalizing ws with
  | _ m ih =>
    intro z out v
    cases ws with
    | nil =>
      refine ⟨false, jSt d [] [] z [] out [],
        (Run.single (by simp [jProg, TM2.stepAux, jSt])).le (by omega), ?_, rfl⟩
      rw [mkJobsLoop_of_none rfl]
      simp [jSt]
    | cons b ws_tl =>
      set ws := b :: ws_tl
      have hws_m : ws.length = m := hlen
      have hloop1 : Run jProg 1 ⟨some .loop, v, jSt d [] ws z [] out []⟩
          ⟨some .readW, true, jSt d [] ws z [] out []⟩ :=
        Run.single (by simp [jProg, TM2.stepAux, jSt, ws])
      cases hu : undelimit ws with
      | none =>
        have hpres : ∀ (input : List Bool) (v₀ : Bool) (S₀ : JStk → List Bool),
            S₀ .ws = input → undelimit input = none →
            ∃ v₁ S₁, RunLe jProg (input.length + 1) ⟨some .readW, v₀, S₀⟩ ⟨some .finish, v₁, S₁⟩ ∧
              S₁ .out = S₀ .out ∧ S₁ .fin = S₀ .fin := by
          intro input
          induction hli : input.length using Nat.strong_induction_on generalizing input with
          | _ k ihk =>
            intro v₀ S₀ hS₀ hnu
            cases input with
            | nil =>
              exact ⟨false, S₀,
                (Run.single (by simp [jProg, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf,
                  hS₀])).le (by omega), rfl, rfl⟩
            | cons c inp =>
              cases c with
              | false => simp [undelimit] at hnu
              | true =>
                cases inp with
                | nil =>
                  refine ⟨false, update S₀ .ws [],
                    (Run.single ?_).le (by omega), by simp, by simp⟩
                  simp [jProg, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS₀]
                | cons c2 inp2 =>
                  let S₁ := update (update S₀ .ws inp2) .tmp (c2 :: S₀ .tmp)
                  have hr1 : Run jProg 1 ⟨some .readW, v₀, S₀⟩ ⟨some .readW, c2, S₁⟩ :=
                    Run.single (by simp [jProg, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf,
                      hS₀, S₁])
                  have hnu2 : undelimit inp2 = none := by simpa [undelimit] using hnu
                  have hlen_inp : inp2.length + 2 = k := by simpa using hli
                  obtain ⟨v₁, S₂, hr2, ho, hf⟩ := ihk inp2.length (by omega)
                    inp2 rfl c2 S₁ (by simp [S₁]) hnu2
                  refine ⟨v₁, S₂, ((hr1.le le_rfl).trans hr2).mono (by omega), ?_, ?_⟩
                  · exact ho.trans (by simp [S₁])
                  · exact hf.trans (by simp [S₁])
        obtain ⟨v₁, S₁, hr, ho, hf⟩ := hpres ws true (jSt d [] ws z [] out []) rfl hu
        refine ⟨v₁, S₁, ((hloop1.le le_rfl).trans hr).mono ?_, ?_, hf⟩
        · rw [← hws_m]; nlinarith
        · rw [mkJobsLoop_of_none hu]
          simpa [jSt] using ho
      | some p =>
        obtain ⟨w, ws'⟩ := p
        have hws_eq : ws = delimit w ++ ws' :=
          (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        have hlen_ws : ws.length = 2 * w.length + 1 + ws'.length := by
          rw [hws_eq, List.length_append, length_delimit]
        obtain ⟨S1, hread, h1ws, h1tmp, h1k⟩ := FramedCNF.Block.run_delimit (M := jProg)
          (a := JStk.ws) (b := JStk.tmp) (d := some) (g := id)
          (self := JLab.readW) (good := .revW) (bad := .finish)
          rfl (by decide) id (fun _ => rfl) w ws' true (jSt d [] ws z [] out [])
          (by simpa [jSt] using hws_eq)
        have hS1 : S1 = jSt d w.reverse ws' z [] out [] := by
          funext k
          cases k with
          | ws => exact h1ws
          | tmp => simpa [jSt] using h1tmp
          | inp | z | w | out | fin => exact h1k _ (by decide) (by decide)
        rw [hS1] at hread
        obtain ⟨v2, S2, hrev, h2tmp, h2w, h2k⟩ := moveB_jSt (a := JStk.tmp) (b := JStk.w)
          (self := JLab.revW) (next := .zip) rfl (by decide) w.reverse false
          (jSt d w.reverse ws' z [] out []) rfl
        have hS2 : S2 = jSt d [] ws' z w out [] := by
          funext k
          cases k with
          | tmp => exact h2tmp
          | w => simpa [jSt] using h2w
          | inp | ws | z | out | fin => exact h2k _ (by decide) (by decide)
        rw [hS2] at hrev
        obtain ⟨v3, w', hw', hzip⟩ := zip_run d ws' z w [] out v2
        simp only [List.append_nil] at hzip
        let out1 := ((padZip w z).flatMap (fun b => [true, true, true, b])).reverse ++ out
        obtain ⟨v4, hclr⟩ := clearW_run d z.reverse ws' [] out1 w' v3
        obtain ⟨v5, S5, hrz, h5tmp, h5z, h5k⟩ := moveB_jSt (a := JStk.tmp) (b := JStk.z)
          (self := JLab.restZ) (next := .mid) rfl (by decide) z.reverse v4
          (jSt d z.reverse ws' [] [] out1 []) rfl
        have hS5 : S5 = jSt d [] ws' z [] out1 [] := by
          funext k
          cases k with
          | tmp => exact h5tmp
          | z => simpa [jSt] using h5z
          | inp | ws | w | out | fin => exact h5k _ (by decide) (by decide)
        rw [hS5] at hrz
        let out2 := false :: true :: true :: true :: true :: true :: out1
        have hmid : Run jProg 1 ⟨some .mid, v5, jSt d [] ws' z [] out1 []⟩
            ⟨some .emitD, v5, jSt d [] ws' (false :: false :: z) [] out2 []⟩ :=
          Run.single (by simp [jProg, TM2.stepAux, jSt, jSt_up_z, jSt_up_out, out2])
        obtain ⟨v6, hemit⟩ := emitD_run ws' (false :: false :: z) d [] out2 v5
        simp only [List.append_nil] at hemit
        let out3 := (d.flatMap (fun b => [true, b])).reverse ++ out2
        obtain ⟨v7, S7, hrd, h7tmp, h7inp, h7k⟩ := moveB_jSt (a := JStk.tmp) (b := JStk.inp)
          (self := JLab.restD) (next := .close) rfl (by decide) d.reverse v6
          (jSt [] d.reverse ws' (false :: false :: z) [] out3 []) rfl
        have hS7 : S7 = jSt d [] ws' (false :: false :: z) [] out3 [] := by
          funext k
          cases k with
          | tmp => exact h7tmp
          | inp => simpa [jSt] using h7inp
          | ws | z | w | out | fin => exact h7k _ (by decide) (by decide)
        rw [hS7] at hrd
        have hcls : Run jProg 1 ⟨some .close, v7, jSt d [] ws' (false :: false :: z) [] out3 []⟩
            ⟨some .loop, v7, jSt d [] ws' (false :: false :: z) [] (false :: out3) []⟩ :=
          Run.single (by simp [jProg, TM2.stepAux, jSt, jSt_up_out])
        have hitem : false :: out3 =
            (delimit (delimit (padZip w z ++ [true]) ++ d)).reverse ++ out := by
          simp only [out3, out2, out1, delimit_delimit_append, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
            List.cons_append]
        have hstep_run :=
          (((((((((hloop1.trans hread).trans hrev).trans hzip).trans hclr).trans hrz).trans
            hmid).trans hemit).trans hrd).trans hcls)
        obtain ⟨v8, S8, hrec, h8out, h8fin⟩ := ih ws'.length (by omega) ws' rfl
          (false :: false :: z) (false :: out3) v7
        refine ⟨v8, S8, ((hstep_run.le le_rfl).trans hrec).mono ?_, ?_, h8fin⟩
        · simp only [List.length_reverse, List.length_cons]
          have h1 : ws'.length + 1 ≤ ws.length := by omega
          have h2 : w.length ≤ ws.length := by omega
          rw [← hws_m]
          nlinarith
        · rw [mkJobsLoop_of_some hu]
          simpa [hitem, List.reverse_append, List.append_assoc] using h8out

private theorem jProg_run (x : List Bool) :
    ∃ v S', RunLe jProg (40 * (x.length + 1) ^ 2)
      ⟨some .readWs, false, jSt x [] [] [] [] [] []⟩
      ⟨some .done, v, S'⟩ ∧ S' .fin = mkJobsRaw x := by
  have hfin_run : ∀ (S : JStk → List Bool) (v : Bool), S .fin = [] →
      ∃ v' S', Run jProg ((S .out).length + 1) ⟨some .finish, v, S⟩ ⟨some .done, v', S'⟩ ∧
        S' .fin = (S .out).reverse := by
    intro S v hfin
    obtain ⟨v', S', hr, _, h2, _⟩ := moveB_jSt (a := JStk.out) (b := JStk.fin)
      (self := JLab.finish) (next := .done) rfl (by decide) (S .out) v S rfl
    exact ⟨v', S', hr, by simpa [hfin] using h2⟩
  have hpres_inp : ∀ (self : JLab) (good : JLab),
      jProg self = FramedCNF.Block.read .inp .tmp some id self good .finish →
      ∀ (input : List Bool) (v₀ : Bool) (S₀ : JStk → List Bool),
      S₀ .inp = input → undelimit input = none →
      ∃ v₁ S₁, RunLe jProg (input.length + 1) ⟨some self, v₀, S₀⟩ ⟨some .finish, v₁, S₁⟩ ∧
        S₁ .out = S₀ .out ∧ S₁ .fin = S₀ .fin := by
    intro self good hself input
    induction hli : input.length using Nat.strong_induction_on generalizing input with
    | _ k ihk =>
      intro v₀ S₀ hS₀ hnu
      cases input with
      | nil =>
        exact ⟨false, S₀,
          (Run.single (by simp [hself, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf,
            hS₀])).le (by omega), rfl, rfl⟩
      | cons c inp =>
        cases c with
        | false => simp [undelimit] at hnu
        | true =>
          cases inp with
          | nil =>
            refine ⟨false, update S₀ .inp [],
              (Run.single ?_).le (by omega), by simp, by simp⟩
            simp [hself, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS₀]
          | cons c2 inp2 =>
            let S₁ := update (update S₀ .inp inp2) .tmp (c2 :: S₀ .tmp)
            have hr1 : Run jProg 1 ⟨some self, v₀, S₀⟩ ⟨some self, c2, S₁⟩ :=
              Run.single (by simp [hself, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf,
                hS₀, S₁])
            have hnu2 : undelimit inp2 = none := by simpa [undelimit] using hnu
            have hlen_inp : inp2.length + 2 = k := by simpa using hli
            obtain ⟨v₁, S₂, hr2, ho, hf⟩ := ihk inp2.length (by omega)
              inp2 rfl c2 S₁ (by simp [S₁]) hnu2
            refine ⟨v₁, S₂, ((hr1.le le_rfl).trans hr2).mono (by omega), ?_, ?_⟩
            · exact ho.trans (by simp [S₁])
            · exact hf.trans (by simp [S₁])
  cases hu1 : undelimit x with
  | none =>
    obtain ⟨v1, S1, hr1, ho1, hf1⟩ := hpres_inp .readWs .revWs rfl x false
      (jSt x [] [] [] [] [] []) rfl hu1
    obtain ⟨v2, S2, hr2, hfin2⟩ := hfin_run S1 v1 hf1
    refine ⟨v2, S2, (hr1.trans (hr2.le le_rfl)).mono ?_, ?_⟩
    · simp only [ho1, jSt, List.length_nil]; nlinarith
    · simp [hfin2, ho1, jSt, mkJobsRaw, hu1]
  | some p1 =>
    obtain ⟨ws, r1⟩ := p1
    have hx_eq : x = delimit ws ++ r1 := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu1
    have hlen1 : x.length = 2 * ws.length + 1 + r1.length := by
      rw [hx_eq, List.length_append, length_delimit]
    obtain ⟨S1, hr1, h1inp, h1tmp, h1k⟩ := FramedCNF.Block.run_delimit (M := jProg)
      (a := JStk.inp) (b := JStk.tmp) (d := some) (g := id)
      (self := JLab.readWs) (good := .revWs) (bad := .finish)
      rfl (by decide) id (fun _ => rfl) ws r1 false (jSt x [] [] [] [] [] [])
      (by simpa [jSt] using hx_eq)
    have hS1 : S1 = jSt r1 ws.reverse [] [] [] [] [] := by
      funext k; cases k with
      | inp => exact h1inp
      | tmp => simpa [jSt] using h1tmp
      | ws | z | w | out | fin => exact h1k _ (by decide) (by decide)
    rw [hS1] at hr1
    obtain ⟨v2, S2, hr2, h2tmp, h2ws, h2k⟩ := moveB_jSt (a := JStk.tmp) (b := JStk.ws)
      (self := JLab.revWs) (next := .readZ) rfl (by decide) ws.reverse false
      (jSt r1 ws.reverse [] [] [] [] []) rfl
    have hS2 : S2 = jSt r1 [] ws [] [] [] [] := by
      funext k; cases k with
      | tmp => exact h2tmp
      | ws => simpa [jSt] using h2ws
      | inp | z | w | out | fin => exact h2k _ (by decide) (by decide)
    rw [hS2] at hr2
    cases hu2 : undelimit r1 with
    | none =>
      obtain ⟨v3, S3, hr3, ho3, hf3⟩ := hpres_inp .readZ .revZ rfl r1 v2
        (jSt r1 [] ws [] [] [] []) rfl hu2
      obtain ⟨v4, S4, hr4, hfin4⟩ := hfin_run S3 v3 hf3
      refine ⟨v4, S4, (((hr1.trans hr2).le le_rfl).trans (hr3.trans (hr4.le le_rfl))).mono ?_, ?_⟩
      · simp only [ho3, jSt, List.length_nil, List.length_reverse]; nlinarith
      · simp [hfin4, ho3, jSt, mkJobsRaw, hu1, hu2]
    | some p2 =>
      obtain ⟨z, d⟩ := p2
      have hr1_eq : r1 = delimit z ++ d := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu2
      have hlen2 : r1.length = 2 * z.length + 1 + d.length := by
        rw [hr1_eq, List.length_append, length_delimit]
      obtain ⟨S3, hr3, h3inp, h3tmp, h3k⟩ := FramedCNF.Block.run_delimit (M := jProg)
        (a := JStk.inp) (b := JStk.tmp) (d := some) (g := id)
        (self := JLab.readZ) (good := .revZ) (bad := .finish)
        rfl (by decide) id (fun _ => rfl) z d v2 (jSt r1 [] ws [] [] [] [])
        (by simpa [jSt] using hr1_eq)
      have hS3 : S3 = jSt d z.reverse ws [] [] [] [] := by
        funext k; cases k with
        | inp => exact h3inp
        | tmp => simpa [jSt] using h3tmp
        | ws | z | w | out | fin => exact h3k _ (by decide) (by decide)
      rw [hS3] at hr3
      obtain ⟨v4, S4, hr4, h4tmp, h4z, h4k⟩ := moveB_jSt (a := JStk.tmp) (b := JStk.z)
        (self := JLab.revZ) (next := .loop) rfl (by decide) z.reverse false
        (jSt d z.reverse ws [] [] [] []) rfl
      have hS4 : S4 = jSt d [] ws z [] [] [] := by
        funext k; cases k with
        | tmp => exact h4tmp
        | z => simpa [jSt] using h4z
        | inp | ws | w | out | fin => exact h4k _ (by decide) (by decide)
      rw [hS4] at hr4
      obtain ⟨v5, S5, hr5, h5out, h5fin⟩ := loop_run d ws z [] v4
      obtain ⟨v6, S6, hr6, hfin6⟩ := hfin_run S5 v5 h5fin
      have hout_len := mkJobsLoop_length_le d ws z
      refine ⟨v6, S6,
        (((((hr1.trans hr2).trans hr3).trans hr4).le le_rfl).trans
          (hr5.trans (hr6.le le_rfl))).mono ?_, ?_⟩
      · simp only [h5out, List.append_nil, List.length_reverse]
        nlinarith
      · simp [hfin6, h5out, mkJobsRaw, hu1, hu2]

private def jComp : Host.Comp where
  K := JStk
  Γ := fun _ => Bool
  L := JLab
  prog := jProg
  ks := [JStk.inp, .tmp, .ws, .z, .w, .out, .fin]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem isPolyTime_mkJobsRaw : IsPolyTime mkJobsRaw := by
  refine Host.isPolyTime_reduction (c := jComp) (cX := JStk.inp) (cO := JStk.fin)
    (gX := id) (start := JLab.readWs) (done := JLab.done) (Equiv.refl Bool) mkJobsRaw
    (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) rfl ?_
  intro x
  obtain ⟨v, S', h, hS⟩ := jProg_run x
  refine ⟨v, S', ?_, hS.trans (List.map_id _).symm⟩
  have hi : update (fun _ : JStk => ([] : List Bool)) .inp (x.map id) =
      jSt x [] [] [] [] [] [] := by
    funext k; cases k <;> simp [jSt]
  change RunLe jProg ((Polynomial.C 40 * (Polynomial.X + 1) ^ 2).eval x.length)
    ⟨some .readWs, false, update (fun _ : JStk => ([] : List Bool)) .inp (x.map id)⟩
    ⟨some .done, v, S'⟩
  rw [hi]
  exact h.mono (by simp)

/-! ### Streaming passes and assembly of the polynomial-time reduction -/

private def sumBits (u : List Bool) : List Bool :=
  field true false (Partition.reduceToSubsetSum u)

private theorem isPolyTime_sumBits : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)

private theorem sumBits_bitEncode (ns : List ℕ) :
    sumBits (bitEncode ns) = encodeNat ns.sum := by
  simp [sumBits, Partition.reduceToSubsetSum, bitDecode_bitEncode, encodeSS, field_delimit]

private def zeroOut : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()

private theorem isPolyTime_zeroOut : IsPolyTime zeroOut := polyScan _ _ _

private theorem zeroOut_eq (l : List Bool) : zeroOut l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons _ l ih => simpa [zeroOut, scan, List.replicate_succ] using ih

private def alternStep : Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (seen, true), _ => ((seen, false), [])
  | (seen, false), true => ((seen, true), [])
  | (false, false), false => ((true, false), [true])
  | (true, false), false => ((true, false), [false, true])

private def alternScan : List Bool → List Bool :=
  scan alternStep (fun _ => []) (false, false)

private theorem isPolyTime_alternScan : IsPolyTime alternScan := polyScan _ _ _

private theorem alternScan_frame (seen : Bool) (p r : List Bool) :
    scan alternStep (fun _ => []) (seen, false) (delimit p ++ r) =
      (if seen then [false, true] else [true]) ++
      scan alternStep (fun _ => []) (true, false) r := by
  induction p with
  | nil =>
    cases seen <;> simp [delimit, scan, alternStep]
  | cons b p ih =>
    simpa [delimit, scan, alternStep] using ih

private theorem alternScan_frames_tail (ps : List (List Bool)) :
    scan alternStep (fun _ => []) (true, false) (ps.map delimit).flatten =
      (List.replicate ps.length [false, true]).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ]
    rw [alternScan_frame true p, ih]
    rfl

private theorem altern_succ_eq (n : ℕ) :
    altern (n + 1) = true :: (List.replicate n [false, true]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [altern, ih, List.replicate_succ, List.flatten_cons]
    rfl

private theorem alternScan_frames {ps : List (List Bool)} (hps : ps ≠ []) :
    alternScan (ps.map delimit).flatten = altern ps.length := by
  cases ps with
  | nil => exact absurd rfl hps
  | cons p ps =>
    simp only [alternScan, List.map_cons, List.flatten_cons, List.length_cons]
    rw [alternScan_frame false p, alternScan_frames_tail, altern_succ_eq]
    rfl

private def dblStep : Bool → Bool → Bool × List Bool
  | false, b => (true, [false, b])
  | true, b => (true, [b])

private def dblFrames : List Bool → List Bool :=
  frameMap dblStep (fun _ => []) false

private theorem isPolyTime_dblFrames : IsPolyTime dblFrames :=
  polyFrameMap dblStep (fun _ => []) false

private theorem scan_dblStep (p : List Bool) :
    scan dblStep (fun _ => []) false p = match p with | [] => [] | b :: bs => false :: b :: bs := by
  cases p with
  | nil => rfl
  | cons b bs =>
    simp only [scan, dblStep, List.cons_append, List.nil_append, List.cons.injEq, true_and]
    induction bs with
    | nil => rfl
    | cons c cs ih => simpa [scan, dblStep] using ih

private theorem dblFrames_bitEncode (ns : List ℕ) :
    dblFrames (bitEncode ns) = bitEncode (ns.map (· * 2)) := by
  change dblFrames ((ns.map encodeNat).map delimit).flatten =
    (((ns.map (· * 2)).map encodeNat).map delimit).flatten
  rw [dblFrames, frameMap_frames]
  simp only [List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun n _ => ?_
  rw [scan_dblStep]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · cases he : encodeNat n with
    | nil => exact absurd (Emit3.encodeNat_eq_nil.mp he) hn.ne'
    | cons b bs =>
      rw [mul_comm n 2, Emit3.encodeNat_bit0 n hn, he]

private def emptyFrames : List Bool → List Bool := marks [false]

private theorem isPolyTime_emptyFrames : IsPolyTime emptyFrames :=
  polyBlocks _ _ _

private theorem emptyFrames_bitEncode (ns : List ℕ) :
    emptyFrames (bitEncode ns) = bitEncode (List.replicate ns.length 0) := by
  change marks [false] ((ns.map encodeNat).map delimit).flatten =
    (((List.replicate ns.length 0).map encodeNat).map delimit).flatten
  rw [marks_frames, List.length_map, List.map_replicate, List.map_replicate]
  rfl

private def xsBits (x : List Bool) : List Bool := field false true (Partition.reduceToSubsetSum x)

private theorem isPolyTime_xsBits : IsPolyTime xsBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField false true)

private def s3Bits (x : List Bool) : List Bool :=
  let ds := delimit (sumBits x)
  sumBits (ds ++ ds ++ ds)

private def s5Bits (x : List Bool) : List Bool :=
  let ds := delimit (sumBits x)
  sumBits (ds ++ ds ++ ds ++ ds ++ ds)

private theorem isPolyTime_s3Bits : IsPolyTime s3Bits :=
  have hd : IsPolyTime fun x => delimit (sumBits x) := isPolyTime_sumBits.comp polyDelimit
  (polyAppend (polyAppend hd hd) hd).comp isPolyTime_sumBits

private theorem isPolyTime_s5Bits : IsPolyTime s5Bits :=
  have hd : IsPolyTime fun x => delimit (sumBits x) := isPolyTime_sumBits.comp polyDelimit
  (polyAppend (polyAppend (polyAppend (polyAppend hd hd) hd) hd) hd).comp isPolyTime_sumBits

private def pad0Bits (x : List Bool) : List Bool := zeroOut (s5Bits x)

private theorem isPolyTime_pad0Bits : IsPolyTime pad0Bits :=
  isPolyTime_s5Bits.comp isPolyTime_zeroOut

private def msumBits (x : List Bool) : List Bool := pad0Bits x ++ alternScan (xsBits x)

private theorem isPolyTime_msumBits : IsPolyTime msumBits :=
  polyAppend isPolyTime_pad0Bits (isPolyTime_xsBits.comp isPolyTime_alternScan)

private theorem polyOverlay {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => List.zipWith xor (f x ++ zeroOut (g x)) (g x)) :=
  (polyPair (polyAppend hf (hg.comp isPolyTime_zeroOut)) hg).comp isPolyTime_zipWith_xor

private def d1Bits (x : List Bool) : List Bool :=
  List.zipWith xor (s3Bits x ++ zeroOut (msumBits x)) (msumBits x)

private def d2Bits (x : List Bool) : List Bool :=
  List.zipWith xor (s5Bits x ++ zeroOut (false :: msumBits x)) (false :: msumBits x)

private theorem isPolyTime_d1Bits : IsPolyTime d1Bits :=
  polyOverlay isPolyTime_s3Bits isPolyTime_msumBits

private theorem isPolyTime_d2Bits : IsPolyTime d2Bits :=
  polyOverlay isPolyTime_s5Bits
    (polyAppend (KeyTheorems.PHCollapse.polyConst [false]) isPolyTime_msumBits)

private def callMk (ws d : List Bool → List Bool) (x : List Bool) : List Bool :=
  mkJobsRaw (delimit (ws x) ++ delimit (pad0Bits x) ++ d x)

private theorem isPolyTime_callMk {ws d : List Bool → List Bool}
    (hws : IsPolyTime ws) (hd : IsPolyTime d) : IsPolyTime (callMk ws d) :=
  (polyAppend (polyAppend (hws.comp polyDelimit) (isPolyTime_pad0Bits.comp polyDelimit)) hd).comp
    isPolyTime_mkJobsRaw

private def jobsBits (x : List Bool) : List Bool :=
  callMk xsBits d1Bits x ++
  callMk (dblFrames ∘ xsBits) d2Bits x ++
  callMk (emptyFrames ∘ xsBits) d2Bits x ++
  callMk (emptyFrames ∘ xsBits) d2Bits x

private theorem isPolyTime_jobsBits : IsPolyTime jobsBits :=
  polyAppend
    (polyAppend
      (polyAppend (isPolyTime_callMk isPolyTime_xsBits isPolyTime_d1Bits)
        (isPolyTime_callMk (isPolyTime_xsBits.comp isPolyTime_dblFrames) isPolyTime_d2Bits))
      (isPolyTime_callMk (isPolyTime_xsBits.comp isPolyTime_emptyFrames) isPolyTime_d2Bits))
    (isPolyTime_callMk (isPolyTime_xsBits.comp isPolyTime_emptyFrames) isPolyTime_d2Bits)

private def mainMap (x : List Bool) : List Bool :=
  delimit (encodeNat 2) ++ delimit (jobsBits x)

private theorem isPolyTime_mainMap : IsPolyTime mainMap :=
  polyAppend (KeyTheorems.PHCollapse.polyConst (delimit (encodeNat 2)))
    (isPolyTime_jobsBits.comp polyDelimit)

private def reduceFromPartition (x : List Bool) : List Bool :=
  if x.isEmpty then bitEncode yesInst
  else if (undelimitBlocks x).isSome then mainMap x else []

private theorem isPolyTime_reduceFromPartition : IsPolyTime reduceFromPartition :=
  polyIte polyIsEmpty (KeyTheorems.PHCollapse.polyConst (bitEncode yesInst))
    (polyIte polyUndelimitBlocksIsSome isPolyTime_mainMap (KeyTheorems.PHCollapse.polyConst []))

private theorem mainMap_eq {x : List Bool} {as : List ℕ}
    (hx : bitDecode (α := List ℕ) x = some as) (has : as ≠ []) :
    mainMap x = bitEncode (redInst as) := by
  let L := (5 * as.sum).size
  have hpos : 0 < as.length := List.length_pos_of_ne_nil has
  have hs : sumBits x = encodeNat as.sum := by
    simp [sumBits, Partition.reduceToSubsetSum, hx, encodeSS, field_delimit]
  have hxs : xsBits x = bitEncode (as.map (· * 2)) := by
    simp only [xsBits, Partition.reduceToSubsetSum, hx, encodeSS, field_delimit, ↓reduceIte]
    change ((as.map (· * 2)).map (fun a => delimit (encodeNat a))).flatten =
      (((as.map (· * 2)).map encodeNat).map delimit).flatten
    simp [List.map_map, Function.comp_def]
  have hs3 : s3Bits x = encodeNat (3 * as.sum) := by
    dsimp only [s3Bits]
    rw [hs]
    have henc : delimit (encodeNat as.sum) ++ delimit (encodeNat as.sum) ++
        delimit (encodeNat as.sum) = bitEncode ([as.sum, as.sum, as.sum] : List ℕ) := by
      change _ = (([as.sum, as.sum, as.sum].map encodeNat).map delimit).flatten
      simp [List.append_assoc]
    rw [henc, sumBits_bitEncode]
    congr 1
    simp; omega
  have hs5 : s5Bits x = encodeNat (5 * as.sum) := by
    dsimp only [s5Bits]
    rw [hs]
    have henc : delimit (encodeNat as.sum) ++ delimit (encodeNat as.sum) ++
        delimit (encodeNat as.sum) ++ delimit (encodeNat as.sum) ++
        delimit (encodeNat as.sum) =
        bitEncode ([as.sum, as.sum, as.sum, as.sum, as.sum] : List ℕ) := by
      change _ = (([as.sum, as.sum, as.sum, as.sum, as.sum].map encodeNat).map delimit).flatten
      simp [List.append_assoc]
    rw [henc, sumBits_bitEncode]
    congr 1
    simp; omega
  have hpad : pad0Bits x = List.replicate L false := by
    rw [pad0Bits, hs5, zeroOut_eq, BinaryNatEncoding.length_encodeNat]
  have halt : alternScan (xsBits x) = altern as.length := by
    rw [hxs]
    change alternScan (((as.map (· * 2)).map encodeNat).map delimit).flatten = _
    have hne : ((as.map (· * 2)).map encodeNat) ≠ [] := by simp [has]
    rw [alternScan_frames hne]
    simp
  have hmsum : msumBits x = List.replicate L false ++ altern as.length := by
    rw [msumBits, hpad, halt]
  have hlen3 : (encodeNat (3 * as.sum)).length ≤ L := by
    rw [BinaryNatEncoding.length_encodeNat]
    exact Nat.size_le.mpr (lt_of_le_of_lt (by omega : 3 * as.sum ≤ 5 * as.sum)
      (Nat.size_le.mp (le_refl L)))
  have hlen5 : (encodeNat (5 * as.sum)).length ≤ L + 1 := by
    rw [BinaryNatEncoding.length_encodeNat]
    omega
  have hd1 : d1Bits x = encodeNat (dEarly as) := by
    rw [d1Bits, hs3, hmsum, zeroOut_eq,
      zipWith_xor_overlay _ (List.replicate L false) (altern as.length)
        (by simpa using hlen3) (fun _ hb => List.eq_of_mem_replicate hb)]
    simpa [dEarly, List.length_replicate] using
      (encodeNat_mSum_add L as.length (3 * as.sum) hpos hlen3).symm
  have hd2 : d2Bits x = encodeNat (dLate as) := by
    rw [d2Bits, hs5, hmsum, zeroOut_eq]
    have hrep : false :: (List.replicate L false ++ altern as.length) =
        List.replicate (L + 1) false ++ altern as.length := by
      rw [List.replicate_succ, List.cons_append]
    rw [hrep, zipWith_xor_overlay _ (List.replicate (L + 1) false) (altern as.length)
      (by simpa using hlen5) (fun _ hb => List.eq_of_mem_replicate hb)]
    simpa [dLate, List.length_replicate] using
      (encodeNat_two_mSum_add L as.length (5 * as.sum) hpos hlen5).symm
  have hle_el (a : ℕ) (ha : a ∈ as) : a ≤ as.sum := List.le_sum_of_mem ha
  have hbound2 : ∀ j (hj : j < (as.map (· * 2)).length),
      (encodeNat (as.map (· * 2))[j]).length ≤ L + 2 * (0 + j) := by
    intro j hj
    rw [BinaryNatEncoding.length_encodeNat, List.getElem_map]
    have ha : as[j]'(by simpa using hj) ≤ as.sum := hle_el _ (List.getElem_mem _)
    have hlt : as[j]'(by simpa using hj) * 2 < 2 ^ L :=
      lt_of_le_of_lt (by omega) (Nat.size_le.mp (le_refl L))
    exact (Nat.size_le.mpr hlt).trans (by omega)
  have hbound4 : ∀ j (hj : j < (as.map (· * 4)).length),
      (encodeNat (as.map (· * 4))[j]).length ≤ L + 2 * (0 + j) := by
    intro j hj
    rw [BinaryNatEncoding.length_encodeNat, List.getElem_map]
    have ha : as[j]'(by simpa using hj) ≤ as.sum := hle_el _ (List.getElem_mem _)
    have hlt : as[j]'(by simpa using hj) * 4 < 2 ^ L :=
      lt_of_le_of_lt (by omega) (Nat.size_le.mp (le_refl L))
    exact (Nat.size_le.mpr hlt).trans (by omega)
  have hbound0 : ∀ j (hj : j < (List.replicate as.length 0).length),
      (encodeNat (List.replicate as.length 0)[j]).length ≤ L + 2 * (0 + j) := by
    intro j hj
    simp [BinaryNatEncoding.length_encodeNat]
  have hE : callMk xsBits d1Bits x = bitEncode (jobsE as) := by
    rw [callMk, mkJobsRaw_eq, hxs, hpad, hd1]
    simpa [jobsE, jobsOf] using mkJobsLoop_frames L (dEarly as) (as.map (· * 2)) 0 hbound2
  have hH : callMk (dblFrames ∘ xsBits) d2Bits x = bitEncode (jobsH as) := by
    rw [callMk, mkJobsRaw_eq, Function.comp_apply, hxs, dblFrames_bitEncode, hpad, hd2]
    have hmap : (as.map (· * 2)).map (· * 2) = as.map (· * 4) := by
      rw [List.map_map]; refine List.map_congr_left fun a _ => by simp; omega
    rw [hmap]
    simpa [jobsH, jobsOf] using mkJobsLoop_frames L (dLate as) (as.map (· * 4)) 0 hbound4
  have hU : callMk (emptyFrames ∘ xsBits) d2Bits x = bitEncode (jobsU as) := by
    rw [callMk, mkJobsRaw_eq, Function.comp_apply, hxs, emptyFrames_bitEncode, hpad, hd2,
      List.length_map]
    simpa [jobsU, jobsOf] using
      mkJobsLoop_frames L (dLate as) (List.replicate as.length 0) 0 hbound0
  have hcat (a b : List (ℕ × ℕ)) : bitEncode a ++ bitEncode b = bitEncode (a ++ b) := by
    change ((a.map bitEncode).map delimit).flatten ++ ((b.map bitEncode).map delimit).flatten =
      (((a ++ b).map bitEncode).map delimit).flatten
    simp [List.map_append, List.flatten_append]
  have hjobs : jobsBits x = bitEncode (redJobs as) := by
    rw [jobsBits, hE, hH, hU, hcat, hcat, hcat, redJobs]
  rw [mainMap, hjobs, redInst]
  change delimit (encodeNat 2) ++ delimit (bitEncode (redJobs as)) =
    delimit (bitEncode (2 : ℕ)) ++ (delimit (bitEncode (redJobs as)) ++ bitEncode (0 : ℕ))
  simp [BinaryNatEncoding.bitEncode_nat, TM2Recursive.encodeNat_zero]

private theorem reduceFromPartition_correct (x : List Bool) :
    partitionDec x = boundedParallelBatchingMaxLatenessDec (reduceFromPartition x) := by
  classical
  unfold reduceFromPartition
  cases x with
  | nil =>
    have hP : partitionDec [] = true := by
      have h0 : bitDecode (α := List ℕ) [] = some [] := by simp [decode_list_nat, undelimitBlocks,
        undelimitBlocksAux]
      simp [partitionDec, h0, PartitionFeasible]
    have hB : boundedParallelBatchingMaxLatenessDec (bitEncode yesInst) = true := by
      simp [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode,
        yesInst_wellFormed_and_feasible]
    simp [hP, hB]
  | cons b xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases hu : undelimitBlocks (b :: xs) with
    | none =>
      have hP : bitDecode (α := List ℕ) (b :: xs) = none := by rw [decode_list_nat, hu]; rfl
      have hnil : boundedParallelBatchingMaxLatenessDec [] = false := by
        have h : bitDecode (α := BoundedParallelBatchingReleaseCompletionInstance) [] = none := rfl
        simp [boundedParallelBatchingMaxLatenessDec, h]
      simp [partitionDec, hP, hnil]
    | some bs =>
      have hdec : bitDecode (α := List ℕ) (b :: xs) = some (bs.map decodeNat) := by
        rw [decode_list_nat, hu]; rfl
      have hbs : bs ≠ [] := by
        intro hnil
        have haux : undelimitBlocksAux (b :: xs).length (b :: xs) = some bs := hu
        have := blocks_decode_sound haux
        rw [hnil] at this
        simp at this
      have has : bs.map decodeNat ≠ [] := by simp [hbs]
      simp only [Option.isSome_some, ↓reduceIte, mainMap_eq hdec has]
      simp only [partitionDec, hdec, boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode,
        redInst_wellFormed has, true_and, redInst_feasible_iff]

private theorem partitionDec_polyManyOneRed_boundedParallelBatchingMaxLateness :
    Cslib.Complexity.PolyManyOneRed partitionDec boundedParallelBatchingMaxLatenessDec :=
  ⟨reduceFromPartition, isPolyTime_reduceFromPartition, reduceFromPartition_correct⟩

/-- **SAT reduces to BOUNDED PARALLEL-BATCHING MAXIMUM LATENESS (`1|p-batch;b<n|L_max`).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker et al. (1998); Brucker and Knust, class bat_p. -/
public theorem satDec_polyManyOneRed_boundedParallelBatchingMaxLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedParallelBatchingMaxLatenessDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 Cslib.CookLevin.satDec
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1)
    partitionDec_polyManyOneRed_boundedParallelBatchingMaxLateness

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness
