/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespanDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES

This module proves `satDec_polyManyOneRed_boundedParallelBatchingReleaseMakespan`: SAT reduces to
BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES (`1|p-batch;r_i;b<n|C_max`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc release batchLength
    IsBatchSequence completion)

-- The reduction starts from the maximum-lateness problem `1|p-batch;b<n|L_max`, whose instances
-- have the same shape: the jobs are read as pairs `(p_j, d_j)` of a processing time and a due
-- date, and the last entry is the lateness bound `L`. With `D` the largest due date, reversing
-- time turns due dates into release dates: job `j` gets the release date `D - d_j` and the
-- makespan bound is `D + L`. A schedule on one side gives one on the other by running the
-- batches in the opposite order: with `N` the largest batch index used, batch `N - k` takes the
-- place of batch `k` and ends at `D + L` minus the start of batch `k`.

/-! ### Running the batches backwards -/

section Reverse

variable {n : ℕ} (p : Fin n → ℕ) (B : Fin n → ℕ) (S : ℕ → ℕ)

-- A schedule completing every job by `H` read backwards from `H`: the reversed schedule keeps
-- the batch sizes, starts the batch of `j` at `H` minus the completion time of `j`, and completes
-- `j` at `H` minus its former start.
private theorem exists_reverse {b H : ℕ} (hseq : IsBatchSequence p B S)
    (hcap : ∀ k, (Finset.univ.filter fun j => B j = k).card ≤ b)
    (hH : ∀ j, completion p B S j ≤ H) :
    ∃ (B' : Fin n → ℕ) (S' : ℕ → ℕ), IsBatchSequence p B' S' ∧
      (∀ k, (Finset.univ.filter fun j => B' j = k).card ≤ b) ∧
      ∀ j, S' (B' j) = H - completion p B S j ∧ completion p B' S' j = H - S (B j) := by
  obtain ⟨N, hle⟩ : ∃ N, ∀ j, B j ≤ N :=
    ⟨Finset.univ.sup B, fun j => Finset.le_sup (Finset.mem_univ j)⟩
  have hlen (j : Fin n) :
      batchLength p (fun j => N - B j) (N - B j) = batchLength p B (B j) := by
    simp only [batchLength]
    congr 1
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hle j
    have := hle j'
    omega
  have hcomp (j : Fin n) : completion p B S j = S (B j) + batchLength p B (B j) := rfl
  refine ⟨fun j => N - B j, fun k => H - (S (N - k) + batchLength p B (N - k)), ?_, ?_, ?_⟩
  · intro j j' hjj'
    dsimp only at hjj' ⊢
    rw [hlen j, Nat.sub_sub_self (hle j), Nat.sub_sub_self (hle j')]
    have h1 := hseq j' j (by have := hle j; have := hle j'; omega)
    have h2 := hH j
    rw [hcomp] at h2
    omega
  · intro k
    refine le_trans (Finset.card_le_card fun j hj => ?_) (hcap (N - k))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := hle j
    omega
  · intro j
    have h2 := hH j
    rw [hcomp] at h2
    refine ⟨?_, ?_⟩
    · change H - (S (N - (N - B j)) + batchLength p B (N - (N - B j))) = H - completion p B S j
      rw [Nat.sub_sub_self (hle j), hcomp]
    · change H - (S (N - (N - B j)) + batchLength p B (N - (N - B j))) +
          batchLength p (fun j => N - B j) (N - B j) = H - S (B j)
      rw [hlen j, Nat.sub_sub_self (hle j)]
      omega

end Reverse

/-! ### Renumbering the jobs -/

section Renumber

variable {m n : ℕ} (e : Fin m ≃ Fin n) (p : Fin n → ℕ) (B : Fin n → ℕ) (S : ℕ → ℕ)

private theorem filter_renumber (k : ℕ) :
    (Finset.univ.filter fun j => B (e j) = k) =
      (Finset.univ.filter fun j => B j = k).map e.symm.toEmbedding := by
  ext j
  simp

private theorem batchLength_renumber (k : ℕ) :
    batchLength (fun j => p (e j)) (fun j => B (e j)) k = batchLength p B k := by
  simp only [batchLength]
  rw [filter_renumber e B k, Finset.sup_map]
  congr 1
  funext j
  simp

private theorem card_renumber (k : ℕ) :
    (Finset.univ.filter fun j => B (e j) = k).card =
      (Finset.univ.filter fun j => B j = k).card := by
  rw [filter_renumber e B k, Finset.card_map]

private theorem completion_renumber (j : Fin m) :
    completion (fun j => p (e j)) (fun j => B (e j)) S j = completion p B S (e j) := by
  simp only [completion, batchLength_renumber e p B]

private theorem isBatchSequence_renumber (h : IsBatchSequence p B S) :
    IsBatchSequence (fun j => p (e j)) (fun j => B (e j)) S := by
  intro j j' hjj'
  simp only [batchLength_renumber e p B]
  exact h (e j) (e j') hjj'

end Renumber

/-! ### The instance map -/

-- The largest due date of the jobs, `0` without jobs.
private def maxDue (jobs : List (ℕ × ℕ)) : ℕ :=
  jobs.foldl (fun c q => max c q.2) 0

-- Release date `D - d_j` for every job and makespan bound `D + L`, with `D` the largest due date.
private def toRelease (i : BoundedParallelBatchingReleaseCompletionInstance) :
    BoundedParallelBatchingReleaseCompletionInstance :=
  (i.1, i.2.1.map (fun q => (q.1, maxDue i.2.1 - q.2)), maxDue i.2.1 + i.2.2)

private theorem le_foldl_max (l : List (ℕ × ℕ)) (c : ℕ) :
    c ≤ l.foldl (fun c q => max c q.2) c ∧ ∀ q ∈ l, q.2 ≤ l.foldl (fun c q => max c q.2) c := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (max c a.2)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

private theorem dueDate_le_maxDue (i : BoundedParallelBatchingReleaseCompletionInstance)
    (j : Fin (numJobs i)) : BoundedParallelBatchingMaxLateness.dueDate i j ≤ maxDue i.2.1 :=
  (le_foldl_max i.2.1 0).2 _ (List.mem_iff_get.mpr ⟨j, rfl⟩)

private theorem numJobs_toRelease (i : BoundedParallelBatchingReleaseCompletionInstance) :
    numJobs (toRelease i) = numJobs i := by
  simp [toRelease, numJobs]

private theorem proc_toRelease (i : BoundedParallelBatchingReleaseCompletionInstance)
    (j : Fin (numJobs (toRelease i))) :
    proc (toRelease i) j = proc i (finCongr (numJobs_toRelease i) j) := by
  unfold toRelease at j ⊢
  simp only [proc, List.get_eq_getElem, List.getElem_map]
  rfl

private theorem release_toRelease (i : BoundedParallelBatchingReleaseCompletionInstance)
    (j : Fin (numJobs (toRelease i))) :
    release (toRelease i) j = maxDue i.2.1 -
      BoundedParallelBatchingMaxLateness.dueDate i (finCongr (numJobs_toRelease i) j) := by
  unfold toRelease at j ⊢
  simp only [release, BoundedParallelBatchingMaxLateness.dueDate, List.get_eq_getElem,
    List.getElem_map]
  rfl

private theorem wellFormed_toRelease (i : BoundedParallelBatchingReleaseCompletionInstance) :
    BoundedParallelBatchingReleaseCompletion.WellFormed (toRelease i) ↔
      BoundedParallelBatchingMaxLateness.WellFormed i ∧ 0 < maxDue i.2.1 + i.2.2 := by
  simp only [BoundedParallelBatchingReleaseCompletion.WellFormed,
    BoundedParallelBatchingMaxLateness.WellFormed, toRelease, numJobs, List.length_map,
    List.forall_mem_map, and_assoc]

/-! ### Correctness -/

private theorem toRelease_correct (i : BoundedParallelBatchingReleaseCompletionInstance) :
    (BoundedParallelBatchingMaxLateness.WellFormed i ∧
        BoundedParallelBatchingMaxLateness.BoundedParallelBatchingMaxLatenessFeasible i) ↔
      (BoundedParallelBatchingReleaseCompletion.WellFormed (toRelease i) ∧
        BoundedParallelBatchingReleaseMakespanFeasible (toRelease i)) := by
  set e := finCongr (numJobs_toRelease i) with he
  have hp : proc (toRelease i) = fun j => proc i (e j) := funext (proc_toRelease i)
  have hp' : proc i = fun j => proc (toRelease i) (e.symm j) := by
    funext j
    rw [proc_toRelease i, ← he, Equiv.apply_symm_apply]
  have hdue := dueDate_le_maxDue i
  rw [wellFormed_toRelease]
  constructor
  · rintro ⟨hw, B, S, hseq, hcap, hlate⟩
    have hH (j : Fin (numJobs i)) : completion (proc i) B S j ≤ maxDue i.2.1 + i.2.2 := by
      have := hlate j
      have := hdue j
      omega
    obtain ⟨B', S', hseq', hcap', hrev⟩ := exists_reverse (proc i) B S hseq hcap hH
    have hpos : 0 < maxDue i.2.1 + i.2.2 := by
      have hn : 0 < numJobs i := by have := hw.2.1; omega
      have hj := hH ⟨0, hn⟩
      have hp0 : 0 < proc i ⟨0, hn⟩ := hw.2.2 _ (List.mem_iff_get.mpr ⟨_, rfl⟩)
      have : proc i ⟨0, hn⟩ ≤ batchLength (proc i) B (B ⟨0, hn⟩) := Finset.le_sup (by simp)
      simp only [completion] at hj
      omega
    refine ⟨⟨hw, hpos⟩, fun j => B' (e j), S', ?_, fun k => ?_, fun j => ?_, fun j => ?_⟩
    · rw [hp]
      exact isBatchSequence_renumber e (proc i) B' S' hseq'
    · rw [card_renumber e B' k]
      exact hcap' k
    · rw [release_toRelease, ← he, (hrev (e j)).1]
      have := hlate (e j)
      have := hdue (e j)
      omega
    · change completion (proc (toRelease i)) (fun j => B' (e j)) S' j ≤ maxDue i.2.1 + i.2.2
      rw [hp, completion_renumber e (proc i) B' S' j, (hrev (e j)).2]
      omega
  · rintro ⟨⟨hw, -⟩, B, S, hseq, hcap, hrel, hmk⟩
    obtain ⟨B', S', hseq', hcap', hrev⟩ := exists_reverse (proc (toRelease i)) B S hseq hcap hmk
    refine ⟨hw, fun j => B' (e.symm j), S', ?_, fun k => ?_, fun j => ?_⟩
    · rw [hp']
      exact isBatchSequence_renumber e.symm (proc (toRelease i)) B' S' hseq'
    · rw [card_renumber e.symm B' k]
      exact hcap' k
    · rw [hp', completion_renumber e.symm (proc (toRelease i)) B' S' j, (hrev (e.symm j)).2]
      have := hrel (e.symm j)
      rw [release_toRelease, ← he, Equiv.apply_symm_apply] at this
      have := hdue j
      have hK : (toRelease i).2.2 = maxDue i.2.1 + i.2.2 := rfl
      omega

/-! ### The reduction is polynomial-time -/

private theorem foldl_max_eq (l : List (ℕ × ℕ)) (c : ℕ) :
    l.foldl (fun c q => max c q.2) c = c ∨ ∃ q ∈ l, l.foldl (fun c q => max c q.2) c = q.2 := by
  induction l generalizing c with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases ih (max c a.2) with h | ⟨q, hq, h⟩
    · rw [h]
      rcases max_choice c a.2 with h' | h'
      · exact .inl h'
      · exact .inr ⟨a, by simp, h'⟩
    · exact .inr ⟨q, List.mem_cons_of_mem _ hq, h⟩

private theorem length_encode_le_of_mem {l : List (ℕ × ℕ)} {q : ℕ × ℕ} (hq : q ∈ l) :
    (bitEncode q.2).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [PolyRaw.encode_prod q, List.length_append, length_delimit]
      omega
    · have := ih hq
      omega

private theorem length_encode_foldl_max_le (c : ℕ) (l : List (ℕ × ℕ)) :
    (bitEncode (l.foldl (fun c q => max c q.2) c)).length ≤ (bitEncode (c, l)).length := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  rcases foldl_max_eq l c with h | ⟨q, hq, h⟩
  · rw [h]
    omega
  · rw [h]
    have := length_encode_le_of_mem hq
    omega

private theorem polyRaw_maxDue : PolyRaw maxDue := by
  have hf : PolyRaw fun q : ℕ × (ℕ × ℕ) => max q.1 q.2.2 :=
    (PolyRaw.ite ((PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp PolyRaw.snd)).comp PolyRaw.natLt)
      (PolyRaw.snd.comp PolyRaw.snd) PolyRaw.fst).congr fun q => by
        simp only [decide_eq_true_eq]
        split_ifs with h
        · exact (max_eq_right h.le).symm
        · exact (max_eq_left (Nat.le_of_not_lt h)).symm
  have hfold := PolyRaw.foldl hf Polynomial.X fun c l => by
    rw [Polynomial.eval_X]
    exact length_encode_foldl_max_le c l
  exact ((PolyRaw.pair (PolyRaw.const 0) PolyRaw.id).comp hfold).congr fun l => rfl

private theorem polyRaw_toRelease : PolyRaw toRelease := by
  have hjobs : PolyRaw fun i : BoundedParallelBatchingReleaseCompletionInstance => i.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have hD : PolyRaw fun i : BoundedParallelBatchingReleaseCompletionInstance => maxDue i.2.1 :=
    hjobs.comp polyRaw_maxDue
  have hmap := PolyRaw.listMap
    (h := fun i : BoundedParallelBatchingReleaseCompletionInstance => i.2.1)
    (f := fun i q => (q.1, maxDue i.2.1 - q.2)) hjobs
    (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.natSub (PolyRaw.fst.comp hD) (PolyRaw.snd.comp PolyRaw.snd)))
  exact (PolyRaw.pair PolyRaw.fst
    (PolyRaw.pair hmap (PolyRaw.natAdd hD (PolyRaw.snd.comp PolyRaw.snd)))).congr fun i => rfl

/-! ### The reduction -/

/-- **SAT reduces to BOUNDED PARALLEL-BATCHING MAKESPAN WITH RELEASE DATES
(`1|p-batch;r_i;b<n|C_max`).** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Brucker et al. (1998); Brucker and Knust, class bat_p. -/
public theorem satDec_polyManyOneRed_boundedParallelBatchingReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedParallelBatchingReleaseMakespanDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    BoundedParallelBatchingMaxLateness.satDec_polyManyOneRed_boundedParallelBatchingMaxLateness
    ⟨fun x => bitEncode ((bitDecode (α := BoundedParallelBatchingReleaseCompletionInstance) x).elim
        (0, [], 0) toRelease),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
          (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
          polyCanonical_nat))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat))
        polyRaw_toRelease (0, [], 0)).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := BoundedParallelBatchingReleaseCompletionInstance) x with
  | none =>
    simp [BoundedParallelBatchingMaxLateness.boundedParallelBatchingMaxLatenessDec,
      boundedParallelBatchingReleaseMakespanDec, hx, bitDecode_bitEncode,
      BoundedParallelBatchingReleaseCompletion.WellFormed]
  | some i =>
    simp only [BoundedParallelBatchingMaxLateness.boundedParallelBatchingMaxLatenessDec,
      boundedParallelBatchingReleaseMakespanDec, hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toRelease_correct i)

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseMakespan
