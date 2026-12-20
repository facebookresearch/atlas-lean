/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Order.Interval.Set.Disjoint

/-!
# NO-WAIT FLOW-SHOP SCHEDULING belongs to NP

A certificate gives each job a tag and, for each processor in order, the start and end times
`(s, e)` of the job's task on that processor. The check `check i C` asks that the instance is well
formed (`0 < m`, `0 < D`, and every job has `m` tasks), that there is one row of `m` pairs per job,
that each pair satisfies `s + l = e ≤ D` for the length `l` of its task, that each task of a job
ends when the next task of the job starts, that the tags are pairwise distinct, and that for any
two rows with different tags and any processor, the two tasks start at different times and the
task that starts first ends by the start of the other. Times are only added and compared, never
enumerated, so the certificate stays short when `D` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  no-wait flow-shop schedule that meets the deadline, the start times of its rows; the flow-shop
  order and the disjointness of the tasks of a job follow from the chaining of each row. A
  well-formed instance with such a schedule `σ` passes the certificate whose job `j` has tag `j`
  and the pairs `(σ p j, σ p j + l(t_p[j]))`; on a bit string `x` that decodes to the instance,
  this certificate has at most `16 (|x| + 1)²` bits (`length_certificateOf_le`).
* `verifyWith checkRaw`: the check on bit strings, read on the raw input with the polynomial-time
  loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`,
  `polyVerifyWith`); `checkRaw_eq` relates it to `check`. The sum `s + l = e` is decided by the
  SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on the numbers `s`, `l` and the
  target `e`, and the distinctness of the tags by the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the tags, each normalized by the
  frame scan `Cslib.Complexity.PolynomialEncoding.StreamScan.blocks`.
* `noWaitFlowShopScheduling_mem_NP`: NO-WAIT FLOW-SHOP SCHEDULING belongs to NP.

## Implementation notes

The section of helpers copied from other modules holds the only declarations that copy, closely
adapt or repeat private code of other modules: `list_frames` (the private `blocks_of_decode` of
`FrameLoop.lean`), `verifyWith` and `polyVerifyWith` (the private `verify` and `polyVerify` of
`ConjunctiveBooleanQueryMemNP.lean`, for any raw check), and `normFrames` with
`normFrames_frames` (the private `normList` and `normList_frames` of
`EnvyFreeAllocation/Membership.lean`). Other parts follow private code of other modules without
copying it: `checkRaw_eq` and the `…Raw_eq` lemmas before it follow the
`checkRaw_eq` of `ConjunctiveBooleanQueryMemNP.lean` and the lemmas before it,
`length_certificateOf_le` follows its `length_certificateOf_le_of_decode` (the bound on the size of
the deadline is the argument of its private `size_decodeNat_le`), and the proof of
`noWaitFlowShopScheduling_mem_NP` follows that of `conjunctiveBooleanQuery_mem_NP`; `addSS` and
`addEq` use the SUBSET-SUM verifier as the private `guardSS` and `guard` of `KAnonymityMemNP.lean`
do, and `tags_eq` follows its private `canon_iff`; `polyAddEq` and `polyCheckRaw` follow the
private `polyGuard` of `KAnonymityMemNP.lean` and `polyCheckRaw` of
`ConjunctiveBooleanQueryMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_frame blocks_nil polyAppend
  polyBlocks polyDelimit polyPair unframeBits unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The certificate: a tag per job, and for each job the start and end times `(s, e)` of its
tasks, one pair per processor in processor order. -/
private abbrev Certificate := List ℕ × List (List (ℕ × ℕ))

/-- A task of length `l` that starts at `t.1` and ends at `t.2`, by the deadline `D`:
`t.1 + l = t.2` and `t.2 ≤ D`. -/
private def taskOk (D l : ℕ) (t : ℕ × ℕ) : Bool :=
  decide (t.1 + l = t.2) && decide (t.2 ≤ D)

/-- The list `r` is nonempty, and each of its pairs ends where the next one starts. -/
private def chainOk (r : List (ℕ × ℕ)) : Bool :=
  !r.isEmpty && decide (r.IsChain fun t u => t.2 = u.1)

/-- The row `r` of start and end times of a job with task lengths `L`: `L` has `m` entries, `r`
has as many, each task fits as `taskOk` says, the row is nonempty, and the tasks follow each other
without waiting. -/
private def rowOk (m D : ℕ) (L : List ℕ) (r : List (ℕ × ℕ)) : Bool :=
  decide (L.length = m) && List.all₂ (taskOk D) L r && chainOk r

/-- Two tasks on one processor with start and end times `t` and `u`: they start at different
times, and if `u` starts before `t`, it ends by the start of `t`. -/
private def taskSep (t u : ℕ × ℕ) : Bool :=
  !decide (t.1 = u.1) && (!decide (u.1 < t.1) || !decide (t.1 < u.2))

/-- Two rows with tags `a` and `b`: the tags are equal, or the rows have equal lengths and their
tasks at each position are separated as `taskSep` says. -/
private def rowSep (a : ℕ) (r : List (ℕ × ℕ)) (b : ℕ) (q : List (ℕ × ℕ)) : Bool :=
  decide (a = b) || List.all₂ taskSep r q

/-- The check of a certificate `C = (tags, rows)` against a decoded instance `(m, jobs, D)`. -/
private def check (i : NoWaitFlowShopSchedulingInstance) (C : Certificate) : Bool :=
  decide (0 < i.1) && decide (0 < i.2.2) && List.all₂ (rowOk i.1 i.2.2) i.2.1 C.2 &&
    List.all₂ (fun a r => List.all₂ (rowSep a r) C.1 C.2) C.1 C.2 && decide C.1.Nodup

-- `List.all₂` at each index.
private theorem all₂_iff_getElem {X Y : Type} (f : X → Y → Bool) (as : List X) (bs : List Y) :
    List.all₂ f as bs = true ↔ as.length = bs.length ∧
      ∀ k (h₁ : k < as.length) (h₂ : k < bs.length), f as[k] bs[k] = true := by
  rw [List.all₂_eq_true, List.forall₂_iff_get]
  rfl

-- The chain condition at each index.
private theorem chainOk_iff (r : List (ℕ × ℕ)) :
    chainOk r = true ↔ r ≠ [] ∧ ∀ k (h : k + 1 < r.length), r[k].2 = r[k + 1].1 := by
  rw [chainOk, Bool.and_eq_true, decide_eq_true_iff, List.isChain_iff_getElem, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]

/-! ### Soundness and completeness of the decoded check -/

-- A schedule `σ` whose tasks end at `e` by the deadline, follow each other without waiting within
-- each job, and are separated as `taskSep` says on each processor for any two different jobs, is a
-- no-wait flow-shop schedule that meets the deadline.
private theorem schedule_of {i : NoWaitFlowShopSchedulingInstance}
    (σ e : Fin i.1 → Fin i.2.1.length → ℕ)
    (hend : ∀ p j, σ p j + taskLength i p j = e p j) (hD : ∀ p j, e p j ≤ i.2.2)
    (hchain : ∀ j (p q : Fin i.1), q.1 = p.1 + 1 → e p j = σ q j)
    (hsep : ∀ p (j k : Fin i.2.1.length), j ≠ k →
      σ p j ≠ σ p k ∧ (σ p k < σ p j → e p k ≤ σ p j)) :
    IsFlowShopSchedule i σ ∧ ∀ j p q, q.1 = p.1 + 1 → σ q j = σ p j + taskLength i p j := by
  have hnw : ∀ j (p q : Fin i.1), q.1 = p.1 + 1 → σ q j = σ p j + taskLength i p j :=
    fun j p q h => by rw [← hchain j p q h, hend]
  have hmono : ∀ j (p q : Fin i.1), p.1 < q.1 → σ p j + taskLength i p j ≤ σ q j := by
    intro j p q hpq
    obtain ⟨d, hd⟩ : ∃ d, q.1 = p.1 + 1 + d := ⟨q.1 - p.1 - 1, by omega⟩
    induction d generalizing q with
    | zero => exact (hnw j p q (by omega)).ge
    | succ d ih =>
      have h₁ := ih ⟨q.1 - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      have h₂ := hnw j ⟨q.1 - 1, by omega⟩ q (by simp only; omega)
      omega
  refine ⟨⟨⟨fun p j k hjk => ?_, fun p j k hlt => ?_, fun j p q hpq => ?_, fun p j => ?_⟩,
    fun j p q h => (hnw j p q h).ge⟩, hnw⟩
  · by_contra hne
    exact (hsep p j k hne).1 hjk
  · by_cases hjk : j = k
    · subst hjk
      exact absurd hlt (lt_irrefl _)
    · rw [hend]
      exact (hsep p j k hjk).2 hlt
  · rw [Set.Ico_disjoint_Ico, min_le_iff, le_max_iff, le_max_iff]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
    · exact Or.inl (Or.inr (hmono j p q h))
    · exact Or.inr (Or.inl (hmono j q p h))
  · rw [hend]
    exact hD p j

-- The entry of a table at row `j` and column `p`, `(0, 0)` outside the table.
private def entry (rows : List (List (ℕ × ℕ))) (j p : ℕ) : ℕ × ℕ := (rows.getD j []).getD p (0, 0)

private theorem entry_eq {rows : List (List (ℕ × ℕ))} {j p : ℕ} (hj : j < rows.length)
    (hp : p < rows[j].length) : entry rows j p = rows[j][p] :=
  (congrArg (List.getD · p (0, 0)) (List.getD_eq_getElem rows [] hj)).trans
    (List.getD_eq_getElem _ _ hp)

private theorem taskLength_eq {i : NoWaitFlowShopSchedulingInstance} (p : Fin i.1)
    (j : Fin i.2.1.length) (hp : p.1 < i.2.1[j.1].length) :
    taskLength i p j = i.2.1[j.1][p.1] := by
  unfold taskLength
  exact List.getD_eq_getElem _ _ hp

/-- **Soundness.** A passing certificate gives a well-formed instance with a no-wait flow-shop
schedule that meets the deadline. -/
private theorem check_sound {i : NoWaitFlowShopSchedulingInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ NoWaitFlowShopSchedulingFeasible i := by
  obtain ⟨m, jobs, D⟩ := i
  obtain ⟨tags, rows⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm, hD⟩, hrows⟩, hpairs⟩, hnd⟩ := h
  rw [all₂_iff_getElem] at hrows hpairs
  obtain ⟨hn, hrow⟩ := hrows
  obtain ⟨htn, hpair⟩ := hpairs
  have hrow' : ∀ j (hj : j < jobs.length), jobs[j].length = m ∧
      ∃ hl : jobs[j].length = (rows[j]'(hn ▸ hj)).length,
        (∀ p (hp : p < jobs[j].length), taskOk D jobs[j][p] ((rows[j]'(hn ▸ hj))[p]'(hl ▸ hp))
          = true) ∧
        ∀ p (hp : p + 1 < (rows[j]'(hn ▸ hj)).length),
          (rows[j]'(hn ▸ hj))[p].2 = (rows[j]'(hn ▸ hj))[p + 1].1 := by
    intro j hj
    have h := hrow j hj (hn ▸ hj)
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlm, htask⟩, hchain⟩ := h
    rw [all₂_iff_getElem] at htask
    obtain ⟨hl, htask⟩ := htask
    exact ⟨hlm, hl, fun p hp => htask p hp (hl ▸ hp), ((chainOk_iff _).mp hchain).2⟩
  refine ⟨⟨hm, fun job hjob => ?_, hD⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hjob
    exact (hrow' j hj).1
  have hlen : ∀ (j : Fin jobs.length), (rows[j.1]'(hn ▸ j.2)).length = m := fun j => by
    obtain ⟨hlm, hl, -⟩ := hrow' j j.2
    omega
  have hkey : ∀ (p : Fin m) (j : Fin jobs.length),
      (entry rows j p).1 + taskLength (m, jobs, D) p j = (entry rows j p).2 ∧
        (entry rows j p).2 ≤ D := by
    intro p j
    obtain ⟨hlm, hl, htask, -⟩ := hrow' j j.2
    have hp : p.1 < jobs[j.1].length := hlm ▸ p.2
    rw [entry_eq (hn ▸ j.2) (hl ▸ hp), taskLength_eq (i := (m, jobs, D)) p j hp]
    simpa [taskOk] using htask p hp
  refine ⟨fun p j => (entry rows j p).1, schedule_of (i := (m, jobs, D)) _
    (fun p j => (entry rows j p).2) (fun p j => (hkey p j).1) (fun p j => (hkey p j).2)
    (fun j p q hpq => ?_) (fun p j k hjk => ?_)⟩
  · obtain ⟨q, hq⟩ := q
    simp only at hpq
    subst hpq
    obtain ⟨-, -, -, hch⟩ := hrow' j j.2
    have hl := hlen j
    rw [entry_eq (hn ▸ j.2) (by omega), entry_eq (hn ▸ j.2) (by omega)]
    exact hch p.1 (by omega)
  · have hjk' : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
    have hjn : j.1 < jobs.length := j.2
    have hkn : k.1 < jobs.length := k.2
    have hjt : j.1 < tags.length := by omega
    have hkt : k.1 < tags.length := by omega
    have htag : tags[j.1] ≠ tags[k.1] := fun he => hjk' ((hnd.getElem_inj_iff).mp he)
    have h := (all₂_iff_getElem _ _ _).mp (hpair j.1 hjt (hn ▸ j.2))
    have h' := h.2 k.1 hkt (hn ▸ k.2)
    simp only [rowSep, Bool.or_eq_true, decide_eq_true_eq, htag, false_or, all₂_iff_getElem] at h'
    have hjl := hlen j
    have hkl := hlen k
    have hs := h'.2 p.1 (by omega) (by omega)
    simp only [taskSep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true, not_lt] at hs
    rw [entry_eq (hn ▸ j.2) (by omega), entry_eq (hn ▸ k.2) (by omega)]
    refine ⟨hs.1, fun hlt => ?_⟩
    rcases hs.2 with h₁ | h₁
    · omega
    · exact h₁

/-- The certificate of a schedule `σ`: job `j` has tag `j`, and its row lists the start and end
times `(σ p j, σ p j + l(t_p[j]))` of its tasks in processor order. -/
private def certificateOf (i : NoWaitFlowShopSchedulingInstance)
    (σ : Fin i.1 → Fin i.2.1.length → ℕ) : Certificate :=
  (List.range i.2.1.length,
    List.ofFn fun j => List.ofFn fun p => (σ p j, σ p j + taskLength i p j))

/-- **Completeness.** A well-formed instance with a no-wait flow-shop schedule `σ` that meets the
deadline passes the certificate of `σ`. -/
private theorem check_complete {i : NoWaitFlowShopSchedulingInstance} (hw : WellFormed i)
    {σ : Fin i.1 → Fin i.2.1.length → ℕ} (hσ : IsFlowShopSchedule i σ)
    (hnw : ∀ j p q, q.1 = p.1 + 1 → σ q j = σ p j + taskLength i p j) :
    check i (certificateOf i σ) = true := by
  obtain ⟨m, jobs, D⟩ := i
  obtain ⟨hm, hjob, hD⟩ := hw
  obtain ⟨⟨hinj, hsep, -, hdl⟩, -⟩ := hσ
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hm, hD⟩, ?_⟩, ?_⟩, decide_eq_true List.nodup_range⟩
  · rw [all₂_iff_getElem]
    refine ⟨by simp, fun j hj hj' => ?_⟩
    have hjm : jobs[j].length = m := hjob _ (List.getElem_mem hj)
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.getElem_ofFn]
    refine ⟨⟨hjm, (all₂_iff_getElem _ _ _).mpr ⟨by simp [hjm], fun p hp hp' => ?_⟩⟩,
      (chainOk_iff _).mpr ⟨?_, fun p hp => ?_⟩⟩
    · simp only [List.getElem_ofFn, taskOk, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, hdl _ _⟩
      rw [taskLength_eq (i := (m, jobs, D)) ⟨p, by omega⟩ ⟨j, hj⟩ hp]
    · simp only [ne_eq, List.ofFn_eq_nil_iff]
      omega
    · simp only [List.length_ofFn] at hp
      simp only [List.getElem_ofFn]
      exact (hnw ⟨j, hj⟩ ⟨p, by omega⟩ ⟨p + 1, hp⟩ rfl).symm
  · rw [all₂_iff_getElem]
    refine ⟨by simp, fun j hj hj' => ?_⟩
    rw [all₂_iff_getElem]
    refine ⟨by simp, fun k hk hk' => ?_⟩
    simp only [rowSep, List.getElem_range, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hjk : j = k
    · exact Or.inl hjk
    · right
      rw [all₂_iff_getElem]
      simp only [List.length_range] at hj hk
      refine ⟨by simp, fun p hp hp' => ?_⟩
      simp only [List.getElem_ofFn, List.length_ofFn] at hp ⊢
      simp only [taskSep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.or_eq_true, not_lt]
      refine ⟨fun he => hjk ?_, ?_⟩
      · exact congrArg Fin.val (hinj ⟨p, hp⟩ he)
      · by_cases hlt : σ ⟨p, hp⟩ ⟨k, hk⟩ < σ ⟨p, hp⟩ ⟨j, hj⟩
        · exact Or.inr (hsep _ _ _ hlt)
        · exact Or.inl (Nat.le_of_not_lt hlt)

/-! ### Helpers copied from other modules

Each declaration of this section copies, closely adapts or repeats private code of another module,
as its note says. -/

-- A decoded list is the concatenation of the frames of raw payloads, one per entry, each decoding
-- to its entry. Adapted from the private `blocks_of_decode` of `FrameLoop.lean`.
private theorem list_frames {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- **The verifier for a raw check `c`.** The instance and the certificate decode, and `c` passes on
the raw instance and certificate. Adapted from the private `verify` of
`ConjunctiveBooleanQueryMemNP.lean`, for any raw check `c`. -/
private def verifyWith (c : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := NoWaitFlowShopSchedulingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && c q.1 q.2

/-- `verifyWith c` is polynomial-time when `c` is polynomial-time on polynomial-time arguments.
Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for any raw check
`c`. -/
private theorem polyVerifyWith {c : List Bool → List Bool → Bool}
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => c (X s) (W s)) : IsPolyTime (verifyWith c) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable NoWaitFlowShopSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hc hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifyWith]

-- Normalizing frame by frame: each frame `delimit p` becomes `delimit (normalizeNat p)`. The same
-- frame scan as the private `normList` of `EnvyFreeAllocation/Membership.lean`.
private def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) fun l => (if l = some false then [true, true] else []) ++ [false]

private theorem normFrames_frames (ps : List (List Bool)) :
    normFrames (ps.map delimit).flatten = ((ps.map normalizeNat).map delimit).flatten := by
  induction ps with
  | nil => exact blocks_nil _ _ _
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normFrames, blocks_frame, ← normFrames, ih, List.nil_append]
    congr 1
    by_cases h : p.getLast? = some false
    · simp only [normalizeNat, h, ↓reduceIte, FrameMap.delimit_append]
      rfl
    · simp only [normalizeNat, h, ↓reduceIte, List.nil_append]
      conv_rhs => rw [← List.append_nil p, FrameMap.delimit_append]
      rfl

/-! ### The check on raw bit strings -/

/-- The SUBSET-SUM instance with the numbers `a` and `b`, in this order, and the target `c`, each
written in canonical binary, built as the private `guardSS` of `KAnonymityMemNP.lean` builds its
instance. -/
private def addSS (a b c : List Bool) : List Bool :=
  delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b))

/-- `a + b = c` for binary naturals, decided by the SUBSET-SUM verifier with both numbers
selected, as the private `guard` of `KAnonymityMemNP.lean` decides its sums. -/
private def addEq (a b c : List Bool) : Bool := Karp.SSVerify.ssCheck (addSS a b c) [true, true]

private theorem addEq_eq (a b c : List Bool) :
    addEq a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : addSS a b c = Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [addSS, Karp.encodeSS, normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, addEq, he, Karp.SSVerify.ssCheck_encode,
    show [true, true] = List.replicate 2 true from rfl, SSVerifierSum.pick_all _ _ (by simp)]
  simp

/-- A task with the raw pair `t` of its start and end and the raw length `l`, against the raw
deadline `D`: the start plus the length is the end, and the end is at most the deadline. -/
private def taskOkRaw (D l t : List Bool) : Bool :=
  addEq (firstFrame t) l (afterFrame t) && !decide (decodeNat D < decodeNat (afterFrame t))

/-- Two consecutive raw pairs `t` and `u` of a row: `u` is empty, which marks the end of the row,
or `t` ends where `u` starts. -/
private def chainStepRaw (_ t u : List Bool) : Bool :=
  u.isEmpty || decide (decodeNat (afterFrame t) = decodeNat (firstFrame u))

/-- The raw row `E` of a job with raw task lengths `L`, read on `c = delimit M ++ D` for the raw
number of processors `M` and the raw deadline `D`. -/
private def rowOkRaw (c L E : List Bool) : Bool :=
  frameCountEq (firstFrame c) L && all2 taskOkRaw (afterFrame c) L E &&
    all2 chainStepRaw [] E (afterFrame E ++ delimit [])

-- The values of the two fields of a raw pair `t`.
local notation "rawPair " t:max => (decodeNat (firstFrame t), decodeNat (afterFrame t))

/-- `taskSep` on raw pairs. -/
private def taskSepRaw (_ t u : List Bool) : Bool := taskSep (rawPair t) (rawPair u)

/-- `rowSep` on a raw tag `b` and row `q`, against the raw tag and row read on
`c = delimit a ++ r`. -/
private def rowSepRaw (c b q : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat b) || all2 taskSepRaw [] (afterFrame c) q

/-- The raw tag `a` and row `r` against every tag and row of the raw certificate `w`. -/
private def pairsRaw (w a r : List Bool) : Bool :=
  all2 rowSepRaw (delimit a ++ r) (firstFrame w) (afterFrame w)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 rowOkRaw (delimit (firstFrame x) ++ afterFrame (afterFrame x))
      (firstFrame (afterFrame x)) (afterFrame w) &&
    all2 pairsRaw w (firstFrame w) (afterFrame w) &&
    countCheck false (normFrames (firstFrame w)) [true, true]

/-! ### The raw check reads the decoded instance -/

private theorem taskOkRaw_eq (D l t : List Bool) {len : ℕ} {τ : ℕ × ℕ}
    (hl : bitDecode (α := ℕ) l = some len) (ht : bitDecode t = some τ) :
    taskOkRaw D l t = taskOk (decodeNat D) len τ := by
  obtain ⟨hs, he⟩ := decode_pair_fields ht
  have el : decodeNat l = len := Option.some.inj hl
  have es : decodeNat (firstFrame t) = τ.1 := Option.some.inj hs
  have ee : decodeNat (afterFrame t) = τ.2 := Option.some.inj he
  rw [taskOkRaw, taskOk, addEq_eq, el, es, ee, Bool.eq_iff_iff]
  simp

-- For raw pairs `b :: bs` that decode to `τ :: r`, the lockstep check of the pairs against the
-- same pairs shifted by one, with an empty frame appended, is the chain condition of `τ :: r`.
private theorem chain_zip {b : List Bool} {τ : ℕ × ℕ} (hb : bitDecode b = some τ)
    {bs : List (List Bool)} {r : List (ℕ × ℕ)}
    (hf : List.Forall₂ (fun b a => bitDecode (α := ℕ × ℕ) b = some a) bs r) :
    ((b :: bs).zip (bs ++ [[]])).all (fun p => chainStepRaw [] p.1 p.2) =
      decide ((τ :: r).IsChain fun t u => t.2 = u.1) := by
  induction hf generalizing b τ with
  | nil => simp [chainStepRaw]
  | @cons c υ bs r hc _ ih =>
    have hce : c.isEmpty = false := by
      cases c with
      | nil =>
        have h0 : bitDecode (α := ℕ × ℕ) [] = none := rfl
        rw [h0] at hc
        cases hc
      | cons _ _ => rfl
    obtain ⟨-, he⟩ := decode_pair_fields hb
    obtain ⟨hs, -⟩ := decode_pair_fields hc
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, ih hc,
      List.isChain_cons_cons, Bool.decide_and]
    congr 1
    simp only [chainStepRaw, hce, Bool.false_or, Option.some.inj he, Option.some.inj hs]

private theorem chain_eq {E : List Bool} {r : List (ℕ × ℕ)} (hE : bitDecode E = some r) :
    all2 chainStepRaw [] E (afterFrame E ++ delimit []) = chainOk r := by
  obtain ⟨bs, rfl, hf⟩ := list_frames hE
  cases hf with
  | nil => rfl
  | @cons b τ bs r hb hf =>
    have hy : afterFrame ((b :: bs).map delimit).flatten ++ delimit [] =
        ((bs ++ [[]]).map delimit).flatten := by
      simp
    rw [hy, all2_frames, chainOk, chain_zip hb hf]
    simp

-- The lockstep form of the decoded checks of `Cslib.Complexity.PolynomialEncoding.FrameLoop` is
-- `List.all₂`.
private theorem zip_all_eq_all₂ {X Y : Type} (f : X → Y → Bool) (as : List X) (bs : List Y) :
    (decide (as.length = bs.length) && (as.zip bs).all fun p => f p.1 p.2) =
      List.all₂ f as bs := by
  rw [Bool.eq_iff_iff, List.all₂_eq_true, List.forall₂_iff_zip]
  simp [List.all_eq_true]

private theorem rowOkRaw_eq (M D L E : List Bool) {l : List ℕ} {r : List (ℕ × ℕ)}
    (hL : bitDecode L = some l) (hE : bitDecode E = some r) :
    rowOkRaw (delimit M ++ D) L E = rowOk (decodeNat M) (decodeNat D) l r := by
  rw [rowOkRaw, rowOk, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode hL,
    chain_eq hE, all2_decode hL hE (fun l' t len τ hl ht => taskOkRaw_eq D l' t hl ht),
    zip_all_eq_all₂]

private theorem taskSepRaw_eq {t u : List Bool} {τ υ : ℕ × ℕ} (ht : bitDecode t = some τ)
    (hu : bitDecode u = some υ) : taskSepRaw [] t u = taskSep τ υ := by
  have key : ∀ {x : List Bool} {π : ℕ × ℕ}, bitDecode x = some π → rawPair x = π := fun hx =>
    Prod.ext (Option.some.inj (decode_pair_fields hx).1) (Option.some.inj (decode_pair_fields hx).2)
  rw [taskSepRaw, key ht, key hu]

private theorem rowSepRaw_eq {a r b q : List Bool} {α β : ℕ} {ρ κ : List (ℕ × ℕ)}
    (ha : bitDecode (α := ℕ) a = some α) (hr : bitDecode r = some ρ)
    (hb : bitDecode (α := ℕ) b = some β) (hq : bitDecode q = some κ) :
    rowSepRaw (delimit a ++ r) b q = rowSep α ρ β κ := by
  rw [rowSepRaw, rowSep, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
    Option.some.inj hb, all2_decode hr hq (fun t u τ υ ht hu => taskSepRaw_eq ht hu),
    zip_all_eq_all₂]

private theorem pairsRaw_eq {w a r : List Bool} {tags : List ℕ} {rows : List (List (ℕ × ℕ))}
    {α : ℕ} {ρ : List (ℕ × ℕ)} (hT : bitDecode (firstFrame w) = some tags)
    (hR : bitDecode (afterFrame w) = some rows) (ha : bitDecode (α := ℕ) a = some α)
    (hr : bitDecode r = some ρ) : pairsRaw w a r = List.all₂ (rowSep α ρ) tags rows := by
  rw [pairsRaw, all2_decode hT hR (fun b q β κ hb hq => rowSepRaw_eq ha hr hb hq),
    zip_all_eq_all₂]

-- On raw tags `T` that decode to `tags`, the multiplicity check on the normalized tags is the
-- distinctness of `tags`, as in the private `canon_iff` of `KAnonymityMemNP.lean` for rows.
private theorem tags_eq {T : List Bool} {tags : List ℕ} (hT : bitDecode T = some tags) :
    countCheck false (normFrames T) [true, true] = decide tags.Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hT
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hT
  have hbs : T = (bs.map delimit).flatten :=
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hn : bs.map normalizeNat = (bs.map decodeNat).map encodeNat := by
    simp [normalizeNat_eq_encode_decode]
  simp only [hbs, normFrames_frames, countCheck, undelimitBlocks_flatten_delimit, hn]
  have hinj : Function.Injective encodeNat := Computability.encodingNatBool.encode_injective
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_eq_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  exact forall₂_congr fun s hs => by have := List.count_pos_iff.mpr hs; omega

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : NoWaitFlowShopSchedulingInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨m, jobs, D⟩ := i
  obtain ⟨tags, rows⟩ := C
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hJ, hD⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hR⟩ := decode_pair_fields hw
  have em : decodeNat (firstFrame x) = m := Option.some.inj hM
  have eD : decodeNat (afterFrame (afterFrame x)) = D := Option.some.inj hD
  rw [checkRaw, check, em, eD, show decodeNat ([] : List Bool) = 0 from rfl, tags_eq hT,
    all2_decode hJ hR (fun L E l r hL hE => by rw [rowOkRaw_eq _ _ L E hL hE, em, eD]),
    all2_decode hT hR (fun a r α ρ ha hr => pairsRaw_eq hT hR ha hr), zip_all_eq_all₂,
    zip_all_eq_all₂ (fun a r => List.all₂ (rowSep a r) tags rows)]

/-! ### The verifier is polynomial-time -/

/-- `addEq` is polynomial-time on polynomial-time arguments. Follows the private `polyGuard` of
`KAnonymityMemNP.lean`. -/
private theorem polyAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) : IsPolyTime fun s => addEq (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime fun s => addSS (a s) (b s) (c s) :=
    polyAppend ((hc.comp hn).comp polyDelimit)
      (polyAppend ((ha.comp hn).comp polyDelimit) ((hb.comp hn).comp polyDelimit))
  exact (polyPair hs (polyConst [true, true])).comp Karp.isPolyTime_ssCheck

/-- `checkRaw` is polynomial-time on polynomial-time arguments. Follows the private
`polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hTask : IsPolyTime fun s => taskOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAddEq ((hA.comp hA).comp hF) (hA.comp hF) ((hA.comp hA).comp hA))
      (polyNotB (polyNatLt hF ((hA.comp hA).comp hA)))
  have hChain : IsPolyTime fun s => chainStepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((hA.comp hA).comp polyIsEmpty)
      (polyNatEq ((hA.comp hF).comp hA) ((hA.comp hA).comp hF))
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq (hF.comp hF) (hA.comp hF))
      (polyAll2 hTask (hF.comp hA) (hA.comp hF) (hA.comp hA)))
      (polyAll2 hChain (polyConst []) (hA.comp hA)
        (polyAppend ((hA.comp hA).comp hA) (polyConst (delimit []))))
  have hSep : IsPolyTime fun s => taskSepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have ht := (hA.comp hF).comp hF
    have hu := (hA.comp hA).comp hF
    have he := (hA.comp hA).comp hA
    exact combine Bool.and (polyNotB (polyNatEq ht hu))
      (combine Bool.or (polyNotB (polyNatLt hu ht)) (polyNotB (polyNatLt ht he)))
  have hRowSep : IsPolyTime fun s => rowSepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyAll2 hSep (polyConst []) (hF.comp hA) (hA.comp hA))
  have hPairs : IsPolyTime fun s => pairsRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hRowSep (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF) (hF.comp hA)
  have hM := hX.comp hF
  have hJ := (hX.comp hA).comp hF
  have hD := (hX.comp hA).comp hA
  have hT := hW.comp hF
  have hR := hW.comp hA
  have c₁ := combine Bool.and (polyNatLt (polyConst []) hM) (polyNatLt (polyConst []) hD)
  have c₂ := polyAll2 hRow (polyPack hM hD) hJ hR
  have c₃ := polyAll2 hPairs hW hT hR
  have c₄ := (polyPair (hT.comp (polyBlocks _ _ _ : IsPolyTime normFrames))
    (polyConst [true, true])).comp
      (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and c₁ c₂) c₃) c₄

/-! ### The certificate is short -/

-- A list whose entries have encodings of at most `K` bits has an encoding of at most
-- `|l| (2 K + 1)` bits.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (K : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ K) : (bitEncode l).length ≤ l.length * (2 * K + 1) := by
  have hs := List.sum_le_length_nsmul (((l.map bitEncode).map delimit).map List.length)
    (2 * K + 1) fun n hn => by
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hn
      obtain ⟨a, ha, rfl⟩ := hn
      have := h a ha
      rw [length_delimit]
      omega
  change (((l.map bitEncode).map delimit).flatten).length ≤ _
  simpa [List.length_flatten] using hs

/-- **The certificate is short.** On a bit string `x` that decodes to a well-formed instance, the
certificate of a schedule whose tasks all end by the deadline has at most `16 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : NoWaitFlowShopSchedulingInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (σ : Fin i.1 → Fin i.2.1.length → ℕ)
    (hσ : ∀ p j, σ p j + taskLength i p j ≤ i.2.2) :
    (bitEncode (certificateOf i σ)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨m, jobs, D⟩ := i
  obtain ⟨Mp, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Jp, Dp, rfl, hJp, hDp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have eD : decodeNat Dp = D := Option.some.inj hDp
  have hn : jobs.length ≤ Jp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hJp
  have hnm : jobs.length * m ≤ Jp.length := by
    have hs := sum_le_of_decode (f := List.length)
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hJp
    have he : (jobs.map List.length).sum = jobs.length * m := by
      rw [List.map_congr_left (g := fun _ => m) fun job hjob => hw.2.1 job hjob]
      simp
    omega
  have hsD : D.size ≤ Dp.length + 1 := by
    rw [← eD, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Dp
  have htags : (bitEncode (List.range jobs.length)).length ≤ jobs.length * (2 * jobs.length + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _ _ (by simp)
      fun a ha => List.mem_range.mp ha
  have hrow (j : Fin jobs.length) :
      (bitEncode (List.ofFn fun p : Fin m => (σ p j, σ p j + taskLength (m, jobs, D) p j))).length
        ≤ m * (2 * (3 * D.size + 1) + 1) := by
    have h := length_encode_list_le
      (List.ofFn fun p : Fin m => (σ p j, σ p j + taskLength (m, jobs, D) p j))
      (3 * D.size + 1) fun a ha => by
        obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ha
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        have h₁ : (σ p j + taskLength (m, jobs, D) p j).size ≤ D.size :=
          Nat.size_le_size (hσ p j)
        have h₂ : (σ p j).size ≤ D.size :=
          Nat.size_le_size (le_trans (Nat.le_add_right (σ p j) _) (hσ p j))
        simp only
        omega
    simpa using h
  have hrows := length_encode_list_le
    (List.ofFn fun j : Fin jobs.length => List.ofFn fun p : Fin m =>
      (σ p j, σ p j + taskLength (m, jobs, D) p j))
    (m * (2 * (3 * D.size + 1) + 1)) fun r hr => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact hrow j
  simp only [List.length_ofFn] at hrows
  change (delimit (bitEncode (List.range jobs.length)) ++ bitEncode (List.ofFn fun j :
    Fin jobs.length => List.ofFn fun p : Fin m =>
      (σ p j, σ p j + taskLength (m, jobs, D) p j))).length ≤ _
  simp only [List.length_append, length_delimit]
  set X := 2 * Mp.length + 1 + (2 * Jp.length + 1 + Dp.length)
  have hnX : jobs.length ≤ X := by omega
  have hnmX : jobs.length * m ≤ X := by omega
  have hsX : D.size ≤ X := by omega
  have h₁ : jobs.length * jobs.length ≤ X * X := Nat.mul_le_mul hnX hnX
  have h₂ : jobs.length * m * D.size ≤ X * X := Nat.mul_le_mul hnmX hsX
  have h₃ : jobs.length * (m * (2 * (3 * D.size + 1) + 1)) =
      6 * (jobs.length * m * D.size) + 3 * (jobs.length * m) := by ring
  nlinarith

/-- **NO-WAIT FLOW-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem noWaitFlowShopScheduling_mem_NP :
    noWaitFlowShopSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verifyWith checkRaw,
    polyVerifyWith polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := NoWaitFlowShopSchedulingInstance) x with
  | none => simp [noWaitFlowShopSchedulingDec, verifyWith, hx]
  | some i =>
    simp only [noWaitFlowShopSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hσ, hnw⟩
      refine ⟨bitEncode (certificateOf i σ), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw σ hσ.1.2.2.2
      · simp only [verifyWith, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hσ hnw
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyWith, hw] at hv
      | some C =>
        simp only [verifyWith, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
