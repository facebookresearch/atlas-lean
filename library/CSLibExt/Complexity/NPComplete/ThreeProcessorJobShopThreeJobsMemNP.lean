/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Three-processor job-shop scheduling with three jobs belongs to NP

The certificate lists task records with binary start and finish times. We check coverage by
requiring the first position of each job and closing under successors. All pairs of records are
checked, so even if a task has several records we can choose any one of them. Equal starts on a
processor are forbidden for distinct tasks, including tasks of duration zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

/-- A record gives both the position and its successor so that the latter can be used directly
as a binary argument to the frame-count test. -/
private structure Row where
  job : ℕ
  pos : ℕ
  next : ℕ
  start : ℕ
  finish : ℕ
  proc : ℕ

private def nextBits (b : Bits) := firstFrame (afterFrame (afterFrame b))

/-- A total interpretation of payloads: no canonical form is needed for the witness. -/
private def row (b : Bits) : Row :=
  let times := afterFrame (afterFrame (afterFrame b))
  ⟨decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)), decodeNat (nextBits b),
    decodeNat (firstFrame times), decodeNat (firstFrame (afterFrame times)),
    decodeNat (afterFrame (afterFrame times))⟩

private def jobs (x : Bits) := firstFrame (afterFrame x)
private def jobAt (x b : Bits) := frameAt (firstFrame b) (jobs x)
private def taskAt (x b : Bits) := frameAt (firstFrame (afterFrame b)) (jobAt x b)

private def firstTest (j b : Bits) : Bool :=
  decide ((row b).job = decodeNat j) && decide ((row b).pos = 0)

private def nextTest (b c : Bits) : Bool :=
  decide ((row c).job = (row b).job) && decide ((row c).pos = (row b).next)

/-- Look up the task in the input. Check the processor, arithmetic and deadline, then require
another record for the successor unless this is the last task of its job. -/
private def rowTest (x w b : Bits) : Bool :=
  let r := row b
  let t := taskAt x b
  frameLt (firstFrame (afterFrame b)) (jobAt x b) &&
    decide (r.pos + 1 = r.next) && decide (r.proc = decodeNat (afterFrame t)) &&
    decide (0 < r.proc) && !decide (3 < r.proc) &&
    decide (r.start + decodeNat (firstFrame t) = r.finish) &&
    !decide (decodeNat (afterFrame (afterFrame x)) < r.finish) &&
    (frameCountEq (nextBits b) (jobAt x b) || anyF nextTest b w)

private def impliesB (a b : Bool) : Bool := !a || b

/-- On one processor test injectivity and disjointness. On consecutive tasks of a job test
that the processor changes and the earlier task finishes before or at the later start. -/
private def pairTest (b c : Bits) : Bool :=
  let r := row b
  let s := row c
  let same := decide (r.proc = s.proc)
  let precedes := !decide (s.start < r.finish)
  impliesB (same && decide (r.start = s.start))
      (decide (r.job = s.job) && decide (r.pos = s.pos)) &&
    impliesB (same && decide (r.start < s.start)) precedes &&
    impliesB (decide (r.job = s.job) && decide (r.next = s.pos)) (!same && precedes)

private def check (x w : Bits) : Bool :=
  decide (decodeNat (firstFrame x) = 3) && frameCountEq (encodeNat 3) (jobs x) &&
    decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    anyF firstTest (encodeNat 0) w && anyF firstTest (encodeNat 1) w &&
    anyF firstTest (encodeNat 2) w &&
    allF (fun p => rowTest (firstFrame p) (afterFrame p)) (delimit x ++ w) w &&
    allF (fun v b => allF pairTest b v) w w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := JobShopSchedulingInstance) q.1).isSome && check q.1 q.2

/-! ### Reading accepted records -/

private theorem impliesB_iff (a b : Bool) : impliesB a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem pairTest_iff (b c : Bits) : pairTest b c = true ↔
    ((row b).proc = (row c).proc → (row b).start = (row c).start →
      (row b).job = (row c).job ∧ (row b).pos = (row c).pos) ∧
    ((row b).proc = (row c).proc → (row b).start < (row c).start →
      (row b).finish ≤ (row c).start) ∧
    ((row b).job = (row c).job → (row b).next = (row c).pos →
      (row b).proc ≠ (row c).proc ∧ (row b).finish ≤ (row c).start) := by
  simp [pairTest, impliesB_iff, and_assoc, and_imp]

private def Names {i : JobShopSchedulingInstance} (t : Task i) (b : Bits) : Prop :=
  (row b).job = t.1.val ∧ (row b).pos = t.2.val

private theorem job_decode {i : JobShopSchedulingInstance} {x b : Bits}
    (hx : bitDecode x = some i) {j : Fin i.2.1.length} (hj : (row b).job = j.val) :
    bitDecode (jobAt x b) = some (i.2.1.get j) := by
  have h := (decode_pair_fields (decode_pair_fields hx).2).1
  change decodeNat (firstFrame b) = j.val at hj
  have hd := frameAt_decode h (j := firstFrame b) (by rw [hj]; exact j.isLt)
  simp only [hj] at hd
  exact hd

private theorem rowTest_iff {i : JobShopSchedulingInstance} {x w b : Bits} {bs : List Bits}
    (hx : bitDecode x = some i) (hw : undelimitBlocks w = some bs) {t : Task i}
    (hn : Names t b) : rowTest x w b = true ↔
      (row b).next = t.2.val + 1 ∧ (row b).proc = taskProcessor i t ∧
      1 ≤ (row b).proc ∧ (row b).proc ≤ 3 ∧
      (row b).start + taskLength i t = (row b).finish ∧ (row b).finish ≤ i.2.2 ∧
      (t.2.val + 1 = (i.2.1.get t.1).length ∨
        ∃ c ∈ bs, (row c).job = t.1.val ∧ (row c).pos = t.2.val + 1) := by
  have hj := job_decode hx hn.1
  have hk : decodeNat (firstFrame (afterFrame b)) = t.2.val := hn.2
  have ht := frameAt_decode hj (j := firstFrame (afterFrame b)) (by rw [hk]; exact t.2.isLt)
  simp only [hk] at ht
  have hl : decodeNat (firstFrame (taskAt x b)) = taskLength i t :=
    Option.some.inj (decode_pair_fields ht).1
  have hp : decodeNat (afterFrame (taskAt x b)) = taskProcessor i t :=
    Option.some.inj (decode_pair_fields ht).2
  have hd : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
  have he : decodeNat (nextBits b) = (row b).next := rfl
  simp only [rowTest, frameLt_decode hj, hk, t.2.isLt, decide_true, Bool.true_and,
    hn.2, hl, hp, hd, frameCountEq_decode hj, he, anyF, hw, nextTest, hn.1, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Bool.or_eq_true,
    List.any_eq_true, and_assoc]
  by_cases h : (row b).next = t.2.val + 1
  · simp [h, Nat.succ_le_iff, eq_comm]
  · simp [h, Ne.symm h]

private theorem check_iff {i : JobShopSchedulingInstance} {x w : Bits} {bs : List Bits}
    (hx : bitDecode x = some i) (hw : undelimitBlocks w = some bs) : check x w = true ↔
      i.1 = 3 ∧ i.2.1.length = 3 ∧ 0 < i.2.2 ∧
      (∀ j : ℕ, j < 3 → ∃ b ∈ bs, (row b).job = j ∧ (row b).pos = 0) ∧
      (∀ b ∈ bs, rowTest x w b = true) ∧ (∀ b ∈ bs, ∀ c ∈ bs, pairTest b c = true) := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hr
  have hm' : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have hd' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hd
  simp only [check, jobs, hm', hd', frameCountEq_decode hj, decode_encodeNat, allF, anyF, hw,
    firstFrame_delimit, afterFrame_delimit, firstTest, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hm, hj, hd, h₀, h₁, h₂, hr, hp⟩
    refine ⟨hm, hj, hd, ?_, hr, hp⟩
    intro j h
    interval_cases j <;> assumption
  · rintro ⟨hm, hj, hd, h, hr, hp⟩
    exact ⟨hm, hj, hd, h 0 (by decide), h 1 (by decide), h 2 (by decide), hr, hp⟩

private theorem check_sound {i : JobShopSchedulingInstance} {x w : Bits}
    (hx : bitDecode x = some i) (h : check x w = true) :
    RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  obtain ⟨bs, hw⟩ : ∃ bs, undelimitBlocks w = some bs := by
    cases hw : undelimitBlocks w with
    | none => simp [check, anyF, hw] at h
    | some bs => exact ⟨bs, rfl⟩
  obtain ⟨hm, hj, hd, heads, rows, pairs⟩ := (check_iff hx hw).mp h
  have head (j : Fin i.2.1.length) := heads j.val (hj ▸ j.isLt)
  have nonempty (j : Fin i.2.1.length) : i.2.1.get j ≠ [] := by
    obtain ⟨b, hb, hjb, -⟩ := head j
    have ht := rows b hb
    intro he
    rw [List.get_eq_getElem] at he
    simp [rowTest, frameLt_decode (job_decode hx hjb), he] at ht
  -- A record for each first task, and then one for each successor.
  have covers (t : Task i) : ∃ b ∈ bs, Names t b := by
    obtain ⟨j, k, hk⟩ := t
    induction k with
    | zero => exact head j
    | succ k ih =>
      obtain ⟨b, hb, hn⟩ := ih (by omega)
      have hs := ((rowTest_iff hx hw hn).mp (rows b hb)).2.2.2.2.2.2
      exact hs.resolve_left (Nat.ne_of_lt hk)
  choose f hf hn using covers
  have facts (t : Task i) := (rowTest_iff hx hw (hn t)).mp (rows _ (hf t))
  have pair (t u : Task i) := (pairTest_iff _ _).mp (pairs _ (hf t) _ (hf u))
  have proc (t : Task i) := (facts t).2.1
  have finish (t : Task i) := (facts t).2.2.2.2.1
  have adj (j : Fin i.2.1.length) (k l : Fin (i.2.1.get j).length) (hl : l.val = k.val + 1) :
      taskProcessor i ⟨j, k⟩ ≠ taskProcessor i ⟨j, l⟩ ∧
      (row (f ⟨j, k⟩)).start + taskLength i ⟨j, k⟩ ≤ (row (f ⟨j, l⟩)).start := by
    rw [← proc, ← proc ⟨j, l⟩, finish]
    apply (pair ⟨j, k⟩ ⟨j, l⟩).2.2
    · exact (hn ⟨j, k⟩).1.trans (hn ⟨j, l⟩).1.symm
    · exact (facts ⟨j, k⟩).1.trans (hl.symm.trans (hn ⟨j, l⟩).2.symm)
  refine ⟨⟨⟨by omega, ?_, ?_, ?_, hd⟩, hm, hj⟩, fun t => (row (f t)).start, ?_, ?_, ?_, ?_⟩
  · intro job hjob
    obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    exact nonempty j
  · intro job hjob a ha
    obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    obtain ⟨k, rfl⟩ := List.get_of_mem ha
    have h := (facts ⟨j, k⟩).2.2
    rw [hm]
    rw [proc] at h
    exact ⟨h.1, h.2.1⟩
  · intro job hjob
    obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    apply List.isChain_iff_getElem.mpr
    intro k hk
    exact (adj j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).1
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp he
    rw [← proc, ← proc ⟨j', k'⟩] at hp
    obtain ⟨hj', hk'⟩ := (pair _ _).1 hp he
    have ej : j = j' := Fin.ext (((hn ⟨j, k⟩).1.symm.trans hj').trans (hn ⟨j', k'⟩).1)
    subst j'
    have ek : k = k' := Fin.ext (((hn ⟨j, k⟩).2.symm.trans hk').trans (hn ⟨j, k'⟩).2)
    rw [ek]
  · intro t u hp hs
    rw [finish]
    exact (pair u t).2.1 ((proc u).trans (hp.symm.trans (proc t).symm)) hs
  · exact fun j k l hl => (adj j k l hl).2
  · intro j k _
    rw [finish]
    exact (facts ⟨j, k⟩).2.2.2.2.2.1

/-! ### Constructing a witness -/

private def record (i : JobShopSchedulingInstance) (σ : Task i → ℕ) (t : Task i) : Bits :=
  bitEncode (t.1.val, t.2.val, t.2.val + 1, σ t, σ t + taskLength i t, taskProcessor i t)

private theorem row_record (i : JobShopSchedulingInstance) (σ : Task i → ℕ) (t : Task i) :
    row (record i σ t) =
      ⟨t.1.val, t.2.val, t.2.val + 1, σ t, σ t + taskLength i t, taskProcessor i t⟩ := by
  change row (delimit (encodeNat t.1.val) ++ (delimit (encodeNat t.2.val) ++
    (delimit (encodeNat (t.2.val + 1)) ++ (delimit (encodeNat (σ t)) ++
    (delimit (encodeNat (σ t + taskLength i t)) ++ encodeNat (taskProcessor i t)))))) = _
  simp only [row, nextBits, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]

private def payloads (i : JobShopSchedulingInstance) (σ : Task i → ℕ) : List Bits :=
  (List.ofFn fun j : Fin i.2.1.length =>
    List.ofFn fun k : Fin (i.2.1.get j).length => record i σ ⟨j, k⟩).flatten

private theorem mem_payloads {i : JobShopSchedulingInstance} {σ : Task i → ℕ} {b : Bits} :
    b ∈ payloads i σ ↔ ∃ t, record i σ t = b := by
  simp [payloads, List.mem_flatten, List.mem_ofFn, Sigma.exists]

private def certificate (i : JobShopSchedulingInstance) (σ : Task i → ℕ) : Bits :=
  ((payloads i σ).map delimit).flatten

private theorem proc_bounds {i : JobShopSchedulingInstance} (hw : RestrictedWellFormed i)
    (t : Task i) : 1 ≤ taskProcessor i t ∧ taskProcessor i t ≤ 3 := by
  rw [← hw.2.1]
  exact hw.1.2.2.1 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)

/-- Precedence propagates the deadline from the last task to the whole job. -/
private theorem all_finish {i : JobShopSchedulingInstance} {σ : Task i → ℕ}
    (ha : ∀ j (k l : Fin (i.2.1.get j).length), l.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, l⟩)
    (hd : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2)
    (t : Task i) : σ t + taskLength i t ≤ i.2.2 := by
  obtain ⟨j, k⟩ := t
  by_cases he : k.val + 1 = (i.2.1.get j).length
  · exact hd j k he
  · let l : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
    exact (ha j k l rfl).trans ((Nat.le_add_right _ _).trans (all_finish ha hd ⟨j, l⟩))
termination_by (i.2.1.get t.1).length - t.2.val
decreasing_by omega

private theorem check_complete {i : JobShopSchedulingInstance} {x : Bits}
    (hx : bitDecode x = some i) (hw : RestrictedWellFormed i) (σ : Task i → ℕ)
    (hinj : ∀ t u, taskProcessor i t = taskProcessor i u → σ t = σ u → t = u)
    (hsep : ∀ t u, taskProcessor i t = taskProcessor i u → σ u < σ t →
      σ u + taskLength i u ≤ σ t)
    (ha : ∀ j (k l : Fin (i.2.1.get j).length), l.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, l⟩)
    (hd : ∀ t, σ t + taskLength i t ≤ i.2.2) : check x (certificate i σ) = true := by
  have hc : undelimitBlocks (certificate i σ) = some (payloads i σ) :=
    undelimitBlocks_flatten_delimit _
  have mem (t : Task i) : record i σ t ∈ payloads i σ := mem_payloads.mpr ⟨t, rfl⟩
  refine (check_iff hx hc).mpr ⟨hw.2.1, hw.2.2, hw.1.2.2.2.2, ?_, ?_, ?_⟩
  · intro j hj
    let a : Fin i.2.1.length := ⟨j, by rw [hw.2.2]; exact hj⟩
    have hn := List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ a))
    refine ⟨_, mem ⟨a, ⟨0, hn⟩⟩, ?_⟩
    rw [row_record]
    exact ⟨rfl, rfl⟩
  · intro b hb
    obtain ⟨t, rfl⟩ := mem_payloads.mp hb
    have hn : Names t (record i σ t) := by simp [Names, row_record]
    apply (rowTest_iff hx hc hn).mpr
    rw [row_record]
    refine ⟨rfl, rfl, (proc_bounds hw t).1, (proc_bounds hw t).2, rfl, hd t, ?_⟩
    by_cases he : t.2.val + 1 = (i.2.1.get t.1).length
    · exact Or.inl he
    · refine Or.inr ⟨_, mem ⟨t.1, ⟨t.2.val + 1, by omega⟩⟩, ?_⟩
      rw [row_record]
      exact ⟨rfl, rfl⟩
  · intro b hb c hc'
    obtain ⟨t, rfl⟩ := mem_payloads.mp hb
    obtain ⟨u, rfl⟩ := mem_payloads.mp hc'
    rw [pairTest_iff, row_record, row_record]
    refine ⟨fun hp hs => ?_, fun hp hs => hsep u t hp.symm hs, ?_⟩
    · rw [hinj t u hp hs]
      exact ⟨rfl, rfl⟩
    · obtain ⟨j, k⟩ := t
      obtain ⟨j', l⟩ := u
      intro hj hk
      have ej : j = j' := Fin.ext hj
      subst j'
      refine ⟨?_, ha j k l hk.symm⟩
      have hkl : k.val + 1 = l.val := hk
      have chain := List.isChain_iff_getElem.mp (hw.1.2.2.2.1 _ (List.get_mem _ j))
      have hp := chain k.val (by rw [hkl]; exact l.isLt)
      simp only [hkl] at hp
      exact hp

/-! ### A quadratic bound on the witness -/

private theorem payloads_length (i : JobShopSchedulingInstance) (σ : Task i → ℕ) :
    (payloads i σ).length = (i.2.1.map List.length).sum := by
  unfold payloads
  rw [List.length_flatten, List.map_ofFn]
  have h : List.ofFn (fun j : Fin i.2.1.length => (i.2.1.get j).length) =
      i.2.1.map List.length := by
    simpa only [List.ofFn_get, Function.comp_def] using
      (List.map_ofFn (f := i.2.1.get) (g := List.length)).symm
  simpa only [Function.comp_def, List.length_ofFn] using congrArg List.sum h

private theorem certificate_length {i : JobShopSchedulingInstance} {σ : Task i → ℕ} {x : Bits}
    (hx : bitDecode x = some i) (hw : RestrictedWellFormed i)
    (hd : ∀ t, σ t + taskLength i t ≤ i.2.2) :
    (certificate i σ).length ≤ 33 * (x.length + 3) ^ 2 := by
  let n := x.length + 3
  have htotal : (i.2.1.map List.length).sum ≤ n := by
    have hj := (decode_pair_fields (decode_pair_fields hx).2).1
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
    apply h.trans
    have h₁ := length_frames (afterFrame x)
    have h₂ := length_afterFrame_le x
    dsimp [n]
    omega
  have hD : i.2.2.size ≤ n := by
    have he : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
    have := length_afterFrame_le (afterFrame x)
    have := length_afterFrame_le x
    dsimp [n]
    omega
  have hsize (a : ℕ) (ha : a ≤ n) : a.size ≤ n :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
  have hframe (t : Task i) : (delimit (record i σ t)).length ≤ 33 * n := by
    have hn : 3 ≤ n := by unfold n; omega
    have hj : t.1.val.size ≤ n := hsize _ (t.1.isLt.le.trans (hw.2.2.le.trans hn))
    have hk : t.2.val + 1 ≤ n := t.2.isLt.trans_le
      ((List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ t.1))).trans
        htotal)
    have hk₀ := hsize t.2.val (by omega)
    have hk₁ := hsize _ hk
    have hs := (Nat.size_le_size ((Nat.le_add_right _ _).trans (hd t))).trans hD
    have hf := (Nat.size_le_size (hd t)).trans hD
    have hp := hsize _ ((proc_bounds hw t).2.trans hn)
    change (delimit (delimit (encodeNat t.1.val) ++ (delimit (encodeNat t.2.val) ++
      (delimit (encodeNat (t.2.val + 1)) ++ (delimit (encodeNat (σ t)) ++
      (delimit (encodeNat (σ t + taskLength i t)) ++ encodeNat (taskProcessor i t))))))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
    omega
  rw [certificate, List.length_flatten]
  apply (List.sum_le_length_nsmul _ (33 * n) ?_).trans
  · rw [List.length_map, List.length_map, payloads_length, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ htotal).trans (by unfold n; exact le_of_eq (by ring))
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, rfl⟩ := mem_payloads.mp hb
    exact hframe t

/-! ### Running time on the encoded input -/

open Cslib.Complexity in
/-- Check a sum by selecting both summands in a two-element SUBSET-SUM instance. -/
private theorem polySumTest {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun z => decide (decodeNat (a z) + decodeNat (b z) = decodeNat (c z)) := by
  have norm := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have input := polyPack (hc.comp norm) (polyPack (ha.comp norm)
    ((hb.comp norm).comp StreamScan.polyDelimit))
  have test := (StreamScan.polyPair input (polyConst [true, true])).comp Karp.isPolyTime_ssCheck
  convert test using 1
  funext z
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [Function.comp_apply, FramedCNF.normalizeNat_eq_encode_decode]
  simpa [Karp.encodeSS, Karp.SSVerify.pick] using
    (Karp.SSVerify.ssCheck_encode [decodeNat (a z), decodeNat (b z)] (decodeNat (c z))
      [true, true]).symm

private theorem polyPairTest : IsPolyTime fun z => pairTest (firstFrame z) (afterFrame z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have left := ((F.comp A).comp A).comp A
  have right := ((A.comp A).comp A).comp A
  have same := polyNatEq ((left.comp A).comp A) ((right.comp A).comp A)
  have precedes := polyNotB (polyNatLt (right.comp F) ((left.comp A).comp F))
  have job := polyNatEq (F.comp F) (A.comp F)
  have pos := polyNatEq ((F.comp A).comp F) ((A.comp A).comp F)
  have next := polyNatEq (((F.comp A).comp A).comp F) ((A.comp A).comp F)
  have eq := polyNatEq (left.comp F) (right.comp F)
  have lt := polyNatLt (left.comp F) (right.comp F)
  exact combine Bool.and (combine Bool.and
    (combine impliesB (combine Bool.and same eq) (combine Bool.and job pos))
    (combine impliesB (combine Bool.and same lt) precedes))
    (combine impliesB (combine Bool.and job next) (combine Bool.and (polyNotB same) precedes))

private theorem polyRowTest : IsPolyTime fun z =>
    rowTest (firstFrame (firstFrame z)) (afterFrame (firstFrame z)) (afterFrame z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have x := F.comp F
  have job := polyFrameAt (A.comp F) ((x.comp A).comp F)
  have pos := (A.comp A).comp F
  have task := polyFrameAt pos job
  have next := ((A.comp A).comp A).comp F
  have times := ((A.comp A).comp A).comp A
  have finish := (times.comp A).comp F
  have proc := (times.comp A).comp A
  have step : IsPolyTime fun z => nextTest (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F))
      (polyNatEq pos (((F.comp A).comp A).comp F))
  have links := combine Bool.or (polyFrameCountEq next job) (polyAnyF step A (F.comp A))
  have idx := combine Bool.and (polyFrameLt pos job)
    (polySumTest pos (polyConst (encodeNat 1)) next)
  have matchesProc := combine Bool.and idx (polyNatEq proc (task.comp A))
  have lower := combine Bool.and matchesProc (polyNatLt (polyConst (encodeNat 0)) proc)
  have upper := combine Bool.and lower (polyNotB (polyNatLt (polyConst (encodeNat 3)) proc))
  have sum := combine Bool.and upper (polySumTest (times.comp F) (task.comp F) finish)
  have deadline := polyNotB (polyNatLt ((x.comp A).comp A) finish)
  exact combine Bool.and (combine Bool.and sum deadline) links

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => check (x z) (w z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have first : IsPolyTime fun z => firstTest (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatEq (A.comp F) F) (polyNatEq ((A.comp A).comp F)
      (polyConst (encodeNat 0)))
  have head (j : ℕ) := polyAnyF first (polyConst (encodeNat j)) hw
  have three := polyConst (encodeNat 3)
  have shape := combine Bool.and (polyNatEq (hx.comp F) three)
    (polyFrameCountEq three ((hx.comp A).comp F))
  have inst := combine Bool.and shape (polyNatLt (polyConst (encodeNat 0)) ((hx.comp A).comp A))
  have heads := combine Bool.and (combine Bool.and (combine Bool.and inst (head 0)) (head 1))
    (head 2)
  have rows := polyAllF (P := fun p => rowTest (firstFrame p) (afterFrame p))
    polyRowTest (polyPack hx hw) hw
  have pairs := polyAllF (P := fun v b => allF pairTest b v) (polyAllF polyPairTest A F) hw hw
  exact combine Bool.and (combine Bool.and heads rows) pairs

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have inst : PolyDecodable JobShopSchedulingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      polyDecodable_nat)
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (inst _ x) (polyCheck x w))
  rintro ⟨s, t⟩
  change ((bitDecode (α := JobShopSchedulingInstance)
    (StreamScan.unframeBits (firstFrame (delimit (bitEncode s) ++ bitEncode t)))).isSome &&
    check (StreamScan.unframeBits (firstFrame (delimit (bitEncode s) ++ bitEncode t)))
      (StreamScan.unframeBits (afterFrame (delimit (bitEncode s) ++ bitEncode t)))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode, verify]

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors and three jobs (`J3|n=3|C_max`).**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorJobShopThreeJobs_mem_NP :
    threeProcessorJobShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 33 * (Polynomial.X + Polynomial.C 3) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [threeProcessorJobShopThreeJobsDec, verify, hx]
  | some i =>
    simp only [threeProcessorJobShopThreeJobsDec, verify, hx, Option.isSome_some, Bool.true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hinj, hsep, ha, hd⟩
      have finish := all_finish ha hd
      refine ⟨certificate i σ, ?_, check_complete hx hw σ hinj hsep ha finish⟩
      simpa using certificate_length hx hw finish
    · rintro ⟨w, -, hv⟩
      exact check_sound hx hv

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
