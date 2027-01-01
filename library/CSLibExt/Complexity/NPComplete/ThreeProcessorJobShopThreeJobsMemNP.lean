/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn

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
open Cslib.Complexity.PolyTimeKit Decoded

private abbrev Payload := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- A record gives both the task position and its successor within the job. -/
private structure Row where
  job : ℕ
  pos : ℕ
  next : ℕ
  start : ℕ
  finish : ℕ
  proc : ℕ

private def row (b : Payload) : Row :=
  ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2⟩

/-- Look up the task in the input. Check the processor, arithmetic and deadline, then require
another record for the successor unless this is the last task of its job. -/
private def rowTest (i : JobShopSchedulingInstance) (bs : List Payload) (b : Payload) : Prop :=
  let r := row b
  let job := i.2.1.getD r.job []
  let t := job.getD r.pos (0, 0)
  r.pos < job.length ∧ r.next = r.pos + 1 ∧ r.proc = t.2 ∧ 1 ≤ r.proc ∧ r.proc ≤ 3 ∧
    r.start + t.1 = r.finish ∧ r.finish ≤ i.2.2 ∧
    (r.next = job.length ∨ ∃ c ∈ bs, (row c).job = r.job ∧ (row c).pos = r.next)

/-- On one processor test injectivity and disjointness. On consecutive tasks of a job test
that the processor changes and the earlier task finishes before or at the later start. -/
private def pairTest (b c : Payload) : Prop :=
    ((row b).proc = (row c).proc → (row b).start = (row c).start →
      (row b).job = (row c).job ∧ (row b).pos = (row c).pos) ∧
    ((row b).proc = (row c).proc → (row b).start < (row c).start →
      (row b).finish ≤ (row c).start) ∧
    ((row b).job = (row c).job → (row b).next = (row c).pos →
      (row b).proc ≠ (row c).proc ∧ (row b).finish ≤ (row c).start)

private def check (i : JobShopSchedulingInstance) (bs : List Payload) : Prop :=
  i.1 = 3 ∧ i.2.1.length = 3 ∧ 0 < i.2.2 ∧
  (∀ j ∈ List.range 3, ∃ b ∈ bs, (row b).job = j ∧ (row b).pos = 0) ∧
  (∀ b ∈ bs, rowTest i bs b) ∧ ∀ b ∈ bs, ∀ c ∈ bs, pairTest b c

-- Executable form of the same predicate for the concrete certificate tests.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some bs => @decide (check i bs) (by unfold check rowTest pairTest; infer_instance)
  | _, _ => false

/-! ### Reading accepted records -/

private def Names {i : JobShopSchedulingInstance} (t : Task i) (b : Payload) : Prop :=
  (row b).job = t.1.val ∧ (row b).pos = t.2.val

private theorem rowTest_iff {i : JobShopSchedulingInstance} {bs : List Payload} {b : Payload}
    {t : Task i} (hn : Names t b) : rowTest i bs b ↔
      (row b).next = t.2.val + 1 ∧ (row b).proc = taskProcessor i t ∧
      1 ≤ (row b).proc ∧ (row b).proc ≤ 3 ∧
      (row b).start + taskLength i t = (row b).finish ∧ (row b).finish ≤ i.2.2 ∧
      (t.2.val + 1 = (i.2.1.get t.1).length ∨
        ∃ c ∈ bs, (row c).job = t.1.val ∧ (row c).pos = t.2.val + 1) := by
  have hk : t.2.val < i.2.1[t.1.val].length := t.2.isLt
  simp only [rowTest, hn.1, hn.2, List.getD_eq_getElem _ _ t.1.isLt,
    List.getD_eq_getElem _ _ hk, hk, true_and, taskProcessor, taskLength, List.get_eq_getElem]
  by_cases h : (row b).next = t.2.val + 1 <;> simp [h]

private theorem check_sound {i : JobShopSchedulingInstance} {bs : List Payload} (h : check i bs) :
    RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  obtain ⟨hm, hj, hd, heads, rows, pairs⟩ := h
  have head (j : Fin i.2.1.length) := heads j.val (List.mem_range.mpr (hj ▸ j.isLt))
  have nonempty (j : Fin i.2.1.length) : i.2.1.get j ≠ [] := by
    obtain ⟨b, hb, hjb, -⟩ := head j
    have ht := rows b hb
    intro he
    rw [List.get_eq_getElem] at he
    simp [rowTest, hjb, he] at ht
  -- A record for each first task, and then one for each successor.
  have covers (t : Task i) : ∃ b ∈ bs, Names t b := by
    obtain ⟨j, k, hk⟩ := t
    induction k with
    | zero => exact head j
    | succ k ih =>
      obtain ⟨b, hb, hn⟩ := ih (by omega)
      have hs := ((rowTest_iff hn).mp (rows b hb)).2.2.2.2.2.2
      exact hs.resolve_left (Nat.ne_of_lt hk)
  choose f hf hn using covers
  have facts (t : Task i) := (rowTest_iff (hn t)).mp (rows _ (hf t))
  have pair (t u : Task i) := pairs _ (hf t) _ (hf u)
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

private def record (i : JobShopSchedulingInstance) (σ : Task i → ℕ) (t : Task i) : Payload :=
  (t.1.val, t.2.val, t.2.val + 1, σ t, σ t + taskLength i t, taskProcessor i t)

private theorem row_record (i : JobShopSchedulingInstance) (σ : Task i → ℕ) (t : Task i) :
    row (record i σ t) =
      ⟨t.1.val, t.2.val, t.2.val + 1, σ t, σ t + taskLength i t, taskProcessor i t⟩ := rfl

private def payloads (i : JobShopSchedulingInstance) (σ : Task i → ℕ) : List Payload :=
  (List.ofFn fun j : Fin i.2.1.length =>
    List.ofFn fun k : Fin (i.2.1.get j).length => record i σ ⟨j, k⟩).flatten

private theorem mem_payloads {i : JobShopSchedulingInstance} {σ : Task i → ℕ} {b : Payload} :
    b ∈ payloads i σ ↔ ∃ t, record i σ t = b := by
  simp [payloads, List.mem_flatten, List.mem_ofFn, Sigma.exists]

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

private theorem check_complete {i : JobShopSchedulingInstance}
    (hw : RestrictedWellFormed i) (σ : Task i → ℕ)
    (hinj : ∀ t u, taskProcessor i t = taskProcessor i u → σ t = σ u → t = u)
    (hsep : ∀ t u, taskProcessor i t = taskProcessor i u → σ u < σ t →
      σ u + taskLength i u ≤ σ t)
    (ha : ∀ j (k l : Fin (i.2.1.get j).length), l.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, l⟩)
    (hd : ∀ t, σ t + taskLength i t ≤ i.2.2) : check i (payloads i σ) := by
  have mem (t : Task i) : record i σ t ∈ payloads i σ := mem_payloads.mpr ⟨t, rfl⟩
  refine ⟨hw.2.1, hw.2.2, hw.1.2.2.2.2, ?_, ?_, ?_⟩
  · intro j hj
    let a : Fin i.2.1.length := ⟨j, by rw [hw.2.2]; exact List.mem_range.mp hj⟩
    have hn := List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ a))
    refine ⟨_, mem ⟨a, ⟨0, hn⟩⟩, ?_⟩
    rw [row_record]
    exact ⟨rfl, rfl⟩
  · intro b hb
    obtain ⟨t, rfl⟩ := mem_payloads.mp hb
    have hn : Names t (record i σ t) := by simp [Names, row_record]
    apply (rowTest_iff hn).mpr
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
    rw [pairTest, row_record, row_record]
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

private theorem certificate_length {i : JobShopSchedulingInstance} {σ : Task i → ℕ} {x : List Bool}
    (hx : bitDecode x = some i) (hw : RestrictedWellFormed i)
    (hd : ∀ t, σ t + taskLength i t ≤ i.2.2) :
    (bitEncode (payloads i σ)).length ≤ x.length * (22 * (x.length + 3) + 11) := by
  let n := x.length + 3
  obtain ⟨a, b, hab, -, hb⟩ := decoded_pair_parts hx
  obtain ⟨u, v, huv, hu, hv⟩ := decoded_pair_parts hb
  have hlen := congrArg List.length hab
  simp only [huv, List.length_append, length_delimit] at hlen
  have htotal : (i.2.1.map List.length).sum ≤ x.length :=
    (sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hu).trans (by omega)
  have hD : i.2.2.size ≤ n := by
    have he : decodeNat v = i.2.2 := Option.some.inj hv
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by unfold n; omega)
  refine (length_bitEncode_list_le (m := 11 * n + 5) ?_).trans ?_
  · intro b hb
    obtain ⟨t, rfl⟩ := mem_payloads.mp hb
    have hn : 3 ≤ n := by unfold n; omega
    have hj := (size_le_self t.1.val).trans (t.1.isLt.le.trans (hw.2.2.le.trans hn))
    have hk : t.2.val + 1 ≤ x.length := t.2.isLt.trans_le
      ((List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ t.1))).trans
        htotal)
    have hk₀ := size_le_self t.2.val
    have hk₁ := size_le_self (t.2.val + 1)
    have hs := (Nat.size_le_size ((Nat.le_add_right _ _).trans (hd t))).trans hD
    have hf := (Nat.size_le_size (hd t)).trans hD
    have hp := (size_le_self _).trans ((proc_bounds hw t).2.trans hn)
    simp only [record, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    unfold n at *
    omega
  · have hl : (payloads i σ).length = (i.2.1.map List.length).sum := by
      simp only [payloads, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn,
        List.get_eq_getElem, List.ofFn_getElem_eq_map]
    rw [hl]
    exact Nat.mul_le_mul htotal (by unfold n; omega)

/-! ### Polynomial-time tests on decoded schedules -/

private theorem checkTest : Test (fun z : JobShopSchedulingInstance × List Payload =>
    check z.1 z.2) := by
  have h := Readable.input (Γ := JobShopSchedulingInstance × List Payload)
  have jobs := h.fst.snd.fst
  have bs := h.snd
  unfold check
  apply Test.and (Test.eq h.fst.fst (.const 3))
  apply Test.and (Test.eq jobs.len (.const 3))
  apply Test.and (Test.lt (.const 0) h.fst.snd.snd)
  apply Test.and
  · apply Test.all (Readable.const (List.range 3))
    apply Test.ex bs.lift
    exact (Test.eq Readable.input.snd.fst Readable.input.fst.snd).and
      (Test.eq Readable.input.snd.snd.fst (.const 0))
  have b := (Readable.input (Γ := (JobShopSchedulingInstance × List Payload) × Payload)).snd
  have pos := b.snd.fst
  have next := b.snd.snd.fst
  have start := b.snd.snd.snd.fst
  have finish := b.snd.snd.snd.snd.fst
  have proc := b.snd.snd.snd.snd.snd
  apply Test.and
  · apply Test.all bs
    have job := jobs.lift.get b.fst []
    have task := job.get pos (0, 0)
    unfold rowTest
    apply Test.and (Test.lt pos job.len)
    apply Test.and (Test.eq next (pos.add (.const 1)))
    apply Test.and (Test.eq proc task.snd)
    apply Test.and (Test.le (.const 1) proc)
    apply Test.and (Test.le proc (.const 3))
    apply Test.and (Test.eq (start.add task.fst) finish)
    apply Test.and (Test.le finish h.fst.snd.snd.lift)
    apply Test.or (Test.eq next job.len)
    apply Test.ex bs.lift
    exact (Test.eq Readable.input.snd.fst b.fst.lift).and
      (Test.eq Readable.input.snd.snd.fst next.lift)
  · apply Test.all bs
    apply Test.all bs.lift
    have c := (Readable.input (Γ := ((JobShopSchedulingInstance × List Payload) × Payload) ×
      Payload)).snd
    have same := Test.eq proc.lift c.snd.snd.snd.snd.snd
    have job := Test.eq b.fst.lift c.fst
    have s := c.snd.snd.snd.fst
    have before := Test.le finish.lift s
    exact (same.imp ((Test.eq start.lift s).imp (job.and (Test.eq pos.lift c.snd.fst)))).and
      ((same.imp ((Test.lt start.lift s).imp before)).and
        (job.imp ((Test.eq next.lift c.snd.fst).imp (same.not.and before))))

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors and three jobs (`J3|n=3|C_max`).**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorJobShopThreeJobs_mem_NP :
    threeProcessorJobShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have inst : PolyDecodable JobShopSchedulingInstance := polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list pair)) n)
  have cert : PolyDecodable (List Payload) := polyDecodable_list (polyDecodable_prod n
    (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_prod n pair))))
  refine DecodedInputTests.mem_NP_of_checks (check := check)
    (good := fun i => RestrictedWellFormed i ∧ JobShopSchedulingFeasible i)
    inst cert (Polynomial.X * (22 * (Polynomial.X + 3) + 11)) (fun x => ?_)
    checkTest (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := JobShopSchedulingInstance) x <;>
      simp [threeProcessorJobShopThreeJobsDec, hx]
  · obtain ⟨hw, σ, hinj, hsep, ha, hd⟩ := hg
    have finish := all_finish ha hd
    exact ⟨payloads i σ, check_complete hw σ hinj hsep ha finish,
      by simpa using certificate_length hx hw finish⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
