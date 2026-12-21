/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.CookLevin
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.OfFn

/-!
# Two-processor no-wait job-shop scheduling belongs to NP

A certificate lists a processor, start and finish for each task, keyed by job and task
indices. Closure under successor in each index guarantees coverage without requiring the list
to be sorted. Pairwise checks enforce consecutive-task constraints and processor conflicts,
including ties at zero-length tasks. The verifier uses `FrameLoop` on the original input and
checks additions by selecting both terms in the SUBSET SUM verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Schedule records -/

/-- `((job, position), processor, start, finish)`. -/
private abbrev Row := (ℕ × ℕ) × ℕ × ℕ × ℕ
private abbrev Instance := JobShopSchedulingInstance

private def Covers (w : List Row) (j k : ℕ) : Prop := ∃ r ∈ w, r.1 = (j, k)

private def Local (i : Instance) (w : List Row) (r : Row) : Prop :=
  let job := i.2.1.getD r.1.1 []
  let task := job.getD r.1.2 (0, 0)
  r.1.1 < i.2.1.length ∧ r.1.2 < job.length ∧ r.2.1 = task.2 ∧
  0 < r.2.1 ∧ r.2.1 ≤ 2 ∧ r.2.2.1 + task.1 = r.2.2.2 ∧ r.2.2.2 ≤ i.2.2 ∧
  (r.1.1 + 1 < i.2.1.length → Covers w (r.1.1 + 1) 0) ∧
  (r.1.2 + 1 < job.length → Covers w r.1.1 (r.1.2 + 1))

private def Compatible (a b : Row) : Prop :=
  (a.1.1 = b.1.1 ∧ a.1.2 + 1 = b.1.2 → a.2.1 ≠ b.2.1 ∧ a.2.2.2 = b.2.2.1) ∧
  (a.2.1 = b.2.1 → (a.2.2.1 = b.2.2.1 → a.1 = b.1) ∧
    (a.2.2.1 < b.2.2.1 → a.2.2.2 ≤ b.2.2.1))

private def Valid (i : Instance) (w : List Row) : Prop :=
  i.1 = 2 ∧ 0 < i.2.2 ∧ (0 < i.2.1.length → Covers w 0 0) ∧
  ∀ a ∈ w, Local i w a ∧ ∀ b ∈ w, Compatible a b

private def entry (i : Instance) (σ : Task i → ℕ) (t : Task i) : Row :=
  ((t.1.val, t.2.val), taskProcessor i t, σ t, σ t + taskLength i t)

private theorem sound {i : Instance} {w : List Row} (h : Valid i w) :
    WellFormed i ∧ TwoProcessorNoWaitJobShopFeasible i := by
  obtain ⟨hm, hd, hfirst, hrows⟩ := h
  have start (j : ℕ) (hj : j < i.2.1.length) : Covers w j 0 := by
    induction j with
    | zero => exact hfirst hj
    | succ j ih =>
      obtain ⟨a, ha, he⟩ := ih (by omega)
      have hl := (hrows a ha).1
      simp only [Local, he] at hl
      obtain ⟨-, -, -, -, -, -, -, moreJobs, -⟩ := hl
      exact moreJobs hj
  have nonempty (j : Fin i.2.1.length) : 0 < (i.2.1.get j).length := by
    obtain ⟨a, ha, he⟩ := start j j.isLt
    have hl := (hrows a ha).1
    simp only [Local, he, List.getD_eq_getElem _ _ j.isLt] at hl
    exact hl.2.1
  have cover (j : Fin i.2.1.length) (k : ℕ) (hk : k < (i.2.1.get j).length) : Covers w j k := by
    induction k with
    | zero => exact start j j.isLt
    | succ k ih =>
      obtain ⟨a, ha, he⟩ := ih (by omega)
      have hl := (hrows a ha).1
      simp only [Local, he, List.getD_eq_getElem _ _ j.isLt] at hl
      obtain ⟨-, -, -, -, -, -, -, -, moreTasks⟩ := hl
      exact moreTasks hk
  have witness (t : Task i) : ∃ s : ℕ, ((t.1.val, t.2.val), taskProcessor i t, s,
      s + taskLength i t) ∈ w ∧ (0 < taskProcessor i t ∧ taskProcessor i t ≤ 2) ∧
      s + taskLength i t ≤ i.2.2 := by
    obtain ⟨⟨p, m, s, e⟩, ha, hp⟩ := cover t.1 t.2 t.2.isLt
    have hl := (hrows _ ha).1
    change p = _ at hp
    subst p
    have hk : t.2.val < i.2.1[t.1.val].length := t.2.isLt
    simp only [Local, List.getD_eq_getElem _ _ t.1.isLt, List.getD_eq_getElem _ _ hk] at hl
    obtain ⟨-, -, rfl, hpos, hle, rfl, hfin, -⟩ := hl
    exact ⟨s, ha, ⟨hpos, hle⟩, hfin⟩
  choose σ hσ using witness
  have pairs (a b : Task i) : Compatible (entry i σ a) (entry i σ b) :=
    (hrows _ (hσ a).1).2 _ (hσ b).1
  have next (j : Fin i.2.1.length) (k k' : Fin (i.2.1.get j).length) (he : k'.val = k.val + 1) :
      σ ⟨j, k'⟩ = σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ :=
    ((pairs ⟨j, k⟩ ⟨j, k'⟩).1 ⟨rfl, he.symm⟩).2.symm
  refine ⟨⟨⟨by omega, ?_, ?_, ?_, hd⟩, hm⟩, σ, ?_, ?_,
    fun j k k' he => (next j k k' he).symm.le, fun j k _ => (hσ ⟨j, k⟩).2.2, next⟩
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact List.length_pos_iff.mp (nonempty j)
  · intro job hj task ht
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    rw [hm]
    exact (hσ ⟨j, k⟩).2.1
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    apply List.isChain_iff_getElem.mpr
    intro k hk
    exact ((pairs ⟨j, ⟨k, by omega⟩⟩ ⟨j, ⟨k + 1, hk⟩⟩).1 ⟨rfl, rfl⟩).1
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp hs
    have he := ((pairs ⟨j, k⟩ ⟨j', k'⟩).2 hp).1 hs
    have ej : j = j' := Fin.ext (congrArg Prod.fst he)
    subst j'
    have ek : k = k' := Fin.ext (congrArg Prod.snd he)
    rw [ek]
  · exact fun a b hp hs => ((pairs b a).2 hp.symm).2 hs

private def certificate (i : Instance) (σ : Task i → ℕ) : List Row :=
  (List.ofFn fun j : Fin i.2.1.length =>
    List.ofFn fun k : Fin (i.2.1.get j).length => entry i σ ⟨j, k⟩).flatten

private theorem mem_certificate {i : Instance} {σ : Task i → ℕ} {r : Row} :
    r ∈ certificate i σ ↔ ∃ t, entry i σ t = r := by
  simp only [certificate, List.mem_flatten, List.mem_ofFn, Sigma.exists]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, h⟩
    exact ⟨j, List.mem_ofFn.mp h⟩
  · rintro ⟨j, k, hk⟩
    exact ⟨_, ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨k, hk⟩⟩

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : TwoProcessorNoWaitJobShopFeasible i) : ∃ σ, Valid i (certificate i σ) := by
  obtain ⟨⟨-, hn, hp, hc, hd⟩, hm⟩ := hw
  obtain ⟨σ, hinj, hsep, -, hlast, hnext⟩ := hf
  let rec deadline (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2 := by
    by_cases h : k.val + 1 = (i.2.1.get j).length
    · exact hlast j k h
    · let k' : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
      rw [← hnext j k k' rfl]
      exact (Nat.le_add_right _ _).trans (deadline j k')
  termination_by (i.2.1.get j).length - k.val
  decreasing_by omega
  have cov (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      Covers (certificate i σ) j k := ⟨_, mem_certificate.mpr ⟨⟨j, k⟩, rfl⟩, rfl⟩
  have start (j : ℕ) (hj : j < i.2.1.length) : Covers (certificate i σ) j 0 :=
    cov ⟨j, hj⟩ ⟨0, List.length_pos_iff.mpr (hn _ (List.get_mem _ _))⟩
  refine ⟨σ, hm, hd, start 0, ?_⟩
  intro a ha
  obtain ⟨⟨j, k⟩, rfl⟩ := mem_certificate.mp ha
  constructor
  · have hproc := hp _ (List.get_mem _ j) _ (List.get_mem _ k)
    rw [hm] at hproc
    have hk : k.val < i.2.1[j.val].length := k.isLt
    simp only [Local, entry, List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ hk]
    exact ⟨j.isLt, k.isLt, rfl, hproc.1, hproc.2, rfl, deadline j k, start _,
      fun h => cov j ⟨k.val + 1, h⟩⟩
  · intro b hb
    obtain ⟨⟨l, m⟩, rfl⟩ := mem_certificate.mp hb
    constructor
    · rintro ⟨hj, hk⟩
      have he : j = l := Fin.ext hj
      subst l
      change k.val + 1 = m.val at hk
      refine ⟨?_, (hnext j k m hk.symm).symm⟩
      have h := List.isChain_iff_getElem.mp (hc _ (List.get_mem _ j)) k.val (by omega)
      simpa only [entry, taskProcessor, List.get_eq_getElem, ← hk] using h
    · intro he
      exact ⟨fun hs => congrArg (fun t => (t.1.val, t.2.val)) (hinj _ _ he hs),
        hsep _ _ he.symm⟩

/-! ### Certificate length -/

private theorem certificate_length (i : Instance) (σ : Task i → ℕ) :
    (certificate i σ).length = (i.2.1.map List.length).sum := by
  simp only [certificate, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn,
    List.get_eq_getElem, List.ofFn_getElem_eq_map]

private theorem encode_bound (w : List Row) (n : ℕ)
    (h : ∀ r ∈ w, r.1.1.size ≤ n ∧ r.1.2.size ≤ n ∧ r.2.1.size ≤ n ∧
      r.2.2.1.size ≤ n ∧ r.2.2.2.size ≤ n) :
    (bitEncode w).length ≤ w.length * (22 * n + 11) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons r w ih =>
    have hr := h r (by simp)
    have hw := ih fun s hs => h s (by simp [hs])
    change (delimit (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      bitEncode r.2.2)) ++ bitEncode w).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem short {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    {σ : Task i → ℕ} (hv : Valid i (certificate i σ)) :
    (bitEncode (certificate i σ)).length ≤ x.length * (22 * (x.length + 2) + 11) := by
  obtain ⟨m, jobs, d⟩ := i
  obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hx
  obtain ⟨u, v, rfl, hu, hvd⟩ := decoded_pair_parts hb
  have hc := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hu
  have hj := decoded_list_length_le hu
  have hd : d.size ≤ v.length + 1 := by
    have e : decodeNat v = d := Option.some.inj hvd
    rw [← e, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
  apply le_trans (encode_bound _ _ ?_) (Nat.mul_le_mul_right _ ?_)
  · intro r hr
    have hl := (hv.2.2.2 r hr).1
    simp only [Local] at hl
    obtain ⟨h₁, h₂, -, -, hp, he, hf, -⟩ := hl
    change r.1.1 < jobs.length at h₁
    change r.1.2 < (jobs.getD r.1.1 []).length at h₂
    rw [List.getD_eq_getElem _ _ h₁] at h₂
    have hk := List.single_le_sum (l := jobs.map List.length) (fun _ _ => Nat.zero_le _)
      jobs[r.1.1].length (List.mem_map_of_mem (List.getElem_mem h₁))
    have hs : r.2.2.1 ≤ d := (Nat.le_add_right _ _).trans (he.le.trans hf)
    have hss := Nat.size_le_size hs
    have hfs := Nat.size_le_size (show r.2.2.2 ≤ d from hf)
    have hps := Nat.size_le_size hp
    have hjs : r.1.1.size ≤ r.1.1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hks : r.1.2.size ≤ r.1.2 := Nat.size_le.mpr Nat.lt_two_pow_self
    have htwo : Nat.size 2 = 2 := by decide
    simp only [List.length_append, length_delimit]
    omega
  · rw [certificate_length]
    simp only [List.length_append, length_delimit]
    omega

/-! ### Verification on bit strings -/

private abbrev Bits := List Bool

private def readRow (r : Bits) : Row :=
  let idx := firstFrame r
  let rest := afterFrame r
  ((decodeNat (firstFrame idx), decodeNat (afterFrame idx)), decodeNat (firstFrame rest),
    decodeNat (firstFrame (afterFrame rest)), decodeNat (afterFrame (afterFrame rest)))

private theorem readRow_eq {r : Bits} {a : Row} (h : bitDecode r = some a) : readRow r = a := by
  obtain ⟨hi, hr⟩ := decode_pair_fields h
  obtain ⟨hj, hk⟩ := decode_pair_fields hi
  obtain ⟨hp, ht⟩ := decode_pair_fields hr
  obtain ⟨hs, he⟩ := decode_pair_fields ht
  exact Prod.ext (Prod.ext (Option.some.inj hj) (Option.some.inj hk))
    (Prod.ext (Option.some.inj hp) (Prod.ext (Option.some.inj hs) (Option.some.inj he)))

private def impliesB (x y : Bool) := !x || y

private theorem impliesB_true (x y : Bool) : impliesB x y = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> decide

private def pairTest (r s : Bits) : Bool :=
  let a := readRow r
  let b := readRow s
  impliesB (decide (a.1.1 = b.1.1) && decide (a.1.2 + 1 = b.1.2))
      (!decide (a.2.1 = b.2.1) && decide (a.2.2.2 = b.2.2.1)) &&
    impliesB (decide (a.2.1 = b.2.1))
      (impliesB (decide (a.2.2.1 = b.2.2.1))
        (decide (a.1.1 = b.1.1) && decide (a.1.2 = b.1.2)) &&
       impliesB (decide (a.2.2.1 < b.2.2.1)) (decide (a.2.2.2 ≤ b.2.2.1)))

private def nextJob (r s : Bits) : Bool :=
  decide ((readRow r).1.1 + 1 = (readRow s).1.1) && decide (0 = (readRow s).1.2)

private def nextTask (r s : Bits) : Bool :=
  decide ((readRow r).1.1 = (readRow s).1.1) && decide ((readRow r).1.2 + 1 = (readRow s).1.2)

private def initial (_ctx s : Bits) : Bool :=
  decide (0 = (readRow s).1.1) && decide (0 = (readRow s).1.2)

private def rowTest (ctx r : Bits) : Bool :=
  let jobs := firstFrame (firstFrame ctx)
  let d := afterFrame (firstFrame ctx)
  let w := afterFrame ctx
  let j := firstFrame (firstFrame r)
  let k := afterFrame (firstFrame r)
  let job := frameAt j jobs
  let task := frameAt k job
  let a := readRow r
  frameLt j jobs && frameLt k job && decide (a.2.1 = decodeNat (afterFrame task)) &&
    decide (0 < a.2.1) && decide (a.2.1 ≤ 2) &&
    decide (a.2.2.1 + decodeNat (firstFrame task) = a.2.2.2) && decide (a.2.2.2 ≤ decodeNat d) &&
    impliesB (frameLt j (afterFrame jobs)) (anyF nextJob r w) &&
    impliesB (frameLt k (afterFrame job)) (anyF nextTask r w) && allF pairTest r w

private def raw (x w : Bits) : Bool :=
  let jobs := firstFrame (afterFrame x)
  decide (decodeNat (firstFrame x) = 2) && decide (0 < decodeNat (afterFrame (afterFrame x))) &&
    impliesB (frameLt [] jobs) (anyF initial [] w) && allF rowTest (delimit (afterFrame x) ++ w) w

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := List Row) q.2).isSome && raw q.1 q.2

private theorem decode_tail {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (h : bitDecode x = some xs) : bitDecode (afterFrame x) = some xs.tail := by
  by_cases hx : x = []
  · subst x
    have he : bitDecode (α := List α) [] = some [] := rfl
    rw [he] at h
    cases h
    rfl
  cases hu : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none hx hu] at h; contradiction
  | some pr =>
    obtain ⟨p, q⟩ := pr
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu] at h ⊢
    rw [decode_list_delimit] at h
    obtain ⟨_, -, hh⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hq, rfl⟩ := Option.map_eq_some_iff.mp hh
    rw [afterFrame_delimit]
    exact hq

private theorem someRow {w : Bits} {W : List Row} (hw : bitDecode w = some W)
    (P : Bits → Bits → Bool) (c : Bits) (j k : ℕ)
    (h : ∀ s, P c s = (decide (j = (readRow s).1.1) && decide (k = (readRow s).1.2))) :
    anyF P c w = true ↔ Covers W j k := by
  rw [anyF_decode (Q := fun a => decide (a.1 = (j, k))) hw]
  · simp only [List.any_eq_true, decide_eq_true_eq, Covers]
  · intro s a ha
    rw [h, readRow_eq ha, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq, eq_comm (a := a.1), Prod.ext_iff]

private theorem pairs_iff {w : Bits} {W : List Row} (hw : bitDecode w = some W)
    (r : Bits) : allF pairTest r w = true ↔ ∀ b ∈ W, Compatible (readRow r) b := by
  classical
  rw [allF_decode (Q := fun b => decide (Compatible (readRow r) b)) hw]
  · simp
  · intro s b hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [pairTest, readRow_eq hb, Compatible, Bool.and_eq_true, impliesB_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Prod.ext_iff, ne_eq]

private theorem rowTest_iff {u w : Bits} {jobs : List (List (ℕ × ℕ))} {d : ℕ}
    {W : List Row} (hu : bitDecode u = some (jobs, d)) (hw : bitDecode w = some W) (r : Bits) :
    rowTest (delimit u ++ w) r = true ↔
      Local (2, jobs, d) W (readRow r) ∧ ∀ b ∈ W, Compatible (readRow r) b := by
  obtain ⟨hj, hd⟩ := decode_pair_fields hu
  have ed : decodeNat (afterFrame u) = d := Option.some.inj hd
  let j := firstFrame (firstFrame r)
  let k := afterFrame (firstFrame r)
  have ej : (readRow r).1.1 = decodeNat j := rfl
  have ek : (readRow r).1.2 = decodeNat k := rfl
  have nj := someRow hw nextJob r (decodeNat j + 1) 0 (fun _ => rfl)
  have nk := someRow hw nextTask r (decodeNat j) (decodeNat k + 1) (fun _ => rfl)
  simp only [rowTest, firstFrame_delimit, afterFrame_delimit, Local, Bool.and_eq_true,
    impliesB_true, frameLt_decode hj, frameLt_decode (decode_tail hj), decide_eq_true_eq,
    nj, nk, pairs_iff hw, ed, ej, ek, List.length_tail, Nat.lt_sub_iff_add_lt, and_assoc]
  by_cases h₁ : decodeNat j < jobs.length
  · have ha := frameAt_decode hj h₁
    rw [List.getD_eq_getElem _ _ h₁, frameLt_decode ha, frameLt_decode (decode_tail ha)]
    by_cases h₂ : decodeNat k < jobs[decodeNat j].length
    · obtain ⟨hl, hp⟩ := decode_pair_fields (frameAt_decode ha h₂)
      have el : decodeNat _ = _ := Option.some.inj hl
      have ep : decodeNat _ = _ := Option.some.inj hp
      rw [List.getD_eq_getElem _ _ h₂, el, ep]
      simp only [decide_eq_true_eq, List.length_tail, Nat.lt_sub_iff_add_lt]
      rfl
    · simp [h₂, k]
  · simp [h₁, j]

private theorem verify_iff {x w : Bits} {i : Instance} {W : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some W) : verify (x, w) = true ↔ Valid i W := by
  classical
  obtain ⟨m, jobs, d⟩ := i
  obtain ⟨hm, hu⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields hu
  have em : decodeNat (firstFrame x) = m := Option.some.inj hm
  have ed : decodeNat (afterFrame (afterFrame x)) = d := Option.some.inj hd
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, em, ed, Bool.and_eq_true,
    impliesB_true, frameLt_decode hj, decide_eq_true_eq, someRow hw initial [] 0 0 (fun _ => rfl),
    Valid, and_assoc]
  rw [allF_decode (Q := fun a => decide (Local (m, jobs, d) W a ∧ ∀ b ∈ W, Compatible a b)) hw]
  · simp [show decodeNat [] = 0 from rfl]
  · intro r a ha
    rw [Bool.eq_iff_iff, decide_eq_true_eq, rowTest_iff hu hw, readRow_eq ha]
    rfl

/-! ### Polynomial running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyImplies {p q : Bits → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => impliesB (p s) (q s) := combine Bool.or (polyNotB hp) hq

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  simpa only [← decide_not, not_lt] using polyNotB (polyNatLt hb ha)

/-- Check the sum after normalising all three payloads, even for noncanonical inputs. -/
private theorem polyAddEq {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have h := StreamScan.polyAppend ((hc.comp hn).comp StreamScan.polyDelimit)
    (StreamScan.polyAppend ((ha.comp hn).comp StreamScan.polyDelimit)
      ((hb.comp hn).comp StreamScan.polyDelimit))
  have ht := (StreamScan.polyPair h (polyConst [true, true])).comp isPolyTime_ssCheck
  convert ht using 2 with s
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  have he := SSVerify.ssCheck_encode [decodeNat (a s), decodeNat (b s)] (decodeNat (c s))
    [true, true]
  simpa [encodeSS, SSVerify.pick] using he.symm

private theorem polyPairTest : IsPolyTime fun s => pairTest (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have ja := (f.comp f).comp f
  have ka := (f.comp f).comp g
  have pa := (f.comp g).comp f
  have sa := ((f.comp g).comp g).comp f
  have ea := ((f.comp g).comp g).comp g
  have jb := (g.comp f).comp f
  have kb := (g.comp f).comp g
  have pb := (g.comp g).comp f
  have sb := ((g.comp g).comp g).comp f
  exact combine Bool.and
    (polyImplies (combine Bool.and (polyNatEq ja jb) (polyAddEq ka (polyConst [true]) kb))
      (combine Bool.and (polyNotB (polyNatEq pa pb)) (polyNatEq ea sb)))
    (polyImplies (polyNatEq pa pb) (combine Bool.and
      (polyImplies (polyNatEq sa sb) (combine Bool.and (polyNatEq ja jb) (polyNatEq ka kb)))
      (polyImplies (polyNatLt sa sb) (polyLe ea sb))))

private theorem polyRowTest : IsPolyTime fun s => rowTest (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hj := (g.comp f).comp f
  have hk := (g.comp f).comp g
  have hp := (g.comp g).comp f
  have hs := ((g.comp g).comp g).comp f
  have he := ((g.comp g).comp g).comp g
  have jobs := (f.comp f).comp f
  have hd := (f.comp f).comp g
  have hw := f.comp g
  have job := polyFrameAt hj jobs
  have task := polyFrameAt hk job
  have nj : IsPolyTime fun s => nextJob (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAddEq ((f.comp f).comp f) (polyConst [true]) hj)
      (polyNatEq (polyConst []) hk)
  have nk : IsPolyTime fun s => nextTask (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq ((f.comp f).comp f) hj)
      (polyAddEq ((f.comp f).comp g) (polyConst [true]) hk)
  have idx := combine Bool.and (polyFrameLt hj jobs) (polyFrameLt hk job)
  have matchProc := combine Bool.and idx (polyNatEq hp (task.comp g))
  have proc := combine Bool.and (combine Bool.and matchProc (polyNatLt (polyConst []) hp))
    (polyLe hp (polyConst [false, true]))
  have times := combine Bool.and (combine Bool.and proc (polyAddEq hs (task.comp f) he))
    (polyLe he hd)
  have moreJobs := polyImplies (polyFrameLt hj (jobs.comp g)) (polyAnyF nj g hw)
  have moreTasks := polyImplies (polyFrameLt hk (job.comp g)) (polyAnyF nk g hw)
  exact combine Bool.and (combine Bool.and (combine Bool.and times moreJobs) moreTasks)
    (polyAllF polyPairTest g hw)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := f.comp hu
  have w := g.comp hu
  have n := polyDecodable_nat
  have inst : PolyDecodable Instance := polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_prod n n))) n)
  have cert : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod (polyDecodable_prod n n) (polyDecodable_prod n (polyDecodable_prod n n)))
  have h₀ : IsPolyTime fun s => initial (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyConst []) ((g.comp f).comp f))
      (polyNatEq (polyConst []) ((g.comp f).comp g))
  have header := combine Bool.and (polyNatEq (x.comp f) (polyConst [false, true]))
    (polyNatLt (polyConst []) ((x.comp g).comp g))
  have first := polyImplies (polyFrameLt (polyConst []) ((x.comp g).comp f))
    (polyAnyF h₀ (polyConst []) w)
  have rows := polyAllF polyRowTest (polyPack (x.comp g) w) w
  have check := combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    (combine Bool.and (combine Bool.and header first) rows)
  refine polyFromRaw check ?_
  rintro ⟨a, b⟩
  have hab : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [hab, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, raw]
  rfl

/-- **TWO-PROCESSOR NO-WAIT JOB-SHOP SCHEDULING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitJobShop_mem_NP :
    twoProcessorNoWaitJobShopDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (22 * (Polynomial.X + 2) + 11), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoProcessorNoWaitJobShopDec, hx, verify]
  | some i =>
    simp only [twoProcessorNoWaitJobShopDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, hv⟩ := complete hw hf
      exact ⟨bitEncode (certificate i σ), by simpa using short hx hv,
        (verify_iff hx (bitDecode_bitEncode _)).mpr hv⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at h
      | some W => exact sound ((verify_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop
