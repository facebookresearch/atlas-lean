/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.BigOperators

/-!
# Membership in NP for the three-job multiprocessor-task job shop

A certificate lists rows `(j, k, k+1, start, finish)` for the operations. Each job must have a
first row and every nonfinal row must have a successor. The verifier checks every pair of rows,
so choosing any one matching row per operation gives a schedule, even if a certificate contains
duplicates. Only the instance needs a decoder: the five fields of a row are total projections
on bits. The checks use binary comparisons and two-summand SUBSET-SUM tests, never a loop up to
the makespan bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength eligible MPMWellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Job := List (ℕ × List ℕ)

private def jobs (x : Bits) := firstFrame (afterFrame x)
private def deadline (x : Bits) := afterFrame (afterFrame x)
private def job (r : Bits) := firstFrame r
private def pos (r : Bits) := firstFrame (afterFrame r)
private def succPos (r : Bits) := firstFrame (afterFrame (afterFrame r))
private def start (r : Bits) := firstFrame (afterFrame (afterFrame (afterFrame r)))
private def finish (r : Bits) := afterFrame (afterFrame (afterFrame (afterFrame r)))
private def task (x r : Bits) := frameAt (pos r) (frameAt (job r) (jobs x))

private def machinesOK (_ m : Bits) : Bool :=
  decide (0 < decodeNat m) && decide (decodeNat m < 4)

private def opOK (_ p : Bits) : Bool :=
  frameLt [] (afterFrame p) && allF machinesOK [] (afterFrame p)

private def jobOK (_ a : Bits) : Bool := frameLt [] a && allF opOK [] a

private def form (x : Bits) : Bool :=
  decide (decodeNat (firstFrame x) = 3) && frameCountEq (encodeNat 3) (jobs x) &&
    allF jobOK [] (jobs x)

private def present (w j k : Bits) : Bool :=
  anyF (fun c r => decide (decodeNat (job r) = decodeNat (firstFrame c)) &&
    decide (decodeNat (pos r) = decodeNat (afterFrame c))) (delimit j ++ k) w

private def share (a b : Bits) : Bool :=
  anyF (fun ms m => anyF (fun p q => decide (decodeNat p = decodeNat q)) m ms) b a

private def impliesB (a b : Bool) := !a || b
private def leB (a b : Bits) := !decide (decodeNat b < decodeNat a)

private def compatible (x r s : Bits) : Bool :=
  impliesB (decide (decodeNat (job r) = decodeNat (job s)) &&
    decide (decodeNat (succPos r) = decodeNat (pos s))) (leB (finish r) (start s)) &&
  impliesB (!(decide (decodeNat (job r) = decodeNat (job s)) &&
    decide (decodeNat (pos r) = decodeNat (pos s))) &&
    share (afterFrame (task x r)) (afterFrame (task x s)) &&
    decide (0 < decodeNat (firstFrame (task x r))) &&
    decide (0 < decodeNat (firstFrame (task x s))))
    (leB (finish r) (start s) || leB (finish s) (start r))

private def rowOK (x w r : Bits) : Bool :=
  decide (decodeNat (pos r) + 1 = decodeNat (succPos r)) &&
    decide (decodeNat (start r) + decodeNat (firstFrame (task x r)) = decodeNat (finish r)) &&
    leB (finish r) (deadline x) &&
    impliesB (frameLt (succPos r) (frameAt (job r) (jobs x))) (present w (job r) (succPos r)) &&
    allF (fun c s => compatible (firstFrame c) (afterFrame c) s) (delimit x ++ r) w

private def check (x w : Bits) : Bool :=
  present w [] [] && present w (encodeNat 1) [] && present w (encodeNat 2) [] &&
    allF (fun c r => rowOK (firstFrame c) (afterFrame c) r) (delimit x ++ w) w

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := MPMJobShopInstance) p.1).isSome && form p.1 && check p.1 p.2

private theorem natVal {p : Bits} {n : ℕ} (h : bitDecode p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    (h : bitDecode x = some as) {P : Bits → Bits → Bool} {Q : α → Prop}
    (he : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, he b a hb])]
  simp

private theorem form_iff {x : Bits} {i : MPMJobShopInstance} (hx : bitDecode x = some i) :
    form x = true ↔ WellFormed i := by
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  have hj : bitDecode (jobs x) = some i.2.1 := (decode_pair_fields hrest).1
  have hjob : allF jobOK [] (jobs x) = true ↔ ∀ a ∈ i.2.1, a ≠ [] ∧
      ∀ o ∈ a, o.2 ≠ [] ∧ ∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 3 := by
    apply all_iff hj
    intro b a ha
    rw [jobOK, Bool.and_eq_true, frameLt_decode ha, decide_eq_true_eq]
    apply and_congr (List.length_pos_iff (l := a))
    apply all_iff ha
    intro p o ho
    have hms := (decode_pair_fields ho).2
    rw [opOK, Bool.and_eq_true, frameLt_decode hms, decide_eq_true_eq]
    apply and_congr (List.length_pos_iff (l := o.2))
    apply all_iff hms
    intro q m hq
    simp only [machinesOK, natVal hq, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [form, Bool.and_eq_true, decide_eq_true_eq, natVal hm, frameCountEq_decode hj,
    decode_encodeNat, hjob, WellFormed, MPMWellFormed]
  constructor
  · rintro ⟨⟨hm', hn⟩, h⟩
    refine ⟨⟨hm', fun a ha => (h a ha).1, fun a ha o ho => ((h a ha).2 o ho).1, ?_⟩, hn⟩
    rw [hm']
    exact fun a ha o ho => ((h a ha).2 o ho).2
  · rintro ⟨⟨hm', h₁, h₂, h₃⟩, hn⟩
    rw [hm'] at h₃
    exact ⟨⟨hm', hn⟩, fun a ha => ⟨h₁ a ha, fun o ho => ⟨h₂ a ha o ho, h₃ a ha o ho⟩⟩⟩

private theorem share_iff {a b : Bits} {ms ns : List ℕ} (ha : bitDecode a = some ms)
    (hb : bitDecode b = some ns) : share a b = true ↔ ∃ m ∈ ms, m ∈ ns := by
  unfold share
  rw [anyF_decode (Q := fun m => decide (m ∈ ns)) ha (fun p m hp => by
    rw [anyF_decode (Q := fun n => decide (m = n)) hb (fun q n hq => by
      rw [natVal hp, natVal hq])]
    rw [Bool.eq_iff_iff]
    simp)]
  simp

private theorem impliesB_iff (a b : Bool) : impliesB a b = true ↔ (a = true → b = true) := by
  cases a <;> simp [impliesB]

private theorem leB_iff (a b : Bits) : leB a b = true ↔ decodeNat a ≤ decodeNat b := by
  simp [leB]

private def Names (r : Bits) (j k : ℕ) := decodeNat (job r) = j ∧ decodeNat (pos r) = k

private theorem present_iff {w : Bits} {rs : List Bits} (hw : undelimitBlocks w = some rs)
    (j k : Bits) : present w j k = true ↔ ∃ r ∈ rs, Names r (decodeNat j) (decodeNat k) := by
  simp [present, anyF, hw, Names]

variable {x w r s : Bits} {rs : List Bits} {i : MPMJobShopInstance} {t u : Operation i}

private theorem job_decode (hx : bitDecode x = some i) (hr : Names r t.1.val t.2.val) :
    bitDecode (frameAt (job r) (jobs x)) = some (i.2.1.get t.1) := by
  have hj : bitDecode (jobs x) = some i.2.1 := (decode_pair_fields (decode_pair_fields hx).2).1
  simpa [hr.1, List.get_eq_getElem] using frameAt_decode hj
    (j := job r) (hr.1.symm ▸ t.1.isLt)

private theorem task_decode (hx : bitDecode x = some i) (hr : Names r t.1.val t.2.val) :
    decodeNat (firstFrame (task x r)) = opLength i t ∧
      bitDecode (afterFrame (task x r)) = some (eligible i t) := by
  have h : bitDecode (task x r) = some ((i.2.1.get t.1).get t.2) := by
    simpa [task, hr.2, List.get_eq_getElem] using frameAt_decode (job_decode hx hr)
      (j := pos r) (hr.2.symm ▸ t.2.isLt)
  exact ⟨natVal (decode_pair_fields h).1, (decode_pair_fields h).2⟩

private theorem check_iff (hw : undelimitBlocks w = some rs) :
    check x w = true ↔ (∀ j : ℕ, j < 3 → ∃ r ∈ rs, Names r j 0) ∧
      ∀ r ∈ rs, rowOK x w r = true := by
  simp only [check, Bool.and_eq_true, present_iff hw, decode_encodeNat, allF, hw,
    List.all_eq_true, firstFrame_delimit, afterFrame_delimit]
  constructor
  · rintro ⟨⟨⟨h₀, h₁⟩, h₂⟩, h⟩
    refine ⟨fun j hj => ?_, h⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨h, h'⟩
    exact ⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h'⟩

private theorem row_iff (hx : bitDecode x = some i) (hw : undelimitBlocks w = some rs)
    (hr : Names r t.1.val t.2.val) : rowOK x w r = true ↔
      (t.2.val + 1 = decodeNat (succPos r) ∧
      decodeNat (start r) + opLength i t = decodeNat (finish r) ∧
      decodeNat (finish r) ≤ i.2.2 ∧
      (t.2.val + 1 < (i.2.1.get t.1).length → ∃ s ∈ rs, Names s t.1.val (t.2.val + 1)) ∧
      ∀ s ∈ rs, compatible x r s = true) := by
  have hd : decodeNat (deadline x) = i.2.2 :=
    natVal (decode_pair_fields (decode_pair_fields hx).2).2
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, leB_iff, impliesB_iff, hd,
    (task_decode hx hr).1, frameLt_decode (job_decode hx hr), present_iff hw, hr.1, hr.2,
    allF, hw, List.all_eq_true, firstFrame_delimit, afterFrame_delimit, and_assoc]
  exact and_congr_right fun h => by rw [h]

private theorem compatible_iff (hx : bitDecode x = some i) (hr : Names r t.1.val t.2.val)
    (hs : Names s u.1.val u.2.val) (hn : t.2.val + 1 = decodeNat (succPos r)) :
    compatible x r s = true ↔
      (t.1 = u.1 → t.2.val + 1 = u.2.val → decodeNat (finish r) ≤ decodeNat (start s)) ∧
      (t ≠ u → (∃ m ∈ eligible i t, m ∈ eligible i u) → 0 < opLength i t → 0 < opLength i u →
        decodeNat (finish r) ≤ decodeNat (start s) ∨
        decodeNat (finish s) ≤ decodeNat (start r)) := by
  obtain ⟨hp, hm⟩ := task_decode hx hr
  obtain ⟨hq, hl⟩ := task_decode hx hs
  have he : (t.1.val = u.1.val ∧ t.2.val = u.2.val) ↔ t = u := by
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    constructor
    · rintro ⟨h, h'⟩
      obtain rfl : j = j' := Fin.ext h
      rw [show k = k' from Fin.ext h']
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
  simp only [compatible, Bool.and_eq_true, impliesB_iff, leB_iff, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq, hr.1, hs.1, hr.2, hs.2, ← hn,
    hp, hq, share_iff hm hl, he]
  simp only [← Fin.ext_iff, and_imp]

private theorem sound (hx : bitDecode x = some i) (hf : WellFormed i) (hc : check x w = true) :
    MultiprocessorTaskJobShopThreeJobsFeasible i := by
  obtain ⟨rs, hw⟩ : ∃ rs, undelimitBlocks w = some rs := by
    cases h : undelimitBlocks w with
    | none => simp [check, allF, h] at hc
    | some rs => exact ⟨rs, rfl⟩
  obtain ⟨hbase, hrows⟩ := (check_iff hw).mp hc
  have cover (t : Operation i) : ∃ r ∈ rs, Names r t.1.val t.2.val := by
    obtain ⟨j, k, hk⟩ := t
    change ∃ r ∈ rs, Names r j.val k
    induction k with
    | zero => exact hbase j.val (hf.2 ▸ j.isLt)
    | succ k ih =>
      have hk' : k < (i.2.1.get j).length := by omega
      obtain ⟨r, hr, hn⟩ := ih hk'
      exact ((row_iff (t := ⟨j, ⟨k, hk'⟩⟩) hx hw hn).mp (hrows r hr)).2.2.2.1 hk
  choose f hmem hnames using cover
  have hrow (t : Operation i) := (row_iff hx hw (hnames t)).mp (hrows _ (hmem t))
  have hpair (t u : Operation i) :=
    (compatible_iff hx (hnames t) (hnames u) (hrow t).1).mp ((hrow t).2.2.2.2 _ (hmem u))
  refine ⟨fun t => decodeNat (start (f t)), ⟨?_, ?_⟩, ?_⟩
  · intro t u htu hshare hp hq
    rw [(hrow t).2.1, (hrow u).2.1]
    exact (hpair t u).2 htu hshare hp hq
  · intro j k l h
    rw [(hrow ⟨j, k⟩).2.1]
    exact (hpair ⟨j, k⟩ ⟨j, l⟩).1 rfl h.symm
  · intro j k _
    rw [(hrow ⟨j, k⟩).2.1]
    exact (hrow ⟨j, k⟩).2.2.1

/-! ### A short certificate from a schedule -/

private def record (σ : Operation i → ℕ) (t : Operation i) : Bits :=
  delimit (encodeNat t.1.val) ++ (delimit (encodeNat t.2.val) ++
    (delimit (encodeNat (t.2.val + 1)) ++ (delimit (encodeNat (σ t)) ++
      encodeNat (σ t + opLength i t))))

private theorem record_names (σ : Operation i → ℕ) (t : Operation i) :
    Names (record σ t) t.1.val t.2.val := by
  simp [Names, record, job, pos]

private noncomputable def operations (i : MPMJobShopInstance) :=
  (Finset.univ : Finset (Operation i)).toList

private noncomputable def certificate (σ : Operation i → ℕ) : Bits :=
  (((operations i).map (record σ)).map delimit).flatten

private theorem complete (hx : bitDecode x = some i) (hf : WellFormed i)
    {σ : Operation i → ℕ} (hs : IsMPTJobShopSchedule i σ)
    (hb : ∀ t, σ t + opLength i t ≤ i.2.2) : check x (certificate σ) = true := by
  have hw := undelimitBlocks_flatten_delimit ((operations i).map (record σ))
  have member (t : Operation i) : record σ t ∈ (operations i).map (record σ) :=
    List.mem_map_of_mem (by simp [operations])
  apply (check_iff hw).2
  constructor
  · intro j hj
    let a : Fin i.2.1.length := ⟨j, by rw [hf.2]; exact hj⟩
    have ha := hf.1.2.1 _ (i.2.1.get_mem a)
    let t : Operation i := ⟨a, ⟨0, List.length_pos_iff.mpr ha⟩⟩
    exact ⟨_, member t, record_names σ t⟩
  · intro r hr
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    apply (row_iff hx hw (record_names σ t)).2
    have hn : t.2.val + 1 = decodeNat (succPos (record σ t)) := by simp [succPos, record]
    refine ⟨hn, ?_, ?_, ?_, ?_⟩
    · simp [record, start, finish]
    · simpa [record, finish] using hb t
    · intro h
      let u : Operation i := ⟨t.1, ⟨t.2.val + 1, h⟩⟩
      exact ⟨_, member u, record_names σ u⟩
    · intro s hs'
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hs'
      apply (compatible_iff hx (record_names σ t) (record_names σ u) hn).2
      simp only [record, start, finish, afterFrame_delimit, firstFrame_delimit, decode_encodeNat]
      refine ⟨?_, hs.1 t u⟩
      obtain ⟨j, k⟩ := t
      obtain ⟨j', k'⟩ := u
      intro h he
      obtain rfl : j = j' := h
      exact hs.2 j k k' he.symm

private theorem all_finish {σ : Operation i → ℕ} (hs : IsMPTJobShopSchedule i σ)
    (hl : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + opLength i ⟨j, k⟩ ≤ i.2.2) (t : Operation i) : σ t + opLength i t ≤ i.2.2 := by
  obtain ⟨j, k, hk⟩ := t
  let n := (i.2.1.get j).length
  suffices ∀ d : ℕ, ∀ l : Fin n, n = l.val + 1 + d →
      σ ⟨j, l⟩ + opLength i ⟨j, l⟩ ≤ i.2.2 from
    this (n - (k + 1)) ⟨k, hk⟩ (Nat.add_sub_of_le hk).symm
  intro d
  induction d with
  | zero => exact fun l h => hl j l h.symm
  | succ d ih =>
    intro l h
    let m : Fin n := ⟨l.val + 1, by omega⟩
    exact (hs.2 j l m rfl).trans ((Nat.le_add_right _ _).trans (ih m (by dsimp [m]; omega)))

private theorem short (hx : bitDecode x = some i) (hf : WellFormed i)
    {σ : Operation i → ℕ} (hb : ∀ t, σ t + opLength i t ≤ i.2.2) :
    (certificate σ).length ≤ 81 * (x.length + 1) ^ 2 := by
  have hj : bitDecode (jobs x) = some i.2.1 := (decode_pair_fields (decode_pair_fields hx).2).1
  have hd : bitDecode (deadline x) = some i.2.2 := (decode_pair_fields (decode_pair_fields hx).2).2
  have hparts : (jobs x).length ≤ x.length ∧ (deadline x).length ≤ x.length := by
    obtain ⟨m, y, rfl, _, hy⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    obtain ⟨b, d, rfl, _, _⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
    simp only [jobs, deadline, firstFrame_delimit, afterFrame_delimit, List.length_append,
      length_delimit]
    omega
  have hK : i.2.2.size ≤ x.length + 1 := by
    rw [← natVal hd, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (Nat.succ_le_succ hparts.2)
  have hlen (j : Fin i.2.1.length) : (i.2.1.get j).length ≤ x.length := by
    have hsum := sum_le_of_decode (fun a : Job => a.length)
      (fun _ _ h => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h) hj
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Job => a.length)
      (i.2.1.get_mem j))).trans (hsum.trans hparts.1)
  have hcount : (operations i).length ≤ 3 * x.length := by
    simp only [operations, Finset.length_toList, Finset.card_univ, Operation, Fintype.card_sigma,
      Fintype.card_fin]
    simpa [hf.2] using Finset.sum_le_card_nsmul Finset.univ
      (fun j => (i.2.1.get j).length) x.length (fun j _ => hlen j)
  have hrow (t : Operation i) : (delimit (record σ t)).length ≤ 27 * (x.length + 1) := by
    have hsize (a : ℕ) : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
    have hj' := hsize t.1.val
    have hn := t.1.isLt.trans_le (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hj)
    have hk := t.2.isLt.trans_le (hlen t.1)
    have hp := hsize t.2.val
    have hs := hsize (t.2.val + 1)
    have h₁ := (Nat.size_le_size (Nat.le_add_right (σ t) (opLength i t))).trans
      ((Nat.size_le_size (hb t)).trans hK)
    have h₂ := (Nat.size_le_size (hb t)).trans hK
    simp only [record, length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
    omega
  have hlist (l : List (Operation i)) : ((l.map (record σ)).map delimit).flatten.length ≤
      l.length * (27 * (x.length + 1)) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        Nat.succ_mul l.length, Nat.add_comm]
      exact Nat.add_le_add ih (hrow t)
  exact (hlist _).trans ((Nat.mul_le_mul_right _ hcount).trans (by nlinarith))

/-! ### Running the checks in polynomial time -/

open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck ssCheck_encode)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit polyPair)

-- Normalize all three fields: a raw binary payload need not be a canonical encoding.
private theorem polySumTest {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun z => decide (decodeNat (a z) + decodeNat (b z) = decodeNat (c z)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hi : IsPolyTime fun z => encodeSS [decodeNat (a z), decodeNat (b z)] (decodeNat (c z)) := by
    simp only [encodeSS, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  convert (polyPair hi (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
    using 2 with z
  change _ = ssCheck (encodeSS [decodeNat (a z), decodeNat (b z)] (decodeNat (c z))) [true, true]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ssCheck_encode]
  simp [pick]

variable {X W R S : Bits → Bits}

private theorem polyForm (hx : IsPolyTime X) : IsPolyTime fun z => form (X z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have h₀ := polyConst []
  have h₃ := polyConst (encodeNat 3)
  have hm : IsPolyTime fun z => machinesOK (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNatLt h₀ ha) (polyNatLt ha (polyConst (encodeNat 4)))
  have hop : IsPolyTime fun z => opOK (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyFrameLt h₀ (ha.comp ha)) (polyAllF hm h₀ (ha.comp ha))
  have hj : IsPolyTime fun z => jobOK (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyFrameLt h₀ ha) (polyAllF hop h₀ ha)
  have hjs := (hx.comp ha).comp hf
  exact combine Bool.and (combine Bool.and (polyNatEq (hx.comp hf) h₃)
    (polyFrameCountEq h₃ hjs)) (polyAllF hj h₀ hjs)

private theorem polyPresent {J K : Bits → Bits} (hw : IsPolyTime W) (hj : IsPolyTime J)
    (hk : IsPolyTime K) : IsPolyTime fun z => present (W z) (J z) (K z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  unfold present
  apply polyAnyF _ (polyPack hj hk) hw
  exact combine Bool.and (polyNatEq (ha.comp hf) (hf.comp hf))
    (polyNatEq ((ha.comp ha).comp hf) (hf.comp ha))

private theorem polyShare (hr : IsPolyTime R) (hs : IsPolyTime S) :
    IsPolyTime fun z => share (R z) (S z) := by
  unfold share
  apply polyAnyF _ hs hr
  apply polyAnyF _ polyAfterFrame polyFirstFrame
  exact polyNatEq polyFirstFrame polyAfterFrame

private theorem polyCompatible (hx : IsPolyTime X) (hr : IsPolyTime R) (hs : IsPolyTime S) :
    IsPolyTime fun z => compatible (X z) (R z) (S z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have htv {V : Bits → Bits} (hv : IsPolyTime V) : IsPolyTime fun z => task (X z) (V z) :=
    polyFrameAt ((hv.comp ha).comp hf) (polyFrameAt (hv.comp hf) ((hx.comp ha).comp hf))
  have htr := htv hr
  have hts := htv hs
  have hjob := polyNatEq (hr.comp hf) (hs.comp hf)
  have hpos := polyNatEq ((hr.comp ha).comp hf) ((hs.comp ha).comp hf)
  have hnext := polyNatEq (((hr.comp ha).comp ha).comp hf) ((hs.comp ha).comp hf)
  have hr' := ((hr.comp ha).comp ha).comp ha
  have hs' := ((hs.comp ha).comp ha).comp ha
  have hrs := polyNotB (polyNatLt (hs'.comp hf) (hr'.comp ha))
  have hsr := polyNotB (polyNatLt (hr'.comp hf) (hs'.comp ha))
  have hconf := combine Bool.and (polyNotB (combine Bool.and hjob hpos))
    (polyShare (htr.comp ha) (hts.comp ha))
  have hposR := polyNatLt (polyConst []) (htr.comp hf)
  have hposS := polyNatLt (polyConst []) (hts.comp hf)
  exact combine Bool.and (combine impliesB (combine Bool.and hjob hnext) hrs)
    (combine impliesB (combine Bool.and (combine Bool.and hconf hposR) hposS)
      (combine Bool.or hrs hsr))

private theorem polyRow (hx : IsPolyTime X) (hw : IsPolyTime W) (hr : IsPolyTime R) :
    IsPolyTime fun z => rowOK (X z) (W z) (R z) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hj := hr.comp hf
  have hk := (hr.comp ha).comp hf
  have hn := ((hr.comp ha).comp ha).comp hf
  have ht := ((hr.comp ha).comp ha).comp ha
  have hrow := polyFrameAt hj ((hx.comp ha).comp hf)
  have hnext := polySumTest hk (polyConst (encodeNat 1)) hn
  have hadd := polySumTest (ht.comp hf) ((polyFrameAt hk hrow).comp hf) (ht.comp ha)
  have hbound := polyNotB (polyNatLt ((hx.comp ha).comp ha) (ht.comp ha))
  have hcover := combine impliesB (polyFrameLt hn hrow) (polyPresent hw hj hn)
  unfold rowOK
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hnext hadd)
    hbound) hcover) ?_
  apply polyAllF _ (polyPack hx hr) hw
  exact polyCompatible (hf.comp hf) (hf.comp ha) ha

private theorem polyCheck (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun z => check (X z) (W z) := by
  have h₀ := polyConst []
  have hfirst := combine Bool.and (combine Bool.and (polyPresent hw h₀ h₀)
    (polyPresent hw (polyConst (encodeNat 1)) h₀)) (polyPresent hw (polyConst (encodeNat 2)) h₀)
  unfold check
  refine combine Bool.and hfirst ?_
  apply polyAllF _ (polyPack hx hw) hw
  exact polyRow (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
    polyAfterFrame

private theorem polyVerify : IsPolyTime verify := by
  have hd : PolyDecodable MPMJobShopInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
      polyDecodable_nat)
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hd _ hx) (polyForm hx)) (polyCheck hx hw)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h
  rintro ⟨a, b⟩
  have hab : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [hab, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **MULTIPROCESSOR-TASK JOB SHOP JMPT3|n=3|Cmax belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskJobShopThreeJobs_mem_NP :
    multiprocessorTaskJobShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 81 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MPMJobShopInstance) x with
  | none => simp [multiprocessorTaskJobShopThreeJobsDec, hx, verify]
  | some i =>
    simp only [multiprocessorTaskJobShopThreeJobsDec, hx, decide_eq_true_eq, verify,
      Option.isSome_some, Bool.true_and, Bool.and_eq_true, form_iff hx]
    constructor
    · rintro ⟨hf, σ, hs, hl⟩
      have hb := all_finish hs hl
      exact ⟨certificate σ, by simpa using short hx hf hb, hf, complete hx hf hs hb⟩
    · rintro ⟨w, _, hf, hc⟩
      exact ⟨hf, sound hx hf hc⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
