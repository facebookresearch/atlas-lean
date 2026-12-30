/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Weighted completion on two multipurpose machines with unit jobs in chains

Use the makespan language with a loose deadline to certify well-formedness, in particular
that the precedence relation consists of chains. Independently check a schedule in job order.
Each row records a job index, a subtotal before that job, a machine and a start time. Starting
at index zero, the verifier checks the next index and charges each weighted completion to the
increase in subtotal, using the input bound in place of the final subtotal. This works for
zero weights too: the small witness comes from ranking occupied times, not from dividing the
bound by a weight.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (MultipurposeParallelTwoMachinesUnitChainsMakespanInstance
    MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible
    multipurposeParallelTwoMachinesUnitChainsMakespanDec
    multipurposeParallelTwoMachinesUnitChainsMakespan_mem_NP)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := MPMParallelTwoMachinesUnitChainsWeightedCompletionInstance
private abbrev Job := List (ℕ × List ℕ)
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev count (i : Input) := i.1.1.2.1.length
private abbrev bound (i : Input) := i.1.1.2.2
private abbrev BaseOK (i : Input) :=
  MultipurposeParallelTwoMachinesUnitChainsMakespan.WellFormed i.1
private abbrev entry (s : List Row) (j : ℕ) : Row := s.getD j ((0, 0), (0, 0))
private abbrev price (i : Input) (u : ℕ → ℕ × ℕ) (j : ℕ) := i.2.getD j 0 * ((u j).2 + 1)

private def fits (job : Job) (r : Row) : Prop := ∀ o ∈ job, r.2.1 ∈ o.2

private def charge (s : List Row) (K w : ℕ) (r : Row) : Prop :=
  let k := r.1.1 + 1
  let c := r.1.2 + w * (r.2.2 + 1)
  if k < s.length then (entry s k).1.1 = k ∧ c ≤ (entry s k).1.2 else c ≤ K

private def valid (i : Input) (s : List Row) : Prop :=
  (count i = s.length ∧ ∀ j < s.length, fits (i.1.1.2.1.getD j []) (entry s j)) ∧
  (i.2.length = s.length ∧ ∀ j < s.length, charge s (bound i) (i.2.getD j 0) (entry s j)) ∧
  (entry s 0).1.1 = 0 ∧
  (∀ r ∈ s, ∀ q ∈ s, r.2 = q.2 → r.1.1 = q.1.1) ∧
  ∀ e ∈ i.1.2, (entry s e.1).2.2 < (entry s e.2).2.2

private theorem ledger {i : Input} {s : List Row} (h : valid i s) :
    (∀ j < s.length, (entry s j).1.1 = j) ∧
    (∑ j ∈ Finset.range (count i), price i (fun k => (entry s k).2) j) ≤ bound i := by
  let f := price i (fun k => (entry s k).2)
  have inv (j : ℕ) (hj : j ≤ s.length) :
      if j < s.length then (entry s j).1.1 = j ∧
        (∑ k ∈ Finset.range j, f k) ≤ (entry s j).1.2
      else (∑ k ∈ Finset.range j, f k) ≤ bound i := by
    induction j with
    | zero =>
      split
      · exact ⟨h.2.2.1, by simp⟩
      · simp
    | succ j ih =>
      have hj' : j < s.length := hj
      specialize ih hj'.le
      rw [ite_eq_left hj'] at ih
      obtain ⟨idx, le⟩ := ih
      have step := h.2.1.2 j hj'
      unfold charge at step
      simp only [idx] at step
      have le' := Nat.add_le_add_right le (f j)
      rw [Finset.sum_range_succ]
      split
      · rw [ite_eq_left ‹_›] at step
        exact ⟨step.1, le'.trans step.2⟩
      · rw [ite_eq_right ‹_›] at step
        exact le'.trans step
  refine ⟨fun j hj => ?_, ?_⟩
  · have hj' := inv j hj.le
    rw [ite_eq_left hj] at hj'
    exact hj'.1
  · rw [h.1.1]
    simpa only [lt_self_iff_false, ite_false] using inv s.length le_rfl

/-! ### Passing between operations and rows -/

private def operationEquiv {i : Input} (h : BaseOK i) : Fin (count i) ≃ Operation i.1.1 where
  toFun j := ⟨j, ⟨0, by rw [(h.2.1 _ (List.get_mem _ j)).1]; decide⟩⟩
  invFun := Sigma.fst
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    have he : k.val = 0 := by have := (h.2.1 _ (List.get_mem _ j)).1; omega
    exact congrArg (Sigma.mk j) (Fin.ext he.symm)

private theorem unitTime {i : Input} (h : BaseOK i) (t : Operation i.1.1) :
    opLength i.1.1 t = 1 := (h.2.1 _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)

private theorem total {i : Input} (h : BaseOK i) (u : ℕ → ℕ × ℕ) :
    (∑ t : Operation i.1.1, weight i t.1 * ((u t.1.val).2 + opLength i.1.1 t)) =
      ∑ j ∈ Finset.range (count i), price i u j := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (operationEquiv h)
  intro j
  rw [unitTime h]
  rfl

private theorem sound {i : Input} {s : List Row} (hw : BaseOK i) (h : valid i s) :
    WellFormed i ∧ MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  obtain ⟨idx, cost⟩ := ledger h
  have hj (j : Fin (count i)) : j.val < s.length := h.1.1 ▸ j.isLt
  let u := fun j => (entry s j).2
  refine ⟨⟨hw, h.2.1.1.trans h.1.1.symm⟩, fun t => (u t.1.val).1, fun t => (u t.1.val).2,
    ⟨?_, ?_, ?_⟩, ?_, (total hw u).le.trans cost⟩
  · intro t
    have hr := h.1.2 _ (hj t.1)
    rw [List.getD_eq_getElem _ _ t.1.isLt] at hr
    exact hr _ (List.get_mem _ t.2)
  · intro t t' hn hm _ _
    rw [unitTime hw, unitTime hw]
    by_cases ht : (u t.1.val).2 = (u t'.1.val).2
    · have mem (j : Fin (count i)) : entry s j.val ∈ s := by
        rw [entry, List.getD_eq_getElem _ _ (hj j)]
        exact List.getElem_mem _
      have he := h.2.2.2.1 _ (mem t.1) _ (mem t'.1) (Prod.ext hm ht)
      rw [idx _ (hj t.1), idx _ (hj t'.1)] at he
      exact (hn ((operationEquiv hw).symm.injective (Fin.ext he))).elim
    · exact lt_or_gt_of_ne ht
  · intro j k l hk
    have := (hw.2.1 _ (List.get_mem _ j)).1
    omega
  · intro t t' hp
    rw [unitTime hw]
    exact h.2.2.2.2 _ hp

-- Rank the occupied times. A strict inequality between two of them remains strict.
private theorem ranks {n : ℕ} (t : Fin n → ℕ) :
    ∃ b : Fin n → ℕ, (∀ j, b j < n ∧ b j ≤ t j) ∧ ∀ j k, t j < t k → b j < b k := by
  let times := Finset.univ.image t
  let earlier := fun j => times.filter (· < t j)
  have mem (j) : t j ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨fun j => (earlier j).card, fun j => ⟨?_, ?_⟩, fun j k hjk => ?_⟩
  · have h : earlier j ⊂ times := Finset.filter_ssubset.mpr ⟨_, mem j, lt_irrefl _⟩
    exact (Finset.card_lt_card h).trans_le (Finset.card_image_le.trans (by simp))
  · rw [← Finset.card_range (t j)]
    exact Finset.card_le_card fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun sub => ?_⟩
    · obtain ⟨hx, lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, lt.trans hjk⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mem j, hjk⟩))).2

private abbrev loose (i : Input) (D : ℕ) :
    MultipurposeParallelTwoMachinesUnitChainsMakespanInstance :=
  ((i.1.1.1, i.1.1.2.1, D), i.1.2)

private def small (i : Input) (r : Row) : Prop :=
  r.1.1 < count i ∧ r.1.2 ≤ bound i ∧ r.2.1 ≤ 2 ∧ r.2.2 < count i

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible i)
    {D : ℕ} (hd : count i ≤ D) :
    MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible (loose i D) ∧
      ∃ s, valid i s ∧ ∀ r ∈ s, small i r := by
  obtain ⟨a, t, hs, hp, hc⟩ := hf
  let e := operationEquiv hw.1
  obtain ⟨b, hb, mono⟩ := ranks (fun j => t (e j))
  have inc (p q : Operation i.1.1) (h : t p + opLength i.1.1 p ≤ t q) : b p.1 < b q.1 := by
    rw [unitTime hw.1] at h
    apply mono
    change t (e (e.symm p)) < t (e (e.symm q))
    simpa only [Equiv.apply_symm_apply] using (show t p < t q from h)
  have excl (p q : Operation i.1.1) (hn : p ≠ q) (ha : a p = a q) : b p.1 ≠ b q.1 := by
    have pos (r) : 0 < opLength i.1.1 r := by rw [unitTime hw.1]; decide
    exact (hs.2.1 p q hn ha (pos p) (pos q)).elim (fun h => (inc p q h).ne)
      (fun h => (inc q p h).ne')
  constructor
  · refine ⟨a, fun p => b p.1, ⟨hs.1, ?_, ?_⟩, ?_, ?_⟩
    · intro p q hn ha _ _
      change b p.1 + opLength i.1.1 p ≤ b q.1 ∨ b q.1 + opLength i.1.1 q ≤ b p.1
      rw [unitTime hw.1, unitTime hw.1]
      exact lt_or_gt_of_ne (excl p q hn ha)
    · intro j k l hkl
      have := (hw.1.2.1 _ (List.get_mem _ j)).1
      change l.val = k.val + 1 at hkl
      omega
    · intro p q h
      change b p.1 + opLength i.1.1 p ≤ b q.1
      rw [unitTime hw.1]
      exact inc p q (hp p q h)
    · intro p
      change b p.1 + opLength i.1.1 p ≤ D
      rw [unitTime hw.1]
      exact (hb p.1).1.trans_le hd
  let u (j : ℕ) := if h : j < count i then (a (e ⟨j, h⟩), b ⟨j, h⟩) else (0, 0)
  have hu (j : Fin (count i)) : u j.val = (a (e j), b j) := by simp [u]
  let subtotal (j : ℕ) := ∑ k ∈ Finset.range j, price i u k
  have cap (j) (hj : j ≤ count i) : subtotal j ≤ bound i := by
    refine (Finset.sum_le_sum_of_subset (f := price i u) (Finset.range_mono hj)).trans ?_
    rw [← total hw.1]
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) hc
    rw [hu p.1]
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    have h := (hb (e.symm p)).2
    rw [Equiv.apply_symm_apply] at h
    exact h
  let row (j : Fin (count i)) : Row := ((j.val, subtotal j.val), u j.val)
  let s := List.ofFn row
  have len : s.length = count i := List.length_ofFn
  have atRow (j : Fin (count i)) : entry s j.val = row j := by
    rw [entry, List.getD_eq_getElem _ _ (show j.val < s.length by rw [len]; exact j.isLt)]
    exact List.getElem_ofFn _
  refine ⟨s, ⟨⟨len.symm, ?_⟩, ⟨hw.2.trans len.symm, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [len]
    intro j hj
    let k : Fin (count i) := ⟨j, hj⟩
    rw [atRow k, List.getD_eq_getElem _ _ hj]
    intro o ho
    obtain ⟨l, rfl⟩ := List.get_of_mem ho
    have eq : (⟨k, l⟩ : Operation i.1.1) = e k := (e.apply_symm_apply ⟨k, l⟩).symm
    change (u k.val).1 ∈ eligible i.1.1 ⟨k, l⟩
    rw [hu, eq]
    exact hs.1 _
  · rw [len]
    intro j hj
    rw [atRow ⟨j, hj⟩]
    change if j + 1 < s.length then (entry s (j+1)).1.1 = j + 1 ∧
      subtotal j + price i u j ≤ (entry s (j+1)).1.2 else subtotal j + price i u j ≤ bound i
    have succ : subtotal j + price i u j = subtotal (j+1) := (Finset.sum_range_succ _ _).symm
    rw [len, succ]
    split
    · rw [atRow ⟨j+1, ‹_›⟩]
      exact ⟨rfl, le_rfl⟩
    · exact cap _ hj
  · by_cases h : 0 < count i
    · rw [atRow ⟨0, h⟩]
    · rw [entry, List.getD_eq_default _ _ (by omega)]
  · intro r hr q hq he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    change u j.val = u k.val at he
    rw [hu, hu, Prod.mk.injEq] at he
    by_cases h : j = k
    · rw [h]
    · exact (excl _ _ (e.injective.ne h) he.1 he.2).elim
  · intro p h
    obtain ⟨hj, hk⟩ := hw.1.2.2.1.1 p h
    let j : Fin (count i) := ⟨p.1, hj⟩
    let k : Fin (count i) := ⟨p.2, hk⟩
    rw [atRow j, atRow k]
    change (u j.val).2 < (u k.val).2
    rw [hu, hu]
    exact inc _ _ (hp (e j) (e k) h)
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hm := (hw.1.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (e j).2) _ (hs.1 (e j))).2
    rw [hw.1.1.1] at hm
    refine ⟨j.isLt, cap _ j.isLt.le, ?_⟩
    change (u j.val).1 ≤ 2 ∧ (u j.val).2 < count i
    rw [hu]
    exact ⟨hm, (hb j).1⟩

/-! ### Checking the schedule on raw frames -/

private abbrev pack (a b : Bits) := delimit a ++ b
private abbrev readTwo (x : Bits) := (decodeNat (firstFrame x), decodeNat (afterFrame x))
private def readRow (x : Bits) : Row := (readTwo (firstFrame x), readTwo (afterFrame x))
private abbrev jobsAndBound (x : Bits) := afterFrame (firstFrame (firstFrame x))

private def fitsRaw (_ job r : Bits) : Bool :=
  allF (fun m o => anyF (fun a b => decide (decodeNat a = decodeNat b)) m (afterFrame o))
    (firstFrame (afterFrame r)) job

private def chargeRaw (c w r : Bits) : Bool :=
  let s := firstFrame c
  let k := encodeNat ((readRow r).1.1 + 1)
  let cost := (readRow r).1.2 + decodeNat w * ((readRow r).2.2 + 1)
  if frameLt k s then
    decide ((readRow (frameAt k s)).1.1 = decodeNat k) &&
      !decide ((readRow (frameAt k s)).1.2 < cost)
  else !decide (decodeNat (afterFrame c) < cost)

private def separate (r q : Bits) : Bool :=
  !(decide ((readRow r).2.1 = (readRow q).2.1) && decide ((readRow r).2.2 = (readRow q).2.2)) ||
    decide ((readRow r).1.1 = (readRow q).1.1)

private def forward (s e : Bits) : Bool :=
  decide ((readRow (frameAt (firstFrame e) s)).2.2 < (readRow (frameAt (afterFrame e) s)).2.2)

private def checkRows (x s : Bits) : Bool :=
  all2 fitsRaw [] (firstFrame (jobsAndBound x)) s &&
  all2 chargeRaw (pack s (afterFrame (jobsAndBound x))) (afterFrame x) s &&
  decide ((readRow (frameAt [] s)).1.1 = 0) &&
  allF (fun u r => allF separate r u) s s && allF forward s (afterFrame (firstFrame x))

private theorem readTwo_eq {x : Bits} {p : ℕ × ℕ} (h : bitDecode x = some p) : readTwo x = p :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem readRow_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : readRow x = r :=
  Prod.ext (readTwo_eq (decode_pair_fields h).1) (readTwo_eq (decode_pair_fields h).2)

private theorem lookup {y : Bits} {s : List Row} (hy : bitDecode y = some s) (j : Bits) :
    readRow (frameAt j y) = entry s (decodeNat j) := by
  by_cases hj : decodeNat j < s.length
  · rw [entry, List.getD_eq_getElem _ _ hj, readRow_eq (frameAt_decode hy hj)]
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some s at hy
  obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp hy
  have hl := length_eq_of_mapM_eq_some bitDecode hbs
  rw [entry, List.getD_eq_default _ _ (by omega), frameAt, hb]
  change readRow (bs.getD (decodeNat j) []) = _
  rw [List.getD_eq_default _ _ (by omega)]
  rfl

private theorem zipped {α : Type} [BitstringEncoding α] {x y c : Bits}
    {xs : List α} {s : List Row} (hx : bitDecode x = some xs) (hy : bitDecode y = some s)
    (d : α) (Q : α → Row → Prop) {P : Bits → Bits → Bits → Bool}
    (h : ∀ a b v r, bitDecode a = some v → bitDecode b = some r → (P c a b = true ↔ Q v r)) :
    all2 P c x y = true ↔ xs.length = s.length ∧ ∀ j < s.length, Q (xs.getD j d) (entry s j) := by
  classical
  rw [all2_decode (Q := fun v r => decide (Q v r)) hx hy fun a b v r ha hb =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, h a b v r ha hb])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_iff_getElem]
  refine and_congr_right fun hl => forall_congr' fun j => ?_
  by_cases hj : j < s.length
  · have hv : j < xs.length := hl.symm ▸ hj
    have hz : j < (xs.zip s).length := by simp [hl, hj]
    simp only [hz, hj, forall_const, List.getElem_zip, entry, List.getD_eq_getElem _ _ hv,
      List.getD_eq_getElem _ _ hj]
    exact ⟨fun h => h True.intro, fun h _ => h⟩
  · simp [List.length_zip, hl, hj]

private theorem fitsRaw_iff {a b : Bits} {v : Job} {r : Row} (ha : bitDecode a = some v)
    (hb : bitDecode b = some r) : fitsRaw [] a b = true ↔ fits v r := by
  unfold fitsRaw fits
  rw [allF_decode (Q := fun o => decide (r.2.1 ∈ o.2)) ha]
  · simp
  intro p o hp
  rw [anyF_decode (Q := fun m => decide (r.2.1 = m)) (decode_pair_fields hp).2]
  · apply Bool.eq_iff_iff.mpr
    simp
  intro q m hq
  have hm : decodeNat q = m := Option.some.inj hq
  have hr : decodeNat (firstFrame (afterFrame b)) = r.2.1 :=
    congrArg (fun z => z.2.1) (readRow_eq hb)
  rw [hm, hr]

private theorem chargeRaw_iff {a b y z : Bits} {s : List Row} {K w : ℕ} {r : Row}
    (hy : bitDecode y = some s) (hz : bitDecode z = some K)
    (ha : bitDecode a = some w) (hb : bitDecode b = some r) :
    chargeRaw (pack y z) a b = true ↔ charge s K w r := by
  have hw : decodeNat a = w := Option.some.inj ha
  have hk : decodeNat z = K := Option.some.inj hz
  simp only [chargeRaw, pack, firstFrame_delimit, afterFrame_delimit, readRow_eq hb,
    hw, hk, frameLt_decode hy, lookup hy, decode_encodeNat, decide_eq_true_eq, charge]
  split <;> simp [not_lt]

private theorem checkRows_iff {x y : Bits} {i : Input} {s : List Row}
    (hx : bitDecode x = some i) (hy : bitDecode y = some s) :
    checkRows x y = true ↔ valid i s := by
  classical
  obtain ⟨hm, hw⟩ := decode_pair_fields hx
  obtain ⟨hb, he⟩ := decode_pair_fields hm
  obtain ⟨hj, hk⟩ := decode_pair_fields (decode_pair_fields hb).2
  let sep (r : Row) := ∀ q ∈ s, r.2 = q.2 → r.1.1 = q.1.1
  have hs : allF (fun u r => allF separate r u) y y = s.all fun r => decide (sep r) := by
    refine allF_decode hy fun p r hp => ?_
    rw [allF_decode (Q := fun q => decide (r.2 = q.2 → r.1.1 = q.1.1)) hy]
    · apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, decide_eq_true_eq, sep]
    intro t q ht
    apply Bool.eq_iff_iff.mpr
    simp [separate, readRow_eq hp, readRow_eq ht, Prod.ext_iff, imp_iff_not_or]
  have hf : allF forward y (afterFrame (firstFrame x)) = i.1.2.all fun e =>
      decide ((entry s e.1).2.2 < (entry s e.2).2.2) := by
    refine allF_decode he fun p e hp => ?_
    have h₁ : decodeNat (firstFrame p) = e.1 := congrArg Prod.fst (readTwo_eq hp)
    have h₂ : decodeNat (afterFrame p) = e.2 := congrArg Prod.snd (readTwo_eq hp)
    rw [forward, lookup hy, lookup hy, h₁, h₂]
  unfold checkRows
  simp only [Bool.and_eq_true, jobsAndBound, zipped hj hy [] fits (P := fitsRaw)
    (c := []) (fun _ _ _ _ => fitsRaw_iff), zipped hw hy 0 (charge s (bound i))
    (P := chargeRaw) (c := pack y (afterFrame (jobsAndBound x)))
    (fun _ _ _ _ => chargeRaw_iff hy hk), hs, hf, lookup hy, decide_eq_true_eq,
    List.all_eq_true, valid, and_assoc]
  rfl

/-! ### Running time -/

private theorem polyCharge : IsPolyTime fun z => chargeRaw (firstFrame z)
    (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have c := F.comp F
  have r := A.comp A
  have one := polyConst [true]
  have k := polyEncodeAdd ((r.comp F).comp F) one
  have prod := polyEncodeMul (A.comp F) (polyEncodeAdd ((r.comp A).comp A) one)
  have cost := polyEncodeAdd ((r.comp F).comp A) prod
  have nxt := (polyFrameAt k c).comp F
  have check := polyIteB (polyFrameLt k c)
    (combine Bool.and (polyNatEq (nxt.comp F) k) (polyNotB (polyNatLt (nxt.comp A) cost)))
    (polyNotB (polyNatLt (F.comp A) cost))
  convert check using 2 with z
  simp only [Function.comp_apply, decode_encodeNat, show decodeNat [true] = 1 from rfl,
    chargeRaw, readRow, readTwo]
  split <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  · exact and_congr Iff.rfl decide_eq_false_iff_not
  · exact decide_eq_false_iff_not

private theorem polyRows {x s : Bits → Bits} (hx : IsPolyTime x) (hs : IsPolyTime s) :
    IsPolyTime fun z => checkRows (x z) (s z) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have fit : IsPolyTime fun z => fitsRaw (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := by
    apply polyAllF _ (((A.comp A).comp A).comp F) (A.comp F)
    exact polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b)) (polyNatEq F A) F (A.comp A)
  have sep : IsPolyTime fun z => separate (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNotB (combine Bool.and
      (polyNatEq ((F.comp A).comp F) ((A.comp A).comp F))
      (polyNatEq ((F.comp A).comp A) ((A.comp A).comp A))))
      (polyNatEq ((F.comp F).comp F) ((A.comp F).comp F))
  have arcs : IsPolyTime fun z => forward (firstFrame z) (afterFrame z) :=
    polyNatLt (((polyFrameAt (A.comp F) F).comp A).comp A)
      (((polyFrameAt (A.comp A) F).comp A).comp A)
  have data := ((hx.comp F).comp F).comp A
  have eligibleRows := polyAll2 (P := fitsRaw) fit (polyConst []) (data.comp F) hs
  have costs := polyAll2 (P := chargeRaw) polyCharge (polyPack hs (data.comp A)) (hx.comp A) hs
  have start := polyNatEq (((polyFrameAt (polyConst []) hs).comp F).comp F) (polyConst [])
  have disjoint := polyAllF (P := fun u r => allF separate r u)
    (polyAllF (P := separate) sep A F) hs hs
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and eligibleRows costs) start) disjoint) (polyAllF arcs hs ((hx.comp F).comp A))

-- Ending the deadline payload with a one gives a canonical number at least as large as
-- the input length. No arithmetic on the (possibly very large) deadline is needed here.
private def makespanInput (x : Bits) : Bits :=
  pack (pack (firstFrame (firstFrame (firstFrame x)))
    (pack (firstFrame (jobsAndBound x)) (x ++ [true]))) (afterFrame (firstFrame x))

private theorem polyMakespan : IsPolyTime makespanInput := by
  have self : IsPolyTime (id : Bits → Bits) :=
    polyFromRaw (f := unframeBits) (polyBlocks [] (fun b => [b]) (fun _ => [])) unframeBits_encode
  have m := polyFirstFrame.comp polyFirstFrame
  exact polyPack (polyPack (m.comp polyFirstFrame)
    (polyPack ((m.comp polyAfterFrame).comp polyFirstFrame) (polyAppend self (polyConst [true]))))
    (polyFirstFrame.comp polyAfterFrame)

private theorem pack_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {a : α} {b : β} (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    bitDecode (pack x y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp [ha, hb]

private theorem makespan_decode {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    bitDecode (makespanInput x) = some (loose i (decodeNat (x ++ [true]))) := by
  obtain ⟨hm, he⟩ := decode_pair_fields (decode_pair_fields hx).1
  obtain ⟨hn, hd⟩ := decode_pair_fields hm
  exact pack_decode (pack_decode hn (pack_decode (decode_pair_fields hd).1 rfl)) he

private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let y := firstFrame q.2
  let w := afterFrame q.2
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List Row) y).isSome &&
    checkRows q.1 y && decide (w.length ≤ p.eval q.1.length) && V (q.1, w)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hv : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have raw : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp raw
  have cert := polyAfterFrame.comp raw
  have y := cert.comp polyFirstFrame
  have w := cert.comp polyAfterFrame
  have n := polyDecodable_nat
  have pair := polyDecodable_prod n n
  have jobs := polyDecodable_list (polyDecodable_list (polyDecodable_prod n (polyDecodable_list n)))
  have inst : PolyDecodable Input := polyDecodable_prod (polyDecodable_prod
    (polyDecodable_prod n (polyDecodable_prod jobs n)) (polyDecodable_list pair))
    (polyDecodable_list n)
  have rows : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod pair pair)
  have checks := combine Bool.and (combine Bool.and (inst _ x) (rows _ y)) (polyRows x y)
  have size := (polyPair (x.comp (polySize p)) w).comp polyLengthLe
  refine polyFromRaw (combine Bool.and (combine Bool.and checks size) ((polyPair x w).comp hv)) ?_
  rintro ⟨a, b⟩
  have henc : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate, verify]

/-! ### Witness size and correctness -/

open Cslib.Complexity.FramedCNF in
private theorem sizes {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    count i ≤ x.length ∧ (bound i).size ≤ x.length + 1 ∧ count i ≤ decodeNat (x ++ [true]) := by
  have hd := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).1).1).2
  have length : (jobsAndBound x).length ≤ x.length := by
    have := length_frames x
    have := length_frames (firstFrame x)
    have := length_frames (firstFrame (firstFrame x))
    unfold jobsAndBound
    omega
  have hc := (decoded_fst_list_length_le hd).trans length
  have hs := length_normalizeNat_le (afterFrame (jobsAndBound x))
  have hk : decodeNat (afterFrame (jobsAndBound x)) = bound i :=
    Option.some.inj (decode_pair_fields hd).2
  rw [normalizeNat_eq_encode_decode, hk, BinaryNatEncoding.length_encodeNat] at hs
  have big : (decodeNat (x ++ [true])).size = x.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    simp [normalizeNat]
  have hle : (decodeNat (x ++ [true])).size ≤ decodeNat (x ++ [true]) :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have := length_afterFrame_le (jobsAndBound x)
  change count i ≤ x.length at hc
  exact ⟨hc, by omega, by omega⟩

private theorem rows_size {i : Input} {s : List Row} {B : ℕ} (hn : count i ≤ B)
    (hk : (bound i).size ≤ B) (ht : 2 ≤ B) (hs : ∀ r ∈ s, small i r) :
    (bitEncode s).length ≤ s.length * (18 * B + 9) := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons r s ih =>
    obtain ⟨⟨hj, hc, hm, hb⟩, tail⟩ := List.forall_mem_cons.mp hs
    have size (n : ℕ) (h : n ≤ B) : n.size ≤ B :=
      (show n.size ≤ n from Nat.size_le.mpr Nat.lt_two_pow_self).trans h
    have hi := size _ (hj.le.trans hn)
    have hp := (Nat.size_le_size hc).trans hk
    have ha := size _ (hm.trans ht)
    have hs' := size _ (hb.le.trans hn)
    specialize ih tail
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode s).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.succ_mul s.length]
    omega

private noncomputable def allowance (p : Polynomial ℕ) : Polynomial ℕ :=
  let B := Polynomial.X + Polynomial.C 2
  Polynomial.C 2 * (B * (Polynomial.C 18 * B + Polynomial.C 9)) + 1 + p

/-- **`PMPM2|chains; p_i=1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem mpmParallelTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, V, hv, spec⟩ := comp_mem_NP
    multipurposeParallelTwoMachinesUnitChainsMakespan_mem_NP polyMakespan
  refine ⟨allowance p, verify p V, polyVerify p hv, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, hx, verify]
  | some i =>
    specialize spec x
    simp only [Function.comp_apply, multipurposeParallelTwoMachinesUnitChainsMakespanDec,
      makespan_decode hx, decide_eq_true_eq] at spec
    simp only [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨hn, hk, hd⟩ := sizes hx
      obtain ⟨feas, s, ok, hs⟩ := complete hw hf hd
      obtain ⟨w, len, acc⟩ := spec.mp ⟨hw.1, feas⟩
      refine ⟨pack (bitEncode s) w, ?_, ?_⟩
      · let B := x.length + 2
        have hr := rows_size (B := B) (by unfold B; omega) (by unfold B; omega)
          (by unfold B; omega) hs
        have sl : s.length ≤ B := ok.1.1.symm.le.trans (hn.trans (by unfold B; omega))
        have h := hr.trans (Nat.mul_le_mul_right _ sl)
        simp only [pack, List.length_append, length_delimit, allowance, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1) len
      · have hc := (checkRows_iff hx (bitDecode_bitEncode s)).mpr ok
        simp [verify, pack, firstFrame_delimit, afterFrame_delimit, hx, hc, len, acc]
    · rintro ⟨w, -, ha⟩
      cases hy : bitDecode (α := List Row) (firstFrame w) with
      | none => simp [verify, hy] at ha
      | some s =>
        simp only [verify, hx, hy, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq] at ha
        obtain ⟨⟨rows, len⟩, acc⟩ := ha
        exact sound (spec.mpr ⟨_, len, acc⟩).1 ((checkRows_iff hx hy).mp rows)

end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
