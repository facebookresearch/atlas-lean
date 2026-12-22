/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for two-processor fixed allocation with total completion time

In input order, record the start, finish, running sum of finishes and processor code of
one task per row. A zip with the input checks the rows; a zip with a shifted copy checks
the running sums. Positive durations make those sums strictly increasing, so they also
identify the tasks in a double loop checking conflicts. Both additions are verified by
selecting both summands in the binary SUBSET-SUM verifier.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Inst := TwoProcessorFixedAllocationTotalCompletionInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev pad : Row := (0, 0, 0, 0)
private abbrev start (r : Row) := r.1
private abbrev finish (r : Row) := r.2.1
private abbrev total (r : Row) := r.2.2.1
private abbrev code (r : Row) := r.2.2.2
private abbrev row (rs : List Row) (j : ℕ) := rs.getD j pad
private abbrev running (rs : List Row) (j : ℕ) := total (row (pad :: rs) j)

/-! ### Processor codes: `0` and `1` for singletons, `2` for both -/

private def Alloc (l : List ℕ) (m : ℕ) : Prop :=
  (m < 2 ∧ l = [m]) ∨ (m = 2 ∧ (l = [0, 1] ∨ l = [1, 0]))

private theorem alloc_exists {l : List ℕ} (hne : l ≠ []) (hd : l.Nodup)
    (hb : ∀ k ∈ l, k < 2) : ∃ m, Alloc l m := by
  match l with
  | [] => contradiction
  | [a] => exact ⟨a, .inl ⟨hb a (by simp), rfl⟩⟩
  | [a, b] =>
    refine ⟨2, .inr ⟨rfl, ?_⟩⟩
    simp at hb hd ⊢
    omega
  | a :: b :: c :: t =>
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hc := hb c (by simp)
    simp at hd
    omega

private theorem alloc_valid {l : List ℕ} {m : ℕ} (h : Alloc l m) :
    l ≠ [] ∧ l.Nodup ∧ ∀ k ∈ l, k < 2 := by
  rcases h with ⟨hm, rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp_all

private theorem common_iff {l l' : List ℕ} {m n : ℕ} (h : Alloc l m) (h' : Alloc l' n) :
    (∃ k ∈ l, k ∈ l') ↔ m = 2 ∨ n = 2 ∨ m = n := by
  rcases h with ⟨hm, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases h' with ⟨hn, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp <;> omega

private def Valid (t : ℕ × List ℕ) (r : Row) : Prop :=
  0 < t.1 ∧ start r + t.1 = finish r ∧ Alloc t.2 (code r)

-- At the end the sentinel has zero finish, impossible for a genuine row.
private def Step (K : ℕ) (a b : Row) : Prop :=
  if finish b = 0 then total a ≤ K else total a + finish b = total b

private def Compatible (a b : Row) : Prop :=
  total a = total b ∨ ¬(code a = 2 ∨ code b = 2 ∨ code a = code b) ∨
    finish a ≤ start b ∨ finish b ≤ start a

private def Pass (i : Inst) (rs : List Row) : Prop :=
  (i.1.length = rs.length ∧ ∀ j (hj : j < i.1.length), Valid i.1[j] (row rs j)) ∧
  (∀ j, j ≤ rs.length → Step i.2 (row (pad :: rs) j) (row rs j)) ∧
  ∀ a ∈ rs, ∀ b ∈ rs, Compatible a b

private def costs (rs : List Row) (n : ℕ) := ∑ j ∈ Finset.range n, finish (row rs j)

private theorem running_eq {i : Inst} {rs : List Row} (h : Pass i rs) (n : ℕ)
    (hn : n ≤ rs.length) : running rs n = costs rs n := by
  induction n with
  | zero => simp [costs, running, row, pad, total]
  | succ n ih =>
    have hrow := h.1.2 n (by rw [h.1.1]; exact hn)
    have hpos : finish (row rs n) ≠ 0 := by
      rw [← hrow.2.1]
      exact (Nat.add_pos_right _ hrow.1).ne'
    have hs := h.2.1 n (by omega)
    rw [Step, ite_eq_right hpos] at hs
    change total (row rs n) = ∑ j ∈ Finset.range (n + 1), finish (row rs j)
    rw [← hs, Finset.sum_range_succ]
    exact congrArg (· + finish (row rs n)) (ih (by omega))

private theorem total_lt {i : Inst} {rs : List Row} (h : Pass i rs) {j k : ℕ}
    (hjk : j < k) (hk : k < i.1.length) : total (row rs j) < total (row rs k) := by
  have hrow := h.1.2 k hk
  have hp : 0 < finish (row rs k) := by rw [← hrow.2.1]; exact Nat.add_pos_right _ hrow.1
  rw [h.1.1] at hk
  change running rs (j + 1) < running rs (k + 1)
  rw [running_eq h _ (by omega), running_eq h _ hk, costs, costs, Finset.sum_range_succ _ k]
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.range_mono hjk))
    (Nat.lt_add_of_pos_right hp)

private theorem cost_bound {i : Inst} {rs : List Row} (h : Pass i rs) :
    costs rs rs.length ≤ i.2 := by
  have hs := h.2.1 rs.length le_rfl
  rw [← running_eq h _ le_rfl]
  have he : row rs rs.length = pad := List.getD_eq_default _ _ le_rfl
  rw [Step, he, ite_eq_left rfl] at hs
  exact hs

private theorem sound {i : Inst} {rs : List Row} (h : Pass i rs) :
    WellFormed i ∧ TwoProcessorFixedAllocationTotalCompletionFeasible i := by
  have hv (j : Fin i.1.length) : Valid (i.1.get j) (row rs j) := h.1.2 j j.isLt
  have hm (j : Fin i.1.length) : row rs j ∈ rs := by
    have hj : j.val < rs.length := h.1.1 ▸ j.isLt
    rw [row, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  refine ⟨?_, fun j => start (row rs j), ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact ⟨(h.1.2 j hj).1, alloc_valid (h.1.2 j hj).2.2⟩
  · intro j k hne hc
    rw [(hv j).2.1, (hv k).2.1]
    rcases h.2.2 _ (hm j) _ (hm k) with he | hd | hsep
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hj | hk
      · exact (ne_of_lt (total_lt h hj k.isLt) he).elim
      · exact (ne_of_lt (total_lt h hk j.isLt) he.symm).elim
    · exact (hd ((common_iff (hv j).2.2 (hv k).2.2).mp hc)).elim
    · exact hsep
  · calc
      _ = ∑ j : Fin i.1.length, finish (row rs j) :=
        Finset.sum_congr rfl fun j _ => (hv j).2.1
      _ = costs rs i.1.length := Fin.sum_univ_eq_sum_range (fun j => finish (row rs j)) _
      _ ≤ i.2 := by rw [h.1.1]; exact cost_bound h

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : TwoProcessorFixedAllocationTotalCompletionFeasible i) : ∃ rs, Pass i rs := by
  obtain ⟨s, hdis, hsum⟩ := hf
  have hex (j : Fin i.1.length) : ∃ m, Alloc (i.1.get j).2 m := by
    have ht := hw _ (List.get_mem i.1 j)
    exact alloc_exists ht.2.1 ht.2.2.1 ht.2.2.2
  choose m hm using hex
  let f (n : ℕ) := if hn : n < i.1.length then s ⟨n, hn⟩ + i.1[n].1 else 0
  let r (j : Fin i.1.length) : Row := (s j, f j, ∑ k ∈ Finset.range (j.val + 1), f k, m j)
  let rs := List.ofFn r
  have hl : rs.length = i.1.length := List.length_ofFn
  have hr (j : ℕ) (hj : j < i.1.length) : row rs j = r ⟨j, hj⟩ := by
    rw [row, List.getD_eq_getElem _ _ (show j < rs.length by omega)]
    exact List.getElem_ofFn _
  have hfin (j : Fin i.1.length) : finish (r j) = s j + (i.1.get j).1 := by
    simp [r, finish, f, j.isLt]
  have hrun (j : ℕ) (hj : j ≤ rs.length) : running rs j = ∑ k ∈ Finset.range j, f k := by
    cases j with
    | zero => simp [running, row, pad, total]
    | succ j =>
      change total (row rs j) = _
      rw [hr j (by omega)]
  refine ⟨rs, ⟨hl.symm, ?_⟩, ?_, ?_⟩
  · intro j hj
    rw [hr j hj]
    exact ⟨(hw _ (List.getElem_mem hj)).1, (hfin ⟨j, hj⟩).symm, hm _⟩
  · intro j hj
    rcases hj.eq_or_lt with rfl | hj'
    · have he : row rs rs.length = pad := List.getD_eq_default _ _ le_rfl
      rw [Step, he, ite_eq_left rfl]
      change running rs rs.length ≤ i.2
      rw [hrun _ le_rfl, hl, ← Fin.sum_univ_eq_sum_range]
      simpa [f] using hsum
    · have hjn : j < i.1.length := by omega
      have hp : 0 < f j := by
        rw [show f j = _ from hfin ⟨j, hjn⟩]
        exact Nat.add_pos_right _ (hw _ (List.getElem_mem hjn)).1
      rw [Step, hr j hjn, ite_eq_right hp.ne']
      change running rs j + f j = ∑ k ∈ Finset.range (j + 1), f k
      rw [hrun j hj, Finset.sum_range_succ]
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    by_cases he : j = k
    · exact .inl (by rw [he])
    right
    by_cases hc : m j = 2 ∨ m k = 2 ∨ m j = m k
    · right
      rw [hfin j, hfin k]
      exact hdis j k he ((common_iff (hm j) (hm k)).mpr hc)
    · exact .inl hc

/-! ### The verifier on raw strings -/

private abbrev Bits := List Bool
private abbrev st (x : Bits) := firstFrame x
private abbrev en (x : Bits) := firstFrame (afterFrame x)
private abbrev tot (x : Bits) := firstFrame (afterFrame (afterFrame x))
private abbrev proc (x : Bits) := afterFrame (afterFrame (afterFrame x))

private def occurs (m l : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) m l

private def allocation (l m : Bits) : Bool :=
  (frameCountEq (encodeNat 1) l && decide (decodeNat m < 2) && occurs m l) ||
  (frameCountEq (encodeNat 2) l && decide (decodeNat m = 2) &&
    occurs (encodeNat 0) l && occurs (encodeNat 1) l)

private def checkRow (_ t r : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame t)) &&
    decide (decodeNat (st r) + decodeNat (firstFrame t) = decodeNat (en r)) &&
    allocation (afterFrame t) (proc r)

private def checkStep (K a b : Bits) : Bool :=
  if decide (decodeNat (en b) = 0) then !decide (decodeNat K < decodeNat (tot a))
  else decide (decodeNat (tot a) + decodeNat (en b) = decodeNat (tot b))

private def checkPair (a b : Bits) : Bool :=
  decide (decodeNat (tot a) = decodeNat (tot b)) ||
    !(decide (decodeNat (proc a) = 2) || decide (decodeNat (proc b) = 2) ||
      decide (decodeNat (proc a) = decodeNat (proc b))) ||
    !decide (decodeNat (st b) < decodeNat (en a)) ||
    !decide (decodeNat (st a) < decodeNat (en b))

private def check (x w : Bits) : Bool :=
  all2 checkRow [] (firstFrame x) w &&
    (all2 checkStep (afterFrame x) (delimit (bitEncode pad) ++ w) (w ++ delimit (bitEncode pad)) &&
      allF (fun c a => allF checkPair a c) w w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List Row) q.2).isSome && check q.1 q.2

private theorem fields {x : Bits} {r : Row} (h : bitDecode x = some r) :
    decodeNat (st x) = start r ∧ decodeNat (en x) = finish r ∧
    decodeNat (tot x) = total r ∧ decodeNat (proc x) = code r := by
  obtain ⟨a, b, c, d⟩ := r
  obtain ⟨h₁, h'⟩ := decode_pair_fields h
  obtain ⟨h₂, h''⟩ := decode_pair_fields h'
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h''
  exact ⟨Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄⟩

private theorem occurs_iff {x : Bits} {l : List ℕ} (h : bitDecode x = some l) (m : Bits) :
    occurs m x = true ↔ decodeNat m ∈ l := by
  unfold occurs
  rw [anyF_decode (Q := fun a => decide (decodeNat m = a)) h (fun b a hb => by
    rw [show decodeNat b = a from Option.some.inj hb])]
  simp

private theorem allocation_iff {x : Bits} {l : List ℕ} (h : bitDecode x = some l) (m : Bits) :
    allocation x m = true ↔ Alloc l (decodeNat m) := by
  have hc (n : ℕ) : decodeNat (encodeNat n) = n := Option.some.inj (bitDecode_bitEncode n)
  simp only [allocation, Bool.or_eq_true, Bool.and_eq_true, frameCountEq_decode h,
    decide_eq_true_eq, occurs_iff h, hc, Alloc]
  match l with
  | [] => simp
  | [a] => simp [eq_comm]
  | [a, b] => simp; omega
  | a :: b :: c :: t => simp

private theorem checkRow_iff {x y : Bits} {t : ℕ × List ℕ} {r : Row}
    (ht : bitDecode x = some t) (hr : bitDecode y = some r) :
    checkRow [] x y = true ↔ Valid t r := by
  obtain ⟨p, l⟩ := t
  obtain ⟨hp, hl⟩ := decode_pair_fields ht
  obtain ⟨hs, he, _, hm⟩ := fields hr
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, allocation_iff hl, hs, he, hm,
    show decodeNat (firstFrame x) = p from Option.some.inj hp, Valid, and_assoc]

private theorem checkStep_iff {x y : Bits} {a b : Row}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) (k : Bits) :
    checkStep k x y = true ↔ Step (decodeNat k) a b := by
  obtain ⟨_, _, h₁, _⟩ := fields ha
  obtain ⟨_, h₂, h₃, _⟩ := fields hb
  by_cases h : finish b = 0 <;> simp [checkStep, Step, h₁, h₂, h₃, h]

private theorem checkPair_iff {x y : Bits} {a b : Row}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    checkPair x y = true ↔ Compatible a b := by
  obtain ⟨hs, he, ht, hm⟩ := fields ha
  obtain ⟨hs', he', ht', hm'⟩ := fields hb
  simp [checkPair, Compatible, hs, he, ht, hm, hs', he', ht', hm', or_assoc, and_assoc]

-- Turn the zip test into pointwise statements without assuming canonical encodings.
private theorem zipped {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys c : Bits} {as : List α} {bs : List β} {P : Bits → Bits → Bits → Bool}
    (d : β) (Q : α → β → Prop) (ha : bitDecode xs = some as) (hb : bitDecode ys = some bs)
    (hq : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P c x y = true ↔ Q a b)) :
    all2 P c xs ys = true ↔ as.length = bs.length ∧
      ∀ j (hj : j < as.length), Q as[j] (bs.getD j d) := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) ha hb (fun x y a b hx hy => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hq x y a b hx hy]), Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun hl => ⟨?_, ?_⟩
  · intro hall j hj
    have hzip : j < (as.zip bs).length := by simp [← hl, hj]
    have h := hall _ (List.getElem_mem hzip)
    rw [List.getElem_zip, decide_eq_true_eq] at h
    rw [List.getD_eq_getElem _ _ (show j < bs.length by omega)]
    exact h
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' := hj
    rw [List.length_zip, lt_min_iff] at hj'
    rw [List.getElem_zip, decide_eq_true_eq]
    simpa only [List.getD_eq_getElem _ _ hj'.2] using h j hj'.1

private theorem padded {w : Bits} {rs : List Row} (h : bitDecode w = some rs) :
    bitDecode (w ++ delimit (bitEncode pad)) = some (rs ++ [pad]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb]
  clear h hb
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm with
  | nil => simpa only [List.map_nil, List.flatten_nil, List.nil_append, List.append_nil] using
      (show bitDecode (delimit (bitEncode pad) ++ []) = some [pad] from bitDecode_bitEncode [pad])
  | @cons x a xs as hx _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
      decode_list_delimit, hx, ih, Option.bind_some, Option.map_some]

private theorem check_iff {x w : Bits} {i : Inst} {rs : List Row} (hx : bitDecode x = some i)
    (hw : bitDecode w = some rs) : check x w = true ↔ Pass i rs := by
  classical
  obtain ⟨ts, K⟩ := i
  obtain ⟨ht, hk⟩ := decode_pair_fields hx
  have hK : decodeNat (afterFrame x) = K := Option.some.inj hk
  have hl : bitDecode (delimit (bitEncode pad) ++ w) = some (pad :: rs) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]; rfl
  rw [check, Bool.and_eq_true, Bool.and_eq_true, zipped pad Valid ht hw
    (fun _ _ _ _ => checkRow_iff), zipped pad (Step K) hl (padded hw)
    (fun _ _ _ _ ha hb => by rw [checkStep_iff ha hb, hK]),
    allF_decode (Q := fun a => rs.all fun b => decide (Compatible a b)) hw (fun _ a ha => by
      apply allF_decode hw
      intro y b hb
      rw [Bool.eq_iff_iff, decide_eq_true_eq, checkPair_iff ha hb])]
  simp only [Pass, List.all_eq_true, decide_eq_true_eq, List.length_cons, List.length_append,
    List.length_nil, Nat.zero_add, eq_self, true_and, Nat.lt_succ_iff]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have he : (rs ++ [pad]).getD j pad = row rs j := by
    rw [List.getD_eq_getElem _ _ (show j < (rs ++ [pad]).length by simp; omega)]
    rcases hj.eq_or_lt with rfl | hj
    · rw [List.getElem_append_right le_rfl, row, List.getD_eq_default _ _ le_rfl]
      simp
    · rw [List.getElem_append_left hj, row, List.getD_eq_getElem _ _ hj]
  rw [he, show row (pad :: rs) j = _ from List.getD_eq_getElem _ _ (Nat.lt_succ_of_le hj)]

/-! ### Polynomial running time -/

open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (ssCheck)

-- Normalize all three fields: a raw natural can have more than one representation.
private theorem polyAddition {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun x => decide (decodeNat (a x) + decodeNat (b x) = decodeNat (c x)) := by
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have machine := (polyPair (polyPack (hc.comp norm) (polyPack (ha.comp norm)
    (polyPack (hb.comp norm) (polyConst [])))) (polyConst [true, true])).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert machine using 2 with x
  simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  change _ = ssCheck (encodeSS [decodeNat (a x), decodeNat (b x)] (decodeNat (c x))) [true, true]
  rw [Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem polyOccurs {m l : Bits → Bits} (hm : IsPolyTime m) (hl : IsPolyTime l) :
    IsPolyTime fun x => occurs (m x) (l x) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hm hl

private theorem polyAllocation {l m : Bits → Bits} (hl : IsPolyTime l) (hm : IsPolyTime m) :
    IsPolyTime fun x => allocation (l x) (m x) := by
  have h₁ := polyConst (encodeNat 1)
  have h₂ := polyConst (encodeNat 2)
  exact combine Bool.or
    (combine Bool.and (combine Bool.and (polyFrameCountEq h₁ hl) (polyNatLt hm h₂))
      (polyOccurs hm hl))
    (combine Bool.and (combine Bool.and (combine Bool.and (polyFrameCountEq h₂ hl)
      (polyNatEq hm h₂)) (polyOccurs (polyConst (encodeNat 0)) hl)) (polyOccurs h₁ hl))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun z => check (x z) (w z) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have a := g.comp f
  have b := g.comp g
  have p := a.comp f
  have hrow : IsPolyTime fun s => checkRow (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (polyNatLt (polyConst []) p)
      (polyAddition (b.comp f) p (b.comp a))) (polyAllocation (a.comp g) (b.comp (b.comp g)))
  have hstep : IsPolyTime fun s => checkStep (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (polyNatEq (b.comp a) (polyConst [])) (polyNotB (polyNatLt f (a.comp (b.comp f))))
      (polyAddition (a.comp (b.comp f)) (b.comp a) (b.comp (b.comp f)))
  have ha := f.comp (b.comp g)
  have hb := g.comp (b.comp g)
  have h₂ := polyConst (encodeNat 2)
  have hpair : IsPolyTime fun s => checkPair (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatEq (f.comp (b.comp f)) (g.comp (b.comp f)))
      (polyNotB (combine Bool.or (combine Bool.or (polyNatEq ha h₂) (polyNatEq hb h₂))
        (polyNatEq ha hb)))) (polyNotB (polyNatLt a (f.comp a))))
      (polyNotB (polyNatLt (f.comp f) (g.comp a)))
  exact combine Bool.and (polyAll2 (P := checkRow) hrow (polyConst []) (hx.comp f) hw)
    (combine Bool.and (polyAll2 (P := checkStep) hstep (hx.comp g)
      (polyPack (polyConst (bitEncode pad)) hw)
      (polyAppend hw (polyConst (delimit (bitEncode pad)))))
      (polyAllF (P := fun c r => allF checkPair r c) (polyAllF (P := checkPair) hpair g f) hw hw))

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hi : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_list hn))) hn
  have hr : PolyDecodable (List Row) :=
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hr _ hw)) (polyCheck hx hw))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Size on the original input, including noncanonical numerals -/

private theorem encoded_length (rs : List Row) (n : ℕ)
    (h : ∀ r ∈ rs, (start r).size ≤ n ∧ (finish r).size ≤ n ∧ (total r).size ≤ n ∧
      (code r).size ≤ n) : (bitEncode rs).length ≤ rs.length * (14 * n + 7) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨ha, hb, hc, hd⟩ := h r List.mem_cons_self
    have ht := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    change (delimit (delimit (bitEncode (start r)) ++ (delimit (bitEncode (finish r)) ++
      (delimit (bitEncode (total r)) ++ bitEncode (code r)))) ++ bitEncode rs).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega

private theorem short {x : Bits} {i : Inst} {rs : List Row} (hx : bitDecode x = some i)
    (h : Pass i rs) : (bitEncode rs).length ≤ x.length * (14 * (x.length + 2) + 7) := by
  obtain ⟨ts, K⟩ := i
  have hn : rs.length ≤ x.length := h.1.1 ▸ decoded_fst_list_length_le hx
  have hK : K.size ≤ x.length + 2 := by
    have he : decodeNat (afterFrame x) = K := Option.some.inj (decode_pair_fields hx).2
    have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, he,
      BinaryNatEncoding.length_encodeNat] at hs
    have := length_afterFrame_le x
    omega
  refine le_trans (encoded_length rs (x.length + 2) ?_) (Nat.mul_le_mul_right _ hn)
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hv := h.1.2 j (by rw [h.1.1]; exact hj)
  have htot : total (row rs j) ≤ K := by
    change running rs (j + 1) ≤ K
    rw [running_eq h _ hj]
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) (cost_bound h)
  have hf : finish (row rs j) ≤ K :=
    le_trans (Finset.single_le_sum (f := fun k => finish (row rs k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)) (cost_bound h)
  have hc : code (row rs j) ≤ 2 := by
    rcases hv.2.2 with h₁ | h₂
    · exact h₁.1.le
    · exact h₂.1.le
  rw [← List.getD_eq_getElem rs pad hj]
  have hs : start (row rs j) ≤ K := (Nat.le_add_right _ _).trans (hv.2.1.le.trans hf)
  exact ⟨(Nat.size_le_size hs).trans hK, (Nat.size_le_size hf).trans hK,
    (Nat.size_le_size htot).trans hK, (Nat.size_le_size hc).trans (by
      change 2 ≤ x.length + 2
      omega)⟩

/-- **TWO-PROCESSOR MULTIPROCESSOR-TASK SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME
(`P2|fixᵢ|∑Cᵢ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem twoProcessorFixedAllocationTotalCompletion_mem_NP :
    twoProcessorFixedAllocationTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 14 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 7),
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoProcessorFixedAllocationTotalCompletionDec, hx, verify]
  | some i =>
    simp only [twoProcessorFixedAllocationTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hp⟩ := complete hw hf
      refine ⟨bitEncode rs, by simpa using short hx hp, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, (check_iff hx (bitDecode_bitEncode rs)).mpr hp]
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs => exact sound ((check_iff hx hw).mp (Bool.and_eq_true_iff.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFixedAllocationTotalCompletion
