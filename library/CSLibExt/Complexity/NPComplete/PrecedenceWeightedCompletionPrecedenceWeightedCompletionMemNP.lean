/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith

/-!
# SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP

The certificate gives the rank of each job and a row per scheduled job. Consecutive rows
record the elapsed time and weighted score before and after a step. Position zero marks
the two endpoints of the trace; all job positions start at one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

open BitstringEncoding Computability DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open Readable (input)

private abbrev Input := PrecedenceWeightedCompletionInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List ℕ × List Row
private abbrev endpoint : Row := (0, 0, 0, 0)
private abbrev index (r : Row) := r.1
private abbrev pos (r : Row) := r.2.1
private abbrev state (r : Row) := r.2.2

private def scheduleStep (i : Input) (ranks : List ℕ) (p r : Row) : Prop :=
  (pos r = 0 ∧ pos p = i.1.length ∧ (state p).2 ≤ i.2.2) ∨
    (index r < i.1.length ∧ pos r = pos p + 1 ∧ ranks.getD (index r) 0 = pos r ∧
      state r = WeightedCompletionStep i.1 (state p) (index r))

private def accepts (i : Input) (w : Cert) : Prop :=
  (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ w.1.getD e.1 0 < w.1.getD e.2 0) ∧
    (∀ r ∈ w.2, pos r ≠ 0) ∧
    List.Forall₂ (scheduleStep i w.1) (endpoint :: w.2) (w.2 ++ [endpoint])

private theorem checksAccepts : Checks (fun z : Input × Cert => accepts z.1 z.2) := by
  have h := input (Γ := Input × Cert)
  have jobs := h.fst.fst
  have ranks := h.snd.fst
  have rows := h.snd.snd
  unfold accepts
  apply Test.and
  · apply Test.all h.fst.snd.fst
    apply Test.and (Test.lt input.snd.fst jobs.len.lift)
    apply Test.and (Test.lt input.snd.snd jobs.len.lift)
    exact Test.lt (ranks.lift.get input.snd.fst 0) (ranks.lift.get input.snd.snd 0)
  apply Test.and
  · apply Test.all rows
    exact (Test.eq input.snd.snd.fst (.const 0)).not
  apply BusRouting.Reads.zip (BusRouting.Reads.cons (Readable.const endpoint) rows)
    (BusRouting.Reads.snoc rows (Readable.const endpoint))
  have z := input (Γ := (Input × Cert) × Row × Row)
  have p := z.snd.fst
  have r := z.snd.snd
  unfold scheduleStep pos state index
  apply Test.or
  · exact (Test.eq r.snd.fst (.const 0)).and ((Test.eq p.snd.fst jobs.len.lift).and
      (Test.le p.snd.snd.snd h.fst.snd.snd.lift))
  apply Test.and (Test.lt r.fst jobs.len.lift)
  apply Test.and (Test.eq r.snd.fst (p.snd.fst.add (.const 1)))
  apply Test.and (Test.eq (ranks.lift.get r.fst 0) r.snd.fst)
  have job := jobs.lift.get r.fst (0, 0)
  have elapsed := p.snd.snd.fst.add job.fst
  simp only [WeightedCompletionStep, Prod.ext_iff]
  apply Test.and (Test.eq r.snd.snd.fst elapsed)
  apply Test.eq r.snd.snd.snd
  apply Readable.add p.snd.snd.snd
  obtain ⟨_, hw, ew⟩ := job.snd
  obtain ⟨_, ht, et⟩ := elapsed
  refine ⟨_, polyEncodeMul hw ht, fun s x hx => ?_⟩
  rw [Option.some.inj (ew s x hx), Option.some.inj (et s x hx)]
  exact bitDecode_bitEncode _

private theorem scheduleChain_sound {i : Input} {ranks : List ℕ} {p : Row}
    {rs : List Row} (hne : ∀ r ∈ rs, pos r ≠ 0)
    (h : List.Forall₂ (scheduleStep i ranks) (p :: rs) (rs ++ [endpoint])) :
    let order := rs.map index
    pos p + order.length = i.1.length ∧
    ((order.foldl (WeightedCompletionStep i.1) (state p)).2 ≤ i.2.2) ∧
    (∀ j ∈ order, j < i.1.length) ∧
    ∀ k (hk : k < order.length), ranks.getD order[k] 0 = pos p + k + 1 := by
  induction rs generalizing p with
  | nil =>
    simpa [scheduleStep, endpoint, pos] using h
  | cons r rs ih =>
    obtain ⟨step, tail⟩ := List.forall₂_cons.mp h
    obtain ⟨hj, hp, hk, hstate⟩ := step.resolve_left fun he => hne r (by simp) he.1
    obtain ⟨hlen, hb, hall, hrank⟩ := ih (fun y hy => hne y (List.mem_cons_of_mem _ hy)) tail
    simp only [List.map_cons, List.length_cons, List.foldl_cons]
    refine ⟨by omega, by rwa [← hstate], ?_, ?_⟩
    · intro j hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact hj
      · exact hall j hj'
    · intro k hk'
      cases k with
      | zero => simpa [hp] using hk
      | succ k =>
        have hkr := hrank k (by omega)
        simpa [hp, Nat.add_assoc, Nat.add_comm 1 k] using hkr

private theorem sound {i : Input} {w : Cert} (h : accepts i w) :
    WellFormed i ∧ PrecedenceWeightedCompletionFeasible i := by
  obtain ⟨hem, hn, hc⟩ := h
  obtain ⟨hlen, hb, hi, hr⟩ := scheduleChain_sound hn hc
  simp only [show pos endpoint = 0 from rfl, Nat.zero_add] at hlen hr
  let order := w.2.map index
  have nd : order.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro j k heq
    have h₁ := hr j.val j.isLt
    have h₂ := hr k.val k.isLt
    change order[j.val] = order[k.val] at heq
    rw [heq, h₂] at h₁
    exact Fin.ext (by omega)
  have hp : order.Perm (List.range i.1.length) :=
    (nd.subperm (fun j hj => List.mem_range.mpr (hi j hj))).perm_of_length_le
      (by simpa only [List.length_range] using hlen.ge)
  have hrank (a : ℕ) (ha : a < i.1.length) :
      w.1.getD a 0 = order.idxOf a + 1 := by
    have hlt := List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr ha))
    have hk := hr (order.idxOf a) hlt
    rwa [List.getElem_idxOf hlt] at hk
  refine ⟨fun e he' => ?_, order, hp, fun e he' => ?_, hb⟩
  · obtain ⟨ha, hb', hlt⟩ := hem e he'
    refine ⟨ha, hb', ?_⟩
    intro hab
    rw [hab] at hlt
    exact (Nat.lt_irrefl _ hlt)
  · obtain ⟨ha, hb', hlt⟩ := hem e he'
    rw [hrank _ ha, hrank _ hb'] at hlt
    omega

private def scheduleRows (jobs : List (ℕ × ℕ)) (k : ℕ) (st : ℕ × ℕ) : List ℕ → List Row
  | [] => []
  | j :: js =>
    let next := WeightedCompletionStep jobs st j
    (j, k + 1, next) :: scheduleRows jobs (k + 1) next js

private theorem scheduleRows_pos_ne_zero (jobs : List (ℕ × ℕ)) (k : ℕ) (st : ℕ × ℕ)
    (order : List ℕ) : ∀ r ∈ scheduleRows jobs k st order, pos r ≠ 0 := by
  induction order generalizing k st with
  | nil => simp [scheduleRows]
  | cons j js ih =>
    rw [scheduleRows, List.forall_mem_cons]
    exact ⟨Nat.succ_ne_zero _, ih _ _⟩

private theorem scheduleRows_chain {i : Input} {ranks : List ℕ} {p : Row} (order : List ℕ)
    (hlen : pos p + order.length = i.1.length)
    (hval : ∀ j ∈ order, j < i.1.length)
    (hrank : ∀ k (hk : k < order.length), ranks.getD order[k] 0 = pos p + k + 1)
    (hb : (order.foldl (WeightedCompletionStep i.1) (state p)).2 ≤ i.2.2) :
    let rows := scheduleRows i.1 (pos p) (state p) order
    List.Forall₂ (scheduleStep i ranks) (p :: rows) (rows ++ [endpoint]) := by
  induction order generalizing p with
  | nil => exact .cons (.inl ⟨rfl, by simpa using hlen, hb⟩) .nil
  | cons j js ih =>
    let r : Row := (j, pos p + 1, WeightedCompletionStep i.1 (state p) j)
    refine .cons (.inr ⟨hval _ (by simp), rfl, hrank 0 (by simp), rfl⟩) ?_
    refine ih (p := r) ?_ (fun a ha => hval a (List.mem_cons_of_mem _ ha)) ?_ hb
    · change pos p + 1 + js.length = _
      simp only [List.length_cons] at hlen
      omega
    · intro k hk
      have hh := hrank (k + 1) (by simp; omega)
      simpa [r, pos, Nat.add_assoc, Nat.add_comm 1 k] using hh

private def rankList (jobs : List (ℕ × ℕ)) (order : List ℕ) : List ℕ :=
  (List.range jobs.length).map fun j => order.idxOf j + 1

private theorem rankList_lookup (jobs : List (ℕ × ℕ)) (order : List ℕ) {j : ℕ}
    (hj : j < jobs.length) :
    (rankList jobs order).getD j 0 = order.idxOf j + 1 := by
  rw [List.getD_eq_getElem _ _ (by simpa [rankList] using hj)]
  simp [rankList]

private theorem complete {i : Input} {order : List ℕ} (hp : order.Perm (List.range i.1.length))
    (he : ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ order.idxOf e.1 < order.idxOf e.2)
    (hb : WeightedCompletion i.1 order ≤ i.2.2) :
    accepts i (rankList i.1 order, scheduleRows i.1 0 (0, 0) order) := by
  have hval (j : ℕ) (hj : j ∈ order) : j < i.1.length :=
    List.mem_range.mp (hp.mem_iff.mp hj)
  have hn : order.Nodup := hp.nodup_iff.mpr List.nodup_range
  refine ⟨?_, scheduleRows_pos_ne_zero _ _ _ _, ?_⟩
  · intro e hmem
    obtain ⟨ha, hb', he'⟩ := he e hmem
    simp only [rankList_lookup _ _ ha, rankList_lookup _ _ hb']
    exact ⟨ha, hb', by omega⟩
  · apply scheduleRows_chain (i := i) (p := endpoint) (ranks := rankList i.1 order) order
      (by simpa [endpoint, pos] using hp.length_eq) hval _ hb
    intro k hk
    rw [rankList_lookup _ _ (hval _ (List.getElem_mem hk)), hn.idxOf_getElem k hk]
    simp [pos]

private theorem fold_score_mono (jobs : List (ℕ × ℕ)) (order : List ℕ) (st : ℕ × ℕ) :
    st.2 ≤ (order.foldl (WeightedCompletionStep jobs) st).2 := by
  induction order generalizing st with
  | nil => exact le_rfl
  | cons j js ih =>
    exact (Nat.le_add_right _ _).trans (ih (WeightedCompletionStep jobs st j))

private theorem scheduleRows_length (jobs : List (ℕ × ℕ)) (order : List ℕ)
    (N k : ℕ) (st : ℕ × ℕ)
    (hsize : ∀ j ∈ order, j < N ∧ (jobs.getD j (0, 0)).1.size ≤ N)
    (hlen : k + order.length ≤ N) (htime : st.1 ≤ k * 2 ^ N)
    (hscore : (order.foldl (WeightedCompletionStep jobs) st).2 < 2 ^ N) :
    (bitEncode (scheduleRows jobs k st order)).length ≤ order.length * (2 * (9 * N + 3) + 1) := by
  induction order generalizing k st with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    let a := jobs.getD j (0, 0)
    let next := WeightedCompletionStep jobs st j
    obtain ⟨hj, hsize'⟩ := hsize j (by simp)
    have hpk : a.1 < 2 ^ N := Nat.size_le.mp hsize'
    have ht : next.1 ≤ (k + 1) * 2 ^ N := by
      change st.1 + a.1 ≤ _
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add htime hpk.le
    have hkn : k + 1 ≤ N := by simp at hlen; omega
    have ht' : next.1 < 2 ^ (2 * N) := by
      have hh := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := N))
        (Nat.pow_pos (n := N) (by decide : 0 < 2))
      rw [show 2 * N = N + N by omega, pow_add]
      exact (ht.trans (Nat.mul_le_mul_right _ hkn)).trans_lt hh
    have hns : next.2 < 2 ^ N :=
      (fold_score_mono jobs js next).trans_lt hscore
    have hr : (bitEncode (j, k + 1, next)).length ≤ 9 * N + 3 := by
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have := (size_le_self j).trans hj.le
      have := (size_le_self _).trans hkn
      have := Nat.size_le.mpr ht'
      have := Nat.size_le.mpr hns
      omega
    have hl := ih (k + 1) next (fun l hl => hsize l (List.mem_cons_of_mem _ hl))
      (by simp at hlen; omega) ht hscore
    rw [scheduleRows, length_bitEncode_cons, List.length_cons, Nat.succ_mul js.length,
      Nat.add_comm (js.length * _)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr) 1) hl

private theorem witness_length {x : List Bool} {i : Input}
    (hx : bitDecode x = some i) {order : List ℕ} (hp : order.Perm (List.range i.1.length))
    (hb : WeightedCompletion i.1 order ≤ i.2.2) :
    (bitEncode (rankList i.1 order, scheduleRows i.1 0 (0, 0) order)).length ≤
      32 * (x.length + 1) ^ 2 := by
  let N := x.length + 1
  have hj := decoded_fst_list_length_le hx
  have hd := (decode_pair_fields (decode_pair_fields hx).2).2
  have hk := length_normalizeNat_le (afterFrame (afterFrame x))
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, Option.some.inj hd] at hk
  have hk' : i.2.2.size ≤ N := hk.trans (Nat.add_le_add_right
    ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)
  have hs := sum_le_of_decode (fun a : ℕ × ℕ => a.1.size) (fun b a ha => by
    obtain ⟨p, w, rfl, hp, -⟩ := decoded_pair_parts ha
    have h := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at h
    rw [List.length_append, length_delimit]
    omega) (decode_pair_fields hx).1
  have := length_frames x
  have ho : order.length = i.1.length := by simpa using hp.length_eq
  have hN : order.length ≤ N := by omega
  have hsize (j : ℕ) (hmem : j ∈ order) : j < N ∧ (i.1.getD j (0, 0)).1.size ≤ N := by
    have hl := List.mem_range.mp (hp.mem_iff.mp hmem)
    have hm := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.1.size)
      (List.getElem_mem hl))
    rw [List.getD_eq_getElem _ _ hl]
    exact ⟨by omega, hm.trans (hs.trans (by omega))⟩
  have hrows := scheduleRows_length i.1 order N 0 (0, 0) hsize (by simpa using hN)
    (by simp) (hb.trans_lt (Nat.size_le.mp hk'))
  have hrows' := hrows.trans (Nat.mul_le_mul_right _ hN)
  have hrank := list_nat_encode_length_le (rankList i.1 order) N (by
    intro a ha
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp ha
    have hmem := hp.mem_iff.mpr hj'
    have hl := List.idxOf_lt_length_of_mem hmem
    exact (size_le_self _).trans (by omega))
  have hrank' : (bitEncode (rankList i.1 order)).length ≤ N * (2 * N + 1) :=
    hrank.trans (Nat.mul_le_mul_right _ (by simp [rankList]; omega))
  rw [length_bitEncode_prod]
  change 2 * (bitEncode (rankList i.1 order)).length + 1 +
    (bitEncode (scheduleRows i.1 0 (0, 0) order)).length ≤ 32 * N ^ 2
  have : 1 ≤ N := by omega
  nlinarith

/-- **SINGLE-MACHINE WEIGHTED COMPLETION WITH PRECEDENCE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceWeightedCompletion_mem_NP :
    precedenceWeightedCompletionDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hi : PolyDecodable Input := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hc : PolyDecodable Cert := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  refine mem_NP_of_checks (check := accepts)
    (good := fun i => WellFormed i ∧ PrecedenceWeightedCompletionFeasible i)
    hi hc (Polynomial.C 32 * (Polynomial.X + 1) ^ 2) (fun x => ?_) checksAccepts
    (fun _ _ => sound) (fun x i hx hg => ?_)
  · cases hd : bitDecode (α := Input) x <;> simp [precedenceWeightedCompletionDec, hd]
  · obtain ⟨hw, order, hp, he, hb⟩ := hg
    exact ⟨_, complete hp (fun e h => ⟨(hw e h).1, (hw e h).2.1, he e h⟩) hb,
      by simpa using witness_length hx hp hb⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion
