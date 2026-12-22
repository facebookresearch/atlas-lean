/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Unit jobs with a single setup server: total tardiness is in NP

A row gives the machine, setup interval, completion time and running cost before and after a
job. Strictly increasing tags distinguish jobs even when the input contains equal pairs. A
shifted scan checks the tags and the cost chain, and a nested scan checks every pair of jobs.
The cost bound itself bounds each completion time by the corresponding due date plus the bound;
there is no need to move jobs or to enumerate the time horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private structure Row where
  tag : ℕ
  machine : ℕ
  start : ℕ
  stop : ℕ
  finish : ℕ
  paid : ℕ
  bill : ℕ
  lhs : ℕ
  rhs : ℕ

private def pack (r : Row) : Bits :=
  bitEncode [r.tag, r.machine, r.start, r.stop, r.finish, r.paid, r.bill, r.lhs, r.rhs]

private def cell : ℕ → Bits → Bits
  | 0, x => firstFrame x
  | k + 1, x => cell k (afterFrame x)

-- The row parser is total: even a truncated row supplies nine numbers, all checked below.
private def readRow (x : Bits) : Row :=
  let v := fun k => decodeNat (cell k x)
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩

private theorem read_pack (r : Row) : readRow (pack r) = r := by
  have cons (n : ℕ) (ns : List ℕ) : bitEncode (n :: ns) =
      delimit (encodeNat n) ++ bitEncode ns := rfl
  simp only [readRow, pack, cons, cell, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]

-- The last two fields compare paid + finish with bill + due. Both sides include the
-- same extra unit, so all arithmetic checks have the form of a unit-job completion.
private def fits (K s d : ℕ) (r : Row) : Bool :=
  (decide (0 < r.tag) && decide (r.machine < 2)) &&
  (decide (r.start + s + 1 = r.finish) && decide (r.stop + 0 + 1 = r.finish)) &&
  (decide (r.paid + r.finish + 1 = r.lhs) && decide (r.bill + d + 1 = r.rhs)) &&
  (!decide (r.rhs < r.lhs) && !decide (r.bill < r.paid) && !decide (K < r.bill))

private def link (r u : Row) : Bool :=
  decide (r.tag = 0) || decide (u.tag = 0) ||
    (decide (r.tag < u.tag) && !decide (u.paid < r.bill))

private def compatible (r u : Row) : Bool :=
  decide (r.tag = u.tag) ||
    ((decide (r.start = r.stop) || decide (u.start = u.stop) ||
      !decide (u.start < r.stop) || !decide (r.start < u.stop)) &&
    (!decide (r.machine = u.machine) || decide (r.stop < u.start) || decide (u.stop < r.start)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TwoMachineSingleServerUnitTotalTardinessInstance) q.1).isSome &&
  all2 (fun k j w => fits (decodeNat k) (decodeNat (firstFrame j)) (decodeNat (afterFrame j))
    (readRow w)) (afterFrame q.1) (firstFrame q.1) q.2 &&
  all2 (fun _ a b => link (readRow a) (readRow b)) [] (delimit [] ++ q.2) (q.2 ++ delimit []) &&
  allF (fun w a => allF (fun x b => compatible (readRow x) (readRow b)) a w) q.2 q.2

/-! ### Running time -/

private theorem polyCell {f : Bits → Bits} (hf : IsPolyTime f) (k : ℕ) :
    IsPolyTime fun x => cell k (f x) := by
  induction k generalizing f with
  | zero => exact hf.comp polyFirstFrame
  | succ k ih => exact ih (hf.comp polyAfterFrame)

-- Select exactly the three summands of a unit-job completion in the SUBSET-SUM verifier.
private theorem polyFinish {a s c : Bits → Bits} (ha : IsPolyTime a) (hs : IsPolyTime s)
    (hc : IsPolyTime c) : IsPolyTime fun x =>
      decide (decodeNat (a x) + decodeNat (s x) + 1 = decodeNat (c x)) := by
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have hp := polyPack (hc.comp norm) (polyPack (ha.comp norm)
    (polyPack (hs.comp norm) (polyConst (delimit (encodeNat 1)))))
  have hv := (polyPair hp (polyConst [true, true, true])).comp isPolyTime_ssCheck
  convert hv using 2 with x
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, decide_eq_true_eq]
  have h := SSVerify.ssCheck_encode [decodeNat (a x), decodeNat (s x), 1]
    (decodeNat (c x)) [true, true, true]
  simpa [encodeSS, SSVerify.pick, Nat.add_assoc] using h.symm

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hA := polyAfterFrame.comp polyFirstFrame
  have hB := polyAfterFrame.comp polyAfterFrame
  have h₀ := polyConst ([] : Bits)
  have h₂ := polyConst (encodeNat 2)
  have hd := polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)) polyDecodable_nat
  have hj : IsPolyTime fun x => fits (decodeNat (firstFrame x))
      (decodeNat (firstFrame (firstFrame (afterFrame x))))
      (decodeNat (afterFrame (firstFrame (afterFrame x))))
      (readRow (afterFrame (afterFrame x))) := by
    have b := polyCell hB
    have labels := combine Bool.and (polyNatLt h₀ (b 0)) (polyNatLt (b 1) h₂)
    have times := combine Bool.and (polyFinish (b 2) (hA.comp polyFirstFrame) (b 4))
      (polyFinish (b 3) h₀ (b 4))
    have sums := combine Bool.and (polyFinish (b 5) (b 4) (b 7))
      (polyFinish (b 6) (hA.comp polyAfterFrame) (b 8))
    have limits := combine Bool.and (combine Bool.and (polyNotB (polyNatLt (b 8) (b 7)))
      (polyNotB (polyNatLt (b 6) (b 5)))) (polyNotB (polyNatLt polyFirstFrame (b 6)))
    exact combine Bool.and (combine Bool.and (combine Bool.and labels times) sums) limits
  have hl : IsPolyTime fun x => link (readRow (firstFrame (afterFrame x)))
      (readRow (afterFrame (afterFrame x))) := by
    have a := polyCell hA
    have b := polyCell hB
    exact combine Bool.or (combine Bool.or (polyNatEq (a 0) h₀) (polyNatEq (b 0) h₀))
      (combine Bool.and (polyNatLt (a 0) (b 0)) (polyNotB (polyNatLt (b 5) (a 6))))
  have hc : IsPolyTime fun x => compatible (readRow (firstFrame x))
      (readRow (afterFrame x)) := by
    have a := polyCell polyFirstFrame
    have b := polyCell polyAfterFrame
    exact combine Bool.or (polyNatEq (a 0) (b 0)) (combine Bool.and
      (combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq (a 2) (a 3))
        (polyNatEq (b 2) (b 3))) (polyNotB (polyNatLt (b 2) (a 3))))
        (polyNotB (polyNatLt (a 2) (b 3))))
      (combine Bool.or (combine Bool.or (polyNotB (polyNatEq (a 1) (b 1)))
        (polyNatLt (a 3) (b 2))) (polyNatLt (b 3) (a 2))))
  have rows := polyAll2 (P := fun k j w => fits (decodeNat k) (decodeNat (firstFrame j))
    (decodeNat (afterFrame j)) (readRow w)) hj (hx.comp polyAfterFrame) (hx.comp polyFirstFrame) hw
  have links := polyAll2 (P := fun _ a b => link (readRow a) (readRow b)) hl h₀
    (polyPack h₀ hw) (polyAppend hw (polyConst (delimit [])))
  have pairs := polyAllF (P := fun w a => allF (fun x b => compatible (readRow x) (readRow b)) a w)
    (polyAllF (P := fun x b => compatible (readRow x) (readRow b)) hc polyAfterFrame polyFirstFrame)
    hw hw
  apply polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and (hd _ hx) rows)
    links) pairs)
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Reading the scans as conditions on indexed rows -/

private abbrev Instance := TwoMachineSingleServerUnitTotalTardinessInstance

private def Good (i : Instance) (r : Fin i.1.length → Row) : Prop :=
  (∀ j, fits i.2 (i.1.get j).1 (i.1.get j).2 (r j) = true) ∧
  (∀ k (hk : k + 1 < i.1.length), link (r ⟨k, by omega⟩) (r ⟨k + 1, hk⟩) = true) ∧
  ∀ j k, compatible (r j) (r k) = true

private def tape {n : ℕ} (w : Fin n → Bits) : Bits := ((List.ofFn w).map delimit).flatten

private theorem tape_of_length {n : ℕ} {bs : List Bits} (h : bs.length = n) :
    ∃ w : Fin n → Bits, List.ofFn w = bs := by
  subst n
  exact ⟨bs.get, List.ofFn_get bs⟩

private theorem input_fields {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    decodeNat (afterFrame x) = i.2 ∧ ∃ a : Fin i.1.length → Bits, firstFrame x = tape a ∧
      ∀ j, decodeNat (firstFrame (a j)) = (i.1.get j).1 ∧
        decodeNat (afterFrame (a j)) = (i.1.get j).2 := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  refine ⟨Option.some.inj hk, ?_⟩
  change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = _ at hj
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨hlen, he⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp hm)
  obtain ⟨a, rfl⟩ := tape_of_length hlen
  refine ⟨a, blocks_decode_sound hb, fun j => ?_⟩
  have h := he j.val (by simp) j.isLt
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta] at h
  obtain ⟨hs, hd⟩ := decode_pair_fields h
  exact ⟨Option.some.inj hs, Option.some.inj hd⟩

private theorem rows_of_accept {x w : Bits} {i : Instance} (hx : bitDecode x = some i)
    (h : verify (x, w) = true) : ∃ b : Fin i.1.length → Bits, w = tape b := by
  obtain ⟨_, a, ha, _⟩ := input_fields hx
  simp only [verify, Bool.and_eq_true] at h
  have hj := h.1.1.2
  rw [ha] at hj
  cases hb : undelimitBlocks w with
  | none => simp [all2, hb] at hj
  | some bs =>
    simp only [all2, tape, undelimitBlocks_flatten_delimit, hb, Bool.and_eq_true,
      decide_eq_true_eq, List.length_ofFn] at hj
    obtain ⟨b, rfl⟩ := tape_of_length hj.1.symm
    exact ⟨b, blocks_decode_sound hb⟩

-- Pad both ends with a row of tag zero. Only the interior comparisons constrain the rows.
private theorem links_iff {n : ℕ} (w : Fin n → Bits) :
    all2 (fun _ a b => link (readRow a) (readRow b)) []
      (delimit [] ++ tape w) (tape w ++ delimit []) = true ↔
      ∀ k (hk : k + 1 < n), link (readRow (w ⟨k, by omega⟩)) (readRow (w ⟨k + 1, hk⟩)) = true := by
  have hr : tape w ++ delimit [] = (((List.ofFn w ++ [[]]).map delimit).flatten) := by
    simp [tape]
  have hl : delimit [] ++ tape w = (([] :: List.ofFn w).map delimit).flatten := rfl
  rw [hl, hr, all2_frames]
  simp only [List.length_cons, List.length_ofFn, List.length_append, List.length_nil,
    decide_true, Bool.true_and, List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip]
  constructor
  · intro h k hk
    have e := h (k + 1) (by simp; omega)
    rw [List.getElem_cons_succ, List.getElem_append_left (by simpa using hk)] at e
    simpa only [List.getElem_ofFn] using e
  · intro h k hk
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.getElem_cons_succ]
      by_cases e : k + 1 < n
      · rw [List.getElem_append_left (by simpa using e)]
        simpa only [List.getElem_ofFn] using h k e
      · simp only [List.length_zip, List.length_append, List.length_cons, List.length_ofFn,
          List.length_nil] at hk
        rw [List.getElem_append_right (by simp; omega)]
        simp [link, show (readRow []).tag = 0 from rfl]

private theorem verify_iff {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (w : Fin i.1.length → Bits) :
    verify (x, tape w) = true ↔ Good i (fun j => readRow (w j)) := by
  obtain ⟨hk, a, ha, hf⟩ := input_fields hx
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, links_iff, Good,
    and_assoc, ha]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · rw [tape, tape, all2_frames]
    simp only [hk, List.length_ofFn, decide_true, Bool.true_and, List.all_eq_true,
      List.forall_mem_iff_getElem, List.getElem_zip, List.getElem_ofFn]
    constructor
    · intro h j
      simpa only [(hf j).1, (hf j).2] using h j.val (by simp)
    · intro h k hk'
      simp only [List.length_zip, List.length_ofFn, min_self] at hk'
      rw [(hf ⟨k, hk'⟩).1, (hf ⟨k, hk'⟩).2]
      exact h _
  · simp only [allF, tape, undelimitBlocks_flatten_delimit, List.all_eq_true, List.mem_ofFn]
    constructor
    · exact fun h j k => h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    · rintro h _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
      exact h j k

/-! ### The scheduling and cost conditions -/

private def costBefore {n : ℕ} (cost : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < k then cost j else 0

private theorem cost_step {n : ℕ} (cost : Fin n → ℕ) (j : Fin n) :
    costBefore cost (j.val + 1) = costBefore cost j.val + cost j := by
  unfold costBefore
  have h : (∑ k : Fin n, if k = j then cost k else 0) = cost j := by simp
  rw [← h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> omega

private theorem fits_spec {K s d : ℕ} {r : Row} (h : fits K s d r = true) :
    0 < r.tag ∧ r.machine < 2 ∧ r.stop = r.start + s ∧
      r.paid + (r.start + s + 1 - d) ≤ r.bill ∧ r.bill ≤ K := by
  simp [fits] at h
  omega

private theorem compatible_iff {r u : Row} (hr : r.start ≤ r.stop) (hu : u.start ≤ u.stop)
    (hne : r.tag ≠ u.tag) : compatible r u = true ↔
      Disjoint (Finset.Ico r.start r.stop) (Finset.Ico u.start u.stop) ∧
      (r.machine = u.machine → Disjoint (Finset.Ico r.start (r.stop + 1))
        (Finset.Ico u.start (u.stop + 1))) := by
  simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← Finset.disjoint_coe, Finset.coe_Ico,
    Set.Ico_disjoint_Ico]
  omega

private theorem cost_le {n K : ℕ} {r : Fin n → Row} (cost : Fin n → ℕ)
    (hrow : ∀ j, (r j).paid + cost j ≤ (r j).bill ∧ (r j).bill ≤ K)
    (hstep : ∀ k (hk : k + 1 < n), (r ⟨k, by omega⟩).bill ≤ (r ⟨k + 1, hk⟩).paid) :
    ∑ j, cost j ≤ K := by
  have bound (k : ℕ) (hk : k < n) : costBefore cost (k + 1) ≤ (r ⟨k, hk⟩).bill := by
    induction k with
    | zero =>
      rw [cost_step cost ⟨0, hk⟩]
      simpa [costBefore] using (Nat.le_add_left _ _).trans (hrow ⟨0, hk⟩).1
    | succ k ih =>
      rw [cost_step cost ⟨k + 1, hk⟩]
      exact (Nat.add_le_add_right ((ih (by omega)).trans (hstep k hk)) _).trans (hrow _).1
  cases n with
  | zero => simp
  | succ n =>
    have h := (bound n (by omega)).trans (hrow _).2
    simpa only [costBefore, Fin.is_lt, ↓reduceIte] using h

private theorem sound {i : Instance} {r : Fin i.1.length → Row} (h : Good i r) :
    TwoMachineSingleServerUnitTotalTardinessFeasible i := by
  have row := fun j => fits_spec (h.1 j)
  have step (k : ℕ) (hk : k + 1 < i.1.length) :
      (r ⟨k, by omega⟩).tag < (r ⟨k + 1, hk⟩).tag ∧
      (r ⟨k, by omega⟩).bill ≤ (r ⟨k + 1, hk⟩).paid := by
    have he := h.2.1 k hk
    simpa [link, (row ⟨k, by omega⟩).1.ne', (row ⟨k + 1, hk⟩).1.ne'] using he
  have mono : StrictMono (fun j => (r j).tag) := by
    suffices ∀ (n : ℕ) (f : Fin n → ℕ), (∀ k (hk : k + 1 < n),
        f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩) → StrictMono f from
      this _ _ (fun k hk => (step k hk).1)
    rintro (_ | n) f hf
    · exact fun i => Fin.elim0 i
    · exact Fin.strictMono_iff_lt_succ.mpr fun k => hf k.val (by omega)
  have pair (j k : Fin i.1.length) (hne : j ≠ k) := by
    have hj := (row j).2.2.1
    have hk := (row k).2.2.1
    have hp := (compatible_iff (by omega) (by omega) (mono.injective.ne hne)).mp (h.2.2 j k)
    rw [hj, hk] at hp
    exact hp
  refine ⟨fun j => ⟨(r j).machine, (row j).2.1⟩, fun j => (r j).start,
    ⟨fun j k hne => (pair j k hne).1, fun j k hne e => (pair j k hne).2 (congrArg Fin.val e)⟩,
    cost_le (r := r) _ (fun j => (row j).2.2.2) (fun k hk => (step k hk).2)⟩

private theorem complete {i : Instance} (h : TwoMachineSingleServerUnitTotalTardinessFeasible i) :
    ∃ r, Good i r ∧ ∀ j, (r j).tag = j.val + 1 := by
  obtain ⟨μ, t, hs, hK⟩ := h
  let stop := fun j => t j + (i.1.get j).1
  let cost := fun j => stop j + 1 - (i.1.get j).2
  let p := costBefore cost
  let r : Fin i.1.length → Row := fun j =>
    ⟨j.val + 1, (μ j).val, t j, stop j, stop j + 1, p j.val, p (j.val + 1),
      p j.val + (stop j + 1) + 1, p (j.val + 1) + (i.1.get j).2 + 1⟩
  refine ⟨r, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro j
    have hk : p (j.val + 1) ≤ i.2 := by
      apply le_trans _ hK
      apply Finset.sum_le_sum
      intro k _
      split <;> simp [cost, stop]
    have he : p (j.val + 1) = p j.val + (stop j + 1 - (i.1.get j).2) := cost_step cost j
    simp [fits, r, stop] at he ⊢
    omega
  · intro k hk
    simp [link, r]
  · intro j k
    by_cases e : j = k
    · simp [e, compatible]
    have ne : (r j).tag ≠ (r k).tag := fun eq => e (Fin.ext (Nat.succ.inj eq))
    apply (compatible_iff (by simp [r, stop]) (by simp [r, stop]) ne).mpr
    exact ⟨hs.1 j k e, fun he => hs.2 j k e (Fin.ext he)⟩

/-! ### Bit length -/

private theorem row_bound {r : Row} {K s d n : ℕ} (h : fits K s d r = true)
    (ht : r.tag ≤ n) (hk : K < 2 ^ (n + 1)) (hd : d < 2 ^ (n + 1)) :
    (delimit (pack r)).length ≤ 36 * n + 91 := by
  have hn : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  simp [fits] at h
  rw [length_delimit]
  unfold pack
  have hb := list_nat_encode_length_le [r.tag, r.machine, r.start, r.stop, r.finish,
    r.paid, r.bill, r.lhs, r.rhs] (n + 2) (by
      intro v hv
      rw [Nat.size_le, pow_succ]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      omega)
  simp only [List.length_cons, List.length_nil] at hb
  omega

private theorem tape_bound {i : Instance} {x : Bits} (hx : bitDecode x = some i)
    {r : Fin i.1.length → Row} (h : Good i r) (ht : ∀ j, (r j).tag = j.val + 1) :
    (tape (fun j => pack (r j))).length ≤ x.length * (36 * x.length + 91) := by
  obtain ⟨hk, a, ha, hf⟩ := input_fields hx
  have hn := decoded_fst_list_length_le hx
  have small (p : Bits) (hp : p.length ≤ x.length) : decodeNat p < 2 ^ (x.length + 1) := by
    have hb := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, length_encodeNat] at hb
    exact Nat.size_le.mp (by omega)
  have k := small (afterFrame x) (length_afterFrame_le x)
  rw [hk] at k
  have hrow (j : Fin i.1.length) : (delimit (pack (r j))).length ≤ 36 * x.length + 91 := by
    apply row_bound (h.1 j) (by rw [ht]; omega) k
    rw [← (hf j).2]
    apply small _ ((length_afterFrame_le _).trans ?_)
    have hj : delimit (a j) ∈ (List.ofFn a).map delimit :=
      List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
    have hl : (delimit (a j)).length ≤ (firstFrame x).length := by
      rw [ha, tape, List.length_flatten]
      exact List.le_sum_of_mem (List.mem_map_of_mem hj)
    rw [length_delimit] at hl
    have := length_frames x
    omega
  unfold tape
  rw [List.length_flatten, List.map_map]
  apply (List.sum_le_length_nsmul _ (36 * x.length + 91) ?_).trans
  · simpa using Nat.mul_le_mul_right (36 * x.length + 91) hn
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact hrow j

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit processing times, total tardiness
(`P2;S1|p_i=1|ΣT_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem twoMachineSingleServerUnitTotalTardiness_mem_NP :
    twoMachineSingleServerUnitTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 36 * Polynomial.X + Polynomial.C 91), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoMachineSingleServerUnitTotalTardinessDec, hx, verify]
  | some i =>
    simp only [twoMachineSingleServerUnitTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨r, hr, ht⟩ := complete h
      refine ⟨tape (fun j => pack (r j)), by simpa using tape_bound hx hr ht, ?_⟩
      simpa only [verify_iff hx, read_pack] using hr
    · rintro ⟨w, _, hw⟩
      obtain ⟨b, rfl⟩ := rows_of_accept hx hw
      exact sound ((verify_iff hx b).mp hw)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
