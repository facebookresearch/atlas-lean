/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Single-server scheduling with equal processing times: NP membership for total completion time

Each job has a certificate row, in input order. Besides the setup start and machine it records
both interval endpoints and the running total before and after the job. Three masks on the same
four numbers verify these times. Consecutive rows must agree on the intervening total. Since the
processing time is positive, the totals before jobs also distinguish jobs in the pairwise test.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open SingleServerTwoMachinesEqualSetupMakespan (IsSingleServerSchedule)
open EqualCardinalityPartition (Bits frames)

private abbrev Instance := SingleServerTwoMachinesEqualProcessingTotalCompletionInstance

-- All projections are total: arbitrary row payloads assign some times and one of two machines.
private def column : ℕ → Bits → Bits
  | 0, r => firstFrame r
  | k + 1, r => column k (afterFrame r)

private def val (k : ℕ) (r : Bits) := decodeNat (column k r)

private def machine (r : Bits) : Fin 2 :=
  if (column 5 r).headD false then 1 else 0

-- The first five columns are the setup start, setup end, completion, prior total and new total.
-- The final column is the machine bit.
private def row (t u c b d : ℕ) (m : Fin 2) : Bits :=
  frames [encodeNat t, encodeNat u, encodeNat c, encodeNat b, encodeNat d, [decide (m = 1)]]

private def clocks (p s r : Bits) : Bool :=
  let amounts := [val 0 r, decodeNat s, decodeNat p, val 3 r]
  !r.isEmpty && ssCheck (encodeSS amounts (val 1 r)) [true, true] &&
    ssCheck (encodeSS amounts (val 2 r)) [true, true, true] &&
    ssCheck (encodeSS amounts (val 4 r)) [true, true, true, true]

-- Empty rows are sentinels only: zero initial total on the left, budget test on the right.
private def carry (K prev next : Bits) : Bool :=
  if next.isEmpty then !decide (decodeNat K < val 4 prev) else decide (val 4 prev = val 3 next)

private def apart (j : ℕ) (r q : Bits) : Bool :=
  !(decide (val 0 r < val j r) && decide (val 0 r < val j q) &&
    decide (val 0 q < val j r) && decide (val 0 q < val j q))

private def compatible (r q : Bits) : Bool :=
  decide (val 3 r = val 3 q) || (apart 1 r q && (decide (machine r ≠ machine q) || apart 2 r q))

private def verify (z : Bits × Bits) : Bool :=
  let x := z.1
  let w := z.2
  (bitDecode (α := Instance) x).isSome && decide (decodeNat [] < decodeNat (firstFrame x)) &&
    all2 clocks (firstFrame x) (firstFrame (afterFrame x)) w &&
    all2 carry (afterFrame (afterFrame x)) (delimit [] ++ w) (w ++ delimit []) &&
    allF (fun rs r => allF compatible r rs) w w

/-! ### Polynomial time on the raw input and certificate -/

private theorem polyColumn (j : ℕ) : IsPolyTime (column j) := by
  induction j with
  | zero => exact polyFirstFrame
  | succ j ih => exact polyAfterFrame.comp ih

private theorem polyClocks : IsPolyTime fun z =>
    clocks (firstFrame z) (firstFrame (afterFrame z)) (afterFrame (afterFrame z)) := by
  let R := afterFrame ∘ afterFrame
  have hR : IsPolyTime R := polyAfterFrame.comp polyAfterFrame
  have norm {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime fun z => encodeNat (decodeNat (f z)) := by
    simp only [← normalizeNat_eq_encode_decode]
    exact hf.comp NormalizeMachine.isPolyTime_normalizeNat
  have hAmounts := polyPack (norm (hR.comp (polyColumn 0)))
    (polyPack (norm (polyAfterFrame.comp polyFirstFrame)) (polyPack (norm polyFirstFrame)
      (polyPack (norm (hR.comp (polyColumn 3))) (polyConst []))))
  have mask (k : ℕ) (bits : Bits) : IsPolyTime fun z => ssCheck
      (encodeSS [val 0 (R z), decodeNat (firstFrame (afterFrame z)), decodeNat (firstFrame z),
        val 3 (R z)] (val k (R z))) bits :=
    (StreamScan.polyPair (polyPack (norm (hR.comp (polyColumn k))) hAmounts)
      (polyConst bits)).comp isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (hR.comp polyIsEmpty))
    (mask 1 [true, true])) (mask 2 [true, true, true])) (mask 4 [true, true, true, true])

private theorem polyCompatible : IsPolyTime fun z => compatible (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have sep (k : ℕ) : IsPolyTime fun z => apart k (firstFrame z) (afterFrame z) :=
    polyNotB (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (f.comp (polyColumn 0)) (f.comp (polyColumn k)))
      (polyNatLt (f.comp (polyColumn 0)) (a.comp (polyColumn k))))
      (polyNatLt (a.comp (polyColumn 0)) (f.comp (polyColumn k))))
      (polyNatLt (a.comp (polyColumn 0)) (a.comp (polyColumn k))))
  have diff := combine (fun b c => decide ((if b then 1 else 0 : Fin 2) ≠ (if c then 1 else 0)))
    (polyHead (f.comp (polyColumn 5))) (polyHead (a.comp (polyColumn 5)))
  exact combine Bool.or (polyNatEq (f.comp (polyColumn 3)) (a.comp (polyColumn 3)))
    (combine Bool.and (sep 1) (combine Bool.or diff (sep 2)))

private theorem verify_poly : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp unframe
  have w := a.comp unframe
  have dec : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have links : IsPolyTime fun z => carry (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    polyIteB ((a.comp a).comp polyIsEmpty) (polyNotB (polyNatLt f ((a.comp f).comp (polyColumn 4))))
      (polyNatEq ((a.comp f).comp (polyColumn 4)) ((a.comp a).comp (polyColumn 3)))
  have pairs := polyAllF (P := fun rs r => allF compatible r rs)
    (polyAllF (P := compatible) polyCompatible a f) w w
  have check := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (dec _ x)
    (polyNatLt (polyConst []) (x.comp f)))
    (polyAll2 (P := clocks) polyClocks (x.comp f) ((x.comp a).comp f) w))
    (polyAll2 (P := carry) links ((x.comp a).comp a) (polyPack (polyConst []) w)
      (StreamScan.polyAppend w (polyConst (delimit []))))) pairs
  apply polyFromRaw check
  rintro ⟨u, v⟩
  have enc : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Reading the three tests -/

private theorem clocks_iff (p s r : Bits) : clocks p s r = true ↔
    r ≠ [] ∧ val 1 r = val 0 r + decodeNat s ∧ val 2 r = val 1 r + decodeNat p ∧
      val 4 r = val 3 r + val 2 r := by
  simp only [clocks, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    ssCheck_encode, and_assoc]
  apply and_congr_right
  intro _
  simp [pick]
  omega

private theorem apart_iff (j : ℕ) (r q : Bits) : apart j r q = true ↔
    Disjoint (Finset.Ico (val 0 r) (val j r)) (Finset.Ico (val 0 q) (val j q)) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  simp only [apart, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

variable {n : ℕ}

private def balance (R : Fin n → Bits) (k : ℕ) := val 4 (([] :: List.ofFn R).getD k [])

private theorem balance_succ (R : Fin n → Bits) (j : Fin n) :
    balance R (j.val + 1) = val 4 (R j) := by
  simp [balance, j.isLt]

private theorem carry_iff (K : Bits) (R : Fin n → Bits) (hn : ∀ j, R j ≠ []) :
    all2 carry K (delimit [] ++ frames (List.ofFn R)) (frames (List.ofFn R) ++ delimit []) = true ↔
      (∀ j, balance R j.val = val 3 (R j)) ∧ balance R n ≤ decodeNat K := by
  let rs := List.ofFn R
  have he : frames rs ++ delimit [] = frames (rs ++ [[]]) := by simp [frames]
  rw [he]
  change all2 carry K (frames ([] :: rs)) (frames (rs ++ [[]])) = true ↔ _
  unfold frames
  rw [all2_frames]
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add, decide_true,
    Bool.true_and, List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip]
  have hlen : rs.length = n := List.length_ofFn
  have get (i : ℕ) (h : i < ([] :: rs).length) : val 4 (([] :: rs)[i]) = balance R i := by
    rw [balance, List.getD_eq_getElem _ _ h]
  have last (h : n < (rs ++ [[]]).length) : (rs ++ [[]])[n] = [] := by
    rw [List.getElem_append_right hlen.le]
    simp [hlen]
  constructor
  · intro h
    constructor
    · intro j
      have hj := h j.val (by simp [hlen])
      rw [List.getElem_append_left (by omega), List.getElem_ofFn] at hj
      simpa only [carry, List.isEmpty_iff, hn, ↓reduceIte, decide_eq_true_eq, get] using hj
    · have hk := h n (by simp [hlen])
      rw [last] at hk
      simpa [carry, get] using hk
  · rintro ⟨h, hk⟩ i hi
    have hi' : i ≤ n := by simpa [hlen] using hi
    rcases Nat.eq_or_lt_of_le hi' with heq | hlt
    · subst i
      rw [last]
      simp [carry, get, hk]
    · rw [List.getElem_append_left (by omega), List.getElem_ofFn]
      simp only [carry, List.isEmpty_iff, hn, ↓reduceIte, get, decide_eq_true_eq]
      exact h ⟨i, hlt⟩

private def Times (p : ℕ) (s : List ℕ) (R : Fin s.length → Bits) : Prop :=
  ∀ j, R j ≠ [] ∧ val 1 (R j) = val 0 (R j) + s.get j ∧ val 2 (R j) = val 1 (R j) + p ∧
    val 4 (R j) = val 3 (R j) + val 2 (R j)

private theorem times_iff {S : Bits} {s : List ℕ} (hs : bitDecode S = some s) (p : Bits)
    (R : Fin s.length → Bits) :
    all2 clocks p S (frames (List.ofFn R)) = true ↔ Times (decodeNat p) s R := by
  rw [decode_list_nat] at hs
  obtain ⟨bs, hb, hbs⟩ := Option.map_eq_some_iff.mp hs
  have hl : bs.length = s.length := by rw [← hbs, List.length_map]
  simp only [all2, hb, frames, undelimitBlocks_flatten_delimit, List.length_ofFn, hl, decide_true,
    Bool.true_and, List.all_eq_true, List.forall_mem_iff_getElem, List.getElem_zip,
    List.getElem_ofFn, clocks_iff]
  have field (i : ℕ) (hi : i < bs.length) : decodeNat bs[i] = s.get ⟨i, by omega⟩ := by
    subst s
    simp
  simp only [field]
  exact ⟨fun h j => h j.val (by simp [hl]), fun h i hi => h ⟨i, by simpa [hl] using hi⟩⟩

private theorem verify_iff {p K : ℕ} {s : List ℕ} {x : Bits} (hx : bitDecode x = some (p, s, K))
    (R : Fin s.length → Bits) : verify (x, frames (List.ofFn R)) = true ↔
      0 < p ∧ Times p s R ∧ ((∀ j, balance R j.val = val 3 (R j)) ∧ balance R s.length ≤ K) ∧
      ∀ j k, compatible (R j) (R k) = true := by
  obtain ⟨hp, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, hk⟩ := decode_pair_fields hr
  have ep : decodeNat (firstFrame x) = p := Option.some.inj hp
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
  have hframes : undelimitBlocks (frames (List.ofFn R)) = some (List.ofFn R) :=
    undelimitBlocks_flatten_delimit _
  have zero : decodeNat [] = 0 := rfl
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, zero, ep,
    decide_eq_true_eq, times_iff hs, allF, hframes, List.all_eq_true, List.mem_ofFn, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro ht
  rw [carry_iff _ _ (fun j => (ht j).1), ek]
  simp [and_assoc]

private theorem rows_of_verify {p K : ℕ} {s : List ℕ} {x w : Bits}
    (hx : bitDecode x = some (p, s, K)) (hv : verify (x, w) = true) :
    ∃ R : Fin s.length → Bits, w = frames (List.ofFn R) := by
  obtain ⟨_, hr⟩ := decode_pair_fields hx
  obtain ⟨hs, _⟩ := decode_pair_fields hr
  rw [decode_list_nat] at hs
  obtain ⟨bs, hb, hbs⟩ := Option.map_eq_some_iff.mp hs
  simp only [verify, Bool.and_eq_true] at hv
  have hf := hv.1.1.2
  cases hw : undelimitBlocks w with
  | none => simp [all2, hw] at hf
  | some rs =>
    simp only [all2, hb, hw, Bool.and_eq_true, decide_eq_true_eq] at hf
    have hl : rs.length = s.length := by rw [← hbs, List.length_map, hf.1]
    refine ⟨fun j => rs[j.val]'(by omega), ?_⟩
    rw [blocks_decode_sound hw]
    congr 2
    exact List.ext_getElem (by simp [hl]) fun i _ _ => by simp

/-! ### The budget and the pairwise constraints -/

private def spent (c : Fin n → ℕ) (k : ℕ) := ∑ j, if j.val < k then c j else 0

private theorem spent_succ (c : Fin n → ℕ) (j : Fin n) :
    spent c (j.val + 1) = spent c j.val + c j := by
  have add (i : Fin n) : (if i.val < j.val + 1 then c i else 0) =
      (if i.val < j.val then c i else 0) + (if i = j then c i else 0) := by
    split_ifs <;> omega
  simp only [spent, add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem spent_mono (c : Fin n → ℕ) : Monotone (spent c) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro k _
  split_ifs <;> omega

private theorem spent_all (c : Fin n → ℕ) : spent c n = ∑ j, c j := by
  simp [spent]

private theorem balance_eq (R : Fin n → Bits) (c : Fin n → ℕ)
    (h : ∀ j : Fin n, val 4 (R j) = spent c (j.val + 1)) (k : ℕ) (hk : k ≤ n) :
    balance R k = spent c k := by
  cases k with
  | zero =>
    have h0 : balance R 0 = 0 := rfl
    simp [h0, spent]
  | succ k => exact (balance_succ R ⟨k, hk⟩).trans (h ⟨k, hk⟩)

private theorem sound {p K : ℕ} {s : List ℕ} {x w : Bits} (hx : bitDecode x = some (p, s, K))
    (hv : verify (x, w) = true) :
    WellFormed (p, s, K) ∧
      SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible (p, s, K) := by
  obtain ⟨R, rfl⟩ := rows_of_verify hx hv
  obtain ⟨hp, ht, ⟨hb, hk⟩, pairs⟩ := (verify_iff hx R).mp hv
  let c (j : Fin s.length) := val 0 (R j) + s.get j + p
  have hc (j) : val 2 (R j) = c j := by rw [(ht j).2.2.1, (ht j).2.1]
  have total (k : ℕ) (h : k ≤ s.length) : balance R k = spent c k := by
    induction k with
    | zero =>
      have h0 : balance R 0 = 0 := rfl
      simp [h0, spent]
    | succ k ih =>
      let j : Fin s.length := ⟨k, h⟩
      rw [balance_succ R j, (ht j).2.2.2, ← hb j, hc j, spent_succ c j, ih (by omega)]
  have inc : StrictMono fun j => val 3 (R j) := by
    intro i j hij
    change val 3 (R i) < val 3 (R j)
    rw [← hb i, ← hb j, total _ i.isLt.le, total _ j.isLt.le]
    have pos : 0 < c i := Nat.add_pos_right _ hp
    calc
      spent c i.val < spent c (i.val + 1) := by rw [spent_succ]; omega
      _ ≤ spent c j.val := spent_mono c hij
  have both (i j : Fin s.length) (hne : i ≠ j) :
      apart 1 (R i) (R j) = true ∧
        (machine (R i) ≠ machine (R j) ∨ apart 2 (R i) (R j) = true) := by
    have hne' : val 3 (R i) ≠ val 3 (R j) := inc.injective.ne hne
    simpa only [compatible, hne', decide_false, Bool.false_or, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] using pairs i j
  refine ⟨hp, machine ∘ R, val 0 ∘ R, ⟨?_, ?_⟩, ?_⟩
  · intro i j hne
    have h := (apart_iff _ _ _).mp (both i j hne).1
    rw [(ht i).2.1, (ht j).2.1] at h
    exact h
  · intro i j hne hm
    have h := (apart_iff _ _ _).mp ((both i j hne).2.resolve_left (not_not.mpr hm))
    rw [hc i, hc j] at h
    exact h
  · rw [total _ le_rfl, spent_all] at hk
    exact hk

private def table {s : List ℕ} (p : ℕ) (m : Fin s.length → Fin 2) (t : Fin s.length → ℕ)
    (j : Fin s.length) : Bits :=
  let c := fun i => t i + s.get i + p
  row (t j) (t j + s.get j) (c j) (spent c j.val) (spent c (j.val + 1)) (m j)

private theorem row_fields (t u c b d : ℕ) (m : Fin 2) :
    let r := row t u c b d m
    r ≠ [] ∧ val 0 r = t ∧ val 1 r = u ∧ val 2 r = c ∧ val 3 r = b ∧ val 4 r = d ∧
      machine r = m := by
  have hm : (if m = 1 then (1 : Fin 2) else 0) = m := by split <;> omega
  have hne : row t u c b d m ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [row, frames, length_delimit] at this
  refine ⟨hne, ?_⟩
  simp only [val, machine, row, frames, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, column, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    List.headD_cons, decide_eq_true_eq, hm, and_self]

private theorem complete {p K : ℕ} {s : List ℕ} {x : Bits} (hx : bitDecode x = some (p, s, K))
    (hp : 0 < p) (m : Fin s.length → Fin 2) (t : Fin s.length → ℕ)
    (hs : IsSingleServerSchedule s.get (fun _ => p) m t)
    (hk : (∑ j, (t j + s.get j + p)) ≤ K) :
    verify (x, frames (List.ofFn (table (s := s) p m t))) = true := by
  let c := fun j => t j + s.get j + p
  let R := table (s := s) p m t
  have fields (j : Fin s.length) :
      R j ≠ [] ∧ val 0 (R j) = t j ∧ val 1 (R j) = t j + s.get j ∧ val 2 (R j) = c j ∧
        val 3 (R j) = spent c j.val ∧ val 4 (R j) = spent c (j.val + 1) ∧ machine (R j) = m j :=
    row_fields _ _ _ _ _ _
  have bal := balance_eq R c (fun j => (fields j).2.2.2.2.2.1)
  apply (verify_iff hx R).mpr
  refine ⟨hp, ?_, ⟨fun j => (bal _ j.isLt.le).trans (fields j).2.2.2.2.1.symm, ?_⟩, ?_⟩
  · intro j
    obtain ⟨hn, h₀, h₁, h₂, h₃, h₄, _⟩ := fields j
    exact ⟨hn, by rw [h₀, h₁], by rw [h₁, h₂], by rw [h₄, h₃, h₂, spent_succ]⟩
  · rw [bal _ le_rfl, spent_all]
    exact hk
  · intro j k
    simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, apart_iff]
    by_cases h : j = k
    · left; rw [h]
    obtain ⟨_, tj, uj, cj, _, _, mj⟩ := fields j
    obtain ⟨_, tk, uk, ck, _, _, mk⟩ := fields k
    rw [tj, tk, uj, uk, cj, ck, mj, mk]
    exact Or.inr ⟨hs.1 j k h, or_iff_not_imp_left.mpr fun he => hs.2 j k h (not_not.mp he)⟩

/-! ### A quadratic bound even for noncanonical instances -/

private theorem table_length {p K : ℕ} {s : List ℕ} {x : Bits}
    (hx : bitDecode x = some (p, s, K)) (m : Fin s.length → Fin 2) (t : Fin s.length → ℕ)
    (hk : (∑ j, (t j + s.get j + p)) ≤ K) :
    (frames (List.ofFn (table (s := s) p m t))).length ≤ x.length * (20 * x.length + 37) := by
  have hlen := decoded_middle_list_length_le hx
  have hsize : K.size ≤ x.length + 1 := by
    obtain ⟨a, y, rfl, _, hy⟩ := decoded_pair_parts hx
    obtain ⟨b, z, rfl, _, hz⟩ := decoded_pair_parts hy
    have eq : decodeNat z = K := Option.some.inj hz
    have hn := length_normalizeNat_le z
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, eq] at hn
    simp only [List.length_append]
    omega
  let c := fun i => t i + s.get i + p
  have all : spent c s.length ≤ K := by rw [spent_all]; exact hk
  rw [frames, List.length_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ Finset.univ.card (α := Fin s.length) • (20 * x.length + 37) := by
      apply Finset.sum_le_card_nsmul
      intro j _
      have hd := (spent_mono c (show j.val + 1 ≤ s.length from j.isLt)).trans all
      have hb := (spent_mono c j.isLt.le).trans all
      have hc : c j ≤ K := by rw [spent_succ] at hd; omega
      have hu : t j + s.get j ≤ K := (Nat.le_add_right _ p).trans hc
      have ht := (Nat.le_add_right _ (s.get j)).trans hu
      have bound {i : ℕ} (h : i ≤ K) := (Nat.size_le_size h).trans hsize
      have := bound ht
      have := bound hu
      have := bound hc
      have := bound hb
      have := bound hd
      change (delimit (row (t j) (t j + s.get j) (c j) (spent c j.val)
        (spent c (j.val + 1)) (m j))).length ≤ _
      simp only [row, frames, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat, List.length_cons,
        List.length_nil]
      omega
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (20 * x.length + 37) hlen

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, total completion time
(`P2;S1|p_i=p|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleServerTwoMachinesEqualProcessingTotalCompletion_mem_NP :
    singleServerTwoMachinesEqualProcessingTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 20 * Polynomial.X + Polynomial.C 37), verify,
    verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [singleServerTwoMachinesEqualProcessingTotalCompletionDec, hx, verify]
  | some i =>
    obtain ⟨p, s, K⟩ := i
    simp only [singleServerTwoMachinesEqualProcessingTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hp, m, t, hs, hk⟩
      exact ⟨_, by simpa using table_length hx m t hk, complete hx hp m t hs hk⟩
    · rintro ⟨w, _, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
