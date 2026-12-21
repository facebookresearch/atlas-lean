/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Sort

/-!
# Weighted completion time in a two-machine unit flow shop with chains is in NP

One row per job records a countdown, both start times, the job's contribution to the
objective and the sum from this row onwards. Comparing the table with a shifted copy
checks the countdown and the suffix sums. The countdown distinguishes different jobs
when comparing all pairs of rows. Strict progress along arcs rules out cycles.

Ranking the occupied time slots makes the witness short even for jobs of weight zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job Arc WellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Instance := TwoProcessorUnitFlowShopChainsTardinessInstance

private def number (s : Bits) := decodeNat (firstFrame s)
private def left (s : Bits) := number (afterFrame s)
private def right (s : Bits) := left (afterFrame s)
private def charge (s : Bits) := right (afterFrame s)
private def total (s : Bits) := decodeNat (afterFrame (afterFrame (afterFrame (afterFrame s))))

private def fits (_ d s : Bits) :=
  decide (left s < right s) && decide (charge s = decodeNat d * (right s + 1))

private def step (_ s t : Bits) :=
  decide (number s = number t + 1) && decide (total s = charge s + total t)

private def tally (w : Bits) := all2 step [] w (afterFrame (w ++ delimit []))

private def disjoint (s t : Bits) :=
  decide (number s = number t) || (!decide (left s = left t) && !decide (right s = right t))

private def ordered (w e : Bits) :=
  frameLt (firstFrame e) w && (frameLt (afterFrame e) w &&
    decide (right (frameAt (firstFrame e) w) < left (frameAt (afterFrame e) w)))

private def chain (e f : Bits) :=
  !(decide (number e = number f) ^^ decide (decodeNat (afterFrame e) = decodeNat (afterFrame f)))

private def pairs (p : Bits → Bits → Bool) (x : Bits) :=
  allF (fun ys y => allF p y ys) x x

private def verify (q : Bits × Bits) :=
  let x := q.1
  let w := q.2
  let es := firstFrame (afterFrame x)
  (bitDecode (α := Instance) x).isSome &&
    (all2 fits [] (firstFrame x) w && (tally w && (pairs disjoint w &&
      (allF ordered w es && (pairs chain es &&
        !decide (decodeNat (afterFrame (afterFrame x)) < total (firstFrame w)))))))

/-! ### Accounting for the rows -/

private def packRows (rs : List Bits) := (rs.map delimit).flatten
private def table {n : ℕ} (r : Fin n → Bits) := packRows (List.ofFn r)

private theorem table_succ {n : ℕ} (r : Fin (n + 1) → Bits) :
    table r = delimit (r 0) ++ table (fun j : Fin n => r j.succ) := by
  simp [table, List.ofFn_succ, packRows]

private theorem tally_cons (s : Bits) (rs : List Bits) :
    tally (delimit s ++ packRows rs) = true ↔
    (number s = number (firstFrame (packRows rs)) + 1 ∧
      total s = charge s + total (firstFrame (packRows rs))) ∧ tally (packRows rs) = true := by
  have spec (xs : List Bits) : tally (packRows xs) = true ↔
      ∀ p ∈ xs.zip (xs ++ [[]]).tail, step [] p.1 p.2 = true := by
    have eq : afterFrame (packRows xs ++ delimit []) = packRows (xs ++ [[]]).tail := by
      rw [show packRows xs ++ delimit [] = packRows (xs ++ [[]]) by simp [packRows]]
      generalize xs ++ [[]] = ys
      cases ys with
      | nil => rfl
      | cons y ys => exact afterFrame_delimit y (packRows ys)
    rw [tally, eq, packRows, packRows, all2_frames]
    simp
  change tally (packRows (s :: rs)) = true ↔ _
  rw [spec, spec]
  cases rs with
  | nil => simp [packRows, step]
  | cons t ts =>
    rw [show packRows (t :: ts) = delimit t ++ packRows ts from rfl, firstFrame_delimit]
    simp [step]

private theorem tally_succ {n : ℕ} (r : Fin (n + 1) → Bits) :
    let w := table (fun j : Fin n => r j.succ)
    tally (table r) = true ↔ (number (r 0) = number (firstFrame w) + 1 ∧
      total (r 0) = charge (r 0) + total (firstFrame w)) ∧ tally w = true := by
  rw [table_succ]
  exact tally_cons _ _

private theorem readTally {n : ℕ} (r : Fin n → Bits) (h : tally (table r) = true) :
    number (firstFrame (table r)) = n ∧ total (firstFrame (table r)) = ∑ j, charge (r j) ∧
    ∀ j, number (r j) = n - j.val := by
  induction n with
  | zero => simp [table, packRows, number, total, decodeNat_eq_zero_iff]
  | succ n ih =>
    obtain ⟨⟨hl, ht⟩, hr⟩ := (tally_succ r).mp h
    obtain ⟨hn, hs, hj⟩ := ih _ hr
    rw [table_succ, firstFrame_delimit, Fin.sum_univ_succ, hl, ht, hn, hs]
    refine ⟨rfl, rfl, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => rw [hl, hn]; rfl
    | succ k => simpa using hj k

private def Match (i : Instance) (r : Job i → Bits) :=
  ∀ j, left (r j) < right (r j) ∧ charge (r j) = weight i j * (right (r j) + 1)

private theorem matchTable {i : Instance} {ds : Bits} (hd : bitDecode ds = some i.1)
    (r : Job i → Bits) : all2 fits [] ds (table r) = true ↔ Match i r := by
  rw [decode_list_nat] at hd
  obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp hd
  have hl : ps.length = i.1.length := by rw [← he, List.length_map]
  have hz : (ps.zip (List.ofFn r)).length = i.1.length := by simp [hl]
  simp only [all2, hp, table, packRows, undelimitBlocks_flatten_delimit, Bool.and_eq_true,
    decide_eq_true_eq, List.length_ofFn, hl, true_and, List.all_eq_true,
    List.forall_mem_iff_get, List.get_eq_getElem, List.getElem_zip, List.getElem_ofFn, fits, Match]
  have eq (j : Job i) : weight i j = decodeNat (ps[j.val]'(hl.symm ▸ j.isLt)) := by
    have h := congrArg (fun l : List ℕ => l.getD j.val 0) he
    have hj : j.val < (ps.map decodeNat).length := by rw [he]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj, List.getElem_map, List.getD_eq_getElem _ _ j.isLt] at h
    exact h.symm
  constructor
  · intro h j
    rw [eq j]
    exact h ⟨j.val, hz.symm ▸ j.isLt⟩
  · intro h j
    have hj := h (Fin.cast hz j)
    rw [eq] at hj
    exact hj

private theorem extract {i : Instance} {ds w : Bits} (hd : bitDecode ds = some i.1)
    (h : all2 fits [] ds w = true) : ∃ r : Job i → Bits, w = table r := by
  rw [decode_list_nat] at hd
  obtain ⟨ps, hp, he⟩ := Option.map_eq_some_iff.mp hd
  cases hw : undelimitBlocks w with
  | none => simp [all2, hw, hp] at h
  | some rs =>
    simp only [all2, hp, hw, Bool.and_eq_true, decide_eq_true_eq] at h
    have hr : rs.length = i.1.length := by rw [← he, List.length_map, h.1]
    refine ⟨fun j => rs.get (Fin.cast hr.symm j), ?_⟩
    rw [blocks_decode_sound hw, table, ← List.ofFn_congr hr rs.get, List.ofFn_get, packRows]

private theorem pairsTable {n : ℕ} (r : Fin n → Bits) :
    pairs disjoint (table r) = true ↔ ∀ j k, number (r j) = number (r k) ∨
      (left (r j) ≠ left (r k) ∧ right (r j) ≠ right (r k)) := by
  simp only [pairs, table, packRows, allF, undelimitBlocks_flatten_delimit]
  simp [List.mem_ofFn, disjoint]

private def ArcTest {n : ℕ} (r : Fin n → Bits) (a : ℕ × ℕ) : Prop :=
  ∃ j k : Fin n, (j.val, k.val) = a ∧ right (r j) < left (r k)

private theorem orderedTable {n : ℕ} (r : Fin n → Bits) {e : Bits} {a : ℕ × ℕ}
    (he : bitDecode e = some a) : ordered (table r) e = true ↔ ArcTest r a := by
  obtain ⟨j, k⟩ := a
  obtain ⟨hj, hk⟩ := decode_pair_fields he
  simp only [ordered, frameLt, frameAt, table, packRows, undelimitBlocks_flatten_delimit,
    List.length_ofFn, (Option.some.inj hj : decodeNat (firstFrame e) = j),
    (Option.some.inj hk : decodeNat (afterFrame e) = k), Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hj, hk, h⟩
    rw [List.getD_eq_getElem _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa),
      List.getElem_ofFn, List.getElem_ofFn] at h
    exact ⟨⟨j, hj⟩, ⟨k, hk⟩, rfl, h⟩
  · rintro ⟨u, v, h, hlt⟩
    cases h
    simp [u.isLt, v.isLt, hlt]

private theorem chains {es : Bits} {arcs : List (ℕ × ℕ)} (he : bitDecode es = some arcs) :
    pairs chain es = true ↔ ∀ a ∈ arcs, ∀ b ∈ arcs, (a.1 = b.1 ↔ a.2 = b.2) := by
  let test (a b : ℕ × ℕ) := decide (a.1 = b.1 ↔ a.2 = b.2)
  have pair (e a) (ha : bitDecode e = some (a : ℕ × ℕ)) :
      allF chain e es = arcs.all (test a) := by
    apply allF_decode he
    rintro f ⟨u, v⟩ hb
    obtain ⟨j, k⟩ := a
    obtain ⟨hj, hk⟩ := decode_pair_fields ha
    obtain ⟨hu, hv⟩ := decode_pair_fields hb
    simp only [chain, number, test, (Option.some.inj hj : decodeNat (firstFrame e) = j),
      (Option.some.inj hk : decodeNat (afterFrame e) = k),
      (Option.some.inj hu : decodeNat (firstFrame f) = u),
      (Option.some.inj hv : decodeNat (afterFrame f) = v)]
    by_cases h : j = u <;> by_cases h' : k = v <;> simp [h, h']
  rw [pairs, allF_decode he (Q := fun a => arcs.all (test a)) pair]
  simp [test]

private theorem verifyTable {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (r : Job i → Bits) : verify (x, table r) = true ↔
    Match i r ∧ tally (table r) = true ∧
    (∀ j k, number (r j) = number (r k) ∨
      (left (r j) ≠ left (r k) ∧ right (r j) ≠ right (r k))) ∧
    (∀ e ∈ i.2.1, ArcTest r e) ∧
    (∀ a ∈ i.2.1, ∀ b ∈ i.2.1, (a.1 = b.1 ↔ a.2 = b.2)) ∧
    total (firstFrame (table r)) ≤ i.2.2 := by
  classical
  obtain ⟨hd, h⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields h
  have ho : allF ordered (table r) (firstFrame (afterFrame x)) =
      i.2.1.all (fun a => decide (ArcTest r a)) := by
    apply allF_decode he
    intro e a ha
    rw [Bool.eq_iff_iff, orderedTable r ha, decide_eq_true_eq]
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    matchTable hd r, pairsTable, ho, List.all_eq_true, decide_eq_true_eq, chains he,
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = i.2.2),
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

private theorem sound {x w : Bits} {i : Instance} (hx : bitDecode x = some i)
    (h : verify (x, w) = true) : WellFormed i ∧ UnitFlowShopChainsWeightedCompletionFeasible i := by
  have hf : all2 fits [] (firstFrame x) w = true := by
    simp only [verify, Bool.and_eq_true] at h
    exact h.2.1
  obtain ⟨r, rfl⟩ := extract (i := i) (decode_pair_fields hx).1 hf
  obtain ⟨hm, ht, hp, ha, hc, hk⟩ := (verifyTable hx r).mp h
  obtain ⟨-, hs, hn⟩ := readTally r ht
  have increasing {j k : Job i} (e : Arc i j k) : right (r j) < left (r k) := by
    obtain ⟨u, v, huv, huv'⟩ := ha _ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv |>.imp Fin.ext Fin.ext
    exact huv'
  have path {j k : Job i} (p : Relation.TransGen (Arc i) j k) : left (r j) < left (r k) := by
    induction p with
    | single e => exact (hm _).1.trans (increasing e)
    | tail _ e ih => exact ih.trans ((hm _).1.trans (increasing e))
  let σ (m : Fin 2) (j : Job i) := if m = 0 then left (r j) else right (r j)
  refine ⟨⟨?_, ?_, ?_, fun j p => (path p).false⟩, σ, ⟨?_, fun j => (hm j).1⟩,
    fun _ _ e => increasing e, ?_⟩
  · intro a e
    obtain ⟨u, v, rfl, -⟩ := ha _ e
    exact ⟨u.isLt, v.isLt⟩
  · intro a ea b eb hab
    exact Prod.ext hab ((hc a ea b eb).mp hab)
  · intro a ea b eb hab
    exact Prod.ext ((hc a ea b eb).mpr hab) hab
  · intro m
    refine ⟨?_, fun _ _ hlt => hlt⟩
    intro j k hEq
    rcases hp j k with hnum | ⟨hl, hr⟩
    · rw [hn, hn] at hnum
      apply Fin.ext
      omega
    · unfold σ at hEq
      split at hEq <;> contradiction
  · rw [hs] at hk
    exact le_trans (Finset.sum_le_sum fun j _ => (hm j).2.ge) hk

/-! ### Constructing a short table -/

private def row (n a b c s : ℕ) : Bits :=
  delimit (encodeNat n) ++ (delimit (encodeNat a) ++ (delimit (encodeNat b) ++
    (delimit (encodeNat c) ++ encodeNat s)))

private theorem makeTable {n B : ℕ} (a b c : Fin n → ℕ) (hn : n ≤ B)
    (ha : ∀ j, a j ≤ B) (hb : ∀ j, b j ≤ B) (hs : (∑ j, c j).size ≤ B) :
    ∃ r : Fin n → Bits, tally (table r) = true ∧
      (∀ j, left (r j) = a j ∧ right (r j) = b j ∧ charge (r j) = c j) ∧
      (table r).length ≤ n * (18 * B + 9) := by
  induction n with
  | zero => exact ⟨Fin.elim0, rfl, fun j => j.elim0, by simp [table, packRows]⟩
  | succ n ih =>
    let s := ∑ j, c j
    have hsum : s = c 0 + ∑ j : Fin n, c j.succ := Fin.sum_univ_succ c
    have hc : (c 0).size ≤ B := (Nat.size_le_size (by change c 0 ≤ s; omega)).trans hs
    have htail : (∑ j : Fin n, c j.succ).size ≤ B :=
      (Nat.size_le_size (by change _ ≤ s; omega)).trans hs
    obtain ⟨t, ht, he, hlen⟩ := ih (fun j => a j.succ) (fun j => b j.succ)
      (fun j => c j.succ) (by omega) (fun j => ha j.succ) (fun j => hb j.succ) htail
    let u := row (n + 1) (a 0) (b 0) (c 0) s
    let r : Fin (n + 1) → Bits := Fin.cons u t
    have tailEq : (fun j : Fin n => r j.succ) = t := by funext j; simp [r]
    have headEq : r 0 = u := Fin.cons_zero ..
    refine ⟨r, ?_, ?_, ?_⟩
    · obtain ⟨hl, hv, -⟩ := readTally t ht
      apply (tally_succ r).mpr
      simp only [fun j => (he j).2.2] at hv
      rw [tailEq, headEq, hl, hv]
      simp [u, row, number, charge, left, right, total, ht, hsum]
    · intro j
      cases j using Fin.cases with
      | zero => simp [headEq, u, row, left, right, charge, number]
      | succ j => simpa [r] using he j
    · have small (k : ℕ) (h : k ≤ B) : k.size ≤ B :=
        Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)
      have := small (n + 1) hn
      have := small (a 0) (ha 0)
      have := small (b 0) (hb 0)
      rw [table_succ, headEq, tailEq, List.length_append, length_delimit, Nat.succ_mul n]
      simp only [u, row, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
      change s.size ≤ B at hs
      omega

-- Index the distinct values of a finite family in increasing order. The index is no
-- larger than the value itself, so compression cannot increase any completion time.
private theorem rankTimes {α : Type} [Fintype α] (u : α → ℕ) :
    ∃ v : α → ℕ, (∀ a, v a < Fintype.card α) ∧ (∀ a, v a ≤ u a) ∧
      ∀ a b, v a < v b ↔ u a < u b := by
  let S := Finset.univ.image u
  let e := S.orderIsoOfFin rfl
  let t (a : α) : S := ⟨u a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have lower (j : Fin S.card) : j.val ≤ (e j).val := by
    obtain ⟨k, hk⟩ := j
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h : (e ⟨k, by omega⟩).val < (e ⟨k + 1, hk⟩).val :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) h)
  refine ⟨fun a => (e.symm (t a)).val, fun a =>
    (e.symm (t a)).isLt.trans_le Finset.card_image_le, ?_, ?_⟩
  · intro a
    simpa [t] using lower (e.symm (t a))
  · intro a b
    exact e.symm.lt_iff_lt

private theorem complete {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : UnitFlowShopChainsWeightedCompletionFeasible i) :
    ∃ w : Bits, w.length ≤ x.length * (18 * (2 * x.length + 1) + 9) ∧ verify (x, w) = true := by
  obtain ⟨σ, ⟨hm, hflow⟩, hp, hk⟩ := hf
  obtain ⟨v, hv, hle, hlt⟩ := rankTimes (fun p : Fin 2 × Job i => σ p.1 p.2)
  let c (j : Job i) := weight i j * (v (1, j) + 1)
  have bound : ∑ j, c j ≤ i.2.2 := by
    refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (weight i j) ?_) hk
    exact Nat.succ_le_succ (hle (1, j))
  have budget : i.2.2.size ≤ x.length + 1 := by
    have hd := (decode_pair_fields (decode_pair_fields hx).2).2
    have hl := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, (Option.some.inj hd : decodeNat _ = i.2.2)] at hl
    exact hl.trans (Nat.succ_le_succ ((length_afterFrame_le _).trans (length_afterFrame_le x)))
  have jobs := decoded_fst_list_length_le hx
  have small (p : Fin 2 × Job i) : v p ≤ 2 * x.length + 1 := by
    have h : v p < 2 * i.1.length := by simpa [Job, Fintype.card_prod] using hv p
    omega
  obtain ⟨r, ht, hr, hlen⟩ := makeTable (fun j => v (0, j)) (fun j => v (1, j)) c
    (B := 2 * x.length + 1) (by omega) (fun j => small _) (fun j => small _)
    ((Nat.size_le_size bound).trans (by omega))
  have inj (m : Fin 2) : Function.Injective (fun j : Job i => v (m, j)) := by
    intro j k heq
    apply (hm m).1
    exact le_antisymm (not_lt.mp (fun h => ((hlt (m, k) (m, j)).mpr h).ne heq.symm))
      (not_lt.mp (fun h => ((hlt (m, j) (m, k)).mpr h).ne heq))
  refine ⟨table r, hlen.trans (Nat.mul_le_mul_right _ jobs), (verifyTable hx r).mpr
    ⟨?_, ht, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    rw [(hr j).1, (hr j).2.1, (hr j).2.2]
    exact ⟨(hlt _ _).mpr (hflow j), rfl⟩
  · intro j k
    by_cases hjk : j = k
    · exact Or.inl (congrArg (fun j => number (r j)) hjk)
    rw [(hr j).1, (hr k).1, (hr j).2.1, (hr k).2.1]
    exact Or.inr ⟨(inj 0).ne hjk, (inj 1).ne hjk⟩
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb⟩ := hw.1 _ he
    let j : Job i := ⟨a, ha⟩
    let k : Job i := ⟨b, hb⟩
    refine ⟨j, k, rfl, ?_⟩
    rw [(hr j).2.1, (hr k).1]
    exact (hlt _ _).mpr (hp j k he)
  · intro a ea b eb
    exact ⟨fun h => congrArg Prod.snd (hw.2.1 a ea b eb h),
      fun h => congrArg Prod.fst (hw.2.2.1 a ea b eb h)⟩
  · rw [(readTally r ht).2.1]
    simpa only [fun j => (hr j).2.2] using bound

/-! ### Polynomial running time on arbitrary inputs -/

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have L := A.comp F
  have R := A.comp L
  have C := A.comp R
  have T := ((A.comp A).comp A).comp A
  have one := polyConst (encodeNat 1)
  have pFits : IsPolyTime fun z => fits (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := by
    have r := A.comp A
    have cost := polyNatEq (r.comp C) (polyEncodeMul L (polyEncodeAdd (r.comp R) one))
    simp only [decode_encodeNat] at cost
    exact combine Bool.and (polyNatLt (r.comp L) (r.comp R)) cost
  have pStep : IsPolyTime fun z => step (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) := by
    have r := A.comp A
    have countdown := polyNatEq (L.comp F) (polyEncodeAdd (r.comp F) one)
    have sum := polyNatEq (L.comp T) (polyEncodeAdd (L.comp C) (r.comp T))
    simp only [decode_encodeNat] at countdown sum
    exact combine Bool.and countdown sum
  have pDisjoint : IsPolyTime fun z => disjoint (firstFrame z) (afterFrame z) :=
    combine Bool.or (polyNatEq (F.comp F) (A.comp F))
      (combine Bool.and (polyNotB (polyNatEq (F.comp L) (A.comp L)))
        (polyNotB (polyNatEq (F.comp R) (A.comp R))))
  have pOrdered : IsPolyTime fun z => ordered (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyFrameLt L F) (combine Bool.and (polyFrameLt (A.comp A) F)
      (polyNatLt ((polyFrameAt L F).comp R) ((polyFrameAt (A.comp A) F).comp L)))
  have pChain : IsPolyTime fun z => chain (firstFrame z) (afterFrame z) :=
    polyNotB (combine Bool.xor (polyNatEq (F.comp F) (A.comp F))
      (polyNatEq (F.comp A) (A.comp A)))
  have pPairs {p : Bits → Bits → Bool} {x : Bits → Bits}
      (h : IsPolyTime fun z => p (firstFrame z) (afterFrame z)) (hx : IsPolyTime x) :
      IsPolyTime fun z => pairs p (x z) :=
    polyAllF (P := fun ys y => allF p y ys) (polyAllF h A F) hx hx
  have input : PolyDecodable Instance := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := F.comp bits
  have w := A.comp bits
  have edges := x.comp L
  have shifted := (StreamScan.polyAppend w (polyConst (delimit []))).comp A
  have budget := polyNotB (polyNatLt (x.comp (A.comp A)) ((w.comp F).comp T))
  have arcs := combine Bool.and (polyAllF pOrdered w edges)
    (combine Bool.and (pPairs pChain edges) budget)
  have rows := combine Bool.and (polyAll2 pStep (polyConst []) w shifted)
    (combine Bool.and (pPairs pDisjoint w) arcs)
  have test := combine Bool.and (input _ x)
    (combine Bool.and (polyAll2 pFits (polyConst []) (x.comp F) w) rows)
  refine polyFromRaw test ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  rfl

/-- **FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopChainsWeightedCompletion_mem_NP :
    unitFlowShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 18 * (C 2 * X + 1) + C 9), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [unitFlowShopChainsWeightedCompletionDec, hx, verify]
  | some i =>
    simp only [unitFlowShopChainsWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hlen, h⟩ := complete hx hw hf
      exact ⟨w, by simpa using hlen, h⟩
    · rintro ⟨w, -, h⟩
      exact sound hx h

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
