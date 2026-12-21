/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Earliness-tardiness with a restrictive common due date belongs to NP

Round all completion times with the same threshold on their fractional parts. This preserves
integral separations. The mean absolute deviation is unchanged because the due date is integral,
so some threshold works. We prove the averaging step by a finite sum over the breakpoints.

The certificate gives labelled start and completion times in input order and the list of absolute
deviations. It also supplies the two totals (processing time and deviation). The verifier checks
all sums with the SUBSET-SUM verifier, selecting every summand. In particular, it checks a claimed
difference by adding it to the smaller operand. No iteration depends on the values of the times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck ssCheck_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### A common threshold for all jobs -/

-- Integrate a strict lower bound for a sum of signed steps on [0,b). Removing a step of
-- greatest width leaves a shorter interval; on the omitted part the sum vanishes.
private theorem step_bound {n : ℕ} (s : Finset (Fin n)) (f a : Fin n → ℝ) (b y : ℝ)
    (hb : 0 < b) (hf : ∀ j ∈ s, 0 ≤ f j ∧ f j ≤ b)
    (h : ∀ t, 0 ≤ t → t < b → y < ∑ j ∈ s, if t < f j then a j else 0) :
    y * b < ∑ j ∈ s, a j * f j := by
  induction s using Finset.strongInductionOn generalizing b y with
  | _ s ih =>
    by_cases hp : ∃ j ∈ s, 0 < f j
    · obtain ⟨j, hj, hjp⟩ := hp
      obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s f ⟨j, hj⟩
      have hk' := hjp.trans_le (hmax j hj)
      have hrec := ih (s.erase k) (Finset.erase_ssubset hk) (f k) (y - a k) hk'
        (fun i hi => ⟨(hf i (Finset.mem_of_mem_erase hi)).1,
          hmax i (Finset.mem_of_mem_erase hi)⟩) (by
          intro t ht htk
          have H := h t ht (htk.trans_le (hf k hk).2)
          rw [← Finset.add_sum_erase _ _ hk, ite_eq_left htk] at H
          exact sub_lt_iff_lt_add'.mpr H)
      rw [← Finset.add_sum_erase _ _ hk]
      rcases (hf k hk).2.eq_or_lt with he | he
      · rw [← he]
        linarith
      have hy := h (f k) hk'.le he
      rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (hmax i hi).not_gt)] at hy
      linarith [mul_le_mul_of_nonpos_left he.le hy.le]
    · push Not at hp
      have hy := h 0 le_rfl hb
      rw [Finset.sum_eq_zero (fun i hi => ite_eq_right (hp i hi).not_gt)] at hy
      rw [Finset.sum_eq_zero (fun i hi => mul_eq_zero_of_right _
        (le_antisymm (hp i hi) (hf i hi).1))]
      exact mul_neg_of_neg_of_pos hy hb

private noncomputable def rounded (t x : ℝ) : ℕ :=
  ⌊x⌋₊ + if t < x - ⌊x⌋₊ then 1 else 0

private theorem rounded_gap {t x z : ℝ} {p : ℕ} (hx : 0 ≤ x) (h : x + p ≤ z) :
    rounded t x + p ≤ rounded t z := by
  have hf := Nat.floor_mono h
  rw [Nat.floor_add_natCast hx] at hf
  unfold rounded
  split_ifs with h₁ h₂ h₂ <;> try omega
  have he : ⌊x⌋₊ + p ≠ ⌊z⌋₊ := by
    intro he
    have H : (⌊x⌋₊ : ℝ) + p = ⌊z⌋₊ := by exact_mod_cast he
    linarith
  omega

private theorem round_schedule {n : ℕ} {p : Fin n → ℕ} {C : Fin n → ℝ}
    (hC : IsSchedule p C) (d : ℕ) :
    ∃ c : Fin n → ℕ, (∀ j, p j ≤ c j) ∧
      (∀ i j, i ≠ j → c i + p j ≤ c j ∨ c j + p i ≤ c i) ∧
      ∑ j, |(c j : ℝ) - d| ≤ ∑ j, |C j - d| := by
  have hn (j) : 0 ≤ C j := (Nat.cast_nonneg _).trans (hC.1 j)
  let f := fun j => C j - ⌊C j⌋₊
  let a : Fin n → ℝ := fun j => if ⌊C j⌋₊ < d then -1 else 1
  have hf (j) : 0 ≤ f j ∧ f j ≤ 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (hn j)), by unfold f; linarith [Nat.lt_floor_add_one (C j)]⟩
  obtain ⟨t, ht, hsum⟩ : ∃ t : ℝ, 0 ≤ t ∧
      (∑ j, if t < f j then a j else 0) ≤ ∑ j, a j * f j := by
    by_contra! h
    have H := step_bound Finset.univ f a 1 (∑ j, a j * f j) zero_lt_one
      (fun j _ => hf j) (fun t ht _ => h t ht)
    simp at H
  refine ⟨fun j => rounded t (C j), fun j => (Nat.le_floor (hC.1 j)).trans
    (Nat.le_add_right _ _), fun i j hij => ?_, ?_⟩
  · exact (hC.2 i j hij).imp (fun h => rounded_gap (hn i) (le_sub_iff_add_le.mp h))
      (fun h => rounded_gap (hn j) (le_sub_iff_add_le.mp h))
  · rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.sum_le_sum (g := fun j =>
      (if t < f j then a j else 0) - a j * f j) fun j _ => ?_) ?_
    · have hl := Nat.floor_le (hn j)
      have hu := Nat.lt_floor_add_one (C j)
      dsimp only [rounded, a, f]
      by_cases h : ⌊C j⌋₊ < d
      · have H : (⌊C j⌋₊ : ℝ) + 1 ≤ d := by exact_mod_cast h
        rw [ite_eq_left h]
        split_ifs <;> push_cast <;> rw [abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)] <;> linarith
      · have H : (d : ℝ) ≤ ⌊C j⌋₊ := by exact_mod_cast le_of_not_gt h
        rw [ite_eq_right h]
        split_ifs <;> push_cast <;> rw [abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)] <;> linarith
    · rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr hsum

/-! ### Certificate semantics -/

private abbrev Instance := EarlinessTardinessRestrictiveCommonDueDateInstance

-- A positive label, start time and completion time. Labels distinguish even jobs of equal length.
private abbrev Row := ℕ × ℕ × ℕ

private abbrev Certificate := ℕ × ℕ × List ℕ × List Row

private def Aligned {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) : Prop :=
  xs.length = ys.length ∧ ∀ k (hx : k < xs.length) (hy : k < ys.length), R xs[k] ys[k]

private def nextRow (r q : Row) : Prop := q.1 = 0 ∨ r.1 < q.1

private def separate (r q : Row) : Prop :=
  r.1 = q.1 ∨ r.2.2 ≤ q.2.1 ∨ q.2.2 ≤ r.2.1

private def checks (i : Instance) (w : Certificate) : Prop :=
  let rs := w.2.2.2
  let es := w.2.2.1
  (i.1.sum = w.1 ∧ i.2.1 < w.1) ∧ (es.sum = w.2.1 ∧ w.2.1 ≤ i.2.2) ∧
  Aligned (fun p r => 0 < p ∧ 0 < r.1 ∧ r.2.1 + p = r.2.2) i.1 rs ∧
  Aligned (fun e r => i.2.1 + e = r.2.2 ∨ r.2.2 + e = i.2.1) es rs ∧
  Aligned nextRow rs (rs ++ [(0, 0, 0)]).tail ∧ ∀ r ∈ rs, ∀ q ∈ rs, separate r q

private theorem as_function {α : Type} {n : ℕ} {l : List α} (h : n = l.length) :
    ∃ f : Fin n → α, l = List.ofFn f := by
  subst n
  exact ⟨l.get, (List.ofFn_get l).symm⟩

private theorem ordered_labels {n : ℕ} {r : Fin n → Row}
    (hp : ∀ j, 0 < (r j).1)
    (hs : Aligned nextRow (List.ofFn r) (List.ofFn r ++ [(0, 0, 0)]).tail) :
    StrictMono (fun j => (r j).1) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have h := hs.2 j.val (by simp) (by simp)
    rw [List.getElem_tail, List.getElem_append_left (by simp),
      List.getElem_ofFn, List.getElem_ofFn] at h
    exact h.resolve_left (hp j.succ).ne'

private theorem checks_sound {i : Instance} {w : Certificate} (h : checks i w) :
    WellFormed i ∧ EarlinessTardinessRestrictiveCommonDueDateFeasible i := by
  obtain ⟨P, D, es, rs⟩ := w
  dsimp only [checks] at h
  obtain ⟨⟨rfl, hP⟩, ⟨rfl, hD⟩, hr, he, hs, hsep⟩ := h
  obtain ⟨r, rfl⟩ := as_function hr.1
  obtain ⟨e, rfl⟩ := as_function (hr.1.trans he.1.symm)
  have jobs (j : Job i) : 0 < processingTime i j ∧ 0 < (r j).1 ∧
      (r j).2.1 + processingTime i j = (r j).2.2 := by
    have H := hr.2 j.val j.isLt (by simp)
    rw [List.getElem_ofFn] at H
    exact H
  have labels := ordered_labels (fun j => (jobs j).2.1) hs
  refine ⟨⟨?_, hP⟩, fun j => ((r j).2.2 : ℝ), ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact (jobs ⟨k, hk⟩).1
  · intro j
    dsimp only
    rw [← (jobs j).2.2]
    exact_mod_cast Nat.le_add_left _ _
  · intro a b hab
    dsimp only
    have H := hsep _ (List.mem_ofFn.mpr ⟨a, rfl⟩) _ (List.mem_ofFn.mpr ⟨b, rfl⟩)
    rcases H.resolve_left (labels.injective.ne hab) with h | h
    · left
      rw [le_sub_iff_add_le, ← (jobs b).2.2]
      exact_mod_cast Nat.add_le_add_right h _
    · right
      rw [le_sub_iff_add_le, ← (jobs a).2.2]
      exact_mod_cast Nat.add_le_add_right h _
  · rw [List.sum_ofFn] at hD
    refine le_trans (b := (↑(∑ j, e j) : ℝ)) ?_ (by exact_mod_cast hD)
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    dsimp only
    have H := he.2 j.val (by simp) (by simp)
    rw [List.getElem_ofFn, List.getElem_ofFn] at H
    change i.2.1 + e j = (r j).2.2 ∨ (r j).2.2 + e j = i.2.1 at H
    rcases H with h | h
    · rw [← h, Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
    · rw [← h, Nat.cast_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private def costs (i : Instance) (c : Job i → ℕ) (j : Job i) :=
  (c j - i.2.1) + (i.2.1 - c j)

private def slots (i : Instance) (c : Job i → ℕ) (j : Job i) : Row :=
  (j.val + 1, c j - processingTime i j, c j)

private def certificate (i : Instance) (c : Job i → ℕ) : Certificate :=
  (i.1.sum, ∑ j, costs i c j, List.ofFn (costs i c), List.ofFn (slots i c))

private theorem checks_complete {i : Instance} (hw : WellFormed i)
    (hi : EarlinessTardinessRestrictiveCommonDueDateFeasible i) :
    ∃ c : Job i → ℕ, checks i (certificate i c) := by
  obtain ⟨C, hC, hcost⟩ := hi
  obtain ⟨c, hc, hgap, hround⟩ := round_schedule hC i.2.1
  refine ⟨c, ?_⟩
  dsimp only [checks, certificate]
  refine ⟨⟨rfl, hw.2⟩, ⟨List.sum_ofFn, ?_⟩, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩,
    ⟨by simp, ?_⟩, ?_⟩
  · have H : (↑(∑ j, costs i c j) : ℝ) ≤ i.2.2 := by
      rw [Nat.cast_sum]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hround.trans hcost)
      unfold costs
      rcases le_total i.2.1 (c j) with h | h
      · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
        exact le_abs_self _
      · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm]
        exact le_abs_self _
    exact_mod_cast H
  · intro k hk hk'
    rw [List.getElem_ofFn]
    exact ⟨hw.1 _ (List.getElem_mem hk), Nat.succ_pos k, Nat.sub_add_cancel (hc ⟨k, hk⟩)⟩
  · intro k hk hk'
    simp only [List.getElem_ofFn, costs, slots]
    omega
  · intro k hk hk'
    rw [List.getElem_tail, List.getElem_ofFn]
    by_cases hl : k + 1 < (List.ofFn (slots i c)).length
    · rw [List.getElem_append_left hl, List.getElem_ofFn]
      exact Or.inr (Nat.lt_succ_self _)
    · rw [List.getElem_append_right (by omega)]
      simp [nextRow]
  · intro r hr q hq
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hq
    by_cases h : a = b
    · exact Or.inl (by rw [h])
    · exact Or.inr ((hgap a b h).imp (fun h => Nat.le_sub_of_add_le h)
        (fun h => Nat.le_sub_of_add_le h))

/-! ### Sums on raw binary fields -/

private abbrev Bits := List Bool

open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

-- The decoder also accepts noncanonical numbers. Normalize each frame before using SUBSET-SUM.
private def summands : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun o => if o = some false then [true, true, false] else [false])

private def total (xs t : Bits) : Bool :=
  ssCheck (delimit (normalizeNat t) ++ summands xs) (marks [true] xs)

private theorem total_spec {xs : Bits} {l : List ℕ} (h : bitDecode xs = some l) (t : Bits) :
    total xs t = true ↔ l.sum = decodeNat t := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have canon : ∀ ps : List Bits, summands (ps.map delimit).flatten =
      (ps.map fun b => delimit (encodeNat (decodeNat b))).flatten := by
    intro ps
    induction ps with
    | nil => simp [summands]
    | cons b ps ih =>
      simp only [List.map_cons, List.flatten_cons]
      rw [summands, blocks_frame, ← summands, ih, List.nil_append, ← normalizeNat_eq_encode_decode]
      congr 1
      unfold normalizeNat
      split <;> simp [Cslib.Complexity.Karp.Emit3.delimit_eq, List.flatMap_append]
  have allPicked (as : List ℕ) : pick as (List.replicate as.length true) = as := by
    induction as <;> simp_all only [pick, List.length_cons, List.replicate_succ,
      List.headD_cons, List.tail_cons, ↓reduceIte]
  have eq : delimit (normalizeNat t) ++ summands (bs.map delimit).flatten =
      encodeSS (bs.map decodeNat) (decodeNat t) := by
    simp [canon, normalizeNat_eq_encode_decode, encodeSS, List.flatMap_def, Function.comp_def]
  rw [total, blocks_decode_sound hb, eq, ssCheck_encode, marks_frames,
    List.flatten_replicate_singleton, ← List.length_map (f := decodeNat) (as := bs), allPicked]

private def plus (a b c : Bits) : Bool := total (delimit a ++ delimit b) c

private theorem plus_spec (a b c : Bits) :
    plus a b c = true ↔ decodeNat a + decodeNat b = decodeNat c := by
  have h : bitDecode (delimit a ++ delimit b) = some [decodeNat a, decodeNat b] := by
    have he : delimit a ++ delimit b = ([a, b].map delimit).flatten := by simp
    rw [he, decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  simp [plus, total_spec h]

private theorem polyTotal {xs t : Bits → Bits} (hx : IsPolyTime xs) (ht : IsPolyTime t) :
    IsPolyTime fun s => total (xs s) (t s) :=
  (polyPair (polyPack (ht.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
    (hx.comp (polyBlocks _ _ _ : IsPolyTime summands)))
      (hx.comp (polyBlocks _ _ _ : IsPolyTime (marks [true])))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyPlus {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun s => plus (a s) (b s) (c s) :=
  polyTotal (polyPack ha (hb.comp polyDelimit)) hc

/-! ### Reading the certificate -/

private def jobRaw (_ p r : Bits) : Bool :=
  decide (decodeNat [] < decodeNat p) && (decide (decodeNat [] < decodeNat (firstFrame r)) &&
    plus (firstFrame (afterFrame r)) p (afterFrame (afterFrame r)))

private def costRaw (d e r : Bits) : Bool :=
  plus d e (afterFrame (afterFrame r)) || plus (afterFrame (afterFrame r)) e d

private def nextRaw (_ r q : Bits) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat []) ||
    decide (decodeNat (firstFrame r) < decodeNat (firstFrame q))

private def separateRaw (r q : Bits) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame q)) ||
    (!decide (decodeNat (firstFrame (afterFrame q)) < decodeNat (afterFrame (afterFrame r))) ||
     !decide (decodeNat (firstFrame (afterFrame r)) < decodeNat (afterFrame (afterFrame q))))

private def sentinel : Bits := delimit (bitEncode ((0, 0, 0) : Row))

private def test (x w : Bits) : Bool :=
  let ps := firstFrame x
  let d := firstFrame (afterFrame x)
  let y := afterFrame (afterFrame x)
  let P := firstFrame w
  let D := firstFrame (afterFrame w)
  let es := firstFrame (afterFrame (afterFrame w))
  let rs := afterFrame (afterFrame (afterFrame w))
  (total ps P && decide (decodeNat d < decodeNat P)) &&
    ((total es D && !decide (decodeNat y < decodeNat D)) &&
      (all2 jobRaw [] ps rs && (all2 costRaw d es rs &&
        (all2 nextRaw [] rs (afterFrame (rs ++ sentinel)) &&
          allF (fun rows r => allF separateRaw r rows) rs rs))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
    ((bitDecode (α := Certificate) q.2).isSome && test q.1 q.2)

private theorem aligned_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {c x y : Bits} {xs : List α} {ys : List β}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) (R : α → β → Prop)
    (h : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (P c u v = true ↔ R a b)) :
    all2 P c x y = true ↔ Aligned R xs ys := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy (fun u v a b hu hv => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h u v a b hu hv])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Aligned]
  refine and_congr_right fun _ => ⟨fun H k hk hk' => ?_, fun H p hp => ?_⟩
  · have hp : k < (xs.zip ys).length := by simp [hk, hk']
    have := H _ (List.getElem_mem hp)
    rw [List.getElem_zip] at this
    exact this
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip]
    exact H _ _ _

-- Shift the rows one position left, padding with a zero label to compare the last row.
private theorem shift_decode {x : Bits} {rs : List Row} (hx : bitDecode x = some rs) :
    bitDecode (afterFrame (x ++ sentinel)) = some (rs ++ [(0, 0, 0)]).tail := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some rs at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have h : bitDecode (x ++ sentinel) = some (rs ++ [(0, 0, 0)]) := by
    have he : x ++ sentinel = ((bs ++ [bitEncode ((0, 0, 0) : Row)]).map delimit).flatten := by
      simp [blocks_decode_sound hb, sentinel]
    change (undelimitBlocks (x ++ sentinel)).bind (List.mapM bitDecode) = _
    rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
    simp [List.mapM_cons, bitDecode_bitEncode]
  have he : ∃ p r, x ++ sentinel = delimit p ++ r := by
    rw [blocks_decode_sound hb]
    cases bs with
    | nil => exact ⟨bitEncode ((0, 0, 0) : Row), [], by simp [sentinel]⟩
    | cons b bs => exact ⟨b, (bs.map delimit).flatten ++ sentinel, by simp⟩
  obtain ⟨p, r, hr⟩ := he
  rw [hr, decode_list_delimit] at h
  obtain ⟨a, _, ha⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨as, hs, he⟩ := Option.map_eq_some_iff.mp ha
  rw [hr, afterFrame_delimit, ← he]
  exact hs

private theorem fields {x : Bits} {r : Row} (h : bitDecode x = some r) :
    decodeNat (firstFrame x) = r.1 ∧ decodeNat (firstFrame (afterFrame x)) = r.2.1 ∧
    decodeNat (afterFrame (afterFrame x)) = r.2.2 := by
  obtain ⟨a, b, c⟩ := r
  obtain ⟨ha, hbc⟩ := decode_pair_fields h
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hc⟩

private theorem test_iff {x w : Bits} {i : Instance} {z : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some z) : test x w = true ↔ checks i z := by
  classical
  obtain ⟨ps, d, y⟩ := i
  obtain ⟨P, D, es, rs⟩ := z
  obtain ⟨hp, hdy⟩ := decode_pair_fields hx
  obtain ⟨hd, hy⟩ := decode_pair_fields hdy
  obtain ⟨hP, hrest⟩ := decode_pair_fields hw
  obtain ⟨hD, htail⟩ := decode_pair_fields hrest
  obtain ⟨he, hr⟩ := decode_pair_fields htail
  have hd' : decodeNat (firstFrame (afterFrame x)) = d := Option.some.inj hd
  have hzero : decodeNat [] = 0 := (decodeNat_eq_zero_iff _).mpr rfl
  dsimp only [test, checks]
  simp only [Bool.and_eq_true, total_spec hp, total_spec he, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, hd',
    (Option.some.inj hy : decodeNat (afterFrame (afterFrame x)) = y),
    (Option.some.inj hP : decodeNat (firstFrame w) = P),
    (Option.some.inj hD : decodeNat (firstFrame (afterFrame w)) = D)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine and_congr (aligned_iff hp hr _ ?_) (and_congr (aligned_iff he hr _ ?_)
    (and_congr (aligned_iff hr (shift_decode hr) _ ?_) ?_))
  · intro u v p r hu hv
    obtain ⟨ha, hb, hc⟩ := fields hv
    simp [jobRaw, plus_spec, hzero, ha, hb, hc, (Option.some.inj hu : decodeNat u = p)]
  · intro u v e r hu hv
    simp [costRaw, plus_spec, hd', (fields hv).2.2, (Option.some.inj hu : decodeNat u = e)]
  · intro u v r q hu hv
    simp [nextRow, nextRaw, hzero, (fields hu).1, (fields hv).1]
  · rw [allF_decode (Q := fun r => rs.all fun q => decide (separate r q)) hr (by
      intro u r hu
      refine allF_decode hr fun v q hv => ?_
      obtain ⟨ha, hb, hc⟩ := fields hu
      obtain ⟨ha', hb', hc'⟩ := fields hv
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp [separateRaw, separate, ha, hb, hc, ha', hb', hc'])]
    simp [List.all_eq_true]

/-! ### Polynomial time on all bit strings -/

private theorem polyTest {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => test (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have Z := polyConst []
  have R := A.comp A
  have L := A.comp F
  have finish := R.comp R
  have job : IsPolyTime fun s => jobRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyNatLt Z L) (combine Bool.and (polyNatLt Z (R.comp F))
      (polyPlus (R.comp L) L finish))
  have cost : IsPolyTime fun s => costRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyPlus F L finish) (polyPlus finish L F)
  have step : IsPolyTime fun s => nextRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (R.comp F) Z) (polyNatLt (L.comp F) (R.comp F))
  have pair : IsPolyTime fun s => separateRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (F.comp F) L) (combine Bool.or
      (polyNotB (polyNatLt (A.comp L) (F.comp R))) (polyNotB (polyNatLt (F.comp L) (A.comp R))))
  have pairs : IsPolyTime fun s => allF separateRaw (afterFrame s) (firstFrame s) :=
    polyAllF pair A F
  have rows := hw.comp (R.comp A)
  have es := hw.comp (R.comp F)
  exact combine Bool.and (combine Bool.and (polyTotal (hx.comp F) (hw.comp F))
    (polyNatLt (hx.comp L) (hw.comp F))) (combine Bool.and
      (combine Bool.and (polyTotal es (hw.comp L)) (polyNotB (polyNatLt (hx.comp R) (hw.comp L))))
      (combine Bool.and (polyAll2 job Z (hx.comp F) rows) (combine Bool.and
        (polyAll2 cost (hx.comp L) es rows) (combine Bool.and
          (polyAll2 step Z rows ((polyAppend rows (polyConst sentinel)).comp A))
          (polyAllF (P := fun rs r => allF separateRaw r rs) pairs rows rows)))))

private theorem polyVerifier : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Instance := polyDecodable_prod hl (polyDecodable_prod hn hn)
  have hr : PolyDecodable Row := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hc : PolyDecodable Certificate := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_list hr)))
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  refine polyFromRaw (combine Bool.and (hi _ x) (combine Bool.and (hc _ w) (polyTest x w))) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### A quadratic certificate bound -/

private theorem size_add {a b m : ℕ} (ha : a.size ≤ m) (hb : b.size ≤ m) :
    (a + b).size ≤ m + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.size_le.mp ha
  have := Nat.size_le.mp hb
  omega

private theorem size_sum (ps : List ℕ) : ps.sum.size ≤ (bitEncode ps).length := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    change (p + ps.sum).size ≤ (delimit (bitEncode p) ++ bitEncode ps).length
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    exact (size_add (le_max_left _ _) (ih.trans (le_max_right _ _))).trans (by omega)

private theorem size_input {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.1.sum.size ≤ 3 * x.length ∧ i.2.1.size ≤ x.length + 1 ∧ i.2.2.size ≤ x.length + 1 := by
  have fieldSize (u : Bits) : (decodeNat u).size ≤ u.length + 1 := by
    simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
      Cslib.Complexity.FramedCNF.length_normalizeNat_le u
  obtain ⟨ps, d, y⟩ := i
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hb
  have hd := fieldSize u
  have hy := fieldSize v
  rw [(Option.some.inj hu : decodeNat u = d)] at hd
  rw [(Option.some.inj hv : decodeNat v = y)] at hy
  have hp := (size_sum ps).trans (decoded_list_nat_encode_length_le ha)
  simp only [List.length_append, length_delimit]
  omega

private theorem rows_length (rs : List Row) (m : ℕ)
    (h : ∀ r ∈ rs, r.1.size ≤ m ∧ r.2.1.size ≤ m ∧ r.2.2.size ≤ m) :
    (bitEncode rs).length ≤ rs.length * (10 * m + 5) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨hi, hs, hc⟩ := h r List.mem_cons_self
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    rw [List.length_cons, Nat.succ_mul, List.length_append, length_delimit, List.length_append,
      length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega

-- The sum bound alone forces each deviation to be at most y, and hence each completion
-- time to be at most d + y. Only their binary lengths enter the estimate.
private theorem short {x : Bits} {i : Instance} {c : Job i → ℕ} (hx : bitDecode x = some i)
    (h : checks i (certificate i c)) :
    (bitEncode (certificate i c)).length ≤ 40 * (x.length + 1) ^ 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  obtain ⟨hp, hd, hy⟩ := size_input hx
  have hD : ∑ j, costs i c j ≤ i.2.2 := h.2.1.2
  have hD' := (Nat.size_le_size hD).trans hy
  have each (j : Job i) : costs i c j ≤ i.2.2 :=
    (Finset.single_le_sum (f := costs i c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hD
  have he := list_nat_encode_length_le (List.ofFn (costs i c)) (x.length + 1) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (Nat.size_le_size (each j)).trans hy)
  have hr := rows_length (List.ofFn (slots i c)) (x.length + 2) (by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hc : c j ≤ i.2.1 + i.2.2 := by
      have hj := each j
      unfold costs at hj
      omega
    have hcs := (Nat.size_le_size hc).trans (size_add hd hy)
    have hj : (j.val + 1).size ≤ j.val + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    exact ⟨hj.trans (by omega), (Nat.size_le_size (Nat.sub_le _ _)).trans hcs, hcs⟩)
  rw [List.length_ofFn] at he hr
  change (delimit (bitEncode i.1.sum) ++ (delimit (bitEncode (∑ j, costs i c j)) ++
    (delimit (bitEncode (List.ofFn (costs i c))) ++ bitEncode (List.ofFn (slots i c))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_right x.length hn]

/-- **EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem earlinessTardinessRestrictiveCommonDueDate_mem_NP :
    earlinessTardinessRestrictiveCommonDueDateDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [earlinessTardinessRestrictiveCommonDueDateDec, verify, hx]
  | some i =>
    simp only [earlinessTardinessRestrictiveCommonDueDateDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hi⟩
      obtain ⟨c, hc⟩ := checks_complete hw hi
      refine ⟨bitEncode (certificate i c), by simpa using short hx hc, ?_⟩
      simp [verify, hx, test_iff hx (bitDecode_bitEncode (certificate i c)), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some z =>
        apply checks_sound (w := z)
        exact (test_iff hx hw).mp (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate
