/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDateDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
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
deviations. It also supplies the two totals (processing time and deviation). The verifier reads
the sums on the decoded lists and checks a claimed difference by adding it to the smaller operand.
No iteration depends on the values of the times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
  (length_bitEncode_list_le length_bitEncode_prod size_add_le size_le_self)
open DecodedInputTests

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

/-! ### Checking the decoded certificate -/

-- The executable check used by the examples decides the same predicate on decoded data.
private def test (x w : List Bool) : Bool :=
  match bitDecode (α := Instance) x, bitDecode (α := Certificate) w with
  | some i, some z =>
    letI : Decidable (checks i z) := by unfold checks Aligned nextRow separate; infer_instance
    decide (checks i z)
  | _, _ => false

private def verify (q : List Bool × List Bool) : Bool := test q.1 q.2

private theorem test_iff {x w : List Bool} {i : Instance} {z : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some z) : test x w = true ↔ checks i z := by
  simp [test, hx, hw]

private theorem checkPoly : Checks (fun z : Instance × Certificate => checks z.1 z.2) := by
  have aligned {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β) :
      Aligned R xs ys ↔ List.Forall₂ R xs ys := List.forall₂_iff_get.symm
  -- A zero row can precede any label, so pad both lists instead of dropping the first frame.
  have shift (rs : List Row) : List.Forall₂ nextRow rs (rs ++ [(0, 0, 0)]).tail ↔
      List.Forall₂ nextRow ((0, 0, 0) :: rs) (rs ++ [(0, 0, 0)]) := by
    have hz (r : Row) : nextRow (0, 0, 0) r := Nat.eq_zero_or_pos r.1
    cases rs <;> simp [List.forall₂_cons, hz]
  have hi := (Reads.self (α := Instance × Certificate)).fst
  have hw := (Reads.self (α := Instance × Certificate)).snd
  have he := hw.snd.snd.fst
  have hr := hw.snd.snd.snd
  simp only [checks, aligned, shift]
  apply Checks.and ((Checks.eq (Decoded.Reads.total hi.fst) hw.fst).and
    (Checks.lt hi.snd.fst hw.fst))
  apply Checks.and ((Checks.eq (Decoded.Reads.total he) hw.snd.fst).and
    (Decoded.Reads.le hw.snd.fst hi.snd.snd))
  have pair := (Reads.self (α := (Instance × Certificate) × ℕ × Row)).snd
  apply Checks.and
  · apply BusRouting.Reads.zip hi.fst hr
    apply Checks.and (Checks.lt (Reads.const 0) pair.fst)
    apply Checks.and (Checks.lt (Reads.const 0) pair.snd.fst)
    exact Checks.eq (Decoded.Reads.add pair.snd.snd.fst pair.fst) pair.snd.snd.snd
  apply Checks.and
  · apply BusRouting.Reads.zip he hr
    have d := hi.snd.fst.lift (γ := ℕ × Row)
    have c := pair.snd.snd.snd
    exact (Checks.eq (Decoded.Reads.add d pair.fst) c).or
      (Checks.eq (Decoded.Reads.add c pair.fst) d)
  apply Checks.and
  · have zero := Reads.const (α := Instance × Certificate) ((0, 0, 0) : Row)
    apply BusRouting.Reads.zip (BusRouting.Reads.cons zero hr) (BusRouting.Reads.snoc hr zero)
    unfold nextRow
    exact (Checks.eq Reads.self.snd.snd.fst (Reads.const 0)).or
      (Checks.lt Reads.self.snd.fst.fst Reads.self.snd.snd.fst)
  · apply Checks.all hr
    apply Checks.all hr.lift
    have ctx := Reads.self (α := ((Instance × Certificate) × Row) × Row)
    have r := ctx.fst.snd
    have q := ctx.snd
    unfold separate
    apply Checks.or (Checks.eq r.fst q.fst)
    exact Checks.or (Decoded.Reads.le r.snd.snd q.snd.fst) (Decoded.Reads.le q.snd.snd r.snd.fst)

/-! ### A quadratic certificate bound -/

-- The sum bound alone forces each deviation to be at most y, and hence each completion
-- time to be at most d + y. Only their binary lengths enter the estimate.
private theorem short {x : List Bool} {i : Instance} {c : Job i → ℕ} (hx : bitDecode x = some i)
    (h : checks i (certificate i c)) :
    (bitEncode (certificate i c)).length ≤ 40 * (x.length + 1) ^ 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  obtain ⟨hps, hdy⟩ := decode_pair_fields hx
  have hp : i.1.sum.size ≤ 3 * x.length := by
    rw [← BinaryNatEncoding.length_encodeNat]
    exact (Partition.sum_encoding_length_le _).trans
      ((decoded_list_nat_encode_length_le hps).trans (by have := length_frames x; omega))
  have hpair : i.2.1.size + i.2.2.size ≤ x.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat, ← BinaryNatEncoding.length_encodeNat]
    exact (NatPair.decoded_payload_length_le hdy).trans (Nat.succ_le_succ (length_afterFrame_le x))
  have hy := (Nat.le_add_left _ _).trans hpair
  have hD : ∑ j, costs i c j ≤ i.2.2 := h.2.1.2
  have hD' := (Nat.size_le_size hD).trans hy
  have each (j : Job i) : costs i c j ≤ i.2.2 :=
    (Finset.single_le_sum (f := costs i c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hD
  have he := list_nat_encode_length_le (List.ofFn (costs i c)) (x.length + 1) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (Nat.size_le_size (each j)).trans hy)
  have hr := length_bitEncode_list_le (l := List.ofFn (slots i c)) (m := 5 * (x.length + 2) + 2) (by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have hc : c j ≤ i.2.1 + i.2.2 := by
      have hj := each j
      unfold costs at hj
      omega
    have hcs := (Nat.size_le_size hc).trans (size_add_le _ _)
    have hs := Nat.size_le_size (Nat.sub_le (c j) (processingTime i j))
    have hj := size_le_self (j.val + 1)
    simp only [slots, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega)
  rw [List.length_ofFn] at he hr
  simp only [certificate, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_right x.length hn]

/-- **EARLINESS-TARDINESS WITH A RESTRICTIVE COMMON DUE DATE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem earlinessTardinessRestrictiveCommonDueDate_mem_NP :
    earlinessTardinessRestrictiveCommonDueDateDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable Instance := polyDecodable_prod hl (polyDecodable_prod hn hn)
  have hr : PolyDecodable Row := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hc : PolyDecodable Certificate := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_list hr)))
  refine mem_NP_of_checks (check := checks)
    (good := fun i => WellFormed i ∧ EarlinessTardinessRestrictiveCommonDueDateFeasible i)
    hi hc (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkPoly (fun _ _ h => checks_sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Instance) x <;>
      simp [earlinessTardinessRestrictiveCommonDueDateDec, hx]
  · obtain ⟨c, hcheck⟩ := checks_complete h.1 h.2
    exact ⟨certificate i c, hcheck, by simpa using short hx hcheck⟩

end MetaMathlibExt.Complexity.NPComplete.EarlinessTardinessRestrictiveCommonDueDate
