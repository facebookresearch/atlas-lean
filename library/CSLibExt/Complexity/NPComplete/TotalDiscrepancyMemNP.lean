/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalDiscrepancyDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Dist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# TOTAL DISCREPANCY belongs to NP

For bound `k`, a certificate gives the task count and, in input order, one row per task:
its length, the shifted midtime `2mᵢ + 2k`, the doubled discrepancy `2|mᵢ - Mᵢ|`, and the
running sum of the doubled discrepancies plus one per task. All fields are binary natural
numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy

/-! ### Rounding all midtimes with the same offset -/

open MeasureTheory (volume)
open intervalIntegral

private theorem cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private theorem rounding_mean (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    IntervalIntegrable (fun u => (Nat.dist ⌊x + u⌋₊ m : ℝ)) volume 0 1 ∧
    (∫ u in (0 : ℝ)..1, (Nat.dist ⌊x + u⌋₊ m : ℝ)) = |x - m| := by
  let n := ⌊x⌋₊
  let b : ℝ := n + 1 - x
  have hn : (n : ℝ) ≤ x := Nat.floor_le hx
  have hn' : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hb : 0 ≤ b := sub_nonneg.mpr hn'.le
  have hb' : b ≤ 1 := by unfold b; linarith
  let f := fun u => (Nat.dist ⌊x + u⌋₊ m : ℝ)
  have part (a c : ℝ) (hac : a ≤ c) (j : ℕ) (lo : (j : ℝ) ≤ x + a)
      (hi : x + c ≤ (j : ℝ) + 1) : IntervalIntegrable f volume a c ∧
      (∫ u in a..c, f u) = (c - a) * |(j : ℝ) - m| := by
    have he : Set.EqOn f (fun _ => |(j : ℝ) - m|) (Set.Ioo a c) := by
      intro u hu
      obtain ⟨ha, hc⟩ := hu
      have hj : ⌊x + u⌋₊ = j := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) j])).mpr
        ⟨by linarith, by linarith⟩
      simp only [f, hj, cast_dist]
    refine ⟨intervalIntegrable_const.congr_uIoo (by rw [Set.uIoo_of_le hac]; exact he.symm), ?_⟩
    rw [integral_congr_Ioo_of_le hac he, integral_const, smul_eq_mul]
  obtain ⟨hl, el⟩ := part 0 b hb n (by simpa) (by unfold b; linarith)
  obtain ⟨hr, er⟩ := part b 1 hb' (n + 1) (by push_cast; unfold b; linarith)
    (by push_cast; linarith)
  refine ⟨hl.trans hr, ?_⟩
  change (∫ u in (0 : ℝ)..1, f u) = _
  rw [← integral_add_adjacent_intervals hl hr, el, er, Nat.cast_add, Nat.cast_one]
  unfold b
  rcases le_or_gt m n with h | h
  · have h' : (m : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - m),
      abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) + 1 - m), abs_of_nonneg (by linarith : 0 ≤ x - m)]
    ring
  · have h' : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (n : ℝ) - m ≤ 0),
      abs_of_nonpos (by linarith : (n : ℝ) + 1 - m ≤ 0), abs_of_nonpos (by linarith : x - m ≤ 0)]
    ring

private theorem round_together {ι : Type} [Fintype ι] (x : ι → ℝ) (m : ι → ℕ) (k : ℕ)
    (hx : ∀ i, 0 ≤ x i) (h : ∑ i, |x i - m i| ≤ (k : ℝ)) :
    ∃ u : ℝ, 0 ≤ u ∧ ∑ i, Nat.dist ⌊x i + u⌋₊ (m i) ≤ k := by
  let f := fun i u => (Nat.dist ⌊x i + u⌋₊ (m i) : ℝ)
  have hf (i : ι) (_ : i ∈ Finset.univ) : IntervalIntegrable (f i) volume 0 1 :=
    (rounding_mean (x i) (hx i) (m i)).1
  have hs : IntervalIntegrable (fun u => ∑ i, f i u) volume 0 1 := by
    simp_rw [← Finset.sum_apply]
    exact IntervalIntegrable.sum Finset.univ hf
  by_contra! he
  have lower := integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (intervalIntegrable_const (c := (k : ℝ) + 1)) hs fun u hu => by
      unfold f
      exact_mod_cast Nat.succ_le_of_lt (he u hu.1)
  rw [integral_const, smul_eq_mul, integral_finsetSum hf] at lower
  simp only [f, (rounding_mean _ (hx _) _).2] at lower
  linarith

private def target (i : TotalDiscrepancyInstance) (t : Task i) : ℕ :=
  preferredMidtime i t + preferredMidtime i t + (i.2 + i.2)

private def Separated (i : TotalDiscrepancyInstance) (z : Task i → ℕ) : Prop :=
  ∀ a b, a ≠ b → z a + (taskLength i a + taskLength i b) ≤ z b ∨
    z b + (taskLength i b + taskLength i a) ≤ z a

private theorem discrete_iff (i : TotalDiscrepancyInstance) :
    TotalDiscrepancyFeasible i ↔ ∃ z : Task i → ℕ, Separated i z ∧
      ∑ t, Nat.dist (z t) (target i t) ≤ i.2 + i.2 := by
  constructor
  · rintro ⟨s, hs, hcost⟩
    let x := fun t => 2 * s t + taskLength i t + 2 * i.2
    have hx (t : Task i) : 0 ≤ x t := by
      have h := (Finset.single_le_sum (f := fun j =>
        |s j + (taskLength i j : ℝ) / 2 - preferredMidtime i j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ t)).trans hcost
      unfold x
      linarith [(abs_le.mp h).1, Nat.cast_nonneg (α := ℝ) (preferredMidtime i t)]
    have hc : ∑ t, |x t - (target i t : ℝ)| ≤ ((i.2 + i.2 : ℕ) : ℝ) := by
      have he (t : Task i) : |x t - (target i t : ℝ)| =
          2 * |s t + (taskLength i t : ℝ) / 2 - preferredMidtime i t| := by
        rw [show x t - (target i t : ℝ) =
          2 * (s t + (taskLength i t : ℝ) / 2 - preferredMidtime i t) by
            unfold x target; push_cast; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp_rw [he]
      rw [← Finset.mul_sum, Nat.cast_add]
      linarith
    obtain ⟨u, hu, h⟩ := round_together x (target i) _ hx hc
    refine ⟨fun t => ⌊x t + u⌋₊, ?_, h⟩
    have gap (a b : Task i) (hab : s a + taskLength i a ≤ s b) :
        ⌊x a + u⌋₊ + (taskLength i a + taskLength i b) ≤ ⌊x b + u⌋₊ := by
      rw [← Nat.floor_add_natCast (add_nonneg (hx a) hu)]
      apply Nat.floor_mono
      unfold x
      push_cast
      linarith
    exact fun a b hne => (hs a b hne).imp (gap a b) (gap b a)
  · rintro ⟨z, hz, hcost⟩
    let s := fun t => ((z t : ℝ) - taskLength i t - 2 * i.2) / 2
    have gap (a b : Task i) (hab : z a + (taskLength i a + taskLength i b) ≤ z b) :
        s a + taskLength i a ≤ s b := by
      have h := Nat.cast_le (α := ℝ) |>.mpr hab
      push_cast at h
      unfold s
      linarith
    refine ⟨s, fun a b hne => (hz a b hne).imp (gap a b) (gap b a), ?_⟩
    have h := Nat.cast_le (α := ℝ) |>.mpr hcost
    have he (t : Task i) : (Nat.dist (z t) (target i t) : ℝ) =
        2 * |s t + (taskLength i t : ℝ) / 2 - preferredMidtime i t| := by
      rw [cast_dist, show (z t : ℝ) - target i t =
        2 * (s t + (taskLength i t : ℝ) / 2 - preferredMidtime i t) by
          unfold s target; push_cast; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [Nat.cast_sum, he, ← Finset.mul_sum, Nat.cast_add] at h
    linarith

/-! ### The certificate check -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
-- The padded rows and the lockstep and pairwise scans follow
-- `TwoProcessorReleaseTotalCompletionMemNP`. Here the extra unit per task makes totals
-- distinguish rows even when two consecutive discrepancies vanish.
open TwoProcessorReleaseTotalCompletion (Row pad total padded allZip partialCost partialCost_step
  Bits decode_snoc_pad rows_length)

private abbrev Input := TotalDiscrepancyInstance
private abbrev Cert := ℕ × List Row

private def fits (k n : ℕ) (job : ℕ × ℕ) (r : Row) : Bool :=
  let m := job.2 + job.2 + (k + k)
  decide (0 < job.1) && decide (0 < job.2) && decide (job.1 = r.1) &&
    (decide (r.2.1 + r.2.2.1 = m) || decide (m + r.2.2.1 = r.2.1)) &&
    !decide (k + k + n < total r)

private def follows (a b : Row) : Bool :=
  decide (b.1 = 0) || decide (total a + (b.2.2.1 + 1) = total b)

private def apart (a b : Row) : Bool :=
  decide (total a = total b) || !decide (b.2.1 < a.2.1 + (a.1 + b.1)) ||
    !decide (a.2.1 < b.2.1 + (b.1 + a.1))

private def check (i : Input) (w : Cert) : Bool :=
  let rs := w.2
  decide (0 < i.2) && decide (0 < w.1) && decide (i.1.length = w.1) &&
    (decide (i.1.length = rs.length) && (i.1.zip rs).all fun p => fits i.2 w.1 p.1 p.2) &&
    ((pad :: rs).zip (rs ++ [pad])).all (fun p => follows p.1 p.2) &&
    rs.all fun a => rs.all (apart a)

private theorem fits_iff (i : Input) (t : Task i) (r : Row) :
    fits i.2 i.1.length (i.1.get t) r = true ↔
      (0 < taskLength i t ∧ 0 < preferredMidtime i t) ∧ taskLength i t = r.1 ∧
      Nat.dist r.2.1 (target i t) = r.2.2.1 ∧ total r ≤ i.2 + i.2 + i.1.length := by
  have hd (a b c : ℕ) : a + c = b ∨ b + c = a ↔ Nat.dist a b = c := by
    unfold Nat.dist
    omega
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, hd, taskLength, preferredMidtime, target, and_assoc]

private theorem check_iff (i : Input) (r : Task i → Row) :
    check i (i.1.length, List.ofFn r) = true ↔
      (0 < i.2 ∧ 0 < i.1.length) ∧ (∀ t, fits i.2 i.1.length (i.1.get t) (r t) = true) ∧
      (∀ t, follows (padded r t.castSucc) (r t) = true) ∧
      ∀ a b, apart (r a) (r b) = true := by
  have hj := allZip i.1.get r (fits i.2 i.1.length)
  rw [List.ofFn_get] at hj
  have hl := allZip (padded r) (Fin.snoc r pad) follows
  rw [List.ofFn_succ' (Fin.snoc r pad), Fin.forall_fin_succ'] at hl
  simp only [padded, List.ofFn_cons, Fin.snoc_last, Fin.snoc_castSucc, List.concat_eq_append,
    show ∀ a, follows a pad = true from fun _ => rfl, and_true] at hl
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, hj, hl, true_and,
    and_true, and_assoc, List.all_eq_true, List.mem_ofFn, padded]
  simp

private theorem sound (i : Input) (r : Task i → Row)
    (h : check i (i.1.length, List.ofFn r) = true) : WellFormed i ∧ TotalDiscrepancyFeasible i := by
  obtain ⟨⟨hk, hn⟩, hf, hl, hp⟩ := (check_iff i r).mp h
  simp only [fits_iff] at hf
  let z := fun t => (r t).2.1
  let d := fun t => Nat.dist (z t) (target i t)
  let s := fun j => total (padded r j)
  have step (t : Task i) : s t.succ = s t.castSucc + (d t + 1) := by
    have he := hl t
    obtain ⟨⟨ht, _⟩, heq, hd, _⟩ := hf t
    simp only [follows, Bool.or_eq_true, decide_eq_true_eq] at he
    simp only [s, padded, Fin.cons_succ, d, z, hd]
    exact (he.resolve_left (by omega)).symm
  have inc : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun t => by rw [step]; omega
  refine ⟨⟨List.length_pos_iff.mp hn, ?_, hk⟩, (discrete_iff i).mpr ⟨z, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact (hf t).1
  · intro a b hne
    have hd : total (r a) ≠ total (r b) := by
      simpa [s, padded] using inc.injective.ne (show a.succ ≠ b.succ by simpa)
    rw [(hf a).2.1, (hf b).2.1]
    simpa [apart, hd, z] using hp a b
  · have bound (j : Fin (i.1.length + 1)) : s j ≤ i.2 + i.2 + i.1.length := by
      cases j using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ t => simpa [s, padded] using (hf t).2.2.2
    have he := (Fin.sum_univ_succ s).symm.trans (Fin.sum_univ_castSucc s)
    have h0 : s 0 = 0 := rfl
    simp only [step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, h0, zero_add] at he
    have := bound (Fin.last _)
    change ∑ t : Fin i.1.length, d t ≤ i.2 + i.2
    omega

private theorem complete {i : Input} (hw : WellFormed i) (hc : TotalDiscrepancyFeasible i) :
    ∃ r : Task i → Row, check i (i.1.length, List.ofFn r) = true := by
  obtain ⟨z, hz, hd⟩ := (discrete_iff i).mp hc
  let d := fun t => Nat.dist (z t) (target i t)
  let c := fun t => d t + 1
  let r := fun t => (taskLength i t, z t, d t, partialCost c t.succ)
  refine ⟨r, (check_iff i r).mpr ⟨⟨hw.2.2, List.length_pos_iff.mpr hw.1⟩, ?_, ?_, ?_⟩⟩
  · intro t
    refine (fits_iff i t _).mpr ⟨hw.2.1 _ (List.get_mem _ _), rfl, rfl, ?_⟩
    have hle := (List.take_sublist t.succ.val (List.ofFn c)).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [Fin.sum_ofFn] at hle
    refine hle.trans ?_
    simpa [c, d, Finset.sum_add_distrib] using Nat.add_le_add_right hd i.1.length
  · have prev (j : Fin (i.1.length + 1)) : total (padded r j) = partialCost c j := by
      cases j using Fin.cases with
      | zero => simp [padded, pad, total, partialCost]
      | succ t => simp [padded, total, r]
    intro t
    rw [follows, Bool.or_eq_true]
    right
    rw [decide_eq_true_eq, prev]
    exact (partialCost_step c t).symm
  · intro a b
    by_cases h : a = b
    · simp [apart, h]
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, or_assoc]
    exact Or.inr (hz a b h)

/-! ### Polynomial time on raw bit strings -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private structure Reader (α : Type) [BitstringEncoding α] where
  read : Bits → α
  correct : ∀ {p a}, bitDecode p = some a → read p = a
  poly : PolyDecodable α

private def number : Reader ℕ := ⟨decodeNat, fun h => Option.some.inj h, polyDecodable_nat⟩

private def Reader.pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : Reader α) (b : Reader β) : Reader (α × β) where
  read p := (a.read (firstFrame p), b.read (afterFrame p))
  correct h := Prod.ext (a.correct (decode_pair_fields h).1) (b.correct (decode_pair_fields h).2)
  poly := polyDecodable_prod a.poly b.poly

private def jobReader := number.pair number
private def rowReader := number.pair (number.pair jobReader)

private def raw (x w : Bits) : Bool :=
  let k := afterFrame x
  let n := firstFrame w
  let js := firstFrame x
  let rs := afterFrame w
  decide (0 < decodeNat k) && decide (0 < decodeNat n) && frameCountEq n js &&
    all2 (fun c a b => fits (decodeNat (firstFrame c)) (decodeNat (afterFrame c))
      (jobReader.read a) (rowReader.read b)) (delimit k ++ n) js rs &&
    all2 (fun _ a b => follows (rowReader.read a) (rowReader.read b)) []
      (delimit (bitEncode pad) ++ rs) (rs ++ delimit (bitEncode pad)) &&
    allF (fun l a => allF (fun p q => apart (rowReader.read p) (rowReader.read q)) a l) rs rs

private theorem raw_eq {x w : Bits} {i : Input} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  obtain ⟨hn, hr⟩ := decode_pair_fields hw
  have ek : decodeNat (afterFrame x) = i.2 := Option.some.inj hk
  have en : decodeNat (firstFrame w) = c.1 := Option.some.inj hn
  have hd : bitDecode (delimit (bitEncode pad) ++ afterFrame w) = some (pad :: c.2) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hr]
    rfl
  unfold raw check
  dsimp only
  rw [frameCountEq_decode hj, ek, en,
    all2_decode (Q := fits i.2 c.1) hj hr (by
      intro a b j r ha hb
      rw [firstFrame_delimit, afterFrame_delimit, ek, en, jobReader.correct ha,
        rowReader.correct hb]),
    all2_decode (Q := follows) hd (decode_snoc_pad hr) (by
      intro a b s t ha hb
      rw [rowReader.correct ha, rowReader.correct hb]),
    allF_decode (Q := fun a => c.2.all (apart a)) hr (by
      intro p a hp
      exact allF_decode hr (fun q b hq => by rw [rowReader.correct hp, rowReader.correct hq]))]
  simp

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have a := g.comp f
  have b := g.comp g
  have z := polyConst []
  have k := f.comp f
  have n := f.comp g
  have m := a.comp g
  have mid := b.comp a
  have cost := (b.comp b).comp f
  have kk := polyEncodeAdd k k
  have goal := polyEncodeAdd (polyEncodeAdd m m) kk
  have localTest : IsPolyTime fun s => fits (decodeNat (firstFrame (firstFrame s)))
      (decodeNat (afterFrame (firstFrame s))) (jobReader.read (firstFrame (afterFrame s)))
      (rowReader.read (afterFrame (afterFrame s))) := by
    have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt z (a.comp f)) (polyNatLt z m)) (polyNatEq (a.comp f) (b.comp f)))
      (combine Bool.or (polyNatEq (polyEncodeAdd mid cost) goal)
        (polyNatEq (polyEncodeAdd goal cost) mid)))
      (polyNotB (polyNatLt (polyEncodeAdd kk n) ((b.comp b).comp g)))
    simp only [decode_encodeNat] at h
    exact h
  have link : IsPolyTime fun s => follows (rowReader.read (firstFrame (afterFrame s)))
      (rowReader.read (afterFrame (afterFrame s))) := by
    have h := combine Bool.or (polyNatEq (b.comp f) z) (polyNatEq
      (polyEncodeAdd ((a.comp b).comp g) (polyEncodeAdd cost (polyConst [true])))
      ((b.comp b).comp g))
    simp only [decode_encodeNat] at h
    exact h
  have pairTest : IsPolyTime fun s => apart (rowReader.read (firstFrame s))
      (rowReader.read (afterFrame s)) := by
    have h := combine Bool.or (combine Bool.or
      (polyNatEq ((f.comp b).comp g) ((g.comp b).comp g))
      (polyNotB (polyNatLt (g.comp a) (polyEncodeAdd (f.comp a) (polyEncodeAdd k a)))))
      (polyNotB (polyNatLt (f.comp a) (polyEncodeAdd (g.comp a) (polyEncodeAdd a k))))
    simp only [decode_encodeNat] at h
    exact h
  have pairs := polyAllF (P := fun p q => apart (rowReader.read p) (rowReader.read q))
    pairTest g f
  have d := polyConst (bitEncode pad)
  have rs := hw.comp g
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt z (hx.comp g)) (polyNatLt z (hw.comp f))) (polyFrameCountEq (hw.comp f) (hx.comp f)))
    (polyAll2 (P := fun c p q => fits (decodeNat (firstFrame c)) (decodeNat (afterFrame c))
      (jobReader.read p) (rowReader.read q)) localTest (polyPack (hx.comp g) (hw.comp f))
      (hx.comp f) rs))
    (polyAll2 (P := fun _ p q => follows (rowReader.read p) (rowReader.read q)) link z
      (polyPack d rs) (StreamScan.polyAppend rs (d.comp StreamScan.polyDelimit))))
    (polyAllF (P := fun l a => allF (fun p q => apart (rowReader.read p) (rowReader.read q)) a l)
      pairs rs rs)

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Input) q.1, bitDecode (α := Cert) q.2 with
  | some i, some c => check i c
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  have un : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp un
  have w := polyAfterFrame.comp un
  have hi : PolyDecodable Input :=
    polyDecodable_prod (polyDecodable_list jobReader.poly) number.poly
  have hc : PolyDecodable Cert :=
    polyDecodable_prod number.poly (polyDecodable_list rowReader.poly)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) (polyRaw x w)) ?_
  rintro ⟨p, q⟩
  have he : bitEncode (p, q) = delimit (bitEncode p) ++ bitEncode q := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  cases hp : bitDecode (α := Input) p <;> cases hq : bitDecode (α := Cert) q <;>
    simp [hp, hq, raw_eq]

/-! ### Size in terms of the received input, including noncanonical encodings -/

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.2.size ≤ x.length + 1 ∧ ∀ t, (taskLength i t).size + (preferredMidtime i t).size ≤
      x.length + 1 := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame x)
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    show decodeNat (afterFrame x) = i.2 from Option.some.inj hk, BinaryNatEncoding.length_encodeNat]
    at hb
  refine ⟨hb.trans (Nat.add_le_add_right (length_afterFrame_le _) 1), fun t => ?_⟩
  let width := fun p : ℕ × ℕ => p.1.size + p.2.size - 1
  have hsum := sum_le_of_decode width (by
    rintro p ⟨l, m⟩ hp
    have := NatPair.decoded_payload_length_le hp
    simp only [BinaryNatEncoding.length_encodeNat] at this
    dsimp only [width]
    omega) hj
  have ht : width (i.1.get t) ≤ (firstFrame x).length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (i.1.get_mem t))).trans hsum
  have := length_frames x
  unfold width at ht
  unfold taskLength preferredMidtime
  omega

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i) (r : Task i → Row)
    (hc : check i (i.1.length, List.ofFn r) = true) :
    (bitEncode (i.1.length, List.ofFn r)).length ≤ 70 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  have hs : i.1.length.size ≤ x.length := Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  let B := 2 ^ (x.length + 1 + 3) - 1
  have hB : B.size ≤ x.length + 4 := Nat.size_le.mpr (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have bound (t : Task i) : (r t).1 ≤ B ∧ (r t).2.1 ≤ B ∧ (r t).2.2.1 ≤ B ∧ total (r t) ≤ B := by
    obtain ⟨hk, hj⟩ := input_bounds hx
    have h₁ := Nat.size_le.mp ((Nat.le_add_right _ _).trans (hj t))
    have h₂ := Nat.size_le.mp ((Nat.le_add_left _ _).trans (hj t))
    have h₃ := Nat.size_le.mp hk
    have h₄ := Nat.size_le.mp (show i.1.length.size ≤ x.length + 1 by omega)
    obtain ⟨_, hf, hl, _⟩ := (check_iff i r).mp hc
    obtain ⟨⟨ht, _⟩, he, hd, hb⟩ := (fits_iff i t _).mp (hf t)
    have h := hl t
    simp only [follows, Bool.or_eq_true, decide_eq_true_eq] at h
    unfold Nat.dist target at hd
    unfold B
    rw [pow_add _ _ 3]
    omega
  have h := rows_length B (List.ofFn r) (by simpa [List.mem_ofFn] using bound)
  rw [List.length_ofFn] at h
  change (delimit (bitEncode i.1.length) ++ bitEncode (List.ofFn r)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hle := h.trans (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hB) 7))
  nlinarith

/-- **TOTAL DISCREPANCY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem totalDiscrepancy_mem_NP :
    totalDiscrepancyDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 70 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [totalDiscrepancyDec, hx, verify]
  | some i =>
    simp only [totalDiscrepancyDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hc⟩
      obtain ⟨r, hr⟩ := complete hw hc
      refine ⟨bitEncode (i.1.length, List.ofFn r), by simpa using short hx r hr, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, hr]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hx, hw] at hv
      | some c =>
        obtain ⟨n, rs⟩ := c
        have hc : check i (n, rs) = true := by simpa [verify, hx, hw] using hv
        have hn : i.1.length = n ∧ i.1.length = rs.length := by
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨hc.1.1.1.2, hc.1.1.2.1⟩
        obtain ⟨rfl, hl⟩ := hn
        let r := fun t : Task i => rs.get (Fin.cast hl t)
        have he : List.ofFn r = rs := List.ext_getElem (by simpa) (by intros; simp [r])
        exact sound i r (by rwa [he])

end MetaMathlibExt.Complexity.NPComplete.TotalDiscrepancy
