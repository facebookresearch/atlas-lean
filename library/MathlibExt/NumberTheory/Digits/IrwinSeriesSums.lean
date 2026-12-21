/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Analysis.Series.RiemannRearrangement
public import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasures
public import MathlibExt.NumberTheory.Digits.OrdinaryMomentRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.IrwinSeriesComplementaryMoments
import MathlibExt.NumberTheory.Digits.IrwinSeriesLeadingIntegral
import MathlibExt.NumberTheory.Digits.IrwinSeriesLeadingLimit
import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasuresComplementaryMomentRecurrenceProperties
import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasuresIntegralIrwinMeasureSucc
import MathlibExt.NumberTheory.Digits.IrwinSeriesOrdinaryMoments

/-!
# Summation, monotonicity, and limit of Irwin series

This module establishes Jean-François Burnol's alternating ordinary-moment representation
(Theorem 1), unconditionally convergent positive complementary-moment representation (Theorem 2),
and strict monotonicity (from count `1` for a nonzero digit and from count `0` for the zero
digit) with asymptotic limit `b * log b` (Proposition 1) for the Irwin sums.

The proofs combine the prefix-restricted integral representations of Irwin sums with uniqueness
of solutions to the ordinary and complementary moment recurrences, and deduce strict decrease
in the digit count (from `1` when `d ≠ 0`, from `0` when `d = 0`) from strict row-monotonicity
of complementary moments of positive moment degree.
-/

namespace MetaMathlibExt

@[expose] public section

open scoped BigOperators ENNReal
open Filter MeasureTheory Set
open MathlibExt.Analysis.Series.RiemannRearrangementWanted (OrderedHasSum orderedHasSum_iff)

private theorem sum_except_eq {b d : ℕ} (hd : d < b) (c : ℝ) :
    (∑ a ∈ Finset.range b, if a = d then (0 : ℝ) else c) = ((b : ℝ) - 1) * c := by
  have h1 : (∑ a ∈ Finset.range b, if a = d then (0 : ℝ) else c) =
      ∑ a ∈ (Finset.range b).erase d, c := by
    rw [← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a = d <;> simp [h]
  rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hd),
    Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]

private theorem ordinaryMoment_recurrence (b d : ℕ) (hb : 1 < b) (hd : d < b) :
    OrdinaryMomentRecurrence b d (fun j m => ordinaryMoment b d j m hd) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hmeas (m : ℕ) : Measurable (fun y : ℝ => y ^ m) := by fun_prop
  have hbdd (m : ℕ) : Bornology.IsBounded ((fun y : ℝ => y ^ m) '' Set.Ico (0 : ℝ) b) := by
    refine (Metric.isBounded_Icc (0 : ℝ) ((b : ℝ) ^ m)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨pow_nonneg hy.1 m, pow_le_pow_left₀ hy.1 hy.2.le m⟩
  have hmul (j m : ℕ) :
      (∫ x in Set.Ico (0 : ℝ) 1, ((b : ℝ) * x) ^ m ∂irwinMeasure b d j hd) =
        (b : ℝ) ^ m * ordinaryMoment b d j m hd := by
    have hfun : (fun x : ℝ => ((b : ℝ) * x) ^ m) = fun x => (b : ℝ) ^ m * x ^ m := by
      funext x
      exact mul_pow (b : ℝ) x m
    change (∫ x, ((b : ℝ) * x) ^ m ∂(irwinMeasure b d j hd).restrict (Set.Ico 0 1)) = _
    rw [hfun, integral_const_mul]
    rfl
  have hadd_range (j m a : ℕ) :
      (∫ x in Set.Ico (0 : ℝ) 1, ((a : ℝ) + x) ^ m ∂irwinMeasure b d j hd) =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) * (a : ℝ) ^ i * ordinaryMoment b d j (m - i) hd := by
    let μ := (irwinMeasure b d j hd).restrict (Set.Ico (0 : ℝ) 1)
    have : IsFiniteMeasure (irwinMeasure b d j hd) :=
      isFiniteMeasure_irwinMeasure_of_summable b d j hd (summable_stringWeight b d j hb hd)
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have hpow : (fun x : ℝ => ((a : ℝ) + x) ^ m) =
        fun x => ∑ i ∈ Finset.range (m + 1),
          ((Nat.choose m i : ℝ) * (a : ℝ) ^ i) * x ^ (m - i) := by
      funext x
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ => by ring
    change (∫ x, ((a : ℝ) + x) ^ m ∂μ) = _
    rw [hpow, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      rfl
    · intro i _
      exact ((continuous_id.pow (m - i)).const_mul _).continuousOn.integrableOn_Icc.mono_set
        Ico_subset_Icc_self
  have hadd (j m a : ℕ) :
      (∫ x in Set.Ico (0 : ℝ) 1, ((a : ℝ) + x) ^ m ∂irwinMeasure b d j hd) =
        ordinaryMoment b d j m hd +
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * (a : ℝ) ^ i * ordinaryMoment b d j (m - i) hd := by
    have hr : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hadd_range, hr, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  have hsum_split (j m : ℕ) :
      (∑ a ∈ Finset.range b,
        if a = d then (0 : ℝ)
        else ∫ x in Set.Ico (0 : ℝ) 1, ((a : ℝ) + x) ^ m ∂irwinMeasure b d j hd) =
        ((b : ℝ) - 1) * ordinaryMoment b d j m hd +
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * digitPowerSum b d i * ordinaryMoment b d j (m - i) hd := by
    have h1 : (∑ a ∈ Finset.range b,
        if a = d then (0 : ℝ)
        else ∫ x in Set.Ico (0 : ℝ) 1, ((a : ℝ) + x) ^ m ∂irwinMeasure b d j hd) =
        (∑ a ∈ Finset.range b, if a = d then (0 : ℝ) else ordinaryMoment b d j m hd) +
          ∑ a ∈ Finset.range b, ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * (if a = d then (0 : ℝ) else (a : ℝ) ^ i) *
              ordinaryMoment b d j (m - i) hd := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases had : a = d
      · simp [had]
      · simp [had, hadd j m a]
    rw [h1, sum_except_eq hd, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [ordinaryMoment, pow_zero, integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ]
    exact irwinMeasure_Ico_zero_one b d hb hd 0
  · intro m hm
    have h0 := integral_irwinMeasure_zero b d hb hd (fun y => y ^ m) (hmeas m) (hbdd m)
    rw [hmul 0 m, zero_pow (by omega), zero_add, hsum_split 0 m] at h0
    have hmulb := congrArg (fun t : ℝ => (b : ℝ) * t) h0
    rw [← mul_assoc, ← pow_succ', ← mul_assoc, mul_one_div_cancel hbR, one_mul] at hmulb
    linarith only [hmulb]
  · intro j hj m
    have h0 := integral_irwinMeasure_succ b d hb hd (fun y => y ^ m) (hmeas m) (hbdd m) j hj
    rw [hmul j m, hsum_split j m, hadd_range (j - 1) m d] at h0
    have hmulb := congrArg (fun t : ℝ => (b : ℝ) * t) h0
    rw [← mul_assoc, ← pow_succ', mul_add, ← mul_assoc, mul_one_div_cancel hbR, one_mul,
      ← mul_assoc, mul_one_div_cancel hbR, one_mul] at hmulb
    linarith only [hmulb]

private theorem ordinaryMomentRecurrence_unique (b d : ℕ) (hb : 1 < b)
    {u₁ u₂ : ℕ → ℕ → ℝ} (h₁ : OrdinaryMomentRecurrence b d u₁)
    (h₂ : OrdinaryMomentRecurrence b d u₂) (j m : ℕ) : u₁ j m = u₂ j m := by
  have hc (k : ℕ) : (b : ℝ) ^ (k + 1) - b + 1 ≠ 0 := by
    have hbR : (1 : ℝ) < b := by exact_mod_cast hb
    have hp : (b : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ hbR.le (Nat.le_add_left 1 k)
    linarith
  induction j generalizing m with
  | zero =>
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · exact h₁.1.trans h₂.1.symm
      · have e₁ := h₁.2.1 (m + 1) (by omega)
        have e₂ := h₂.2.1 (m + 1) (by omega)
        have hsum : (∑ i ∈ Finset.Icc 1 (m + 1),
            (Nat.choose (m + 1) i : ℝ) * digitPowerSum b d i * u₁ 0 (m + 1 - i)) =
            ∑ i ∈ Finset.Icc 1 (m + 1),
              (Nat.choose (m + 1) i : ℝ) * digitPowerSum b d i * u₂ 0 (m + 1 - i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          rw [ih _ (by omega)]
        rw [hsum, ← e₂] at e₁
        exact mul_left_cancel₀ (hc (m + 1)) e₁
  | succ j ihj =>
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      have e₁ := h₁.2.2 (j + 1) (by omega) m
      have e₂ := h₂.2.2 (j + 1) (by omega) m
      have hsum1 : (∑ i ∈ Finset.Icc 1 m,
          (Nat.choose m i : ℝ) * digitPowerSum b d i * u₁ (j + 1) (m - i)) =
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * digitPowerSum b d i * u₂ (j + 1) (m - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [ihm _ (by omega)]
      have hsum2 : (∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) * (d : ℝ) ^ i * u₁ (j + 1 - 1) (m - i)) =
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : ℝ) * (d : ℝ) ^ i * u₂ (j + 1 - 1) (m - i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_cancel, ihj (m - i)]
      rw [hsum1, hsum2, ← e₂] at e₁
      exact mul_left_cancel₀ (hc m) e₁

private theorem complementaryMoment_recurrence (b d : ℕ) (hb : 1 < b) (hd : d < b) :
    ComplementaryMomentRecurrence b d (fun j m => complementaryMoment b d j m hd) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hmeas (m : ℕ) : Measurable (fun y : ℝ => ((b : ℝ) - y) ^ m) := by fun_prop
  have hbdd (m : ℕ) :
      Bornology.IsBounded ((fun y : ℝ => ((b : ℝ) - y) ^ m) '' Set.Ico (0 : ℝ) b) := by
    refine (Metric.isBounded_Icc (0 : ℝ) ((b : ℝ) ^ m)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have h0 : 0 ≤ (b : ℝ) - y := sub_nonneg.mpr hy.2.le
    exact ⟨pow_nonneg h0 m, pow_le_pow_left₀ h0 (sub_le_self _ hy.1) m⟩
  have hmul (j m : ℕ) :
      (∫ x in Set.Ico (0 : ℝ) 1, ((b : ℝ) - (b : ℝ) * x) ^ m ∂irwinMeasure b d j hd) =
        (b : ℝ) ^ m * complementaryMoment b d j m hd := by
    have hfun : (fun x : ℝ => ((b : ℝ) - (b : ℝ) * x) ^ m) =
        fun x => (b : ℝ) ^ m * (1 - x) ^ m := by
      funext x
      rw [← mul_pow]
      congr 1
      ring
    change (∫ x, ((b : ℝ) - (b : ℝ) * x) ^ m
      ∂(irwinMeasure b d j hd).restrict (Set.Ico 0 1)) = _
    rw [hfun, integral_const_mul]
    rfl
  have hadd_range (j m a : ℕ) (ha : a < b) :
      (∫ x in Set.Ico (0 : ℝ) 1, ((b : ℝ) - ((a : ℝ) + x)) ^ m ∂irwinMeasure b d j hd) =
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) * ((b - 1 - a : ℕ) : ℝ) ^ i *
            complementaryMoment b d j (m - i) hd := by
    let μ := (irwinMeasure b d j hd).restrict (Set.Ico (0 : ℝ) 1)
    have : IsFiniteMeasure (irwinMeasure b d j hd) :=
      isFiniteMeasure_irwinMeasure_of_summable b d j hd (summable_stringWeight b d j hb hd)
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have hcast : ((b - 1 - a : ℕ) : ℝ) = (b : ℝ) - 1 - (a : ℝ) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + a ≤ b)]
      push_cast
      ring
    have hpow : (fun x : ℝ => ((b : ℝ) - ((a : ℝ) + x)) ^ m) =
        fun x => ∑ i ∈ Finset.range (m + 1),
          ((Nat.choose m i : ℝ) * ((b - 1 - a : ℕ) : ℝ) ^ i) * (1 - x) ^ (m - i) := by
      funext x
      rw [show (b : ℝ) - ((a : ℝ) + x) = ((b - 1 - a : ℕ) : ℝ) + (1 - x) by linarith [hcast],
        add_pow]
      refine Finset.sum_congr rfl fun i _ => by ring
    change (∫ x, ((b : ℝ) - ((a : ℝ) + x)) ^ m ∂μ) = _
    rw [hpow, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      rfl
    · intro i _
      exact (((continuous_const.sub continuous_id).pow (m - i)).const_mul
        _).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hadd (j m a : ℕ) (ha : a < b) :
      (∫ x in Set.Ico (0 : ℝ) 1, ((b : ℝ) - ((a : ℝ) + x)) ^ m ∂irwinMeasure b d j hd) =
        complementaryMoment b d j m hd +
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * ((b - 1 - a : ℕ) : ℝ) ^ i *
              complementaryMoment b d j (m - i) hd := by
    have hr : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hadd_range j m a ha, hr, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
  have hsum_cdeg (i : ℕ) :
      (∑ a ∈ Finset.range b, if a = d then (0 : ℝ) else ((b - 1 - a : ℕ) : ℝ) ^ i) =
        complementaryDigitPowerSum b d i := by
    unfold complementaryDigitPowerSum digitPowerSum
    refine Finset.sum_bij (fun a _ => b - 1 - a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_range] at ha ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      rw [Finset.mem_range] at ha₁ ha₂
      omega
    · intro a' ha'
      rw [Finset.mem_range] at ha'
      exact ⟨b - 1 - a', Finset.mem_range.mpr (by omega), by omega⟩
    · intro a ha
      rw [Finset.mem_range] at ha
      have heq : a = d ↔ b - 1 - a = b - 1 - d := by omega
      simp [heq]
  have hsum_split (j m : ℕ) :
      (∑ a ∈ Finset.range b,
        if a = d then (0 : ℝ)
        else ∫ x in Set.Ico (0 : ℝ) 1, ((b : ℝ) - ((a : ℝ) + x)) ^ m ∂irwinMeasure b d j hd) =
        ((b : ℝ) - 1) * complementaryMoment b d j m hd +
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * complementaryDigitPowerSum b d i *
              complementaryMoment b d j (m - i) hd := by
    have h1 : (∑ a ∈ Finset.range b,
        if a = d then (0 : ℝ)
        else ∫ x in Set.Ico (0 : ℝ) 1, ((b : ℝ) - ((a : ℝ) + x)) ^ m ∂irwinMeasure b d j hd) =
        (∑ a ∈ Finset.range b, if a = d then (0 : ℝ) else complementaryMoment b d j m hd) +
          ∑ a ∈ Finset.range b, ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) *
              (if a = d then (0 : ℝ) else ((b - 1 - a : ℕ) : ℝ) ^ i) *
              complementaryMoment b d j (m - i) hd := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases had : a = d
      · simp [had]
      · simp [had, hadd j m a (Finset.mem_range.mp ha)]
    rw [h1, sum_except_eq hd, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_cdeg]
  refine ⟨?_, ?_⟩
  · intro m
    have h0 := integral_irwinMeasure_zero b d hb hd (fun y => ((b : ℝ) - y) ^ m)
      (hmeas m) (hbdd m)
    rw [hmul 0 m, sub_zero, hsum_split 0 m] at h0
    have hmulb := congrArg (fun t : ℝ => (b : ℝ) * t) h0
    rw [← mul_assoc, ← pow_succ', mul_add, ← pow_succ', ← mul_assoc,
      mul_one_div_cancel hbR, one_mul] at hmulb
    linarith only [hmulb]
  · intro j hj m
    have h0 := integral_irwinMeasure_succ b d hb hd (fun y => ((b : ℝ) - y) ^ m)
      (hmeas m) (hbdd m) j hj
    rw [hmul j m, hsum_split j m, hadd_range (j - 1) m d hd] at h0
    have hmulb := congrArg (fun t : ℝ => (b : ℝ) * t) h0
    rw [← mul_assoc, ← pow_succ', mul_add, ← mul_assoc, mul_one_div_cancel hbR, one_mul,
      ← mul_assoc, mul_one_div_cancel hbR, one_mul] at hmulb
    linarith only [hmulb]

private theorem complementaryMomentRecurrence_unique (b d : ℕ) (hb : 1 < b)
    {v₁ v₂ : ℕ → ℕ → ℝ} (h₁ : ComplementaryMomentRecurrence b d v₁)
    (h₂ : ComplementaryMomentRecurrence b d v₂) (j m : ℕ) : v₁ j m = v₂ j m := by
  have hc (k : ℕ) : (b : ℝ) ^ (k + 1) - b + 1 ≠ 0 := by
    have hbR : (1 : ℝ) < b := by exact_mod_cast hb
    have hp : (b : ℝ) ≤ (b : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ hbR.le (Nat.le_add_left 1 k)
    linarith
  induction j generalizing m with
  | zero =>
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have e₁ := h₁.1 m
      have e₂ := h₂.1 m
      have hsum : (∑ i ∈ Finset.Icc 1 m,
          (Nat.choose m i : ℝ) * complementaryDigitPowerSum b d i * v₁ 0 (m - i)) =
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * complementaryDigitPowerSum b d i * v₂ 0 (m - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [ih _ (by omega)]
      rw [hsum, ← e₂] at e₁
      exact mul_left_cancel₀ (hc m) e₁
  | succ j ihj =>
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      have e₁ := h₁.2 (j + 1) (by omega) m
      have e₂ := h₂.2 (j + 1) (by omega) m
      have hsum1 : (∑ i ∈ Finset.Icc 1 m,
          (Nat.choose m i : ℝ) * complementaryDigitPowerSum b d i * v₁ (j + 1) (m - i)) =
          ∑ i ∈ Finset.Icc 1 m,
            (Nat.choose m i : ℝ) * complementaryDigitPowerSum b d i * v₂ (j + 1) (m - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [ihm _ (by omega)]
      have hsum2 : (∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℝ) * (b - 1 - d : ℕ) ^ i * v₁ (j + 1 - 1) (m - i)) =
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : ℝ) * (b - 1 - d : ℕ) ^ i * v₂ (j + 1 - 1) (m - i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_cancel, ihj (m - i)]
      rw [hsum1, hsum2, ← e₂] at e₁
      exact mul_left_cancel₀ (hc m) e₁

private theorem integerLength_eq_of_mem_Ico {b l n : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (hn : n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l)) : integerLength b n = l := by
  rw [Finset.mem_Ico] at hn
  have hle : integerLength b n ≤ l := (Nat.digits_length_le_iff hb n).mpr hn.2
  have hlt : l - 1 < integerLength b n := (Nat.lt_digits_length_iff hb n).mpr hn.1
  omega

private theorem mem_Ico_iff_integerLength_lt {b l m : ℕ} (hb : 1 < b) (hm : 0 < m) :
    m ∈ Finset.Ico 1 (b ^ (l - 1)) ↔ integerLength b m < l := by
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨_, hlt⟩
    by_contra! hge
    cases l with
    | zero =>
      rw [Nat.zero_sub, pow_zero] at hlt
      omega
    | succ l' =>
      have hlt' : l' < (Nat.digits b m).length := by
        change l' < integerLength b m
        omega
      have hle : b ^ (l' + 1 - 1) ≤ m := by
        rw [Nat.add_sub_cancel]
        exact (Nat.lt_digits_length_iff hb m).mp hlt'
      omega
  · intro hlt
    refine ⟨hm, ?_⟩
    by_contra! hge
    have hgt : l - 1 < integerLength b m := (Nat.lt_digits_length_iff hb m).mpr hge
    omega

private theorem leadingDigits_mem_Ico {b l m : ℕ} (hb : 1 < b) (hl : 1 ≤ l)
    (hm : b ^ (l - 1) ≤ m) :
    leadingDigits b l m ∈ Finset.Ico (b ^ (l - 1)) (b ^ l) := by
  set L := integerLength b m
  have hLgt : l - 1 < L := (Nat.lt_digits_length_iff hb m).mpr hm
  have hLge : l ≤ L := by omega
  have hm_lt : m < b ^ L := (Nat.digits_length_le_iff hb m).mp le_rfl
  have hm_ge : b ^ (L - 1) ≤ m := (Nat.lt_digits_length_iff hb m).mp (by
    change L - 1 < L
    omega)
  have htpos : 0 < b ^ (L - l) := pow_pos (by omega) _
  have hpow1 : b ^ (L - 1) = b ^ (l - 1) * b ^ (L - l) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : b ^ L = b ^ l * b ^ (L - l) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Finset.mem_Ico, leadingDigits]
  refine ⟨?_, ?_⟩
  · have hdiv := Nat.div_le_div_right (c := b ^ (L - l)) hm_ge
    rwa [hpow1, Nat.mul_div_cancel _ htpos] at hdiv
  · exact (Nat.div_lt_iff_lt_mul htpos).mpr (hpow2 ▸ hm_lt)

private theorem irwinTerm_eq_prefix_sum (b d k l m : ℕ) (hb : 1 < b) (hl : 1 ≤ l) :
    (if 0 < m ∧ digitCount b d m = k then (1 : ℝ) / m else 0) =
      (if m ∈ Finset.Ico 1 (b ^ (l - 1)) ∧ digitCount b d m = k then (1 : ℝ) / m else 0) +
        ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
          if digitCount b d n ≤ k then leadingReciprocalTerm b d k n m else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp [leadingReciprocalTerm]
  by_cases hm : m < b ^ (l - 1)
  · have hmem : m ∈ Finset.Ico 1 (b ^ (l - 1)) := Finset.mem_Ico.mpr ⟨hmpos, hm⟩
    have hlen : integerLength b m < l := (mem_Ico_iff_integerLength_lt hb hmpos).mp hmem
    have hzero : ∀ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        (if digitCount b d n ≤ k then leadingReciprocalTerm b d k n m else 0) = 0 := by
      intro n hn
      have hnlen := integerLength_eq_of_mem_Ico hb hl hn
      split_ifs with hnk
      · unfold leadingReciprocalTerm
        rw [ite_eq_right]
        intro h
        omega
      · rfl
    rw [Finset.sum_eq_zero hzero, add_zero]
    simp [hmpos, hmem]
  · have hmge : b ^ (l - 1) ≤ m := le_of_not_gt hm
    have hnmem : m ∉ Finset.Ico 1 (b ^ (l - 1)) := by
      rw [Finset.mem_Ico]
      omega
    have hfirst :
        (if m ∈ Finset.Ico 1 (b ^ (l - 1)) ∧ digitCount b d m = k then (1 : ℝ) / m else 0) = 0 :=
      by simp [hnmem]
    rw [hfirst, zero_add]
    let n₀ := leadingDigits b l m
    have hn₀ : n₀ ∈ Finset.Ico (b ^ (l - 1)) (b ^ l) := leadingDigits_mem_Ico hb hl hmge
    have hn₀len : integerLength b n₀ = l := integerLength_eq_of_mem_Ico hb hl hn₀
    have hn₀pos : 0 < n₀ :=
      lt_of_lt_of_le (pow_pos (by omega) _) (Finset.mem_Ico.mp hn₀).1
    have hsum : (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        if digitCount b d n ≤ k then leadingReciprocalTerm b d k n m else 0) =
        if digitCount b d n₀ ≤ k then leadingReciprocalTerm b d k n₀ m else 0 := by
      refine Finset.sum_eq_single_of_mem n₀ hn₀ fun n hn hne => ?_
      have hnlen := integerLength_eq_of_mem_Ico hb hl hn
      split_ifs with hnk
      · unfold leadingReciprocalTerm
        rw [ite_eq_right]
        intro h
        exact hne (by simpa [n₀, hnlen] using h.2.2.1.symm)
      · rfl
    rw [hsum]
    have hmlen : l ≤ integerLength b m := by
      have := (mem_Ico_iff_integerLength_lt hb hmpos).not.mp hnmem
      omega
    by_cases hmk : digitCount b d m = k
    · have hterm : leadingReciprocalTerm b d k n₀ m = (1 : ℝ) / m := by
        unfold leadingReciprocalTerm
        rw [ite_eq_left]
        exact ⟨hmpos, hn₀len ▸ hmlen, by simp [n₀, hn₀len], hmk⟩
      have hne0 : leadingReciprocalTerm b d k n₀ m ≠ 0 := by
        rw [hterm, one_div]
        exact inv_ne_zero (by exact_mod_cast hmpos.ne')
      have hn₀k : digitCount b d n₀ ≤ k := by
        by_contra! hlt
        exact hne0 (leadingReciprocalTerm_eq_zero_of_lt_digitCount hb hn₀pos hlt)
      simp [hmpos, hmk, hn₀k, hterm]
    · have hterm : leadingReciprocalTerm b d k n₀ m = 0 := by
        unfold leadingReciprocalTerm
        rw [ite_eq_right]
        intro h
        exact hmk h.2.2.2
      simp [hmpos, hmk, hterm]

private theorem irwinSum_hasSum_prefix (b d : ℕ) (hb : 1 < b) (hd : d < b)
    (k l : ℕ) (hl : 1 ≤ l) :
    HasSum (fun m : ℕ => if 0 < m ∧ digitCount b d m = k then (1 : ℝ) / m else 0)
      ((∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0) +
        ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
          if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0) := by
  let f₁ (m : ℕ) : ℝ :=
    if m ∈ Finset.Ico 1 (b ^ (l - 1)) ∧ digitCount b d m = k then (1 : ℝ) / m else 0
  have h1 : HasSum f₁
      (∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
        if digitCount b d n = k then (1 : ℝ) / n else 0) := by
    have hz : ∀ m ∉ Finset.Ico 1 (b ^ (l - 1)), f₁ m = 0 := by
      intro m hm
      dsimp only [f₁]
      rw [ite_eq_right (fun h => hm h.1)]
    have hs : HasSum f₁ (∑ m ∈ Finset.Ico 1 (b ^ (l - 1)), f₁ m) :=
      hasSum_sum_of_ne_finset_zero hz
    have heq : (∑ m ∈ Finset.Ico 1 (b ^ (l - 1)), f₁ m) =
        ∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [f₁]
      by_cases hq : digitCount b d n = k
      · rw [ite_eq_left ⟨hn, hq⟩, ite_eq_left hq]
      · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]
    rwa [heq] at hs
  have h2_each : ∀ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
      HasSum (fun m : ℕ => if digitCount b d n ≤ k then leadingReciprocalTerm b d k n m else 0)
        (if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0) := by
    intro n hn
    by_cases hnk : digitCount b d n ≤ k
    · have hnpos : 0 < n :=
        lt_of_lt_of_le (pow_pos (by omega) _) (Finset.mem_Ico.mp hn).1
      obtain ⟨S, hS, _⟩ := leadingReciprocal_hasSum_ordinaryMoments b d hb hd k n hnpos hnk
      have hSeq : leadingIrwinSum b d k n = S := hS.tsum_eq
      simpa only [hnk, ↓reduceIte, hSeq] using hS
    · simp only [hnk, ↓reduceIte]
      exact hasSum_zero
  have h2 := hasSum_sum h2_each
  refine (h1.add h2).congr_fun fun m => ?_
  exact irwinTerm_eq_prefix_sum b d k l m hb hl

private theorem orderedHasSum_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, OrderedHasSum (f i) (a i)) :
    OrderedHasSum (fun m => ∑ i ∈ s, f i m) (∑ i ∈ s, a i) := by
  rw [orderedHasSum_iff]
  have h : (fun N => ∑ m ∈ Finset.range N, ∑ i ∈ s, f i m) =
      fun N => ∑ i ∈ s, ∑ m ∈ Finset.range N, f i m := by
    funext N
    exact Finset.sum_comm
  rw [h]
  exact tendsto_finsetSum s fun i hi => (orderedHasSum_iff _ _).1 (hf i hi)

private theorem orderedHasSum_drop_zero (f : ℕ → ℝ) (a : ℝ) (hf : OrderedHasSum f a) :
    OrderedHasSum (fun m => if 1 ≤ m then f m else 0) (a - f 0) := by
  rw [orderedHasSum_iff] at hf ⊢
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have h : (fun N => ∑ m ∈ Finset.range (N + 1), if 1 ≤ m then f m else 0) =
      fun N => (∑ m ∈ Finset.range (N + 1), f m) - f 0 := by
    funext N
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hcongr : (∑ m ∈ Finset.range N, if 1 ≤ m + 1 then f (m + 1) else 0) =
        ∑ m ∈ Finset.range N, f (m + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
    rw [hcongr]
    simp
  rw [h]
  exact ((tendsto_add_atTop_iff_nat 1).mpr hf).sub tendsto_const_nhds

/-- **Alternating series for the Irwin sum.** Let $b > 1$ and $d < b$ be natural numbers, let
$(u_{j;m})_{j, m \in \mathbb{N}}$ be a family of real numbers satisfying the ordinary moment
recurrence for $b$ and $d$, and let $k$ and $l \ge 1$ be natural numbers. For a natural number
$n$ write $c(n)$ for the number of occurrences of the digit $d$ in the base-$b$ expansion of $n$,
and let $H^{(k)}_{b,d}$ be the Irwin sum, the sum of $1/n$ over the positive integers $n$ with
$c(n) = k$. For $m \ge 1$ put
$$
a_m = (-1)^m \sum_{\substack{b^{l-1} \le n < b^l \\ c(n) \le k}} \frac{u_{k - c(n);m}}{n^{m+1}}.
$$
Then the partial sums $a_1 + \dots + a_M$ converge, as $M \to \infty$, to
$$
H^{(k)}_{b,d} - \sum_{\substack{1 \le n < b^{l-1} \\ c(n) = k}} \frac{1}{n} -
b \sum_{\substack{b^{l-1} \le n < b^l \\ c(n) \le k}} \frac{1}{n}.
$$
Only the convergence of these ordered partial sums is asserted, not unconditional (absolute)
summability: for $l = 1$ the series can converge only conditionally, for example for $b = 10$,
$d = 0$ and $k = 0$.

Source: Jean-François Burnol, *Measures for the Summation of Irwin Series*,
INTEGERS 26 (2026), Article A11, Theorem 1. -/
public theorem irwinSum_orderedHasSum_alternating
    (b d : ℕ) (hb : 1 < b) (hd : d < b) (u : ℕ → ℕ → ℝ)
    (hu : OrdinaryMomentRecurrence b d u) (k l : ℕ) (hl : 1 ≤ l) :
    OrderedHasSum
      (fun m : ℕ =>
        if 1 ≤ m then
          (-1 : ℝ) ^ m *
            ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
              if digitCount b d n ≤ k then
                u (k - digitCount b d n) m / (n : ℝ) ^ (m + 1)
              else 0
        else 0)
      (irwinSum b d k -
        (∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0) -
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
            if digitCount b d n ≤ k then (1 : ℝ) / n else 0) := by
  have hu_eq (j m : ℕ) : ordinaryMoment b d j m hd = u j m :=
    ordinaryMomentRecurrence_unique b d hb (ordinaryMoment_recurrence b d hb hd) hu j m
  have hu0 (j : ℕ) : u j 0 = b := (ordinaryMomentRecurrence_properties b d hb hd u hu).1 j
  have hirwin : irwinSum b d k =
      (∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
        if digitCount b d n = k then (1 : ℝ) / n else 0) +
      ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0 :=
    (irwinSum_hasSum_prefix b d hb hd k l hl).tsum_eq
  let g (n m : ℕ) : ℝ :=
    if digitCount b d n ≤ k then (-1 : ℝ) ^ m * u (k - digitCount b d n) m / (n : ℝ) ^ (m + 1)
    else 0
  have heach : ∀ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
      OrderedHasSum (g n)
        (if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0) := by
    intro n hn
    by_cases hnk : digitCount b d n ≤ k
    · have hnpos : 0 < n :=
        lt_of_lt_of_le (pow_pos (by omega) _) (Finset.mem_Ico.mp hn).1
      obtain ⟨S, hS, hOrd⟩ := leadingReciprocal_hasSum_ordinaryMoments b d hb hd k n hnpos hnk
      have hSeq : leadingIrwinSum b d k n = S := hS.tsum_eq
      simp only [hnk, ↓reduceIte, hSeq]
      have hcongr : (fun m : ℕ =>
          (-1 : ℝ) ^ m * ordinaryMoment b d (k - digitCount b d n) m hd / (n : ℝ) ^ (m + 1)) =
          g n := by
        funext m
        simp [g, hnk, hu_eq]
      rwa [hcongr] at hOrd
    · simp only [g, hnk, ↓reduceIte]
      rw [orderedHasSum_iff]
      simp only [Finset.sum_const_zero]
      exact tendsto_const_nhds
  have hsum := orderedHasSum_drop_zero _ _
    (orderedHasSum_sum (Finset.Ico (b ^ (l - 1)) (b ^ l)) g _ heach)
  have hfun : (fun m : ℕ => if 1 ≤ m then ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n m else 0) =
      fun m : ℕ =>
        if 1 ≤ m then
          (-1 : ℝ) ^ m *
            ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
              if digitCount b d n ≤ k then
                u (k - digitCount b d n) m / (n : ℝ) ^ (m + 1)
              else 0
        else 0 := by
    funext m
    split_ifs with hm
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hnk : digitCount b d n ≤ k
      · simp [g, hnk, mul_div_assoc]
      · simp [g, hnk]
    · rfl
  have hg0 : (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n 0) =
      (b : ℝ) * ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        if digitCount b d n ≤ k then (1 : ℝ) / n else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnk : digitCount b d n ≤ k
    · simp only [g, hnk, ↓reduceIte, pow_zero, one_mul, zero_add, pow_one, hu0]
      ring
    · simp [g, hnk]
  have hval : (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0) -
        (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n 0) =
      irwinSum b d k -
        (∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0) -
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
            if digitCount b d n ≤ k then (1 : ℝ) / n else 0 := by
    rw [hg0]
    linarith only [hirwin]
  rwa [hfun, hval] at hsum

/-- **Complementary-moment series for the Irwin sums.** Let $b > 1$ and $d < b$ be natural
numbers, let $k$ and $l \ge 1$ be natural numbers, and let $(v_{j,m})_{j, m \ge 0}$ be a family
of real numbers satisfying the complementary moment recurrence for $b$ and $d$. For a natural
number $n$ let $k(n)$ be the number of occurrences of $d$ in the base-$b$ representation of $n$,
and let $H^{(k)}$ be the Irwin sum, the sum of $1/n$ over the positive integers $n$ with
$k(n) = k$. Then the family indexed by $m \ge 1$ of
$$\sum_{b^{l-1} \le n < b^l,\ k(n) \le k} \frac{v_{k - k(n), m}}{(n + 1)^{m + 1}}$$
is summable, with sum
$$H^{(k)} - \sum_{1 \le n < b^{l-1},\ k(n) = k} \frac{1}{n} -
b \sum_{b^{l-1} \le n < b^l,\ k(n) \le k} \frac{1}{n + 1}.$$

The hypothesis $b > 1$ is the paper's standing assumption, in place of an isolated $b > 0$ in the
statement of Theorem 2.

Source: Jean-François Burnol, *Measures for the
Summation of Irwin Series*, INTEGERS 26 (2026), Article A11, Theorem 2. -/
public theorem irwinSum_hasSum_positive
    (b d : ℕ) (hb : 1 < b) (hd : d < b) (v : ℕ → ℕ → ℝ)
    (hv : ComplementaryMomentRecurrence b d v) (k l : ℕ) (hl : 1 ≤ l) :
    HasSum
      (fun m : ℕ =>
        if 1 ≤ m then
          ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
            if digitCount b d n ≤ k then
              v (k - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1)
            else 0
        else 0)
      (irwinSum b d k -
        (∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0) -
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
            if digitCount b d n ≤ k then (1 : ℝ) / ((n : ℝ) + 1) else 0) := by
  have hv_eq (j m : ℕ) : complementaryMoment b d j m hd = v j m :=
    complementaryMomentRecurrence_unique b d hb (complementaryMoment_recurrence b d hb hd) hv j m
  have hv0 (j : ℕ) : v j 0 = b :=
    (complementaryMomentRecurrence_properties b d hb hd v hv).1 j
  have hirwin : irwinSum b d k =
      (∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
        if digitCount b d n = k then (1 : ℝ) / n else 0) +
      ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0 :=
    (irwinSum_hasSum_prefix b d hb hd k l hl).tsum_eq
  let g (n m : ℕ) : ℝ :=
    if digitCount b d n ≤ k then v (k - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1) else 0
  have heach : ∀ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
      HasSum (g n) (if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0) := by
    intro n hn
    by_cases hnk : digitCount b d n ≤ k
    · have hnpos : 0 < n :=
        lt_of_lt_of_le (pow_pos (by omega) _) (Finset.mem_Ico.mp hn).1
      obtain ⟨S, hS, hMom, _, _⟩ :=
        leadingReciprocal_hasSum_complementaryMoments b d hb hd k n hnpos hnk
      have hSeq : leadingIrwinSum b d k n = S := hS.tsum_eq
      simp only [hnk, ↓reduceIte, hSeq]
      have hcongr : (fun m : ℕ =>
          complementaryMoment b d (k - digitCount b d n) m hd / ((n : ℝ) + 1) ^ (m + 1)) =
          g n := by
        funext m
        simp [g, hnk, hv_eq]
      rwa [hcongr] at hMom
    · simp only [g, hnk, ↓reduceIte]
      exact hasSum_zero
  have hfull := hasSum_sum heach
  have hsub := hfull.sub (hasSum_ite_eq 0 (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n 0))
  have hfun : (fun m : ℕ =>
      (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n m) -
        if m = 0 then ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n 0 else 0) =
      fun m : ℕ =>
        if 1 ≤ m then
          ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
            if digitCount b d n ≤ k then
              v (k - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1)
            else 0
        else 0 := by
    funext m
    cases m <;> simp [g]
  have hg0 : (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n 0) =
      (b : ℝ) * ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        if digitCount b d n ≤ k then (1 : ℝ) / ((n : ℝ) + 1) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnk : digitCount b d n ≤ k
    · simp only [g, hnk, ↓reduceIte, zero_add, pow_one, hv0]
      ring
    · simp [g, hnk]
  have hval : (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
        if digitCount b d n ≤ k then leadingIrwinSum b d k n else 0) -
        (∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l), g n 0) =
      irwinSum b d k -
        (∑ n ∈ Finset.Ico 1 (b ^ (l - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0) -
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (l - 1)) (b ^ l),
            if digitCount b d n ≤ k then (1 : ℝ) / ((n : ℝ) + 1) else 0 := by
    rw [hg0]
    linarith only [hirwin]
  rwa [hfun, hval] at hsub

private theorem digitCount_le_one_of_mem_Ico {b d n : ℕ} (hn : n ∈ Finset.Ico 1 b) :
    digitCount b d n ≤ 1 ∧ (d = 0 → digitCount b d n = 0) := by
  rw [Finset.mem_Ico] at hn
  have hdig : Nat.digits b n = [n] := Nat.digits_of_lt b n (by omega) hn.2
  refine ⟨?_, ?_⟩
  · unfold digitCount
    rw [hdig]
    by_cases hnd : n = d <;> simp [hnd]
  · rintro rfl
    unfold digitCount
    rw [hdig]
    have hne : n ≠ 0 := by omega
    simp [hne]

private theorem irwinSum_succ_lt (b d k : ℕ) (hb : 1 < b) (hd : d < b)
    (hcond : d = 0 ∨ 1 ≤ k) : irwinSum b d (k + 1) < irwinSum b d k := by
  let v (j m : ℕ) : ℝ := complementaryMoment b d j m hd
  have hv : ComplementaryMomentRecurrence b d v := complementaryMoment_recurrence b d hb hd
  obtain ⟨_, hvpos, _, hvdec, _⟩ := complementaryMomentRecurrence_properties b d hb hd v hv
  have hk_le : ∀ n ∈ Finset.Ico 1 b, digitCount b d n ≤ k := by
    intro n hn
    obtain ⟨h1, h0⟩ := digitCount_le_one_of_mem_Ico (d := d) hn
    rcases hcond with rfl | hk1
    · simp [h0 rfl]
    · omega
  have hkp_le : ∀ n ∈ Finset.Ico 1 b, digitCount b d n ≤ k + 1 :=
    fun n hn => (hk_le n hn).trans (Nat.le_succ k)
  let C : ℝ := (b : ℝ) * ∑ n ∈ Finset.Ico 1 b, (1 : ℝ) / ((n : ℝ) + 1)
  let f (m : ℕ) : ℝ :=
    if 1 ≤ m then
      ∑ n ∈ Finset.Ico 1 b, v (k - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1)
    else 0
  let g (m : ℕ) : ℝ :=
    if 1 ≤ m then
      ∑ n ∈ Finset.Ico 1 b, v (k + 1 - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1)
    else 0
  have hf_raw := irwinSum_hasSum_positive b d hb hd v hv k 1 le_rfl
  have hg_raw := irwinSum_hasSum_positive b d hb hd v hv (k + 1) 1 le_rfl
  have hf : HasSum f (irwinSum b d k - C) := by
    have hfun : (fun m : ℕ =>
        if 1 ≤ m then
          ∑ n ∈ Finset.Ico (b ^ (1 - 1)) (b ^ 1),
            if digitCount b d n ≤ k then
              v (k - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1)
            else 0
        else 0) = f := by
      funext m
      dsimp only [f]
      simp only [Nat.sub_self, pow_zero, pow_one]
      split_ifs with hm
      · refine Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (hk_le n hn)]
      · rfl
    have hC : ((∑ n ∈ Finset.Ico 1 (b ^ (1 - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0) +
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (1 - 1)) (b ^ 1),
            if digitCount b d n ≤ k then (1 : ℝ) / ((n : ℝ) + 1) else 0) = C := by
      dsimp only [C]
      simp only [Nat.sub_self, pow_zero, pow_one, Finset.Ico_self, Finset.sum_empty, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (hk_le n hn)]
    rw [hfun] at hf_raw
    rwa [show (irwinSum b d k -
        (∑ n ∈ Finset.Ico 1 (b ^ (1 - 1)),
          if digitCount b d n = k then (1 : ℝ) / n else 0) -
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (1 - 1)) (b ^ 1),
            if digitCount b d n ≤ k then (1 : ℝ) / ((n : ℝ) + 1) else 0) =
        irwinSum b d k - C by linarith [hC]] at hf_raw
  have hg : HasSum g (irwinSum b d (k + 1) - C) := by
    have hfun : (fun m : ℕ =>
        if 1 ≤ m then
          ∑ n ∈ Finset.Ico (b ^ (1 - 1)) (b ^ 1),
            if digitCount b d n ≤ k + 1 then
              v (k + 1 - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1)
            else 0
        else 0) = g := by
      funext m
      dsimp only [g]
      simp only [Nat.sub_self, pow_zero, pow_one]
      split_ifs with hm
      · refine Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (hkp_le n hn)]
      · rfl
    have hC : ((∑ n ∈ Finset.Ico 1 (b ^ (1 - 1)),
          if digitCount b d n = k + 1 then (1 : ℝ) / n else 0) +
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (1 - 1)) (b ^ 1),
            if digitCount b d n ≤ k + 1 then (1 : ℝ) / ((n : ℝ) + 1) else 0) = C := by
      dsimp only [C]
      simp only [Nat.sub_self, pow_zero, pow_one, Finset.Ico_self, Finset.sum_empty, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (hkp_le n hn)]
    rw [hfun] at hg_raw
    rwa [show (irwinSum b d (k + 1) -
        (∑ n ∈ Finset.Ico 1 (b ^ (1 - 1)),
          if digitCount b d n = k + 1 then (1 : ℝ) / n else 0) -
        (b : ℝ) *
          ∑ n ∈ Finset.Ico (b ^ (1 - 1)) (b ^ 1),
            if digitCount b d n ≤ k + 1 then (1 : ℝ) / ((n : ℝ) + 1) else 0) =
        irwinSum b d (k + 1) - C by linarith [hC]] at hg_raw
  have hg_nonneg : ∀ m, 0 ≤ g m := by
    intro m
    dsimp [g]
    split_ifs with hm
    · exact Finset.sum_nonneg fun n _ =>
        div_nonneg (hvpos _ m hm).1.le (by positivity)
    · exact le_rfl
  have hterm_lt : ∀ m, 1 ≤ m → ∀ n ∈ Finset.Ico 1 b,
      v (k + 1 - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1) <
        v (k - digitCount b d n) m / ((n : ℝ) + 1) ^ (m + 1) := by
    intro m hm n hn
    have hsub : k + 1 - digitCount b d n = (k - digitCount b d n) + 1 := by
      have := hk_le n hn
      omega
    rw [hsub]
    exact div_lt_div_of_pos_right (hvdec (k - digitCount b d n) m hm) (by positivity)
  have hle : ∀ m, g m ≤ f m := by
    intro m
    dsimp [f, g]
    split_ifs with hm
    · exact Finset.sum_le_sum fun n hn => (hterm_lt m hm n hn).le
    · exact le_rfl
  have hlt1 : g 1 < f 1 := by
    dsimp [f, g]
    exact Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hb⟩⟩ (hterm_lt 1 le_rfl)
  have htsum : (∑' m, g m) < ∑' m, f m :=
    Summable.tsum_lt_tsum_of_nonneg hg_nonneg hle hlt1 hf.summable
  rw [hg.tsum_eq, hf.tsum_eq] at htsum
  linarith

/-- **Monotonicity and limit of the Irwin sums.** Let $b > 1$ be a base and $d < b$ a digit, and
for $k \ge 0$ let $H^{(k)}$ be the Irwin sum, the sum of $1/n$ over the positive integers $n$ whose
base-$b$ expansion contains exactly $k$ occurrences of $d$. If $d \ne 0$, then $k \mapsto H^{(k)}$
is strictly decreasing on $k \ge 1$; if $d = 0$, it is strictly decreasing on all $k \ge 0$. In
both cases $H^{(k)} \to b \log b$ as $k \to \infty$.

Source: Jean-François Burnol, *Measures for the
Summation of Irwin Series*, INTEGERS 26 (2026), Article A11, Proposition 1. -/
public theorem irwinSum_strictAnti_and_tendsto
    (b d : ℕ) (hb : 1 < b) (hd : d < b) :
    (d ≠ 0 → StrictAntiOn (irwinSum b d) (Set.Ici 1)) ∧
    (d = 0 → StrictAnti (irwinSum b d)) ∧
    Tendsto (irwinSum b d) atTop (nhds ((b : ℝ) * Real.log b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _
    have hanti : StrictAnti (fun k : ℕ => irwinSum b d (k + 1)) :=
      strictAnti_nat_of_succ_lt fun k => irwinSum_succ_lt b d (k + 1) hb hd (Or.inr (by omega))
    intro a ha c hc hac
    have ha1 : 1 ≤ a := ha
    have hc1 : 1 ≤ c := hc
    simpa only [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hc1] using
      hanti (show a - 1 < c - 1 by omega)
  · intro hd0
    exact strictAnti_nat_of_succ_lt fun k => irwinSum_succ_lt b d k hb hd (Or.inl hd0)
  · have hirwin (k : ℕ) :
        irwinSum b d k = ∑ n ∈ Finset.Ico 1 b, leadingIrwinSum b d k n := by
      have h := (irwinSum_hasSum_prefix b d hb hd k 1 le_rfl).tsum_eq
      simp only [Nat.sub_self, pow_zero, pow_one, Finset.Ico_self, Finset.sum_empty,
        zero_add] at h
      unfold irwinSum
      rw [h]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hnk : digitCount b d n ≤ k
      · simp [hnk]
      · have hnpos : 0 < n := (Finset.mem_Ico.mp hn).1
        have hz : ∀ m, leadingReciprocalTerm b d k n m = 0 := fun m =>
          leadingReciprocalTerm_eq_zero_of_lt_digitCount hb hnpos (by omega)
        simp [hnk, leadingIrwinSum, hz]
    have hlim : Tendsto (fun k : ℕ => irwinSum b d k) atTop
        (nhds (∑ n ∈ Finset.Ico 1 b, (b : ℝ) * Real.log (1 + 1 / (n : ℝ)))) := by
      simp_rw [hirwin]
      exact tendsto_finsetSum (Finset.Ico 1 b) fun n hn =>
        (leadingIrwinSum_tendsto b d hb hd n (Finset.mem_Ico.mp hn).1).2
    have hlog : (∑ n ∈ Finset.Ico 1 b, (b : ℝ) * Real.log (1 + 1 / (n : ℝ))) =
        (b : ℝ) * Real.log b := by
      rw [← Finset.mul_sum]
      congr 1
      have hterm (n : ℕ) (hn : n ∈ Finset.Ico 1 b) :
          Real.log (1 + 1 / (n : ℝ)) = Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_ne_zero (by have := (Finset.mem_Ico.mp hn).1; omega)).ne'
        rw [show (1 : ℝ) + 1 / (n : ℝ) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) by push_cast; field_simp]
        exact Real.log_div (by positivity) hn0
      rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_eq_sub _ hb.le,
        Finset.sum_range_sub (fun n : ℕ => Real.log (n : ℝ)) b,
        Finset.sum_range_sub (fun n : ℕ => Real.log (n : ℝ)) 1]
      simp
    rwa [hlog] at hlim

end

end MetaMathlibExt
