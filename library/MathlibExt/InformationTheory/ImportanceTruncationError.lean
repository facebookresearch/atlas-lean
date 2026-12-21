/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Probability.MonteCarloRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite-sample truncation bound for ordinary importance sampling
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

private def isAverage {α : Type*} (n : ℕ) (g : α → ℝ) (z : Fin n → α) : ℝ :=
  (∑ i, g (z i)) / (n : ℝ)

private lemma finite_change_of_law {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hac : ν ≪ μ) (g : α → ℝ) :
    (∫ x, (ν.real {x} / μ.real {x}) * g x ∂μ) = ∫ x, g x ∂ν := by
  classical
  let _ := Fintype.ofFinite α
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  change (μ {x}).toReal * ((ν {x}).toReal / (μ {x}).toReal * g x) =
    (ν {x}).toReal * g x
  by_cases hz : μ {x} = 0
  · simp [hz, hac hz]
  · have hp : (μ {x}).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top _ _⟩
    field_simp [hp]

private lemma isAverage_moments {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (g : α → ℝ) :
    let P := Measure.pi fun _ : Fin n => μ
    (∫ z, isAverage n g z ∂P) = (∫ x, g x ∂μ) ∧
      variance (isAverage n g) P = variance g μ / (n : ℝ) := by
  classical
  let _ := Fintype.ofFinite α
  intro P
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Y := fun (i : Fin n) (z : Fin n → α) => g (z i)
  have hm : Measurable g := Measurable.of_discrete
  have hl : HasLaw g (μ.map g) μ := hasLaw_map hm.aemeasurable
  have hid (i : Fin n) : IdentDistrib (Y i) g P μ :=
    (hl.comp (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw).identDistrib hl
  have hind : iIndepFun Y P :=
    iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => g)
      (fun _ => hm.aemeasurable)
  constructor
  · simpa only [isAverage, Fintype.card_fin] using
      (MathlibExt.Probability.integral_sample_mean (X := Y)
        (fun _ => Integrable.of_finite) (fun i => (hid i).integral_eq))
  · change variance (fun z : Fin n → α => (∑ i, Y i z)/(n:ℝ)) P = _
    simpa only [Fintype.card_fin] using
      (MathlibExt.Probability.variance_sample_mean (X := Y)
        (fun _ => MemLp.of_discrete) hind (fun i => (hid i).variance_eq))

private lemma isAverage_abs_deviation {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (g : α → ℝ) :
    let P := Measure.pi fun _ : Fin n => μ
    (∫ z, |isAverage n g z - ∫ x, g x ∂μ| ∂P) ≤
      Real.sqrt (variance g μ / (n : ℝ)) := by
  classical
  let _ := Fintype.ofFinite α
  intro P
  let A := isAverage n g
  let m := ∫ x, g x ∂μ
  obtain ⟨hm, hv⟩ := isAverage_moments μ hn g
  have hc : (∫ z, (A z - m) ^ 2 ∂P) = variance g μ / (n : ℝ) := by
    change variance (isAverage n g) P = _ at hv
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hm] at hv
    exact hv
  have hLp : MemLp (fun z => |A z - m|) 2 P := MemLp.of_discrete
  have hvar := variance_nonneg (fun z => |A z - m|) P
  rw [variance_eq_sub hLp] at hvar
  change 0 ≤ (∫ z, |A z - m| ^ 2 ∂P) - (∫ z, |A z - m| ∂P) ^ 2 at hvar
  simp only [sq_abs, hc] at hvar
  apply (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _)
    (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg n))).2
  linarith only [hvar]

private lemma abs_split_error (a b c d : ℝ) :
    |(a + b) - (c + d)| ≤ |a - c| + |b| + |d| := by
  calc
    _ = |((a - c) + b) + (-d)| := by congr 1; ring
    _ ≤ |(a - c) + b| + |-d| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith only [abs_add_le (a-c) b]

/-- **Truncation bound for the mean absolute error of ordinary importance sampling.**

Let $\nu\ll\mu$ be probability laws on a finite alphabet, let $f$ be real-valued,
and let $\rho$ be the target-to-proposal mass ratio, taken as zero at null proposal
atoms. For $n>0$ independent proposal draws, the sample average of $\rho f$ has
mean absolute error for $\mathbb E_\nu f$ at most
$\sqrt{K\mathbb E_\nu[f^2]/n}+2\mathbb E_\nu[|f|\mathbf1_{\{\rho>K\}}]$
for every $K>0$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.28(a), p. 337, asks for a mean-error bound and
prints a tail probability under the proposal. The finite-law bound here uses a target-law
absolute tail moment and an arbitrary likelihood cutoff; it does not assert the printed
proposal-tail formula. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem importance_truncation_error {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hac : ν ≪ μ) (f : α → ℝ)
    {n : ℕ} (hn : 0 < n) (K : ℝ) (hK : 0 < K) :
    let ρ := fun x : α => ν.real {x} / μ.real {x}
    let P := Measure.pi fun _ : Fin n => μ
    (∫ z, |(∑ i, ρ (z i) * f (z i)) / (n : ℝ) - ∫ x, f x ∂ν| ∂P) ≤
      Real.sqrt (K * (∫ x, f x ^ 2 ∂ν) / (n : ℝ)) +
        2 * ∫ x, (if K < ρ x then |f x| else 0) ∂ν := by
  classical
  let _ := Fintype.ofFinite α
  intro ρ P
  let g := fun x => if ρ x ≤ K then ρ x * f x else 0
  let v := fun x => if K < ρ x then ρ x * f x else 0
  let τ := ∫ x, (if K < ρ x then |f x| else 0) ∂ν
  have hr (x : α) : 0 ≤ ρ x := div_nonneg measureReal_nonneg measureReal_nonneg
  have changeLaw (u : α → ℝ) :
      (∫ x, ρ x * u x ∂μ) = ∫ x, u x ∂ν :=
    finite_change_of_law μ ν hac u
  have splitAt (x : α) : ρ x * f x = g x + v x := by
    by_cases h : ρ x ≤ K
    · simp [g, v, h, not_lt.mpr h]
    · simp [g, v, h, lt_of_not_ge h]
  have target :
      (∫ x, f x ∂ν) = (∫ x, g x ∂μ) + ∫ x, v x ∂μ := by
    rw [← changeLaw f]
    simp_rw [splitAt]
    exact integral_add Integrable.of_finite Integrable.of_finite
  have tailMean : (∫ x, |v x| ∂μ) = τ := by
    calc
      _ = ∫ x, ρ x * (if K < ρ x then |f x| else 0) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          by_cases h : K < ρ x <;> simp [v, h, abs_mul, abs_of_nonneg (hr x)]
      _ = _ := changeLaw _
  have oneTail : |∫ x, v x ∂μ| ≤ τ :=
    (show |∫ x, v x ∂μ| ≤ ∫ x, |v x| ∂μ from abs_integral_le_integral_abs).trans_eq
      tailMean
  have second : (∫ x, g x ^ 2 ∂μ) ≤ K * ∫ x, f x ^ 2 ∂ν := by
    calc
      _ ≤ ∫ x, ρ x * (K * f x ^ 2) ∂μ := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro x
        by_cases h : ρ x ≤ K
        · change (if ρ x ≤ K then ρ x * f x else 0) ^ 2 ≤ _
          rw [ite_eq_left h]
          calc
            _ = (ρ x * f x ^ 2) * ρ x := by ring
            _ ≤ (ρ x * f x ^ 2) * K :=
              mul_le_mul_of_nonneg_left h (mul_nonneg (hr x) (sq_nonneg _))
            _ = _ := by ring
        · simpa [g, h] using mul_nonneg (hr x) (mul_nonneg hK.le (sq_nonneg (f x)))
      _ = ∫ x, K * f x ^ 2 ∂ν := changeLaw _
      _ = _ := by rw [integral_const_mul]
  have vg : variance g μ ≤ K * ∫ x, f x ^ 2 ∂ν := by
    have h := variance_eq_sub (MemLp.of_discrete : MemLp g 2 μ)
    change variance g μ = (∫ x, g x ^ 2 ∂μ) - (∫ x, g x ∂μ) ^ 2 at h
    linarith only [h, second, sq_nonneg (∫ x, g x ∂μ)]
  have core :
      (∫ z, |isAverage n g z - ∫ x, g x ∂μ| ∂P) ≤
        Real.sqrt (K * (∫ x, f x ^ 2 ∂ν) / (n : ℝ)) :=
    (isAverage_abs_deviation μ hn g).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right vg (Nat.cast_nonneg n)))
  have avSplit (z : Fin n → α) :
      isAverage n (fun x => ρ x * f x) z = isAverage n g z + isAverage n v z := by
    simp only [isAverage, splitAt, Finset.sum_add_distrib, add_div]
  have avTail (z : Fin n → α) :
      |isAverage n v z| ≤ isAverage n (fun x => |v x|) z := by
    simp only [isAverage, abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)
  have point (z : Fin n → α) :
      |isAverage n (fun x => ρ x * f x) z - ∫ x, f x ∂ν| ≤
        |isAverage n g z - ∫ x, g x ∂μ| + isAverage n (fun x => |v x|) z + τ := by
    rw [avSplit, target]
    exact (abs_split_error _ _ _ _).trans
      (add_le_add (add_le_add_right (avTail z) _) oneTail)
  have eTail : (∫ z, isAverage n (fun x => |v x|) z ∂P) = τ :=
    (isAverage_moments μ hn (fun x => |v x|)).1.trans tailMean
  calc
    _ ≤ ∫ z, (|isAverage n g z - ∫ x, g x ∂μ| +
        isAverage n (fun x => |v x|) z + τ) ∂P :=
      integral_mono Integrable.of_finite Integrable.of_finite point
    _ = (∫ z, |isAverage n g z - ∫ x, g x ∂μ| ∂P) + τ + τ := by
      rw [integral_add Integrable.of_finite (integrable_const τ),
        integral_add Integrable.of_finite Integrable.of_finite, eTail,
        integral_const, probReal_univ, one_smul]
    _ ≤ _ := by change _ ≤ _ + 2 * τ; linarith only [core]

end InformationTheory
