/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DeterministicCalibration
public import MathlibExt.InformationTheory.RandomFlatOutputError
public import MathlibExt.Probability.Statistics.Measurement.ProductMoments

/-!
# The calibration error measured with bins

A model gives a confidence $c_i$ to each of $n$ answers, and answer $i$ is right with
probability $q_i$, independently of the other answers. The answers are put in bins, and the
calibration error is measured as $\frac1n \sum_{k} |\sum_{i \in k} (c_i - y_i)|$, a sum over the
bins $k$, where $y_i = 1$ if answer $i$ is right and $y_i = 0$ otherwise. What does the measured
value say about the true value, in which $q_i$ replaces $y_i$?

**Setting.** A finite set of $n$ answers, a map that assigns a bin to each answer, real
confidences, and outcomes with the product law of independent Bernoulli variables of means
$q_i \in [0, 1]$. The confidences and the bins are fixed before the outcomes are drawn. A bin
is counted only if it contains an answer, and $B$ is the number of such bins.

* `binnedError`: the binned error $\frac1n \sum_k |\sum_{b(i) = k} z_i|$ of a real vector $z$.
* `binnedError_comp_le`: merging bins does not increase the binned error.
* `binnedError_eq_l1CalibrationError`: with the distinct forecast values as bins, the measured
  error is the $\ell_1$ calibration error of a sequence of forecasts.
* `integral_binnedError_bounds`: on average the measured error lies between the true error and
  the true error plus $\frac1n \sum_k \sqrt{\sum_{b(i) = k} q_i(1 - q_i)}$, and this excess is
  at most $\frac12\sqrt{B/n}$.
* `integral_binnedError_calibrated`: for a perfectly calibrated model the true error is $0$,
  and on average the measured error is positive as soon as some $q_i$ lies strictly between
  $0$ and $1$.
* `integral_binnedError_half`: with all confidences and probabilities equal to $1/2$, the mean
  measured error is $\binom{m-1}{\lfloor (m-1)/2 \rfloor}/2^m$ if $n \ge 1$ and each occupied bin
  has $m$ answers.

**Reading.** On average the measured value is at least the true one, and at most $\frac12\sqrt{B/n}$
larger. For $n \ge 1$, if every occupied bin has $m$ answers and all confidences and success
probabilities are $1/2$, the mean measured error is $1/2$, $1/4$ and $63/512$ for $m = 1, 2, 10$,
respectively. Splitting bins never lowers the measured value, for any outcome. The bound
$\frac12\sqrt{B/n}$ concerns the mean of the measured value and is not a test. Nothing is claimed
for confidences or bins that depend on the outcomes, for bins chosen from the data, for other norms,
for a corrected estimate, or for two choices of bins neither of which refines the other.

## References

* C. Guo, G. Pleiss, Y. Sun and K. Q. Weinberger, *On Calibration of Modern Neural Networks*, ICML
  2017 (not read; unverified)
* D. Berend and A. Kontorovich, *A sharp estimate of the binomial mean absolute deviation with
  applications*, Statistics and Probability Letters 83 (2013), 1254–1259, §1, eq. (1) (not read;
  unverified)
* M. Qiao and G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping* (not read;
  unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.BinnedCalibrationError

open Finset MeasureTheory

variable {I β β' : Type*} [Fintype I]

/-- **The binned error of a vector.** Let $I$ be a finite set of $n$ answers, $b$ a map from
$I$ to a set of bins and $z$ a real vector indexed by $I$. The binned error is
$$\frac1n \sum_{k \in b(I)} \Bigl| \sum_{i \in I,\ b(i) = k} z_i \Bigr|,$$
a sum over the bins that contain an answer; it is $0$ when $I$ is empty. For confidences $c_i$
and outcomes $y_i \in \{0, 1\}$, the measured calibration error is the binned error of
$(c_i - y_i)_i$; for probabilities $q_i$ of right answers, the true calibration error is the
binned error of $(c_i - q_i)_i$.

Source: introduced here, for any real vector and any map to bins; for confidences $c_i$, outcomes
$y_i$ and bins that are intervals of confidences, the measured calibration error is the expected
calibration error of C. Guo, G. Pleiss, Y. Sun and K. Q. Weinberger, *On Calibration of Modern
Neural Networks*, ICML 2017 (not read; unverified). -/
noncomputable def binnedError [DecidableEq β] (b : I → β) (z : I → ℝ) : ℝ :=
  (∑ k ∈ univ.image b, |∑ i with b i = k, z i|) / Fintype.card I

/-- **Merging bins does not increase the binned error.** Let $I$ be a finite set of $n$ answers, $b$
a map from $I$ to a set of bins, $g$ a map from this set to another set of bins, and $z$ a real
vector indexed by $I$. Each bin of $g \circ b$ is the union of the bins of $b$ that $g$ sends to it,
and $$\frac1n \sum_{k} \Bigl|\sum_{g(b(i)) = k} z_i\Bigr| \le \frac1n \sum_{k'} \Bigl|\sum_{b(i) =
k'} z_i\Bigr|,$$ the sums running over the bins that contain an answer. Finer bins therefore give a
measured calibration error at least as large for every outcome, and a true calibration error at
least as large.

Source: derived here. -/
theorem binnedError_comp_le [DecidableEq β] [DecidableEq β'] (b : I → β') (g : β' → β)
    (z : I → ℝ) : binnedError (g ∘ b) z ≤ binnedError b z := by
  unfold binnedError
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- each coarse bin is the union of the fine bins it contains
  have hsplit : ∀ k ∈ univ.image (g ∘ b), ∑ i with (g ∘ b) i = k, z i =
      ∑ k' ∈ univ.image b with g k' = k, ∑ i with b i = k', z i := by
    intro k _
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun i => (g ∘ b) i = k)
      (t := (univ.image b).filter fun k' => g k' = k) (g := b) (fun i hi => by
        rw [mem_filter] at hi ⊢
        exact ⟨mem_image_of_mem b (mem_univ i), hi.2⟩)]
    refine sum_congr rfl fun k' hk' => ?_
    rw [filter_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact (mem_filter.1 hk').2, h⟩
  calc ∑ k ∈ univ.image (g ∘ b), |∑ i with (g ∘ b) i = k, z i|
      = ∑ k ∈ univ.image (g ∘ b),
          |∑ k' ∈ univ.image b with g k' = k, ∑ i with b i = k', z i| :=
        sum_congr rfl fun k hk => by rw [hsplit k hk]
    _ ≤ ∑ k ∈ univ.image (g ∘ b), ∑ k' ∈ univ.image b with g k' = k,
          |∑ i with b i = k', z i| := sum_le_sum fun k _ => abs_sum_le_sum_abs _ _
    _ = ∑ k' ∈ univ.image b, |∑ i with b i = k', z i| := by
        refine sum_fiberwise_of_maps_to (fun k' hk' => ?_) _
        obtain ⟨i, -, rfl⟩ := mem_image.1 hk'
        exact mem_image_of_mem (g ∘ b) (mem_univ i)

/-- **With the distinct forecast values as bins, the binned error is the $\ell_1$ calibration
error.** Let $p_0, \dots, p_{T-1}$ be real forecasts and $y_0, \dots, y_{T-1} \in \{0, 1\}$
outcomes, and put two rounds in the same bin when their forecasts are equal. Then the binned
error of $(p_t - y_t)_t$ is
$$\frac1T \sum_{v} \Bigl|\sum_{t < T,\ p_t = v} (y_t - v)\Bigr|,$$
the sum running over the distinct forecast values $v$; both sides are $0$ when $T = 0$.

Source: the sum of absolute discrepancies grouped by distinct forecast values is the calibration
error of M. Qiao and G. Valiant, *Stronger Calibration Lower Bounds via Sidestepping* (not read;
unverified), before division by the number of forecasts. The identification with the binned error
after normalization is derived here. -/
theorem binnedError_eq_l1CalibrationError {T : ℕ} (p : Fin T → ℝ) (y : Fin T → Bool) :
    binnedError p (fun t => p t - if y t then 1 else 0) =
      MathlibExt.GameTheory.DeterministicCalibration.l1CalibrationError p y := by
  classical
  unfold binnedError MathlibExt.GameTheory.DeterministicCalibration.l1CalibrationError
  rw [Fintype.card_fin]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [← abs_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr (by ext t; simp) fun t ht => ?_
  rw [(mem_filter.1 ht).2]
  ring

-- The mass of an outcome under the product law, as a real number.
private noncomputable def wt [DecidableEq I] (q : I → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) (y : I → Bool) : ℝ :=
  (Measurement.localIndepPMF q hq0 hq1 y).toReal

section ProductLaw

variable [DecidableEq I]

variable {q : I → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)

-- A mean under the product law as a finite sum.
private theorem integral_eq_sum_toReal (F : (I → Bool) → ℝ) :
    ∫ y, F y ∂(Measurement.localIndepPMF q hq0 hq1).toMeasure =
      ∑ y : I → Bool, wt q hq0 hq1 y * F y := by
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  rfl

-- The masses sum to one.
private theorem sum_wt :
    ∑ y : I → Bool, wt q hq0 hq1 y = 1 := by
  have h := integral_eq_sum_toReal hq0 hq1 (fun _ => (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h.symm

-- The mean of a function of one outcome.
private theorem sum_mul_apply (j : I) (f : Bool → ℝ) :
    ∑ y : I → Bool, wt q hq0 hq1 y * f (y j) =
      q j * f true + (1 - q j) * f false := by
  have hm := (Measurement.localIndepPMF_coordinate_moments q hq0 hq1).1 j
  rw [integral_eq_sum_toReal] at hm
  have e : ∀ y : I → Bool, wt q hq0 hq1 y * f (y j) =
      f false * wt q hq0 hq1 y + (f true - f false) *
        (wt q hq0 hq1 y * if y j then 1 else 0) := by
    intro y
    cases y j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_wt, hm]
  ring

-- The mean of a product of functions of two different outcomes.
private theorem sum_mul_apply_mul_apply {j k : I} (hjk : j ≠ k) (f g : Bool → ℝ) :
    ∑ y : I → Bool, wt q hq0 hq1 y * (f (y j) * g (y k)) =
      (q j * f true + (1 - q j) * f false) * (q k * g true + (1 - q k) * g false) := by
  have h1 := (Measurement.localIndepPMF_coordinate_moments q hq0 hq1).1
  have h2 := (Measurement.localIndepPMF_coordinate_moments q hq0 hq1).2 j k hjk
  simp only [integral_eq_sum_toReal] at h1 h2
  have e : ∀ y : I → Bool, wt q hq0 hq1 y * (f (y j) * g (y k)) =
      f false * g false * wt q hq0 hq1 y +
        f false * (g true - g false) * (wt q hq0 hq1 y * if y k then 1 else 0) +
        (f true - f false) * g false * (wt q hq0 hq1 y * if y j then 1 else 0) +
        (f true - f false) * (g true - g false) *
          (wt q hq0 hq1 y * ((if y j then 1 else 0) * if y k then 1 else 0)) := by
    intro y
    cases y j <;> cases y k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_wt, h1, h2]
  ring

-- The mean of a sum over a bin of the signed errors.
private theorem sum_mul_sum_bin (c : I → ℝ) (s : Finset I) :
    ∑ y : I → Bool, wt q hq0 hq1 y * ∑ i ∈ s, (c i - if y i then 1 else 0) =
      ∑ i ∈ s, (c i - q i) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul_apply hq0 hq1 i (fun b => c i - if b then 1 else 0)]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

-- The mean square of a sum over a bin of the centred outcomes.
private theorem sum_mul_sq_bin (s : Finset I) :
    ∑ y : I → Bool, wt q hq0 hq1 y * (∑ i ∈ s, (q i - if y i then 1 else 0)) ^ 2 =
      ∑ i ∈ s, q i * (1 - q i) := by
  have e : ∀ y : I → Bool, wt q hq0 hq1 y * (∑ i ∈ s, (q i - if y i then 1 else 0)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, wt q hq0 hq1 y *
        ((q i - if y i then 1 else 0) * (q j - if y j then 1 else 0)) := by
    intro y
    rw [sq, sum_mul_sum, mul_sum]
    simp only [mul_sum]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single i]
  · have := sum_mul_apply hq0 hq1 i (fun b => (q i - if b then 1 else 0) ^ 2)
    simp only [↓reduceIte, Bool.false_eq_true] at this
    simp only [← sq]
    rw [this]
    ring
  · intro j _ hji
    have := sum_mul_apply_mul_apply hq0 hq1 (Ne.symm hji)
      (fun b => q i - if b then 1 else 0) (fun b => q j - if b then 1 else 0)
    simp only [↓reduceIte, Bool.false_eq_true] at this
    rw [this]
    ring
  · intro h
    exact absurd hi h

-- The mean of the absolute error of a bin, bounded below and above.
private theorem bin_bounds (c : I → ℝ) (s : Finset I) :
    |∑ i ∈ s, (c i - q i)| ≤
      ∑ y : I → Bool, wt q hq0 hq1 y * |∑ i ∈ s, (c i - if y i then 1 else 0)| ∧
    ∑ y : I → Bool, wt q hq0 hq1 y * |∑ i ∈ s, (c i - if y i then 1 else 0)| ≤
      |∑ i ∈ s, (c i - q i)| + √(∑ i ∈ s, q i * (1 - q i)) := by
  have hw : ∀ y, 0 ≤ wt q hq0 hq1 y := fun y => by unfold wt; exact ENNReal.toReal_nonneg
  refine ⟨?_, ?_⟩
  · rw [← sum_mul_sum_bin hq0 hq1 c s]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw y)]
  · set T : (I → Bool) → ℝ := fun y => ∑ i ∈ s, (q i - if y i then 1 else 0) with hT
    have hsplit : ∀ y : I → Bool, ∑ i ∈ s, (c i - if y i then 1 else 0) =
        ∑ i ∈ s, (c i - q i) + T y := by
      intro y
      rw [hT, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    -- Cauchy–Schwarz for the weights
    have hcs : ∑ y : I → Bool, wt q hq0 hq1 y * |T y| ≤ √(∑ i ∈ s, q i * (1 - q i)) := by
      rw [← sum_mul_sq_bin hq0 hq1 s]
      refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
      have := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (I → Bool))
        (r := fun y => wt q hq0 hq1 y * |T y|) (f := wt q hq0 hq1)
        (g := fun y => wt q hq0 hq1 y * T y ^ 2) (fun y _ => hw y)
        (fun y _ => mul_nonneg (hw y) (sq_nonneg _)) (fun y _ => by
          rw [mul_pow, sq_abs]; nlinarith [hw y])
      rwa [sum_wt hq0 hq1, one_mul] at this
    calc ∑ y : I → Bool, wt q hq0 hq1 y * |∑ i ∈ s, (c i - if y i then 1 else 0)|
        ≤ ∑ y : I → Bool, wt q hq0 hq1 y * (|∑ i ∈ s, (c i - q i)| + |T y|) :=
          sum_le_sum fun y _ => by
            rw [hsplit y]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw y)
      _ = |∑ i ∈ s, (c i - q i)| + ∑ y : I → Bool, wt q hq0 hq1 y * |T y| := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, sum_wt hq0 hq1, one_mul]
      _ ≤ _ := by linarith

-- The mean measured error as a sum over the bins of the mean absolute errors.
private theorem integral_binnedError_eq [DecidableEq β] (b : I → β) (c : I → ℝ) :
    ∫ y, binnedError b (fun i => c i - if y i then 1 else 0)
        ∂(Measurement.localIndepPMF q hq0 hq1).toMeasure =
      (∑ k ∈ univ.image b, ∑ y : I → Bool, wt q hq0 hq1 y *
        |∑ i with b i = k, (c i - if y i then 1 else 0)|) / Fintype.card I := by
  rw [integral_eq_sum_toReal]
  unfold binnedError
  simp only [mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]

-- The outcomes in a set of answers have the product law of their own probabilities.
private theorem sum_wt_restrict (s : Finset I) (F : (s → Bool) → ℝ) :
    ∑ y : I → Bool, wt q hq0 hq1 y * F (fun x => y x) =
      ∑ a : s → Bool, (∏ x : s, if a x then q x else 1 - q x) * F a := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => Bool)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have hr : ∀ a', (fun x : s => e.symm (a, a') x) = a := by
    intro a'
    funext x
    simp [e, x.2]
  have hw : ∀ a', wt q hq0 hq1 (e.symm (a, a')) = (∏ x : s, if a x then q x else 1 - q x) *
      ∏ x : {x // x ∉ s}, if a' x then q x else 1 - q x := by
    intro a'
    rw [wt, Measurement.localIndepPMF_toReal_apply,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s)]
    congr 1
    · refine prod_congr (by congr 1; exact Subsingleton.elim _ _) fun x _ => ?_
      simp [e, x.2]
    · refine prod_congr rfl fun x _ => ?_
      simp [e, x.2]
  simp only [hr, hw]
  have h1 : ∑ a' : {x // x ∉ s} → Bool, ∏ x : {x // x ∉ s}, (if a' x then q x else 1 - q x) =
      1 := by
    rw [← Fintype.prod_sum (fun (x : {x // x ∉ s}) (b : Bool) => if b then q x else 1 - q x)]
    exact prod_eq_one fun x _ => by simp
  calc ∑ a' : {x // x ∉ s} → Bool, (∏ x : s, (if a x then q x else 1 - q x)) *
        (∏ x : {x // x ∉ s}, if a' x then q x else 1 - q x) * F a
      = (∏ x : s, (if a x then q x else 1 - q x)) * F a *
          ∑ a' : {x // x ∉ s} → Bool, ∏ x : {x // x ∉ s}, (if a' x then q x else 1 - q x) := by
        rw [mul_sum]
        exact sum_congr rfl fun a' _ => by ring
    _ = _ := by rw [h1, mul_one]

end ProductLaw

omit [Fintype I] in
-- Counting the outcomes by their number of right answers.
private theorem sum_card_true {α : Type*} [Fintype α] [DecidableEq α] (f : ℕ → ℝ) :
    ∑ a : α → Bool, f #{x | a x = true} =
      ∑ j ∈ range (Fintype.card α + 1), ((Fintype.card α).choose j : ℝ) * f j := by
  let e : (α → Bool) ≃ Finset α :=
    { toFun := fun a => univ.filter fun x => a x = true
      invFun := fun T x => decide (x ∈ T)
      left_inv := fun a => funext fun x => by simp
      right_inv := fun T => by ext; simp }
  calc ∑ a : α → Bool, f #{x | a x = true} = ∑ T : Finset α, f #T := e.sum_comp (fun T => f #T)
    _ = _ := by
      rw [← powerset_univ, sum_powerset_apply_card, card_univ]
      simp only [nsmul_eq_mul]

open MathlibExt.InformationTheory.RandomFlatOutputError in
-- The mean absolute error of one bin of answers at confidence and probability one half.
private theorem half_bin [DecidableEq I] (hh0 : ∀ _ : I, (0 : ℝ) ≤ 1 / 2)
    (hh1 : ∀ _ : I, (1 / 2 : ℝ) ≤ 1) (s : Finset I) (hs : s.Nonempty) :
    ∑ y : I → Bool, wt (fun _ => (1 / 2 : ℝ)) hh0 hh1 y *
        |∑ i ∈ s, ((1 / 2 : ℝ) - if y i then 1 else 0)| =
      #s * ((#s - 1).choose ((#s - 1) / 2) / 2 ^ #s) := by
  have h1 : ∀ y : I → Bool, |∑ i ∈ s, ((1 / 2 : ℝ) - if y i then 1 else 0)| =
      (fun a : s → Bool => |(#{x | a x = true} : ℝ) - #s / 2|) (fun x => y x) := by
    intro y
    simp only
    rw [← sum_coe_sort s, sum_sub_distrib, sum_const, card_univ, Fintype.card_coe, sum_boole,
      ← abs_neg, nsmul_eq_mul]
    congr 1
    ring
  rw [sum_congr rfl fun y _ => by rw [h1 y],
    sum_wt_restrict hh0 hh1 s (fun a => |(#{x | a x = true} : ℝ) - #s / 2|)]
  have h2 : ∀ a : s → Bool, (∏ x : s, if a x then (1 / 2 : ℝ) else 1 - 1 / 2) = (1 / 2) ^ #s := by
    intro a
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    simp
  simp only [h2, ← mul_sum]
  rw [sum_card_true (fun j => |(j : ℝ) - #s / 2|), Fintype.card_coe]
  obtain ⟨n, hn⟩ : ∃ n, #s = n + 1 := ⟨#s - 1, by have := hs.card_pos; omega⟩
  rw [hn]
  have hd := Nat.div_add_mod (n + 1) 2
  have hr := Nat.mod_lt (n + 1) (show 0 < 2 by norm_num)
  have hl : (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 / 2) := by
    have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
    have : (2 * ((n + 1) / 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hu : ((n + 1 : ℕ) : ℝ) * (1 / 2) < (((n + 1) / 2 : ℕ) : ℝ) + 1 := by
    have : n + 1 < 2 * ((n + 1) / 2) + 2 := by omega
    have : ((n + 1 : ℕ) : ℝ) < (2 * ((n + 1) / 2) + 2 : ℕ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hdev := binomial_deviation (1 / 2) n ((n + 1) / 2) hl hu
  unfold binMean atom at hdev
  have hc : (n + 1) / 2 ≤ n := by omega
  have hsymm : n.choose ((n + 1) / 2) = n.choose (n / 2) := Nat.choose_symm_of_eq_add (by omega)
  have hatom : ∀ j ∈ range (n + 1 + 1), ((n + 1).choose j : ℝ) * (1 / 2) ^ j *
      (1 - 1 / 2) ^ (n + 1 - j) = (1 / 2) ^ (n + 1) * (n + 1).choose j := by
    intro j hj
    have hj' : j ≤ n + 1 := by have := mem_range.1 hj; omega
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hj']
    ring
  rw [sum_congr rfl fun j hj => by rw [hatom j hj]] at hdev
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc (((n.choose _ : ℕ) : ℝ)),
    ← pow_add, Nat.add_sub_cancel' hc, hsymm] at hdev
  simp only [mul_assoc, ← mul_sum] at hdev
  rw [Nat.add_sub_cancel]
  have e2 : ∀ j : ℕ, |(j : ℝ) - ((n + 1 : ℕ) : ℝ) / 2| = |(j : ℝ) - ((n + 1 : ℕ) : ℝ) * (1 / 2)| :=
    fun j => by ring_nf
  simp only [e2]
  rw [hdev, show ((1 : ℝ) / 2) ^ n = ((2 : ℝ) ^ n)⁻¹ by rw [one_div, inv_pow]]
  push_cast
  field_simp
  ring
/-- **For $n$ independent outcomes with fixed confidences and $B$ occupied bins fixed in advance,
the mean measured calibration error lies between the true error and the true error plus
$\frac12\sqrt{B/n}$.** Let $I$ be a finite set of $n$ answers with real confidences $c_i$, let $b$
assign a bin to each answer, and let $B$ be the number of bins that contain an answer. Let the
outcomes $y_i \in \{0, 1\}$ be independent, with $\Pr[y_i = 1] = q_i \in [0, 1]$. Write $M = \frac1n
\sum_k |\sum_{b(i) = k} (c_i - y_i)|$ for the measured error and $\tau = \frac1n \sum_k
|\sum_{b(i) = k} (c_i - q_i)|$ for the true error, the sums over $k$ running over the bins that
contain an answer. Then

1. $\tau \le \mathbb E[M]$;
2. $\mathbb E[M] \le \tau + \frac1n \sum_k \sqrt{\textstyle\sum_{b(i) = k} q_i (1 - q_i)}$;
3. $\frac1n \sum_k \sqrt{\textstyle\sum_{b(i) = k} q_i (1 - q_i)} \le \frac12 \sqrt{B/n}$.

When $n = 0$ every quantity is $0$.

Source: derived here. -/
theorem integral_binnedError_bounds [DecidableEq I] [DecidableEq β] (b : I → β) (c q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    binnedError b (fun i => c i - q i) ≤ ∫ y, binnedError b (fun i => c i - if y i then 1 else 0)
      ∂(Measurement.localIndepPMF q hq0 hq1).toMeasure ∧
    ∫ y, binnedError b (fun i => c i - if y i then 1 else 0)
        ∂(Measurement.localIndepPMF q hq0 hq1).toMeasure ≤ binnedError b (fun i => c i - q i) +
      (∑ k ∈ univ.image b, √(∑ i with b i = k, q i * (1 - q i))) / Fintype.card I ∧
    (∑ k ∈ univ.image b, √(∑ i with b i = k, q i * (1 - q i))) / Fintype.card I ≤
      √(#(univ.image b) / Fintype.card I) / 2 := by
  have hn : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_binnedError_eq hq0 hq1, binnedError]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun k _ => (bin_bounds hq0 hq1 c _).1) hn
  · rw [integral_binnedError_eq hq0 hq1, binnedError, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hn
    rw [← sum_add_distrib]
    exact sum_le_sum fun k _ => (bin_bounds hq0 hq1 c _).2
  · set n : ℝ := (Fintype.card I : ℝ) with hndef
    set B : ℝ := (#(univ.image b) : ℝ) with hB
    set v : β → ℝ := fun k => ∑ i with b i = k, q i * (1 - q i) with hv
    have hv0 : ∀ k, 0 ≤ v k := fun k =>
      sum_nonneg fun i _ => mul_nonneg (hq0 i) (sub_nonneg.2 (hq1 i))
    have hsum : ∑ k ∈ univ.image b, v k = ∑ i, q i * (1 - q i) :=
      sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem b (mem_univ i)) _
    have hquarter : ∑ i, q i * (1 - q i) ≤ n / 4 := by
      rw [hndef, ← card_univ, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (q i - 1 / 2)]
    have hcs : (∑ k ∈ univ.image b, √(v k)) ^ 2 ≤ B * (n / 4) := by
      have := sum_mul_sq_le_sq_mul_sq (univ.image b) (fun _ => (1 : ℝ)) (fun k => √(v k))
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
      simp only [Real.sq_sqrt (hv0 _)] at this
      rw [hsum] at this
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_left hquarter (Nat.cast_nonneg _)
    have hS0 : 0 ≤ ∑ k ∈ univ.image b, √(v k) := sum_nonneg fun k _ => Real.sqrt_nonneg _
    rcases eq_or_lt_of_le hn with h0 | hpos
    · rw [← h0, div_zero, div_zero, Real.sqrt_zero, zero_div]
    · rw [div_le_div_iff₀ hpos two_pos]
      have h2 : (∑ k ∈ univ.image b, √(v k)) * 2 = √((∑ k ∈ univ.image b, √(v k) * 2) ^ 2) := by
        rw [Real.sqrt_sq (by positivity), sum_mul]
      rw [h2, ← sum_mul]
      have e : √(B / n) * n = √(B * n) := by
        have hsq : n = √(n ^ 2) := (Real.sqrt_sq hpos.le).symm
        calc √(B / n) * n = √(B / n) * √(n ^ 2) := by rw [← hsq]
          _ = √(B / n * n ^ 2) := (Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hn) _).symm
          _ = √(B * n) := by congr 1; field_simp
      rw [e]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [hcs]

/-- **For independent outcomes with confidences equal to their success probabilities, the mean
measured calibration error is positive if some success probability lies strictly between $0$ and
$1$.** Let $I$ be a finite set of $n$ answers, let $b$ assign a bin to each answer, and let the
outcomes $y_i \in \{0, 1\}$ be independent with $\Pr[y_i = 1] = q_i \in [0, 1]$; the confidences are
$c_i = q_i$. For a bin $k$ that contains an answer, let $m_k \ge 1$ be its number of answers. Then

1. the true calibration error $\frac1n \sum_k |\sum_{b(i) = k} (q_i - q_i)|$ is $0$, for
   every choice of bins;
2. the measured error $M = \frac1n \sum_k |\sum_{b(i) = k} (q_i - y_i)|$ satisfies
   $\mathbb E[M] \ge \frac1n \sum_k \frac{1}{m_k} \sum_{b(i) = k} q_i (1 - q_i)$;
3. if $0 < q_i < 1$ for some answer $i$, then $\mathbb E[M] > 0$.

The sums over $k$ run over the bins that contain an answer.

Source: derived here. -/
theorem integral_binnedError_calibrated [DecidableEq I] [DecidableEq β] (b : I → β) (q : I → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    binnedError b (fun i => q i - q i) = 0 ∧
    (∑ k ∈ univ.image b, (∑ i with b i = k, q i * (1 - q i)) / #{i | b i = k}) /
        Fintype.card I ≤ ∫ y, binnedError b (fun i => q i - if y i then 1 else 0)
          ∂(Measurement.localIndepPMF q hq0 hq1).toMeasure ∧
    ((∃ i, 0 < q i ∧ q i < 1) → 0 < ∫ y, binnedError b (fun i => q i - if y i then 1 else 0)
      ∂(Measurement.localIndepPMF q hq0 hq1).toMeasure) := by
  have hw : ∀ y, 0 ≤ wt q hq0 hq1 y := fun y => by unfold wt; exact ENNReal.toReal_nonneg
  set v : β → ℝ := fun k => ∑ i with b i = k, q i * (1 - q i) with hv
  have hv0 : ∀ k, 0 ≤ v k := fun k =>
    sum_nonneg fun i _ => mul_nonneg (hq0 i) (sub_nonneg.2 (hq1 i))
  -- in each bin the mean absolute error is at least the variance over the size
  have hbin : ∀ k ∈ univ.image b, v k / #{i | b i = k} ≤ ∑ y : I → Bool, wt q hq0 hq1 y *
      |∑ i with b i = k, (q i - if y i then 1 else 0)| := by
    intro k hk
    obtain ⟨i₀, -, rfl⟩ := mem_image.1 hk
    have hm : (0 : ℝ) < #{i | b i = b i₀} := by
      exact_mod_cast card_pos.2 ⟨i₀, by simp⟩
    rw [div_le_iff₀ hm, hv]
    simp only
    rw [← sum_mul_sq_bin hq0 hq1, sum_mul]
    refine sum_le_sum fun y _ => ?_
    have hT : |∑ i with b i = b i₀, (q i - if y i then 1 else 0)| ≤ #{i | b i = b i₀} := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_one, ← sum_const]
      exact sum_le_sum fun i _ => by
        rw [abs_le]
        constructor <;> split_ifs <;> linarith [hq0 i, hq1 i]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw y)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have hlow : (∑ k ∈ univ.image b, v k / #{i | b i = k}) / Fintype.card I ≤
      ∫ y, binnedError b (fun i => q i - if y i then 1 else 0)
        ∂(Measurement.localIndepPMF q hq0 hq1).toMeasure := by
    rw [integral_binnedError_eq hq0 hq1]
    exact div_le_div_of_nonneg_right (sum_le_sum hbin) (Nat.cast_nonneg _)
  refine ⟨by simp [binnedError], hlow, fun ⟨i, hi0, hi1⟩ => lt_of_lt_of_le ?_ hlow⟩
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  refine div_pos ?_ hn
  have hm : (0 : ℝ) < #{j | b j = b i} := by exact_mod_cast card_pos.2 ⟨i, by simp⟩
  have hvi : 0 < v (b i) := by
    refine lt_of_lt_of_le (mul_pos hi0 (sub_pos.2 hi1)) ?_
    exact single_le_sum (f := fun j => q j * (1 - q j))
      (fun j _ => mul_nonneg (hq0 j) (sub_nonneg.2 (hq1 j))) (by simp)
  refine lt_of_lt_of_le (div_pos hvi hm) ?_
  exact single_le_sum (f := fun k => v k / #{j | b j = k})
    (fun k _ => div_nonneg (hv0 k) (Nat.cast_nonneg _)) (mem_image_of_mem b (mem_univ i))

/-- **Mean measured calibration error for independent fair Bernoulli outcomes with all confidences
equal to $1/2$.** Let $I$ be a finite set of $n$ answers, let $b$ assign a bin to each answer, and
let the outcomes $y_i \in \{0, 1\}$ be independent with $\Pr[y_i = 1] = 1/2$; all confidences are
$1/2$, so the model is perfectly calibrated. For a bin $k$ that contains an answer, let $m_k \ge 1$
be its number of answers, so that $m_k - 1$ is a natural number. The measured error $M = \frac1n
\sum_k |\sum_{b(i) = k} (1/2 - y_i)|$ satisfies

1. $\mathbb E[M] = \frac1n \sum_k m_k \binom{m_k - 1}{\lfloor (m_k - 1)/2 \rfloor} 2^{-m_k}$,
   the sum running over the bins that contain an answer;
2. if $n \ge 1$ and every bin that contains an answer contains exactly $m$ answers, then
   $\mathbb E[M] = \binom{m-1}{\lfloor (m-1)/2 \rfloor}/2^m$.

Source: derived here, except the mean absolute deviation of a binomial count from its mean,
which is De Moivre's formula for the binomial mean absolute deviation, as given in D. Berend
and A. Kontorovich, *A sharp estimate of the binomial mean absolute deviation with
applications*, Statistics and Probability Letters 83 (2013), 1254–1259, §1, eq. (1) (not read;
unverified). -/
theorem integral_binnedError_half [DecidableEq I] [DecidableEq β] (b : I → β) :
    ∫ y, binnedError b (fun i => 1 / 2 - if y i then 1 else 0)
        ∂(Measurement.localIndepPMF (fun _ => 1 / 2) (fun _ => by norm_num)
          (fun _ => by norm_num)).toMeasure =
      (∑ k ∈ univ.image b, (#{i | b i = k} : ℝ) *
        ((#{i | b i = k} - 1).choose ((#{i | b i = k} - 1) / 2) / 2 ^ #{i | b i = k})) /
          Fintype.card I ∧
    ∀ m : ℕ, Nonempty I → (∀ i, #{j | b j = b i} = m) →
      ∫ y, binnedError b (fun i => 1 / 2 - if y i then 1 else 0)
          ∂(Measurement.localIndepPMF (fun _ => 1 / 2) (fun _ => by norm_num)
            (fun _ => by norm_num)).toMeasure = ((m - 1).choose ((m - 1) / 2) : ℝ) / 2 ^ m := by
  have hval : ∫ y, binnedError b (fun i => 1 / 2 - if y i then 1 else 0)
      ∂(Measurement.localIndepPMF (fun _ => 1 / 2) (fun _ => by norm_num)
        (fun _ => by norm_num)).toMeasure =
      (∑ k ∈ univ.image b, (#{i | b i = k} : ℝ) *
        ((#{i | b i = k} - 1).choose ((#{i | b i = k} - 1) / 2) / 2 ^ #{i | b i = k})) /
          Fintype.card I := by
    rw [integral_binnedError_eq]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨i₀, -, rfl⟩ := mem_image.1 hk
    exact half_bin _ _ _ ⟨i₀, by simp⟩
  refine ⟨hval, fun m hI hm => ?_⟩
  rw [hval]
  have hk : ∀ k ∈ univ.image b, #{i | b i = k} = m := by
    intro k hk
    obtain ⟨i₀, -, rfl⟩ := mem_image.1 hk
    exact hm i₀
  rw [sum_congr rfl fun k hk' => by rw [hk k hk'], sum_const, nsmul_eq_mul]
  have hn : (Fintype.card I : ℝ) = #(univ.image b) * m := by
    rw [← card_univ, card_eq_sum_card_image b univ, sum_congr rfl fun k hk' => hk k hk',
      sum_const, smul_eq_mul]
    push_cast
    ring
  have hpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hm0 : (m : ℝ) ≠ 0 := by
    rintro h
    rw [hn, h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  rw [hn]
  field_simp

end MathlibExt.Probability.Statistics.BinnedCalibrationError
