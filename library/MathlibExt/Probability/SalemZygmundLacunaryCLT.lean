/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.ExpIMulTaylor

/-!
# The Salem–Zygmund central limit theorem for lacunary sine sums

Write `Fₖ(m)` for the integral of `exp(i v Sₖ(x))` against the character of frequency `m`.
Integration by parts expresses `m Fₖ(m)` in terms of `v rⱼ Fₖ(m ± rⱼ)` for `j < k`.
At `m = ±rₖ` the Hadamard gaps keep every shifted frequency away from zero relative to
the sum of the earlier frequencies. Applying the estimate twice gives `Fₖ(±rₖ) = O(v²)`,
while a single application gives `Fₖ(±2rₖ) = O(|v|)`. The quadratic Taylor polynomial
of the next sine factor thus gives `Fₖ₊₁(0) = (1 - v²/4) Fₖ(0) + O(|v|³)`, uniformly
in `k`. For `v = t / √n` the accumulated error tends to zero.
-/

@[expose] public section

namespace MathlibExt.Probability.ScottishBook161Wanted

/-- **Central limit theorem for lacunary sine sums.** A sequence of integers $(r_k)_{k \ge 0}$
satisfies the central limit theorem for lacunary sine sums if for all real numbers $a < b$, the
Lebesgue measure of the set of $x \in [0, 1]$ with
$a < \frac{1}{\sqrt{n}} \sum_{k=0}^{n-1} \sin(2 \pi r_k x) < b$ tends to
$\frac{1}{\sqrt{\pi}} \int_a^b e^{-y^2} \, dy$ as $n \to \infty$. -/
def LacunaryCLT (r : ℕ → ℤ) : Prop :=
  ∀ a b : ℝ, a < b →
    Filter.Tendsto
      (fun n : ℕ =>
        (MeasureTheory.volume {x : ℝ | x ∈ Set.Icc 0 1 ∧
          a < (∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * (r k : ℝ) * x)) /
              Real.sqrt (n : ℝ) ∧
          (∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * (r k : ℝ) * x)) /
              Real.sqrt (n : ℝ) < b}).toReal)
      Filter.atTop
      (nhds ((1 / Real.sqrt Real.pi) * MeasureTheory.integral
        (MeasureTheory.volume.restrict (Set.Ioc a b)) (fun y => Real.exp (- y ^ 2))))

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal

private noncomputable def angle (m : ℤ) (x : ℝ) := 2 * Real.pi * (m : ℝ) * x

private noncomputable def sineSum (r : ℕ → ℤ) (k : ℕ) (x : ℝ) :=
  ∑ j ∈ range k, Real.sin (angle (r j) x)

private noncomputable def wave (r : ℕ → ℤ) (v : ℝ) (k : ℕ) (m : ℤ) : C(ℝ, ℂ) :=
  ⟨fun x => Complex.exp (↑(v * sineSum r k x + angle m x) * Complex.I), by
    unfold sineSum angle
    fun_prop⟩

private noncomputable def avg : C(ℝ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x in (0 : ℝ)..1, f x
  map_add' f g := intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
    (g.continuous.intervalIntegrable _ _)
  map_smul' c f := by
    change (∫ x in (0 : ℝ)..1, c * f x) = c * _
    rw [intervalIntegral.integral_const_mul]

private lemma norm_avg_le (f : C(ℝ, ℂ)) (d : ℝ) (h : ∀ x, ‖f x‖ ≤ d) : ‖avg f‖ ≤ d := by
  simpa [avg] using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun x => f x) (fun x _ => h x))

private lemma norm_wave (r : ℕ → ℤ) (v : ℝ) (k : ℕ) (m : ℤ) (x : ℝ) :
    ‖wave r v k m x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma wave_shift (r : ℕ → ℤ) (v : ℝ) (k : ℕ) (m l : ℤ) (x : ℝ) :
    wave r v k (m + l) x = wave r v k m x * Complex.exp (↑(angle l x) * Complex.I) := by
  unfold wave
  simp only [ContinuousMap.coe_mk, ← Complex.exp_add]
  congr 1
  unfold angle
  push_cast
  ring

private lemma wave_shift_pair (r : ℕ → ℤ) (v : ℝ) (k : ℕ) (m l : ℤ) (x : ℝ) :
    wave r v k (m + l) x + wave r v k (m - l) x =
        2 * wave r v k m x * (Real.cos (angle l x) : ℂ) ∧
      wave r v k (m + l) x - wave r v k (m - l) x =
        2 * wave r v k m x * (Real.sin (angle l x) : ℂ) * Complex.I := by
  rw [sub_eq_add_neg m l, wave_shift, wave_shift,
    show angle (-l) x = -angle l x by unfold angle; push_cast; ring]
  simp only [Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  constructor <;> ring

private lemma deriv_sineSum (r : ℕ → ℤ) (k : ℕ) (x : ℝ) :
    HasDerivAt (sineSum r k)
      (∑ j ∈ range k, Real.cos (angle (r j) x) * (2 * Real.pi * (r j : ℝ))) x := by
  apply HasDerivAt.fun_sum
  intro j _
  simpa [angle] using (((hasDerivAt_id' x).const_mul (2 * Real.pi * (r j : ℝ))).sin)

private lemma wave_endpoints (r : ℕ → ℤ) (v : ℝ) (k : ℕ) (m : ℤ) :
    wave r v k m 1 = wave r v k m 0 := by
  have hs (l : ℤ) : Real.sin (angle l 1) = 0 := by
    rw [show angle l 1 = ((2 * l : ℤ) : ℝ) * Real.pi by unfold angle; push_cast; ring]
    exact Real.sin_int_mul_pi _
  simp only [wave, ContinuousMap.coe_mk, sineSum, hs, sum_const_zero, mul_zero, zero_add]
  unfold angle
  simp only [mul_zero, Real.sin_zero, sum_const_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, zero_add]
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast
  ring

private lemma fourier_recurrence (r : ℕ → ℤ) (v : ℝ) (k : ℕ) (m : ℤ) :
    (m : ℂ) * avg (wave r v k m) = -((v : ℂ) / 2) *
      ∑ j ∈ range k, (r j : ℂ) * (avg (wave r v k (m + r j)) + avg (wave r v k (m - r j))) := by
  let e := wave r v k
  let g : C(ℝ, ℂ) := (2 * (Real.pi : ℂ) * Complex.I) • ((m : ℂ) • e m +
    ((v : ℂ) / 2) • ∑ j ∈ range k, (r j : ℂ) • (e (m + r j) + e (m - r j)))
  have hd (x : ℝ) : HasDerivAt (fun y => e m y) (g x) x := by
    have h := ((deriv_sineSum r k x).const_mul v).add
      ((hasDerivAt_id' x).const_mul (2 * Real.pi * (m : ℝ)))
    apply ((h.ofReal_comp.mul_const Complex.I).cexp).congr_deriv
    simp only [g, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sum_apply,
      smul_eq_mul, mul_one]
    change wave r v k m x * _ = _
    simp only [e, (wave_shift_pair r v k m _ x).1]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
    ring_nf
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  have hg : avg g = 0 := by
    change (∫ x in (0 : ℝ)..1, g x) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (g.continuous.intervalIntegrable _ _), wave_endpoints, sub_self]
  simp only [g, e, map_smul, map_add, map_sum, smul_eq_mul] at hg
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  linear_combination (mul_eq_zero.mp hg).resolve_left hn

private lemma gap_control {r : ℕ → ℤ} (hr : ∀ k, 0 < r k) {q : ℝ} (hq : 1 < q)
    (hg : ∀ k, q ≤ (r (k + 1) : ℝ) / (r k : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k,
      (∑ i ∈ range k, (r i : ℝ)) ≤ B * (r k : ℝ) ∧
      ∀ j < k, 0 < (r k : ℝ) - (r j : ℝ) ∧
        (∑ i ∈ range k, (r i : ℝ)) ≤ B * ((r k : ℝ) - (r j : ℝ)) := by
  have hp k : 0 < (r k : ℝ) := by exact_mod_cast hr k
  have hstep k := (le_div_iff₀ (hp k)).mp (hg k)
  have mono : StrictMono fun k => (r k : ℝ) := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (by nlinarith [mul_pos (sub_pos.mpr hq) (hp k)]) (hstep k)
  let A := (q - 1)⁻¹
  have hA : 0 < A := inv_pos.mpr (sub_pos.mpr hq)
  have hAq : A * (q - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hq.ne')
  have hsum k : (∑ i ∈ range k, (r i : ℝ)) ≤ A * (r k : ℝ) := by
    induction k with
    | zero => simp [le_of_lt (mul_pos hA (hp 0))]
    | succ k ih =>
      rw [sum_range_succ]
      nlinarith [mul_le_mul_of_nonneg_left (hstep k) hA.le,
        congrArg (· * (r k : ℝ)) hAq]
  refine ⟨A * (1 + A), by positivity, fun k => ⟨?_, fun j hj => ?_⟩⟩
  · exact (hsum k).trans (by nlinarith [mul_nonneg (sq_nonneg A) (hp k).le])
  have hgap := (hstep j).trans (mono.monotone (Nat.succ_le_of_lt hj))
  have hj' : (r j : ℝ) ≤ A * ((r k : ℝ) - (r j : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hgap hA.le, congrArg (· * (r j : ℝ)) hAq]
  refine ⟨sub_pos.mpr (mono hj), (hsum k).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  linarith

private lemma norm_int (m : ℤ) : ‖(m : ℂ)‖ = |(m : ℝ)| := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private lemma freq_bound {r : ℕ → ℤ} (hr : ∀ i, 0 < r i) (v : ℝ) (k : ℕ) (m : ℤ)
    {B H : ℝ} (hm : 0 < |(m : ℝ)|) (hs : (∑ i ∈ range k, (r i : ℝ)) ≤ B * |(m : ℝ)|)
    (hH : 0 ≤ H) (hh : ∀ j < k,
      ‖avg (wave r v k (m + r j))‖ ≤ H ∧ ‖avg (wave r v k (m - r j))‖ ≤ H) :
    ‖avg (wave r v k m)‖ ≤ |v| * B * H := by
  let F (l : ℤ) := avg (wave r v k l)
  have h := congrArg norm (fourier_recurrence r v k m)
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
    norm_int] at h
  apply le_of_mul_le_mul_left (a := |(m : ℝ)|) _ hm
  calc |(m : ℝ)| * ‖F m‖ = |v| / 2 * ‖∑ j ∈ range k, (r j : ℂ) *
        (F (m + r j) + F (m - r j))‖ := h
    _ ≤ |v| / 2 * ∑ j ∈ range k, (r j : ℝ) * (H + H) := by
      gcongr
      apply (norm_sum_le _ _).trans (sum_le_sum _)
      intro j hj
      obtain ⟨h₁, h₂⟩ := hh j (mem_range.mp hj)
      have hp : 0 < (r j : ℝ) := by exact_mod_cast hr j
      rw [norm_mul, norm_int, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hp.le
    _ = (|v| * H) * (∑ j ∈ range k, (r j : ℝ)) := by rw [← sum_mul]; ring
    _ ≤ (|v| * H) * (B * |(m : ℝ)|) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

private lemma high_freq {r : ℕ → ℤ} (hr : ∀ i, 0 < r i) (v : ℝ) (k : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hs : (∑ i ∈ range k, (r i : ℝ)) ≤ B * (r k : ℝ))
    (hd : ∀ j < k, 0 < (r k : ℝ) - (r j : ℝ) ∧
      (∑ i ∈ range k, (r i : ℝ)) ≤ B * ((r k : ℝ) - (r j : ℝ)))
    (m : ℤ) (hm : (r k : ℝ) ≤ |(m : ℝ)|) :
    ‖avg (wave r v k m)‖ ≤ |v| * B ∧ ‖avg (wave r v k m)‖ ≤ (|v| * B) ^ 2 := by
  have one (l : ℤ) (hl : 0 < |(l : ℝ)|) (h : (∑ i ∈ range k, (r i : ℝ)) ≤ B * |(l : ℝ)|) :
      ‖avg (wave r v k l)‖ ≤ |v| * B := by
    simpa using freq_bound hr v k l hl h zero_le_one (fun j _ =>
      ⟨norm_avg_le _ 1 (fun x => (norm_wave _ _ _ _ x).le),
       norm_avg_le _ 1 (fun x => (norm_wave _ _ _ _ x).le)⟩)
  have hp : 0 < (r k : ℝ) := by exact_mod_cast hr k
  have h := hs.trans (mul_le_mul_of_nonneg_left hm hB)
  refine ⟨one m (hp.trans_le hm) h, ?_⟩
  rw [sq]
  apply freq_bound hr v k m (hp.trans_le hm) h (by positivity)
  intro j hj
  have hjp : 0 < (r j : ℝ) := by exact_mod_cast hr j
  obtain ⟨hpos, hsum⟩ := hd j hj
  have use (l : ℤ) (h : (r k : ℝ) - (r j : ℝ) ≤ |(l : ℝ)|) :=
    one l (hpos.trans_le h) (hsum.trans (mul_le_mul_of_nonneg_left h hB))
  constructor <;> apply use <;> push_cast <;> rcases le_total 0 (m : ℝ) with h | h
  all_goals first | rw [abs_of_nonneg h] at hm | rw [abs_of_nonpos h] at hm
  all_goals first | exact le_trans (by linarith) (le_abs_self _) |
    exact le_trans (by linarith) (neg_le_abs _)

-- The quadratic Taylor polynomial uses only the frequencies 0, ±rₖ and ±2rₖ.
private noncomputable def approxWave (r : ℕ → ℤ) (v : ℝ) (k : ℕ) : C(ℝ, ℂ) :=
  let e := wave r v k
  ((1 - v ^ 2 / 4 : ℝ) : ℂ) • e 0 + ((v : ℂ) / 2) • (e (r k) - e (-r k)) +
    ((v : ℂ) ^ 2 / 8) • (e (r k + r k) + e (-(r k + r k)))

private lemma avg_taylor (r : ℕ → ℤ) {v : ℝ} (hv : |v| ≤ 1) (k : ℕ) :
    ‖avg (wave r v (k + 1) 0 - approxWave r v k)‖ ≤ |v| ^ 3 := by
  apply norm_avg_le
  intro x
  let a := angle (r k) x
  let s := Real.sin a
  let z : ℂ := ↑(v * s) * Complex.I
  let e := wave r v k
  have hs : |s| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hvs : |v * s| ≤ |v| := by simpa [abs_mul] using mul_le_mul_of_nonneg_left hs (abs_nonneg v)
  have he : wave r v (k + 1) 0 x = e 0 x * Complex.exp z := by
    unfold e wave z s a
    simp only [ContinuousMap.coe_mk, sineSum, sum_range_succ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hl := (wave_shift_pair r v k 0 (r k) x).2
  have hq := (wave_shift_pair r v k 0 (r k + r k) x).1
  simp only [zero_add, zero_sub] at hl hq
  have hc : (Real.cos (angle (r k + r k) x) : ℂ) = 1 - 2 * (s : ℂ) ^ 2 := by
    have hd : angle (r k + r k) x = 2 * a := by unfold a angle; push_cast; ring
    rw [hd]
    exact_mod_cast (show Real.cos (2 * a) = 1 - 2 * s ^ 2 by
      rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq a])
  have hp : approxWave r v k x = e 0 x * (1 + z + z ^ 2 / 2) := by
    simp only [approxWave, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hl, hq, hc, z, Complex.ofReal_mul]
    change _ = wave r v k 0 x * _
    unfold s a
    push_cast
    simp only [mul_pow, Complex.I_sq]
    ring
  rw [ContinuousMap.sub_apply, he, hp, ← mul_sub, norm_mul, norm_wave, one_mul]
  calc ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ = ‖Complex.exp z - 1 - z - z ^ 2 / 2‖ := by
        congr 1; ring
    _ ≤ |v * s| ^ 3 := Complex.norm_exp_ofReal_mul_I_sub_taylor_two_le_pow_three (hvs.trans hv)
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hvs _

private lemma step_error (r : ℕ → ℤ) {v B : ℝ} (hv : |v| ≤ 1) (k : ℕ) (hp : 0 < r k)
    (h : ∀ m : ℤ, (r k : ℝ) ≤ |(m : ℝ)| →
      ‖avg (wave r v k m)‖ ≤ |v| * B ∧ ‖avg (wave r v k m)‖ ≤ (|v| * B) ^ 2) :
    ‖avg (wave r v (k + 1) 0) - ((1 - v ^ 2 / 4 : ℝ) : ℂ) * avg (wave r v k 0)‖ ≤
      (1 + B ^ 2 + B / 4) * |v| ^ 3 := by
  let F m := avg (wave r v k m)
  let L := ((v : ℂ) / 2) * (F (r k) - F (-r k))
  let Q := ((v : ℂ) ^ 2 / 8) * (F (r k + r k) + F (-(r k + r k)))
  have hr : 0 < (r k : ℝ) := by exact_mod_cast hp
  have hL : ‖L‖ ≤ |v| / 2 * ((|v| * B) ^ 2 + (|v| * B) ^ 2) := by
    dsimp only [L]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (h _ (le_abs_self _)).2
      (h _ (by simp [abs_of_pos hr])).2)
  have hQ : ‖Q‖ ≤ |v| ^ 2 / 8 * (|v| * B + |v| * B) := by
    dsimp only [Q]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    gcongr
    apply (norm_add_le _ _).trans (add_le_add (h _ ?_).1 (h _ ?_).1)
    · rw [Int.cast_add, abs_of_pos (add_pos hr hr)]
      linarith
    · rw [Int.cast_neg, abs_neg, Int.cast_add, abs_of_pos (add_pos hr hr)]
      linarith
  let R := avg (wave r v (k + 1) 0 - approxWave r v k)
  have hid : avg (wave r v (k + 1) 0) - ((1 - v ^ 2 / 4 : ℝ) : ℂ) * F 0 = R + L + Q := by
    simp only [R, L, Q, F, approxWave, map_sub, map_add, map_smul, smul_eq_mul]
    ring
  rw [hid]
  calc ‖R + L + Q‖ ≤ ‖R‖ + ‖L‖ + ‖Q‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hL, hQ, show ‖R‖ ≤ |v| ^ 3 from avg_taylor r hv k]

private lemma iterate_error (F : ℕ → ℂ) (a : ℂ) (d : ℝ) (h₀ : F 0 = 1) (ha : ‖a‖ ≤ 1)
    (hd : ∀ k, ‖F (k + 1) - a * F k‖ ≤ d) (n : ℕ) : ‖F n - a ^ n‖ ≤ n * d := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [pow_succ', show F (n + 1) - a * a ^ n = (F (n + 1) - a * F n) + a * (F n - a ^ n)
        by ring]
    calc _ ≤ ‖F (n + 1) - a * F n‖ + ‖a‖ * ‖F n - a ^ n‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ d + 1 * (n * d) := add_le_add (hd n) (mul_le_mul ha ih (norm_nonneg _) zero_le_one)
      _ = _ := by push_cast; ring

private lemma fourier_limit (r : ℕ → ℤ) (hr : ∀ k, 0 < r k) {q : ℝ} (hq : 1 < q)
    (hg : ∀ k, q ≤ (r (k + 1) : ℝ) / (r k : ℝ)) (t : ℝ) :
    Tendsto (fun n : ℕ => avg (wave r (t / Real.sqrt n) n 0)) atTop
      (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 4))) := by
  obtain ⟨B, hB, hgap⟩ := gap_control hr hq hg
  let C := 1 + B ^ 2 + B / 4
  let v (n : ℕ) := t / Real.sqrt n
  let a (n : ℕ) : ℂ := ↑(1 - (v n) ^ 2 / 4 : ℝ)
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => a n ^ n) atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 4))) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_one_add_div_pow_exp (-(t ^ 2) / 4))
    convert h using 2 with n
    · simp only [a, v, Function.comp_apply, ← Complex.ofReal_pow, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      congr 2
      ring
    · rw [Complex.ofReal_exp]; push_cast; rfl
  have hv : Tendsto (fun n => |v n|) atTop (𝓝 0) := by
    simpa [v, div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp hs).const_mul t).abs
  have he : Tendsto (fun n : ℕ => avg (wave r (v n) n 0) - a n ^ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh : Tendsto (fun n : ℕ => C * |t| ^ 3 / Real.sqrt n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (C * |t| ^ 3)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [hv.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with n hv' hn
    have ha : ‖a n‖ ≤ 1 := by
      dsimp only [a]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hh := abs_le.mp hv'
      constructor <;> nlinarith [sq_nonneg (v n), (sq_abs (v n)),
        mul_nonneg (sub_nonneg.mpr hv') (add_nonneg (abs_nonneg (v n)) zero_le_one)]
    have h₀ : avg (wave r (v n) 0 0) = 1 := by simp [avg, wave, sineSum, angle]
    have hb k := step_error r hv' k (hr k) (high_freq hr (v n) k B hB (hgap k).1 (hgap k).2)
    refine (iterate_error (fun k => avg (wave r (v n) k 0)) (a n) (C * |v n| ^ 3)
      h₀ ha hb n).trans (le_of_eq ?_)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [show |v n| = |t| / Real.sqrt n by simp [v, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]]
    have alg (d : ℝ) (hd : 0 < d) : d ^ 2 * (C * (|t| / d) ^ 3) = C * |t| ^ 3 / d := by
      field_simp
    simpa only [Real.sq_sqrt hn'.le] using alg _ (Real.sqrt_pos.mpr hn')
  simpa only [sub_add_cancel, zero_add] using he.add hp

private lemma gaussian_interval (a b : ℝ) :
    ((gaussianReal 0 (1 / 2)) (Ioo a b)).toReal =
      (1 / Real.sqrt Real.pi) * ∫ y in Ioc a b, Real.exp (-y ^ 2) := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ =>
      gaussianPDFReal_nonneg _ _ _), integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y _
  simp [gaussianPDFReal, one_div]
  field_simp

private lemma clt_of_fourier (r : ℕ → ℤ)
    (h : ∀ t : ℝ, Tendsto (fun n : ℕ => avg (wave r (t / Real.sqrt n) n 0)) atTop
      (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 4)))) : LacunaryCLT r := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  let X (n : ℕ) (x : ℝ) := sineSum r n x / Real.sqrt n
  have hm n : Measurable (X n) := by unfold X sineSum angle; fun_prop
  let ν (n : ℕ) : ProbabilityMeasure ℝ := ⟨μ.map (X n),
    (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance⟩
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (1 / 2), inferInstance⟩
  have hw : Tendsto ν atTop (𝓝 γ) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    change Tendsto (fun n => charFun (μ.map (X n)) t) _ (𝓝 (charFun (gaussianReal 0 (1 / 2)) t))
    rw [charFun_gaussianReal]
    convert h t using 2 with n
    · rw [charFun_apply_real, integral_map (hm n).aemeasurable (by fun_prop)]
      change (∫ x in Icc (0 : ℝ) 1, _) = ∫ x in (0 : ℝ)..1, _
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      simp [wave, X, angle]
      congr 1
      ring
    · norm_num
      congr 1
      ring
  intro a b hab
  let : NullSingletonClass (gaussianReal 0 (1 / 2)) := nullSingletonClass_gaussianReal (by norm_num)
  have hf : (γ : Measure ℝ) (frontier (Ioo a b)) = 0 := by
    change gaussianReal 0 (1 / 2) (frontier (Ioo a b)) = 0
    rw [frontier_Ioo hab]
    exact ((Set.finite_singleton b).insert a).countable.measure_zero _
  have hm' : Tendsto (fun n => μ.map (X n) (Ioo a b)) atTop
      (𝓝 (gaussianReal 0 (1 / 2) (Ioo a b))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hf
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hm'
  rw [gaussian_interval] at ht
  apply ht.congr
  intro n
  change ((μ.map (X n)) (Ioo a b)).toReal = _
  rw [Measure.map_apply (hm n) measurableSet_Ioo, Measure.restrict_apply ((hm n) measurableSet_Ioo),
    Set.inter_comm]
  rfl

/--
**Salem–Zygmund central limit theorem for lacunary sine sums.** Let $(r_k)_{k \ge 0}$ be a
sequence of positive integers with Hadamard gaps: there is $q > 1$ such that
$r_{k+1} / r_k \ge q$ for every $k$. Then $(r_k)$ satisfies the central limit theorem for
lacunary sine sums. In particular this holds for $r_k = 2^k$ and for $r_k = 2^{k^2}$.

This is the case of unit coefficients of the Salem–Zygmund theorem, which normalises a lacunary
sum $\sum_{k < n} a_k \sin(2 \pi r_k x)$ by $\bigl(\frac12 \sum_{k < n} a_k^2\bigr)^{1/2}$ and
obtains the standard normal law in the limit; with $a_k = 1$ the normaliser is $\sqrt{n/2}$, so
dividing by $\sqrt{n}$ instead gives the normal law with variance $1/2$.

The Hadamard-gap condition differs from Kac's condition in `kacLacunaryCentralLimitTheorem`:
$r_n = 2^n$ has Hadamard gaps with $q = 2$ but does not satisfy Kac's condition, and the
Fibonacci numbers $1, 2, 3, 5, 8, \dots$ have Hadamard gaps with $q = 3/2$ while
$r_n - (r_0 + \dots + r_{n-1})$ tends to $-\infty$ for them.

Source: R. Salem and A. Zygmund, "On lacunary trigonometric series", Proc. Natl.
Acad. Sci. USA 33 (1947), 333-338.
-/
theorem salemZygmundLacunaryCentralLimitTheorem :
    ∀ r : ℕ → ℤ, (∀ k, 0 < r k) →
      (∃ q : ℝ, 1 < q ∧ ∀ k, q ≤ (r (k + 1) : ℝ) / (r k : ℝ)) → LacunaryCLT r := by
  rintro r hr ⟨q, hq, hg⟩
  exact clt_of_fourier r (fourier_limit r hr hq hg)

end MathlibExt.Probability.ScottishBook161Wanted
