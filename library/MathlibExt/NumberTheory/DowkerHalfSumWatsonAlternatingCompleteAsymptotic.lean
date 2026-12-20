/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WatsonAlternatingBounds
public import MathlibExt.NumberTheory.WatsonCoshIntegral
public import MathlibExt.NumberTheory.WatsonCotangentDerivatives
public import MathlibExt.NumberTheory.DowkerHalfSumWatsonCosSumSixthLimits
import MathlibExt.Analysis.Calculus.EulerMaclaurinFormula
import MathlibExt.Combinatorics.Enumerative.AlzerRichardsBernoulliDerivatives
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complete asymptotic expansion of Watson's alternating cosecant sum

This module proves `MetaMathlibExt.watson_alternating_complete_asymptotic`: for every `N ≥ 2`
the alternating cosecant sum `C_n` equals the truncated expansion `M_N(n)` up to an error
`O(n^{1 - 2N})` along even `n`.

For even `n = 2m` and `h = π / (2n)` the sum `C_n` is twice a trapezoidal sum of `x ↦ tan (h x)`
on `[0, m]`, so the Euler–Maclaurin formula of order `2N` applies. The odd derivatives of the
tangent at `0` come from comparing the recurrences `tan' = 1 + tan²` and `th' = 1 - th²` for
`th x = (e^{2x} - 1) / (e^{2x} + 1)`, together with `x th x = x - g (2x) + g (4x)` for
`g y = y / (e^y - 1)`, whose derivatives at `0` are the Bernoulli numbers. The odd derivatives at
`π / 4` follow from `tan (π / 4 + x) = tan (2x) + 1 / cos (2x)`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Real Finset Filter Topology

private lemma csc_double (x : ℝ) :
    1 / sin (2 * x) = cot x - cot (2 * x) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_two_mul, cos_two_mul]
  by_cases hs : sin x = 0
  · simp [hs]
  by_cases hc : cos x = 0
  · simp [hc]
  field_simp
  ring

private lemma cot_double (x : ℝ) :
    2 * cot (2 * x) = cot x - tan x := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, tan_eq_sin_div_cos, sin_two_mul, cos_two_mul']
  by_cases hs : sin x = 0
  · simp [hs]
  by_cases hc : cos x = 0
  · simp [hc]
  field_simp

private lemma alternating_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range (2 * m), (-1 : ℝ) ^ (k + 1) * f k =
      (∑ k ∈ range (2 * m), f k) - 2 * ∑ k ∈ range m, f (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [sum_range_succ, pow_succ, pow_mul] at ih ⊢
    norm_num at ih ⊢
    linarith

private lemma cot_sum_zero (n : ℕ) (he : Even n) (h : ℝ) (hh : (n : ℝ) * h = π / 2) :
    ∑ k ∈ Ico 1 n, (-1 : ℝ) ^ (k + 1) * cot (2 * (k * h)) = 0 := by
  let f (k : ℕ) := (-1 : ℝ) ^ (k + 1) * cot (2 * (k * h))
  change ∑ k ∈ Ico 1 n, f k = 0
  have href : (∑ k ∈ Ico 1 n, f (n - k)) = ∑ k ∈ Ico 1 n, f k := by
    simpa using sum_Ico_reflect f 1 (n := n) (m := n) (by omega)
  have hneg : (∑ k ∈ Ico 1 n, f (n - k)) = -(∑ k ∈ Ico 1 n, f k) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_Ico.mp hk).2.le
    have hang : 2 * (((n - k : ℕ) : ℝ) * h) = π - 2 * (k * h) := by
      rw [Nat.cast_sub hk']
      linarith only [hh]
    have hs : (-1 : ℝ) ^ (n - k + 1) = (-1) ^ (k + 1) := by
      apply neg_one_pow_congr
      simp only [Nat.even_iff] at he ⊢
      omega
    simp [f, hs, hang, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div]
  linarith

/-- For even `n = 2m`, Watson's alternating sum is a trapezoidal sum of the tangent. -/
private lemma tangent_sum (n m : ℕ) (hn : n = 2 * m) (hnpos : 0 < n)
    (h : ℝ) (hh : (n : ℝ) * h = π / 2) :
    watsonAlternatingCosecantSum n =
      ∑ k ∈ range m, (tan (k * h) + tan (((k + 1 : ℕ) : ℝ) * h)) := by
  have he : Even n := ⟨m, by omega⟩
  have hangle (k : ℕ) : π * k / n = 2 * (k * h) := by
    apply (div_eq_iff (by exact_mod_cast hnpos.ne')).2
    linear_combination -2 * (k : ℝ) * hh
  let f (k : ℕ) := cot (k * h)
  have halt : watsonAlternatingCosecantSum n =
      ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * f k := by
    unfold watsonAlternatingCosecantSum
    rw [show Icc 1 (n - 1) = Ico 1 n by ext k; simp; omega, sum_range_eq_add_Ico _ hnpos]
    simp only [hangle, csc_double, mul_sub, sum_sub_distrib, cot_sum_zero n he h hh, sub_zero]
    simp [f, cot_eq_cos_div_sin]
  have href : (∑ k ∈ range m, f (m + k)) =
      ∑ k ∈ range m, tan (((k + 1 : ℕ) : ℝ) * h) := by
    rw [← sum_range_reflect (fun k => f (m + k)) m]
    apply sum_congr rfl
    intro k hk
    have hk' : k < m := mem_range.mp hk
    have heq : m + (m - 1 - k) = n - (k + 1) := by omega
    have hang : ((n - (k + 1) : ℕ) : ℝ) * h = π / 2 - (k + 1 : ℕ) * h := by
      rw [Nat.cast_sub (by omega)]
      linarith only [hh]
    simp [f, heq, hang, cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub,
      tan_eq_sin_div_cos]
  have hd (k : ℕ) : 2 * f (2 * k) = f k - tan (k * h) := by
    simpa [f, mul_assoc] using cot_double (k * h)
  rw [halt, hn, alternating_sum, two_mul m, sum_range_add, href, mul_sum, sum_add_distrib]
  simp_rw [hd]
  rw [sum_sub_distrib]
  ring

/-- Rescaling the variable of an iterated derivative at a point of analyticity. -/
private lemma iteratedDeriv_comp_mul (f : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    ∀ x : ℝ, AnalyticAt ℝ f (c * x) →
      iteratedDeriv n (fun y => f (c * y)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hU : IsOpen ((fun y => c * y) ⁻¹' {z | AnalyticAt ℝ f z}) :=
      (isOpen_analyticAt ℝ f).preimage (continuous_const_mul c)
    have hev : iteratedDeriv n (fun y => f (c * y)) =ᶠ[𝓝 x]
        fun y => c ^ n * iteratedDeriv n f (c * y) := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    have hd : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (c * x)) (c * x) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_succ_apply']
      exact (hx.iterated_deriv n).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt (fun y => c ^ n * iteratedDeriv n f (c * y))
        (c ^ n * (iteratedDeriv (n + 1) f (c * x) * c)) x :=
      (hd.comp x hlin).const_mul (c ^ n)
    rw [iteratedDeriv_succ, hev.deriv_eq, h2.deriv]
    ring

private lemma analyticAt_tan' {x : ℝ} (hx : cos x ≠ 0) : AnalyticAt ℝ tan x := by
  have h : tan = fun y => sin y / cos y := funext tan_eq_sin_div_cos
  rw [h]
  exact Real.analyticAt_sin.div Real.analyticAt_cos hx

private lemma iteratedDeriv_even_of_odd_fun (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) (j : ℕ) :
    iteratedDeriv (2 * j) f 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2 * j) f 0
  rw [show (fun x => f (-x)) = fun x => -f x from funext hf, iteratedDeriv_fun_neg, neg_zero,
    pow_mul] at h
  norm_num at h
  linarith

private lemma iteratedDeriv_odd_of_even_fun (f : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) (j : ℕ) :
    iteratedDeriv (2 * j + 1) f 0 = 0 := by
  have h := iteratedDeriv_comp_neg (2 * j + 1) f 0
  rw [show (fun x => f (-x)) = f from funext hf, neg_zero, pow_succ, pow_mul] at h
  norm_num at h
  linarith

private lemma deriv_tan_eventually :
    deriv tan =ᶠ[𝓝 (0 : ℝ)] fun x => 1 + tan x * tan x := by
  filter_upwards [continuous_cos.continuousAt.eventually_ne (by simp : cos (0 : ℝ) ≠ 0)]
    with x hx
  rw [deriv_tan, ← inv_one_add_tan_sq hx, one_div, inv_inv, sq]

private lemma tan_rec (k : ℕ) (hk : 1 ≤ k) :
    iteratedDeriv (k + 1) tan 0 = ∑ i ∈ range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i tan 0 * iteratedDeriv (k - i) tan 0 := by
  have hc : ContDiffAt ℝ k tan 0 := (analyticAt_tan' (by simp)).contDiffAt
  rw [iteratedDeriv_succ', deriv_tan_eventually.iteratedDeriv_eq k,
    iteratedDeriv_const_add (by omega), iteratedDeriv_fun_mul hc hc]

private lemma tan_one : iteratedDeriv 1 tan 0 = 1 := by
  simp [deriv_tan]

/-- A real form of the hyperbolic tangent. -/
private noncomputable def th (x : ℝ) : ℝ := (exp (2 * x) - 1) / (exp (2 * x) + 1)

private lemma th_hasDerivAt (x : ℝ) : HasDerivAt th (1 - th x * th x) x := by
  have hE : HasDerivAt (fun y => exp (2 * y)) (exp (2 * x) * 2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).exp
  have hpos : exp (2 * x) + 1 ≠ 0 := by positivity
  have h := (hE.sub_const 1).div (hE.add_const 1) hpos
  unfold th
  convert h using 1
  field_simp
  ring

private lemma th_analyticAt (x : ℝ) : AnalyticAt ℝ th x := by
  have hE : AnalyticAt ℝ (fun y : ℝ => exp (2 * y)) x :=
    analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  change AnalyticAt ℝ (fun y => (exp (2 * y) - 1) / (exp (2 * y) + 1)) x
  exact (hE.sub analyticAt_const).div (hE.add analyticAt_const) (by positivity)

private lemma th_neg (x : ℝ) : th (-x) = -th x := by
  unfold th
  rw [show 2 * -x = -(2 * x) by ring, exp_neg]
  have := exp_pos (2 * x)
  field_simp
  ring

private lemma th_rec (k : ℕ) (hk : 1 ≤ k) :
    iteratedDeriv (k + 1) th 0 = -∑ i ∈ range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i th 0 * iteratedDeriv (k - i) th 0 := by
  have hc : ContDiffAt ℝ k th 0 := (th_analyticAt 0).contDiffAt
  have hd : deriv th = fun x => 1 - th x * th x := funext fun x => (th_hasDerivAt x).deriv
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_sub (by omega), iteratedDeriv_neg,
    iteratedDeriv_fun_mul hc hc]

private lemma th_one : iteratedDeriv 1 th 0 = 1 := by
  rw [iteratedDeriv_one, (th_hasDerivAt 0).deriv]
  simp [th]

private lemma neg_one_pow_split (a b j : ℕ) (h : a + b + 1 = j) :
    (-1 : ℝ) ^ a * (-1) ^ b = -(-1) ^ j := by
  subst h
  rw [pow_succ, pow_add]
  ring

/-- The Taylor coefficients of `tan` and `th` at `0` differ by the sign `(-1) ^ (i / 2)`. -/
private lemma tan_eq_th (i : ℕ) :
    iteratedDeriv i tan 0 = (-1) ^ (i / 2) * iteratedDeriv i th 0 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' i
  · subst hj
    rw [iteratedDeriv_even_of_odd_fun tan (fun x => tan_neg x) j,
      iteratedDeriv_even_of_odd_fun th th_neg j]
    ring
  · subst hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num [tan_one, th_one]
    · rw [tan_rec (2 * j) (by omega), th_rec (2 * j) (by omega),
        show (2 * j + 1) / 2 = j by omega, mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [ih i (by omega), ih (2 * j - i) (by omega)]
      obtain ⟨p, hp | hp⟩ := Nat.even_or_odd' i
      · subst hp
        rw [iteratedDeriv_even_of_odd_fun th th_neg p]
        ring
      · have hs := neg_one_pow_split (i / 2) ((2 * j - i) / 2) j (by omega)
        linear_combination ((2 * j).choose i * iteratedDeriv i th 0 *
          iteratedDeriv (2 * j - i) th 0 : ℝ) * hs

/-- The analytic extension of `y ↦ (1 - exp y) / y` (value `-1` at `0`), the function `f` of the
Bernoulli derivative lemma. -/
private noncomputable def bf (y : ℝ) : ℝ := if y = 0 then -1 else (1 - exp y) / y

/-- `y ↦ -(1 / bf y)`, which equals `y ↦ y / (exp y - 1)` away from `0` and is `1` at `0`. -/
private noncomputable def bg (y : ℝ) : ℝ := -(1 / bf y)

private lemma bf_analyticAt : AnalyticAt ℝ bf 0 := by
  have ha : AnalyticAt ℝ (fun x : ℝ => 1 - exp x) 0 := analyticAt_const.sub analyticAt_rexp
  have hd : bf = dslope (fun x : ℝ => 1 - exp x) 0 := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [bf, dslope_same]
    · simp [bf, dslope_of_ne _ hx, slope_def_field, hx]
  rw [hd]
  exact ha.dslope 0

private lemma bg_analyticAt : AnalyticAt ℝ bg 0 := by
  change AnalyticAt ℝ (fun y => -(1 / bf y)) 0
  exact (analyticAt_const.div bf_analyticAt (by simp [bf])).neg

private lemma bg_deriv (k : ℕ) : iteratedDeriv k bg 0 = (bernoulli k : ℝ) := by
  change iteratedDeriv k (fun y => -(1 / bf y)) 0 = _
  rw [iteratedDeriv_fun_neg, iteratedDeriv_inv_one_sub_exp_div_self_zero (f := bf)
    (by simp [bf]) (fun x hx => by simp [bf, hx]), neg_neg]

private lemma bg_of_ne {y : ℝ} (hy : y ≠ 0) : bg y = y / (exp y - 1) := by
  simp only [bg, bf, hy, ↓reduceIte]
  rw [one_div_div, ← div_neg, neg_sub]

private lemma th_mul_eq : (fun x => x * th x) = fun x => x - bg (2 * x) + bg (4 * x) := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [th, bg, bf]
  · have h2 : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    have h4 : 4 * x ≠ 0 := mul_ne_zero four_ne_zero hx
    have hE : exp (2 * x) ≠ 1 := by rw [Ne, exp_eq_one_iff]; exact h2
    have hE2 : exp (2 * x) + 1 ≠ 0 := by positivity
    have h4e : exp (4 * x) = exp (2 * x) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    have hE4 : exp (2 * x) - 1 ≠ 0 := sub_ne_zero.mpr hE
    rw [bg_of_ne h2, bg_of_ne h4, h4e]
    unfold th
    rw [show exp (2 * x) ^ 2 - 1 = (exp (2 * x) - 1) * (exp (2 * x) + 1) by ring]
    generalize exp (2 * x) = E at hE4 hE2 ⊢
    have hu := mul_inv_cancel₀ hE4
    have hv := mul_inv_cancel₀ hE2
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination x * (1 - 2 * (E - 1)⁻¹) * hv + 2 * x * (E + 1)⁻¹ * hu

/-- The odd derivatives of `th` at `0` in terms of Bernoulli numbers. -/
private lemma th_odd_deriv (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) * iteratedDeriv (k - 1) th 0 = ((4 : ℝ) ^ k - 2 ^ k) * (bernoulli k : ℝ) := by
  have hc2 : AnalyticAt ℝ (fun x : ℝ => bg (2 * x)) 0 :=
    bg_analyticAt.fun_comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hc4 : AnalyticAt ℝ (fun x : ℝ => bg (4 * x)) 0 :=
    bg_analyticAt.fun_comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
  have hid : ContDiffAt ℝ k (fun x : ℝ => x) 0 := contDiff_id.contDiffAt
  have hL : iteratedDeriv k (fun x => x * th x) 0 = k * iteratedDeriv (k - 1) th 0 := by
    rw [iteratedDeriv_fun_mul hid (th_analyticAt 0).contDiffAt, sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero]
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero, hi]
    · intro h
      simp at h
      omega
  have e2 := iteratedDeriv_comp_mul bg 2 k 0 (by rw [mul_zero]; exact bg_analyticAt)
  have e4 := iteratedDeriv_comp_mul bg 4 k 0 (by rw [mul_zero]; exact bg_analyticAt)
  rw [mul_zero] at e2 e4
  have hk1 : k ≠ 1 := by omega
  rw [← hL, th_mul_eq, iteratedDeriv_fun_add (hid.sub hc2.contDiffAt) hc4.contDiffAt,
    iteratedDeriv_fun_sub hid hc2.contDiffAt, e2, e4, iteratedDeriv_fun_id_zero, bg_deriv]
  simp only [hk1, ↓reduceIte]
  ring

/-- The odd derivatives of the tangent at `0` in terms of Bernoulli numbers. -/
private lemma tan_coeff (k : ℕ) (hk : 1 ≤ k) :
    2 * (k : ℝ) * iteratedDeriv (2 * k - 1) tan 0 =
      (-1) ^ (k + 1) * ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        (bernoulli (2 * k) : ℝ) := by
  have h1 := th_odd_deriv (2 * k) (by omega)
  have h2 := tan_eq_th (2 * k - 1)
  have e1 : (2 * k - 1) / 2 = k - 1 := by omega
  have e2 : (-1 : ℝ) ^ (k + 1) = (-1) ^ (k - 1) := by
    rw [show k + 1 = k - 1 + 2 by omega, pow_add]
    norm_num
  have e3 : (4 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ (2 * k)) ^ 2 := by
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring_nf
  rw [h2, e1, e2]
  push_cast at h1
  rw [e3] at h1
  linear_combination (-1 : ℝ) ^ (k - 1) * h1

private lemma tan_quarter_add {x : ℝ} (h1 : cos (π / 4 + x) ≠ 0) (h2 : cos (2 * x) ≠ 0) :
    tan (π / 4 + x) = tan (2 * x) + 1 / cos (2 * x) := by
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, ← add_div, div_eq_div_iff h1 h2, sin_add,
    cos_add, sin_pi_div_four, cos_pi_div_four, sin_two_mul, cos_two_mul']
  linear_combination (√2 / 2 * (cos x - sin x)) * sin_sq_add_cos_sq x

/-- The odd derivatives of the tangent at `π / 4`. -/
private lemma tan_quarter (j : ℕ) :
    iteratedDeriv (2 * j + 1) tan (π / 4) = 2 ^ (2 * j + 1) * iteratedDeriv (2 * j + 1) tan 0 := by
  have hshift : iteratedDeriv (2 * j + 1) tan (π / 4) =
      iteratedDeriv (2 * j + 1) (fun x => tan (π / 4 + x)) 0 := by
    rw [iteratedDeriv_comp_const_add]
    simp
  have c1 : ∀ᶠ x in 𝓝 (0 : ℝ), cos (π / 4 + x) ≠ 0 :=
    (by fun_prop : Continuous fun x : ℝ => cos (π / 4 + x)).continuousAt.eventually_ne
      (by rw [add_zero, cos_pi_div_four]; positivity)
  have c2 : ∀ᶠ x in 𝓝 (0 : ℝ), cos (2 * x) ≠ 0 :=
    (by fun_prop : Continuous fun x : ℝ => cos (2 * x)).continuousAt.eventually_ne (by simp)
  have hev : (fun x => tan (π / 4 + x)) =ᶠ[𝓝 0] fun x => tan (2 * x) + 1 / cos (2 * x) := by
    filter_upwards [c1, c2] with x h1 h2 using tan_quarter_add h1 h2
  have hlin : AnalyticAt ℝ (fun x : ℝ => 2 * x) 0 := analyticAt_const.mul analyticAt_id
  have ht2 : AnalyticAt ℝ (fun x : ℝ => tan (2 * x)) 0 :=
    (analyticAt_tan' (x := 0) (by simp)).fun_comp_of_eq hlin (by simp)
  have hc2 : AnalyticAt ℝ (fun x : ℝ => cos (2 * x)) 0 :=
    (Real.analyticAt_cos (x := 0)).fun_comp_of_eq hlin (by simp)
  have hsec : AnalyticAt ℝ (fun x : ℝ => 1 / cos (2 * x)) 0 :=
    analyticAt_const.div hc2 (by simp)
  have ht0 : AnalyticAt ℝ tan (2 * 0) := by
    rw [mul_zero]
    exact analyticAt_tan' (by simp)
  have e2 := iteratedDeriv_comp_mul tan 2 (2 * j + 1) 0 ht0
  rw [mul_zero] at e2
  rw [hshift, hev.iteratedDeriv_eq, iteratedDeriv_fun_add ht2.contDiffAt hsec.contDiffAt, e2,
    iteratedDeriv_odd_of_even_fun (fun x => 1 / cos (2 * x))
      (fun x => by rw [mul_neg, cos_neg]) j, add_zero]

/-- The `k`-th Euler–Maclaurin correction equals the `k`-th term of the expansion. -/
private noncomputable def term (r n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) *
      ((2 : ℝ) ^ (2 * r) - 1) * π ^ (2 * r - 1) *
      (((bernoulli (2 * r) : ℚ) : ℝ) ^ 2) /
    ((r : ℝ) * (Nat.factorial (2 * r) : ℝ) * (n : ℝ) ^ (2 * r - 1))

private lemma per_term (k n : ℕ) (hk : 1 ≤ k) (hn : n ≠ 0) :
    (bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ) *
        ((π / (2 * (n : ℝ))) ^ (2 * k - 1) * iteratedDeriv (2 * k - 1) tan (π / 4) -
          (π / (2 * (n : ℝ))) ^ (2 * k - 1) * iteratedDeriv (2 * k - 1) tan 0) =
      term k n := by
  have hq : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hq, tan_quarter (k - 1), ← hq]
  have hc := tan_coeff k hk
  have h2k : (2 : ℝ) ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hF : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
  have hT0 : iteratedDeriv (2 * k - 1) tan 0 = (-1) ^ (k + 1) *
      ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) * (bernoulli (2 * k) : ℝ) / (2 * k) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hc
  rw [hT0]
  unfold term
  rw [h2k, div_pow, mul_pow]
  field_simp

private lemma sum_Icc_int (f : ℝ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc (0 : ℤ) m, f (k : ℝ) = ∑ k ∈ range (m + 1), f (k : ℝ) := by
  refine Finset.sum_nbij' (fun k => k.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro k _
    simp
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [show ((k.toNat : ℕ) : ℝ) = ((k.toNat : ℤ) : ℝ) from (Int.cast_natCast _).symm,
      Int.toNat_of_nonneg hk.1]

private lemma kernel_bound (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℕ → ℝ → ℝ,
    (∀ k x, P k (x + 1) = P k x) →
    (∀ x ∈ Set.Ico (0 : ℝ) 1, P p x = ∑ j ∈ range (p + 1), (Nat.choose p j : ℝ) *
      (if j = 1 then (-1 / 2 : ℝ) else (bernoulli j : ℝ)) * x ^ (p - j)) →
    ∀ x, |P p x| ≤ C := by
  refine ⟨∑ j ∈ range (p + 1),
    |(Nat.choose p j : ℝ) * (if j = 1 then (-1 / 2 : ℝ) else (bernoulli j : ℝ))|,
    sum_nonneg fun _ _ => abs_nonneg _, fun P hPer hPoly x => ?_⟩
  have hper : Function.Periodic (P p) 1 := fun y => hPer p y
  have hx : P p x = P p (Int.fract x) := by
    have h := hper.sub_int_mul_eq (x := x) ⌊x⌋
    rw [mul_one, Int.self_sub_floor] at h
    exact h.symm
  rw [hx, hPoly _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul _ (Int.fract x ^ (p - j)), abs_pow]
  have hf : |Int.fract x| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  have h1 : |Int.fract x| ^ (p - j) ≤ 1 := pow_le_one₀ (abs_nonneg _) hf
  exact mul_le_of_le_one_right (abs_nonneg _) h1

private lemma tan_deriv_bound (p : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ y ∈ Set.Icc (0 : ℝ) (π / 4), |iteratedDeriv p tan y| ≤ S := by
  have hcont : ContinuousOn (iteratedDeriv p tan) (Set.Icc 0 (π / 4)) := by
    intro y hy
    have hc : cos y ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, pi_pos]⟩).ne'
    rw [iteratedDeriv_eq_iterate]
    exact ((analyticAt_tan' hc).iterated_deriv p).continuousAt.continuousWithinAt
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max S 0, le_max_right _ _, fun y hy => ?_⟩
  have h := hS y hy
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- The Euler–Maclaurin expansion of order `2N` of Watson's alternating sum. -/
private lemma expansion (N n m : ℕ) (hN : 1 ≤ N) (hnm : n = 2 * m) (hm : 1 ≤ m) (C S : ℝ)
    (hC0 : 0 ≤ C)
    (hC : ∀ P : ℕ → ℝ → ℝ, (∀ k x, P k (x + 1) = P k x) →
      (∀ x ∈ Set.Ico (0 : ℝ) 1, P (2 * N) x = ∑ j ∈ range (2 * N + 1),
        (Nat.choose (2 * N) j : ℝ) * (if j = 1 then (-1 / 2 : ℝ) else (bernoulli j : ℝ)) *
          x ^ (2 * N - j)) →
      ∀ x, |P (2 * N) x| ≤ C)
    (hS : ∀ y ∈ Set.Icc (0 : ℝ) (π / 4), |iteratedDeriv (2 * N) tan y| ≤ S) :
    ∃ R : ℝ, |R| ≤ C * ((π / (2 * (n : ℝ))) ^ (2 * N) * S) * m / (Nat.factorial (2 * N)) ∧
      watsonAlternatingCosecantSum n =
        2 * (n : ℝ) * log 2 / π + 2 * ∑ k ∈ Icc 1 N, term k n + 2 * R := by
  have hnpos : (0 : ℝ) < n := by
    rw [hnm]
    push_cast
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  set h := π / (2 * (n : ℝ)) with hh
  have hpos : 0 < h := by positivity
  have hnh : (n : ℝ) * h = π / 2 := by
    rw [hh]
    field_simp
  have hhm : h * m = π / 4 := by
    rw [hh, hnm]
    push_cast
    field_simp
    ring
  have hmem : ∀ x ∈ Set.Icc (0 : ℝ) m, h * x ∈ Set.Icc 0 (π / 4) := fun x hx =>
    ⟨mul_nonneg hpos.le hx.1, hhm ▸ mul_le_mul_of_nonneg_left hx.2 hpos.le⟩
  have hcos : ∀ y ∈ Set.Icc (0 : ℝ) (π / 4), cos y ≠ 0 := fun y hy =>
    (cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, pi_pos]⟩).ne'
  have hlin : ∀ x, AnalyticAt ℝ (fun y : ℝ => h * y) x := fun x =>
    analyticAt_const.mul analyticAt_id
  have hga : ∀ x ∈ Set.Icc (0 : ℝ) m, AnalyticAt ℝ (fun y => tan (h * y)) x := fun x hx =>
    (analyticAt_tan' (hcos _ (hmem x hx))).fun_comp_of_eq (hlin x) rfl
  have hD : ∀ j, ∀ x ∈ Set.Icc (0 : ℝ) m,
      iteratedDerivWithin j (fun y => tan (h * y)) (Set.Icc 0 m) x =
        h ^ j * iteratedDeriv j tan (h * x) := by
    intro j x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hmpos) (hga x hx).contDiffAt hx]
    exact iteratedDeriv_comp_mul tan h j x (analyticAt_tan' (hcos _ (hmem x hx)))
  have hcd : ContDiffOn ℝ (2 * N : ℕ) (fun y => tan (h * y)) (Set.Icc 0 m) := fun x hx =>
    (hga x hx).contDiffAt.contDiffWithinAt
  obtain ⟨P, hPer, hPoly, hEM⟩ := eulerMaclaurinFormula 0 (m : ℤ) (2 * N)
    (fun y => tan (h * y)) (by omega) (by omega) (by simpa using hcd)
  simp only [Int.cast_zero, Int.cast_natCast] at hEM
  have hsum := sum_Icc_int (fun y => tan (h * y)) m
  rw [hsum, show 2 * N / 2 = N by omega] at hEM
  -- The integral of the tangent.
  have hint : ∫ x in (0 : ℝ)..m, tan (h * x) = log 2 / (2 * h) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) m,
        HasDerivAt (fun x => -log (cos (h * x)) / h) (tan (h * x)) x := by
      intro x hx
      rw [Set.uIcc_of_le hmpos.le] at hx
      have hc := hcos _ (hmem x hx)
      have h1 : HasDerivAt (fun x => cos (h * x)) (-sin (h * x) * h) x := by
        simpa using ((hasDerivAt_id x).const_mul h).cos
      have h2 := ((h1.log hc).neg).div_const h
      convert h2 using 1
      rw [tan_eq_sin_div_cos]
      field_simp
    have hcont : ContinuousOn (fun x => tan (h * x)) (Set.uIcc 0 m) := by
      intro x hx
      rw [Set.uIcc_of_le hmpos.le] at hx
      exact (hga x hx).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [mul_zero, cos_zero, log_one, neg_zero, zero_div, sub_zero, hhm, cos_pi_div_four]
    rw [log_div (by positivity) two_ne_zero, log_sqrt (by norm_num)]
    field_simp
    ring
  -- The correction terms.
  have hE : ∑ k ∈ Icc 1 N, (bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ) *
      (iteratedDerivWithin (2 * k - 1) (fun y => tan (h * y)) (Set.Icc 0 m) m -
        iteratedDerivWithin (2 * k - 1) (fun y => tan (h * y)) (Set.Icc 0 m) 0) =
      ∑ k ∈ Icc 1 N, term k n := by
    refine sum_congr rfl fun k hk => ?_
    rw [hD _ m ⟨hmpos.le, le_rfl⟩, hD _ 0 ⟨le_rfl, hmpos.le⟩, hhm, mul_zero]
    exact per_term k n (mem_Icc.mp hk).1 (by omega)
  rw [hE, hint] at hEM
  refine ⟨(-1 : ℝ) ^ (2 * N + 1) / (Nat.factorial (2 * N) : ℝ) *
    ∫ x in (0 : ℝ)..m, P (2 * N) x *
      iteratedDerivWithin (2 * N) (fun y => tan (h * y)) (Set.Icc 0 m) x, ?_, ?_⟩
  · have hb : ∀ x ∈ Set.uIoc (0 : ℝ) m, ‖P (2 * N) x *
        iteratedDerivWithin (2 * N) (fun y => tan (h * y)) (Set.Icc 0 m) x‖ ≤
          C * (h ^ (2 * N) * S) := by
      intro x hx
      rw [Set.uIoc_of_le hmpos.le] at hx
      have hx' : x ∈ Set.Icc (0 : ℝ) m := ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul, hD _ x hx', abs_mul, abs_of_pos (pow_pos hpos _)]
      exact mul_le_mul (hC P hPer hPoly x)
        (mul_le_mul_of_nonneg_left (hS _ (hmem x hx')) (pow_pos hpos _).le)
        (by positivity) hC0
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hmpos] at hI
    have hF : (0 : ℝ) < Nat.factorial (2 * N) := by positivity
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hF, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hI hF.le
  · have hT := tangent_sum n m hnm (by omega) h hnh
    have hsplit : ∑ k ∈ range m, (tan (k * h) + tan (((k + 1 : ℕ) : ℝ) * h)) =
        2 * ∑ k ∈ range (m + 1), tan (h * k) - tan (h * 0) - tan (h * m) := by
      rw [sum_add_distrib, two_mul]
      nth_rewrite 1 [sum_range_succ]
      rw [sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_comm h]
      ring
    rw [hT, hsplit, hEM]
    simp only [mul_zero, tan_zero, hhm, tan_pi_div_four]
    rw [hh]
    field_simp
    ring

end Helpers

open Filter MeasureTheory Set
open scoped BigOperators Topology

/--
**Complete asymptotic expansion of Watson's alternating cosecant sum.** For natural numbers $N$
and $n$ let $C_n = \sum_{l=1}^{n-1} (-1)^{l+1} / \sin(\pi l / n)$ and
$$
M_N(n) = \frac{2 n \log 2}{\pi} + 2 \sum_{r=1}^{N-1}
\frac{(-1)^{r+1} (2^{2r-1} - 1)(2^{2r} - 1) \pi^{2r-1} B_{2r}^2}{r \, (2r)! \, n^{2r-1}},
$$
where $B_{2r}$ is the $2r$-th Bernoulli number. For every $N \ge 2$ there is a real constant
$K \ge 0$ such that for every even $n \ge 2$,
$$
|C_n - M_N(n)| \le \frac{K}{n^{2N-1}}.
$$
In other words, $C_n = M_N(n) + O(n^{1-2N})$ as $n \to \infty$ through even values.

Source: Iaroslav V. Blagouchine, *On a Generalization of Watson’s Trigonometric Sum (On Dowker’s Sum
of Order One Half)*, INTEGERS 25 (2025), Article A30, Corollary 2.
-/
public theorem watson_alternating_complete_asymptotic (N : ℕ) (hN : 2 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, Even n → 2 ≤ n →
      |watsonAlternatingCosecantSum n - watsonAlternatingMain N n| ≤
        K / (n : ℝ) ^ (2 * N - 1)
    := by
  obtain ⟨C, hC0, hC⟩ := kernel_bound (2 * N)
  obtain ⟨S, hS0, hS⟩ := tan_deriv_bound (2 * N)
  set A := |term N 1|
  set B2 := C * S * Real.pi ^ (2 * N) / (2 ^ (2 * N) * 2 * (Nat.factorial (2 * N) : ℝ))
  have hB2 : 0 ≤ B2 := by positivity
  refine ⟨2 * A + 2 * B2, by positivity, fun n hn hn2 => ?_⟩
  obtain ⟨m, hm⟩ := hn
  have hnm : n = 2 * m := by omega
  obtain ⟨R, hR, hEq⟩ := expansion N n m (by omega) hnm (by omega) C S hC0 hC hS
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsplit : ∑ k ∈ Finset.Icc 1 N, term k n =
      ∑ k ∈ Finset.Icc 1 (N - 1), term k n + term N n := by
    have h := Finset.sum_Icc_succ_top (show 1 ≤ N - 1 + 1 by omega) (fun k => term k n)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h
  have hdiff : watsonAlternatingCosecantSum n - watsonAlternatingMain N n =
      2 * term N n + 2 * R := by
    rw [hEq, hsplit]
    simp only [watsonAlternatingMain, term]
    ring
  have hterm : term N n = term N 1 / (n : ℝ) ^ (2 * N - 1) := by
    simp only [term, Nat.cast_one, one_pow, mul_one, div_div]
  have hp : (n : ℝ) ^ (2 * N) = (n : ℝ) ^ (2 * N - 1) * n := by
    rw [← pow_succ]
    congr 1
    omega
  have hm' : (m : ℝ) = n / 2 := by
    rw [hnm]
    push_cast
    ring
  have hRb : |R| ≤ B2 / (n : ℝ) ^ (2 * N - 1) := by
    refine hR.trans (le_of_eq ?_)
    rw [hm', div_pow, mul_pow, hp]
    simp only [B2]
    field_simp
  rw [hdiff]
  calc |2 * term N n + 2 * R| ≤ |2 * term N n| + |2 * R| := abs_add_le _ _
    _ = 2 * |term N n| + 2 * |R| := by rw [abs_mul, abs_mul, abs_two]
    _ ≤ 2 * (A / (n : ℝ) ^ (2 * N - 1)) + 2 * (B2 / (n : ℝ) ^ (2 * N - 1)) := by
      rw [hterm, abs_div, abs_of_pos (pow_pos hnpos _)]
      gcongr
    _ = (2 * A + 2 * B2) / (n : ℝ) ^ (2 * N - 1) := by ring

end

end MetaMathlibExt
