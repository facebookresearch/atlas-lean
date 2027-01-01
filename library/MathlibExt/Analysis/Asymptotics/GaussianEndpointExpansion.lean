/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-!
# Gaussian endpoint expansions on a positive finite interval

An integration-by-parts recurrence retains both endpoint contributions. The remaining
weighted integral is nonnegative, giving a one-sided error at every truncation order.
-/

public section

open Set Filter Real MeasureTheory intervalIntegral Finset
open scoped Topology

namespace MathlibExt.GaussianEndpoint

local macro "G(" a:term "," t:term "," x:term ")" : term => `(Real.exp (-$t * ($x^2 - $a^2)))
local macro "Iₖ(" a:term "," b:term "," t:term "," k:term ")" : term =>
  `(∫ x in $a..$b, G($a,$t,x) / x ^ (2 * $k))
local macro "Dₖ(" a:term "," b:term "," t:term "," k:term ")" : term =>
  `(1 / $a ^ (2 * $k + 1) - G($a,$t,$b) / $b ^ (2 * $k + 1))
local macro "Wₖ(" t:term "," k:term ")" : term =>
  `(∏ j ∈ Finset.range $k, ((2 * (j : ℝ) + 1) / (2 * $t)))

private lemma recurrence {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℝ) (k : ℕ) :
    2 * t * Iₖ(a,b,t,k) + (2 * (k : ℝ) + 1) * Iₖ(a,b,t,k+1) = Dₖ(a,b,t,k) := by
  let w (j : ℕ) (x : ℝ) := G(a,t,x) / x ^ (2*j)
  have cont (j : ℕ) : ContinuousOn (w j) (Icc a b) := by
    apply ContinuousOn.div (f := fun x ↦ G(a,t,x)) (g := fun x : ℝ ↦ x ^ (2*j))
    · fun_prop
    · fun_prop
    · exact fun x hx ↦ pow_ne_zero _ (ha.trans_le hx.1).ne'
  have di (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (fun z ↦ -(G(a,t,z) / z ^ (2*k+1)))
      (2*t*w k x + (2*(k : ℝ)+1)*w (k+1) x) x := by
    rw [uIcc_of_le hab] at hx
    have h0 := (ha.trans_le hx.1).ne'
    have hG : HasDerivAt (fun z ↦ G(a,t,z)) (G(a,t,x) * (-t * (2*x))) x := by
      convert ((((hasDerivAt_pow 2 x).sub_const (a^2)).const_mul (-t)).exp) using 1; norm_num
    have H := (hG.div (hasDerivAt_pow (2*k+1) x) (pow_ne_zero _ h0)).neg
    apply H.congr_deriv
    dsimp [w]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, Nat.mul_add, Nat.mul_one, pow_add, pow_one]
    field_simp; ring
  have h := integral_eq_sub_of_hasDerivAt di
    ((((cont k).const_mul (2*t)).intervalIntegrable_of_Icc hab).add
      (((cont (k+1)).const_mul (2*(k : ℝ)+1)).intervalIntegrable_of_Icc hab))
  rw [integral_add (((cont k).const_mul _).intervalIntegrable_of_Icc hab)
    (((cont (k+1)).const_mul _).intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [sub_self, mul_zero, Real.exp_zero] at h
  change 2*t*(∫ x in a..b, w k x)+(2*(k : ℝ)+1)*(∫ x in a..b, w (k+1) x) = _
  linarith

private lemma nonnegI {a b : ℝ} (hab : a ≤ b) (t : ℝ) (k : ℕ) : 0 ≤ Iₖ(a,b,t,k) :=
  integral_nonneg hab fun x _ ↦ div_nonneg (Real.exp_pos _).le (by rw [pow_mul]; positivity)

private lemma weight_pos {t : ℝ} (ht : 0 < t) (m : ℕ) : 0 < Wₖ(t,m) :=
  Finset.prod_pos fun j _ ↦ by positivity

private lemma exact_tail {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (m : ℕ) :
    (∫ x in a..b, G(a,t,x)) =
      (∑ k ∈ range m, (-1 : ℝ)^k * Wₖ(t,k) * Dₖ(a,b,t,k) / (2*t)) +
      (-1 : ℝ)^m * Wₖ(t,m) * Iₖ(a,b,t,m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, sum_range_succ, prod_range_succ, pow_succ (-1 : ℝ) m, add_assoc]
    congr 1
    rw [← recurrence ha hab t m]
    generalize Iₖ(a,b,t,m) = u; generalize Iₖ(a,b,t,m+1) = v
    generalize Wₖ(t,m) = w; generalize (-1 : ℝ)^m = c
    field_simp [ht.ne']; ring

/-- **A finite Gaussian integral has alternating endpoint bounds at every truncation order.**
Fix $0<a\le b$, $t>0$, and a natural number $m$. Write $G(x)=e^{-t(x^2-a^2)}$,
$D_k=a^{-(2k+1)}-G(b)b^{-(2k+1)}$ and $W_k=\prod_{j<k}\frac{2j+1}{2t}$.
If $S_m=\sum_{k<m}(-1)^kW_kD_k/(2t)$, then
$0\le(-1)^m(\int_a^bG-S_m)\le W_mD_m/(2t)$.

Source: proved here. -/
theorem signed_remainder_bounds {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (m : ℕ) :
    let G (x : ℝ) := Real.exp (-t * (x ^ 2 - a ^ 2))
    let D (k : ℕ) := 1 / a ^ (2*k+1) - G b / b ^ (2*k+1)
    let W (k : ℕ) := ∏ j ∈ range k, (2 * (j : ℝ) + 1) / (2 * t)
    let S := ∑ k ∈ range m, (-1 : ℝ) ^ k * W k * D k / (2*t)
    (-1 : ℝ)^m * ((∫ x in a..b, G x) - S) ∈ Icc 0 (W m * D m / (2*t)) := by
  dsimp only
  rw [exact_tail ha hab ht m, add_sub_cancel_left,
    show (-1 : ℝ)^m * ((-1 : ℝ)^m * Wₖ(t,m) * Iₖ(a,b,t,m)) = Wₖ(t,m) * Iₖ(a,b,t,m) by
      rw [mul_assoc, ← mul_assoc ((-1 : ℝ)^m), ← mul_pow]; norm_num]
  refine ⟨mul_nonneg (weight_pos ht m).le (nonnegI hab t m), (le_div_iff₀ (by positivity)).mpr ?_⟩
  have h := recurrence ha hab t m
  have hh := mul_nonneg (weight_pos ht m).le (mul_nonneg (by positivity : 0 ≤ 2*(m:ℝ)+1)
    (nonnegI hab t (m+1)))
  linear_combination Wₖ(t,m) * h + hh

/-- **The leading term of every weighted Gaussian endpoint integral is explicit.**
For $0<a<b$ and a natural number $k$, as the real parameter $t$ tends to positive infinity,
$2t\int_a^b e^{-t(x^2-a^2)}x^{-2k}\,dx$ tends to $a^{-(2k+1)}$.

Source: proved here. -/
theorem weighted_endpoint_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ 2 * t * ∫ x in a..b, Real.exp (-t * (x^2-a^2)) / x^(2*k))
      atTop (𝓝 (1 / a ^ (2*k+1))) := by
  have hb : 0 < b := ha.trans hab
  have e : Tendsto (fun t : ℝ ↦ G(a,t,b)) atTop (𝓝 0) := by
    have hd : 0 < b^2-a^2 := by nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]
    simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const hd)
  have d (j : ℕ) : Tendsto (fun t : ℝ ↦ Dₖ(a,b,t,j)) atTop (𝓝 (1/a^(2*j+1))) := by
    simpa only [zero_div, sub_zero] using tendsto_const_nhds.sub (e.div_const _)
  have i (j : ℕ) : Tendsto (fun t : ℝ ↦ Iₖ(a,b,t,j)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t : ℝ ↦ (1/a^(2*j+1))/(2*t))
      (.of_forall fun t ↦ nonnegI hab.le t j) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      apply (le_div_iff₀ (by positivity : 0 < 2*t)).mpr
      have H := recurrence ha hab.le t j
      have hpos : 0 ≤ G(a,t,b) / b^(2*j+1) := by positivity
      linarith [mul_nonneg (by positivity : 0 ≤ 2*(j:ℝ)+1) (nonnegI hab.le t (j+1))]
    · have hlim := tendsto_inv_atTop_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa only [Function.comp_def, id_eq, div_eq_mul_inv, mul_zero] using
        hlim.const_mul (1/a^(2*j+1))
  have H := (d k).sub ((i (k+1)).const_mul (2*(k : ℝ)+1))
  simp only [mul_zero, sub_zero] at H
  exact H.congr (fun t ↦ by have h := recurrence ha hab.le t k; linarith)

/-- **The scaled Gaussian truncation error has an exact limit at each order.**
Fix $0<a<b$ and a natural number $m$. Put $P_k=\prod_{j<k}(2j+1)$,
$G_t(x)=\exp(-t(x^2-a^2))$ and $D_k(t)=a^{-(2k+1)}-G_t(b)b^{-(2k+1)}$. Subtract the sum
$\sum_{k<m}(-1)^k P_kD_k(t)/(2t)^{k+1}$ from $\int_a^b G_t(x)\,dx$. Multiplying this
remainder by $(-1)^m(2t)^{m+1}$ gives a limit of $P_m/a^{2m+1}$ as $t\to+\infty$.

Source: proved here. -/
theorem scaled_remainder_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) (m : ℕ) :
    let P (k : ℕ) := ∏ j ∈ range k, (2 * (j : ℝ) + 1)
    let G (t x : ℝ) := Real.exp (-t * (x^2-a^2))
    let D (t : ℝ) (k : ℕ) := 1 / a ^ (2*k+1) - G t b / b ^ (2*k+1)
    let S (t : ℝ) := ∑ k ∈ range m, (-1 : ℝ)^k * P k * D t k / (2*t)^(k+1)
    Tendsto (fun t : ℝ ↦ (-1 : ℝ)^m * (2*t)^(m+1) * ((∫ x in a..b, G t x) - S t))
      atTop (𝓝 (P m / a ^ (2*m+1))) := by
  dsimp only
  let P (k : ℕ) := ∏ j ∈ range k, (2 * (j : ℝ) + 1)
  have hw (t : ℝ) (j : ℕ) : Wₖ(t,j) = P j / (2*t)^j := by
    rw [prod_div_distrib]; simp [P]
  have H := (weighted_endpoint_limit ha hab m).const_mul (P m)
  rw [show P m * (1 / a^(2*m+1)) = P m / a^(2*m+1) by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have term (k : ℕ) : (-1 : ℝ)^k * Wₖ(t,k) * Dₖ(a,b,t,k) / (2*t) =
      (-1 : ℝ)^k * P k * Dₖ(a,b,t,k) / (2*t)^(k+1) := by rw [hw, pow_succ]; ring
  rw [exact_tail ha hab.le ht m]; simp_rw [term]; rw [add_sub_cancel_left, hw]
  have sq : (-1 : ℝ)^m * (-1)^m = 1 := by rw [← mul_pow]; norm_num
  change P m * (2*t*Iₖ(a,b,t,m)) = _
  generalize Iₖ(a,b,t,m) = v
  rw [pow_succ (2*t) m]; field_simp [ht.ne']
  linear_combination -(P m) * v * sq

end MathlibExt.GaussianEndpoint
