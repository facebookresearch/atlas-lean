/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds

/-!
# The best sub-Gaussian proxy of a Bernoulli variable

Hoeffding's lemma bounds the exponential moments of $X - \mathbb{E} X$ by $e^{t^2/8}$ for every
variable $X$ with values in $[0, 1]$: it treats each of them as if its variance were $1/4$. For the
indicator of a rare event this is wasteful. For a variable $X$ that takes the value $1$ with
probability $p$ and $0$ otherwise, the best Gaussian bound
$\mathbb{E}\, e^{t(X - p)} \le e^{\sigma^2 t^2/2}$ for every real $t$ holds with
$\sigma^2(p) = (1 - 2p)/(2\log((1 - p)/p))$, and $\sigma^2(1/2) = 1/4$; at $p = 0$ and $p = 1$ the
proxy is $0$.

## Results

* `mgf_le`: for every $p \in [0, 1]$ and every real $t$,
  $p\, e^{t(1 - p)} + (1 - p)\, e^{-tp} \le e^{\sigma^2(p) t^2/2}$.
* `hasSubgaussianMGF_sub`: the same bound as a sub-Gaussian statement for a measurable random
  variable with values $0$ and $1$ almost surely, centred at the probability $p$ of the value $1$.
* `bernoulliProxy_le_of_mgf_le`: for $0 < p < 1$ no smaller proxy works; for $p \ne 1/2$ there is
  equality at $t = 2\log((1 - p)/p)$.
* `bernoulliProxy_bounds`: for $0 < p < 1$, $p(1 - p) \le \sigma^2(p) \le 1/4$; for $0 < p \le 1/2$,
  $\sigma^2(p) \le 1/(2\log(1/p))$; and $2\log(1/p)\,\sigma^2(p) \to 1$ as $p \to 0$.
* `measure_sum_ge_le`: for independent trials with values $0$ and $1$ and the same probability $p$
  of success, and $t \ge 0$, the number of successes among $n$ trials is at least $n(p + t)$, or at
  most $n(p - t)$, with probability at most $\exp(-nt^2/(2\sigma^2))$ each.

For an event of probability $1/1000$ the proxy is about $0.072$ instead of $0.25$, so the same tail
bound needs about $3.5$ times fewer samples (not formalized). For a rare event and a deviation $t$
of the order of $p$, Bernstein's inequality and the relative-entropy bound are better still: at
$t = p = 1/1000$ their exponents are about $3.8 \cdot 10^{-4}\, n$ and $3.9 \cdot 10^{-4}\, n$,
against $6.9 \cdot 10^{-6}\, n$ here (not formalized).

## Implementation notes

The proxy is `bernoulliProxy p`, defined by the formula above with the value $1/4$ at $p = 1/2$. For
$p < 1/2$, with $L = \log((1 - p)/p)$, the gap $F(t) = \sigma^2 t^2/2 + tp - \log(p e^t + 1 - p)$
satisfies $F(2L - t) = F(t)$, and its derivative is $p + \sigma^2 t$ minus the logistic function at
$t - L$. The logistic function is convex on $(-\infty, 0]$ and the line meets it at $t = 0$ and
$t = L$, so $F$ decreases to $F(0) = 0$ on $(-\infty, 0]$ and increases on $[0, L]$. The case
$p > 1/2$ follows by exchanging $p$ and $1 - p$, and $p = 1/2$ from $\cosh x \le e^{x^2/2}$. The
variance bound follows from $\cosh x \ge 1 + x^2/2$ near $t = 0$, the bound $1/4$ from
$\log((1 + x)/(1 - x)) = 2\,\mathrm{artanh}\, x \ge 2x$, and the tails from Mathlib's Hoeffding
bound for independent sub-Gaussian variables.

## References

* M. Kearns and L. Saul, *Large deviation methods for approximate probabilistic inference*, UAI 1998
  (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.BernoulliSubGaussian

open Real Set Filter Topology

-- The variance proxy of a Bernoulli variable of parameter `p`.
@[nolint docBlame]
noncomputable def bernoulliProxy (p : ℝ) : ℝ :=
  if p = 1 / 2 then 1 / 4 else (1 - 2 * p) / (2 * Real.log ((1 - p) / p))

/-! ### The logistic function is convex on the negative half-line -/

private lemma convexOn_sigmoid_Iic : ConvexOn ℝ (Iic 0) sigmoid := by
  refine MonotoneOn.convexOn_of_deriv (convex_Iic 0) continuous_sigmoid.continuousOn
    differentiable_sigmoid.differentiableOn ?_
  rw [deriv_sigmoid, interior_Iic]
  intro x hx y hy hxy
  have hy' : sigmoid y ≤ 1 / 2 := by
    have := sigmoid_le (le_of_lt (mem_Iio.1 hy)); rwa [sigmoid_zero, ← one_div] at this
  have hxy' : sigmoid x ≤ sigmoid y := sigmoid_le hxy
  change sigmoid x * (1 - sigmoid x) ≤ sigmoid y * (1 - sigmoid y)
  nlinarith

/-! ### The case `0 < p < 1/2` -/

section Small

variable {p : ℝ}

-- The exponential moment of a centred Bernoulli variable.
private noncomputable def M (p t : ℝ) : ℝ := p * exp (t * (1 - p)) + (1 - p) * exp (-(t * p))

-- The gap between the logarithm of the Gaussian bound and that of the exponential moment.
private noncomputable def F (p s t : ℝ) : ℝ :=
  s * t ^ 2 / 2 + t * p - Real.log (p * exp t + (1 - p))

private lemma M_eq (p t : ℝ) : M p t = exp (-(t * p)) * (p * exp t + (1 - p)) := by
  unfold M
  rw [show t * (1 - p) = t + -(t * p) by ring, exp_add]
  ring

private lemma pos_inner (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) : 0 < p * exp t + (1 - p) := by
  have := exp_pos t; nlinarith

private lemma M_le_iff (hp0 : 0 < p) (hp1 : p < 1) (s t : ℝ) :
    M p t ≤ exp (s * t ^ 2 / 2) ↔ 0 ≤ F p s t := by
  rw [M_eq, ← exp_log (pos_inner hp0 hp1 t), ← exp_add, exp_le_exp]
  unfold F
  constructor <;> intro h <;> linarith

private lemma M_eq_iff (hp0 : 0 < p) (hp1 : p < 1) (s t : ℝ) :
    M p t = exp (s * t ^ 2 / 2) ↔ F p s t = 0 := by
  rw [M_eq, ← exp_log (pos_inner hp0 hp1 t), ← exp_add, exp_eq_exp]
  unfold F
  constructor <;> intro h <;> linarith

-- The logistic function shifted by `L = log ((1 - p) / p)`.
private lemma sigmoid_sub_log (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) :
    sigmoid (t - Real.log ((1 - p) / p)) = p * exp t / (p * exp t + (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  rw [sigmoid_def, neg_sub, exp_sub, exp_log (div_pos hq hp0)]
  have := exp_pos t
  field_simp

private lemma hasDerivAt_F (hp0 : 0 < p) (hp1 : p < 1) (s t : ℝ) :
    HasDerivAt (F p s) (s * t + p - sigmoid (t - Real.log ((1 - p) / p))) t := by
  rw [sigmoid_sub_log hp0 hp1]
  have h1 : HasDerivAt (fun t => s * t ^ 2 / 2) (s * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul s).div_const 2 using 1; push_cast; ring
  have h2 : HasDerivAt (fun t => t * p) p t := by
    simpa using (hasDerivAt_id t).mul_const p
  have h3 : HasDerivAt (fun t => Real.log (p * exp t + (1 - p)))
      (p * exp t / (p * exp t + (1 - p))) t :=
    (((hasDerivAt_exp t).const_mul p).add_const (1 - p)).log (pos_inner hp0 hp1 t).ne'
  exact (h1.add h2).sub h3

private lemma F_zero (s : ℝ) : F p s 0 = 0 := by simp [F]

-- The gap is symmetric about `L = log ((1 - p) / p)` for the proxy `s = (1 - 2p) / (2L)`.
private lemma F_symm (hp0 : 0 < p) (hp1 : p < 1) {s : ℝ}
    (hs : s * (2 * Real.log ((1 - p) / p)) = 1 - 2 * p) (t : ℝ) :
    F p s (2 * Real.log ((1 - p) / p) - t) = F p s t := by
  set L := Real.log ((1 - p) / p) with hL
  have hq : 0 < 1 - p := by linarith
  have hqp : 0 < (1 - p) / p := div_pos hq hp0
  have hin : p * exp (2 * L - t) + (1 - p) = (1 - p) / p * exp (-t) * (p * exp t + (1 - p)) := by
    rw [show 2 * L - t = L + L + -t by ring, exp_add, exp_add, hL, exp_log hqp]
    have := exp_pos t
    rw [exp_neg]
    field_simp
    ring
  have hlog : Real.log (p * exp (2 * L - t) + (1 - p)) =
      L - t + Real.log (p * exp t + (1 - p)) := by
    rw [hin, Real.log_mul (by positivity) (pos_inner hp0 hp1 t).ne',
      Real.log_mul hqp.ne' (exp_pos _).ne', Real.log_exp, ← hL]
    ring
  unfold F
  rw [hlog]
  have : s * (2 * L - t) ^ 2 / 2 = s * t ^ 2 / 2 + s * (2 * L) * L - s * (2 * L) * t := by ring
  rw [this, hs]
  ring

private lemma F_nonneg_small (hp0 : 0 < p) (hp : p < 1 / 2) (t : ℝ) :
    0 ≤ F p ((1 - 2 * p) / (2 * Real.log ((1 - p) / p))) t := by
  set L := Real.log ((1 - p) / p) with hL
  have hp1 : p < 1 := by linarith
  have hLpos : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  have hL0 : L ≠ 0 := hLpos.ne'
  set s := (1 - 2 * p) / (2 * L) with hsdef
  have hs : s * (2 * L) = 1 - 2 * p := by rw [hsdef]; field_simp
  have hsig0 : sigmoid (0 - L) = p := by
    rw [sigmoid_sub_log hp0 hp1, exp_zero, mul_one, show p + (1 - p) = 1 by ring, div_one]
  have hsigL : sigmoid (L - L) = 1 / 2 := by rw [sub_self, sigmoid_zero, one_div]
  have hderiv : ∀ x, deriv (F p s) x = s * x + p - sigmoid (x - L) :=
    fun x => (hasDerivAt_F hp0 hp1 s x).deriv
  have hdiff : Differentiable ℝ (F p s) := fun x => (hasDerivAt_F hp0 hp1 s x).differentiableAt
  -- below `0`, the logistic function lies above the line through its values at `0` and `L`
  have hneg : ∀ x < 0, deriv (F p s) x ≤ 0 := by
    intro x hx
    rw [hderiv]
    have h := convexOn_sigmoid_Iic.slope_mono_adjacent (x := x - L) (y := 0 - L) (z := L - L)
      (by simp only [mem_Iic]; linarith) (by simp) (by linarith) (by linarith)
    rw [hsig0, hsigL] at h
    have e1 : 0 - L - (x - L) = -x := by ring
    have e2 : L - L - (0 - L) = L := by ring
    rw [e1, e2, div_le_div_iff₀ (by linarith) hLpos] at h
    have : (1 / 2 - p) = s * L := by linarith
    rw [this] at h
    nlinarith
  -- between `0` and `L`, it lies below that line
  have hmid : ∀ x ∈ Ioo 0 L, 0 ≤ deriv (F p s) x := by
    intro x hx
    rw [hderiv]
    have hm1 : (0 - L) ∈ Iic (0 : ℝ) := by simp only [mem_Iic]; linarith
    have hm2 : (L - L) ∈ Iic (0 : ℝ) := by simp
    have h := convexOn_sigmoid_Iic.2 hm1 hm2 (div_nonneg (by linarith [hx.2]) hLpos.le)
      (div_nonneg hx.1.le hLpos.le) (by field_simp; ring : (L - x) / L + x / L = 1)
    have e : ((L - x) / L) • (0 - L) + (x / L) • (L - L) = x - L := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e, hsig0, hsigL] at h
    simp only [smul_eq_mul] at h
    have h' : sigmoid (x - L) ≤ p + (1 / 2 - p) * x / L := by
      calc sigmoid (x - L) ≤ (L - x) / L * p + x / L * (1 / 2) := h
        _ = p + (1 / 2 - p) * x / L := by field_simp; ring
    have : (1 / 2 - p) * x / L = s * x := by
      rw [show (1 / 2 - p) = s * L by linarith]; field_simp
    linarith
  have hanti : AntitoneOn (F p s) (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    intro x hx; rw [interior_Iic] at hx; exact hneg x hx
  have hmono : MonotoneOn (F p s) (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    intro x hx; rw [interior_Icc] at hx; exact hmid x hx
  have hle : ∀ x ≤ L, 0 ≤ F p s x := by
    intro x hx
    rcases le_total x 0 with h0 | h0
    · have := hanti (mem_Iic.2 h0) (mem_Iic.2 le_rfl) h0
      rwa [F_zero] at this
    · have := hmono (left_mem_Icc.2 hLpos.le) ⟨h0, hx⟩ h0
      rwa [F_zero] at this
  rcases le_total t L with ht | ht
  · exact hle t ht
  · rw [← F_symm hp0 hp1 hs t]
    exact hle _ (by linarith)

private lemma F_two_log (hp0 : 0 < p) (hp1 : p < 1) {s : ℝ}
    (hs : s * (2 * Real.log ((1 - p) / p)) = 1 - 2 * p) :
    F p s (2 * Real.log ((1 - p) / p)) = 0 := by
  have := F_symm hp0 hp1 hs 0
  rwa [sub_zero, F_zero] at this

end Small

/-! ### All parameters -/

section General

variable {p : ℝ}

private lemma M_symm (p t : ℝ) : M p t = M (1 - p) (-t) := by
  unfold M; ring_nf

private lemma proxy_ne (h : p ≠ 1 / 2) :
    bernoulliProxy p = (1 - 2 * p) / (2 * Real.log ((1 - p) / p)) := by
  rw [bernoulliProxy]
  split_ifs with h'
  · exact absurd h' h
  · rfl

private lemma proxy_symm (p : ℝ) : bernoulliProxy (1 - p) = bernoulliProxy p := by
  by_cases h : p = 1 / 2
  · subst h; norm_num
  · have h' : 1 - p ≠ 1 / 2 := fun h'' => h (by linarith)
    rw [proxy_ne h, proxy_ne h', sub_sub_cancel, show 1 - 2 * (1 - p) = -(1 - 2 * p) by ring,
      show p / (1 - p) = ((1 - p) / p)⁻¹ by rw [inv_div], Real.log_inv]
    ring

private lemma proxy_small (h : p < 1 / 2) :
    bernoulliProxy p = (1 - 2 * p) / (2 * Real.log ((1 - p) / p)) := proxy_ne h.ne

private lemma log_ratio_pos (hp0 : 0 < p) (h : p < 1 / 2) : 0 < Real.log ((1 - p) / p) :=
  Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)

private lemma proxy_mul_small (hp0 : 0 < p) (h : p < 1 / 2) :
    bernoulliProxy p * (2 * Real.log ((1 - p) / p)) = 1 - 2 * p := by
  rw [proxy_small h]
  have := (log_ratio_pos hp0 h).ne'
  field_simp

private lemma proxy_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ bernoulliProxy p := by
  rcases lt_trichotomy p (1 / 2) with h | h | h
  · rcases hp0.eq_or_lt with h0 | h0
    · subst h0; simp [bernoulliProxy]
    · rw [proxy_small h]
      exact div_nonneg (by linarith) (by linarith [log_ratio_pos h0 h])
  · subst h; norm_num [bernoulliProxy]
  · rw [← proxy_symm]
    rcases hp1.eq_or_lt with h1 | h1
    · subst h1; simp [bernoulliProxy]
    · have hq0 : 0 < 1 - p := by linarith
      have hq : 1 - p < 1 / 2 := by linarith
      have := log_ratio_pos hq0 hq
      rw [proxy_small hq]
      exact div_nonneg (by linarith) (by linarith)

-- The bound for `0 < p < 1/2`.
private lemma M_le_small (hp0 : 0 < p) (h : p < 1 / 2) (t : ℝ) :
    M p t ≤ exp (bernoulliProxy p * t ^ 2 / 2) := by
  rw [M_le_iff hp0 (by linarith), proxy_small h]
  exact F_nonneg_small hp0 h t

private lemma M_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    M p t ≤ exp (bernoulliProxy p * t ^ 2 / 2) := by
  rcases lt_trichotomy p (1 / 2) with h | h | h
  · rcases hp0.eq_or_lt with h0 | h0
    · subst h0; simp [M, bernoulliProxy]
    · exact M_le_small h0 h t
  · subst h
    have hc := cosh_le_exp_half_sq (t / 2)
    rw [cosh_eq] at hc
    unfold M
    rw [show bernoulliProxy (1 / 2) = 1 / 4 by simp [bernoulliProxy]]
    convert hc using 1
    · ring_nf
    · ring_nf
  · rcases hp1.eq_or_lt with h1 | h1
    · subst h1; simp [M, bernoulliProxy]
    · rw [M_symm, ← proxy_symm, show t ^ 2 = (-t) ^ 2 by ring]
      exact M_le_small (by linarith) (by linarith) (-t)

-- Equality at `t = 2 log ((1 - p) / p)` for `p ≠ 1/2`.
private lemma M_eq_two_log (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    M p (2 * Real.log ((1 - p) / p)) =
      exp (bernoulliProxy p * (2 * Real.log ((1 - p) / p)) ^ 2 / 2) := by
  rcases lt_or_gt_of_ne hp with h | h
  · rw [M_eq_iff hp0 hp1]
    exact F_two_log hp0 hp1 (proxy_mul_small hp0 h)
  · have hq0 : 0 < 1 - p := by linarith
    have hq : 1 - p < 1 / 2 := by linarith
    have e : 2 * Real.log ((1 - p) / p) = -(2 * Real.log ((1 - (1 - p)) / (1 - p))) := by
      rw [sub_sub_cancel, show p / (1 - p) = ((1 - p) / p)⁻¹ by rw [inv_div], Real.log_inv]
      ring
    rw [M_symm, ← proxy_symm, e, neg_neg, neg_sq, M_eq_iff hq0 (by linarith)]
    exact F_two_log hq0 (by linarith) (proxy_mul_small hq0 hq)

-- A Gaussian bound on the exponential moments is at least the variance `p (1 - p)`.
private lemma variance_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : ℝ}
    (hc : ∀ t, M p t ≤ exp (c * t ^ 2 / 2)) : p * (1 - p) ≤ c := by
  -- `cosh x ≥ 1 + x² / 2`
  have hcosh : ∀ x : ℝ, 1 + x ^ 2 / 2 ≤ cosh x := fun x => by
    have hle := sum_le_hasSum (Finset.range 2)
      (fun k _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (hasSum_cosh x)
    norm_num [Finset.sum_range_succ] at hle
    linarith
  -- the symmetrized moments are at least `2 + p (1 - p) t²`
  have hlow : ∀ t, 2 + p * (1 - p) * t ^ 2 ≤ M p t + M p (-t) := fun t => by
    have h1 := hcosh (t * (1 - p))
    have h2 := hcosh (t * p)
    rw [cosh_eq] at h1 h2
    unfold M
    have hq : 0 ≤ 1 - p := by linarith
    simp only [neg_mul, neg_neg]
    have e1 := mul_le_mul_of_nonneg_left h1 hp0
    have e2 := mul_le_mul_of_nonneg_left h2 hq
    nlinarith
  by_contra hlt
  push Not at hlt
  set δ := p * (1 - p) - c with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set u := min (1 / (|c| + 1)) (δ / (c ^ 2 + 1)) with hu
  have hupos : 0 < u := lt_min (by positivity) (div_pos hδpos (by positivity))
  have hu1 : u ≤ 1 / (|c| + 1) := min_le_left _ _
  have hu2 : u ≤ δ / (c ^ 2 + 1) := min_le_right _ _
  set t := Real.sqrt u with ht
  have ht2 : t ^ 2 = u := Real.sq_sqrt hupos.le
  have hsmall : |c * t ^ 2 / 2| ≤ 1 := by
    rw [ht2, abs_div, abs_mul, abs_of_pos hupos, abs_two]
    have : |c| * u ≤ 1 := by
      calc |c| * u ≤ |c| * (1 / (|c| + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hexp := abs_exp_sub_one_sub_id_le hsmall
  have hup : exp (c * t ^ 2 / 2) ≤ 1 + c * t ^ 2 / 2 + (c * t ^ 2 / 2) ^ 2 := by
    have := (abs_le.1 hexp).2; linarith
  have h1 := hc t
  have h2 := hc (-t)
  rw [neg_sq] at h2
  have hl := hlow t
  rw [ht2] at hup hl h1 h2
  -- `p (1 - p) u ≤ c u + c² u² / 2`, so `δ ≤ c² u / 2 < δ`
  have key : p * (1 - p) * u ≤ c * u + c ^ 2 * u ^ 2 / 2 := by nlinarith [h1, h2, hup, hl]
  have key2 : δ ≤ c ^ 2 * u / 2 := by
    have : δ * u ≤ c ^ 2 * u / 2 * u := by rw [hδ]; nlinarith
    exact le_of_mul_le_mul_right this hupos
  have key3 : c ^ 2 * u ≤ δ * c ^ 2 / (c ^ 2 + 1) := by
    calc c ^ 2 * u ≤ c ^ 2 * (δ / (c ^ 2 + 1)) := by gcongr
      _ = δ * c ^ 2 / (c ^ 2 + 1) := by ring
  have key4 : δ * c ^ 2 / (c ^ 2 + 1) < δ * 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg c]
  linarith

-- The rare-event inequality `2 p log p ≤ log (1 - p)` for `0 ≤ p ≤ 1/2`.
private lemma two_mul_log_le (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    2 * p * Real.log p ≤ Real.log (1 - p) := by
  have ha : 0 ≤ 1 - 2 * p := by linarith
  have hb : 0 ≤ 2 * p := by linarith
  have hab : 1 - 2 * p + 2 * p = 1 := by ring
  -- `x log x` lies below its chord between `0` and `1/2`
  have h1 := Real.convexOn_mul_log.2 (mem_Ici.2 le_rfl) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
    ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, zero_mul] at h1
  rw [show 2 * p * (1 / 2) = p by ring, one_div, Real.log_inv] at h1
  -- `exp` lies below its chord between `0` and `-log 2`
  have h2 := convexOn_exp.2 (mem_univ 0) (mem_univ (-Real.log 2)) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, exp_neg,
    exp_log (by norm_num : (0 : ℝ) < 2)] at h2
  have h3 : 2 * p * -Real.log 2 ≤ Real.log (1 - p) := by
    rw [← Real.log_exp (2 * p * -Real.log 2)]
    exact Real.log_le_log (exp_pos _) (by linarith)
  nlinarith

end General

/-! ### The theorems -/

variable {p : ℝ}

/-- **The exponential moments of a centred Bernoulli variable of parameter $p \in [0, 1]$ are at
most $e^{\sigma^2 t^2/2}$ with $\sigma^2 = (1 - 2p)/(2 \log((1 - p)/p))$, and $1/4$ for $p = 1/2$.**
For $0 \le p \le 1$ let $\sigma^2(p) = (1 - 2p)/(2 \log((1 - p)/p))$ for $p \ne 1/2$ and
$\sigma^2(1/2) = 1/4$; at $p = 0$ and $p = 1$ the formula gives $\sigma^2 = 0$, by the convention
that a division by $0$ gives $0$ and $\log 0 = 0$. Then:

1. $\sigma^2(p) \ge 0$;
2. for every real $t$, $p\, e^{t(1 - p)} + (1 - p)\, e^{-tp} \le e^{\sigma^2(p) t^2/2}$.

The left side is the mean of $e^{t(X - p)}$ for a variable $X$ that takes the value $1$ with
probability $p$ and $0$ otherwise. At $p = 0$ and $p = 1$ both sides are $1$.

Source: derived here. Background: M. Kearns and L. Saul, *Large deviation methods for approximate
probabilistic inference*, UAI 1998 (not read; unverified). -/
theorem mgf_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernoulliProxy p ∧ ∀ t : ℝ,
      p * exp (t * (1 - p)) + (1 - p) * exp (-(t * p)) ≤ exp (bernoulliProxy p * t ^ 2 / 2) :=
  ⟨proxy_nonneg hp0 hp1, M_le hp0 hp1⟩

/-- **No smaller variance proxy works: for $0 < p < 1$ every Gaussian bound on the exponential
moments has a variance at least $\sigma^2(p)$, and for $p \ne 1/2$ there is equality at
$t = 2\log((1 - p)/p)$.** Let $0 < p < 1$ and let $\sigma^2(p) = (1 - 2p)/(2 \log((1 - p)/p))$ for
$p \ne 1/2$, $\sigma^2(1/2) = 1/4$. Then:

1. if $p \ne 1/2$ and $t = 2 \log((1 - p)/p)$, then
   $p\, e^{t(1 - p)} + (1 - p)\, e^{-tp} = e^{\sigma^2(p) t^2/2}$;
2. if $p\, e^{t(1 - p)} + (1 - p)\, e^{-tp} \le e^{c t^2/2}$ for every real $t$, then
   $\sigma^2(p) \le c$.

Source: derived here. Background: M. Kearns and L. Saul, *Large deviation methods for approximate
probabilistic inference*, UAI 1998 (not read; unverified). -/
theorem bernoulliProxy_le_of_mgf_le (hp0 : 0 < p) (hp1 : p < 1) :
    (p ≠ 1 / 2 →
      p * exp (2 * Real.log ((1 - p) / p) * (1 - p)) +
          (1 - p) * exp (-(2 * Real.log ((1 - p) / p) * p)) =
        exp (bernoulliProxy p * (2 * Real.log ((1 - p) / p)) ^ 2 / 2)) ∧
    ∀ c : ℝ, (∀ t : ℝ, p * exp (t * (1 - p)) + (1 - p) * exp (-(t * p)) ≤ exp (c * t ^ 2 / 2)) →
      bernoulliProxy p ≤ c := by
  refine ⟨fun hp => M_eq_two_log hp0 hp1 hp, fun c hc => ?_⟩
  by_cases hp : p = 1 / 2
  · have := variance_le hp0.le hp1.le hc
    rw [hp] at this ⊢
    rw [show bernoulliProxy (1 / 2) = 1 / 4 by simp [bernoulliProxy]]
    linarith
  · set t := 2 * Real.log ((1 - p) / p) with htdef
    have hq : 0 < (1 - p) / p := div_pos (by linarith) hp0
    have hne : (1 - p) / p ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq hp0.ne'] at h; exact hp (by linarith)
    have ht : t ≠ 0 := mul_ne_zero two_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hq hne)
    have h := hc t
    have heq : M p t = exp (bernoulliProxy p * t ^ 2 / 2) := M_eq_two_log hp0 hp1 hp
    unfold M at heq
    rw [heq, exp_le_exp] at h
    have ht2 : 0 < t ^ 2 := by positivity
    nlinarith

/-- **For $0 < p < 1$ the best proxy lies between the variance $p(1 - p)$ and $1/4$, is at most
$1/(2\log(1/p))$ for $p \le 1/2$, and is equivalent to it as $p \to 0$.** Let
$\sigma^2(p) = (1 - 2p)/(2 \log((1 - p)/p))$ for $p \ne 1/2$ and $\sigma^2(1/2) = 1/4$. Then:

1. for $0 < p < 1$, $p(1 - p) \le \sigma^2(p) \le 1/4$;
2. for $0 < p \le 1/2$, $\sigma^2(p) \le 1/(2 \log(1/p))$;
3. $2 \log(1/p)\, \sigma^2(p)$ tends to $1$ as $p$ tends to $0$ from above.

Source: derived here. Background: M. Kearns and L. Saul, *Large deviation methods for approximate
probabilistic inference*, UAI 1998 (not read; unverified). -/
theorem bernoulliProxy_bounds :
    (∀ p : ℝ, 0 < p → p < 1 → p * (1 - p) ≤ bernoulliProxy p ∧ bernoulliProxy p ≤ 1 / 4) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 / 2 → bernoulliProxy p ≤ 1 / (2 * Real.log (1 / p))) ∧
    Tendsto (fun p => 2 * Real.log (1 / p) * bernoulliProxy p) (𝓝[>] 0) (𝓝 1) := by
  -- the bound `1/4` for `p < 1/2`
  have hquarter : ∀ p : ℝ, 0 < p → p < 1 / 2 → bernoulliProxy p ≤ 1 / 4 := by
    intro p hp0 hp
    have hx0 : 0 ≤ 1 - 2 * p := by linarith
    have hx1 : 1 - 2 * p < 1 := by linarith
    have hart := Real.add_pow_three_div_three_le_artanh hx0 hx1
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩,
      show (1 + (1 - 2 * p)) / (1 - (1 - 2 * p)) = (1 - p) / p by field_simp; ring] at hart
    have hL := log_ratio_pos hp0 hp
    rw [proxy_small hp, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx0 3]
  refine ⟨fun p hp0 hp1 => ⟨variance_le hp0.le hp1.le (M_le hp0.le hp1.le), ?_⟩,
    fun p hp0 hp => ?_, ?_⟩
  · rcases lt_trichotomy p (1 / 2) with h | h | h
    · exact hquarter p hp0 h
    · subst h; norm_num [bernoulliProxy]
    · rw [← proxy_symm]; exact hquarter (1 - p) (by linarith) (by linarith)
  · have hlog2 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
    rcases hp.lt_or_eq with h | h
    · have hL := log_ratio_pos hp0 h
      have hl : 0 < Real.log (1 / p) := by
        rw [one_div, Real.log_inv]; linarith [Real.log_neg hp0 (by linarith : p < 1)]
      rw [proxy_small h, div_le_div_iff₀ (by linarith) (by linarith)]
      have key := two_mul_log_le hp0.le hp
      rw [one_div, Real.log_inv, Real.log_div (by linarith) hp0.ne']
      nlinarith
    · subst h
      rw [show bernoulliProxy (1 / 2) = 1 / 4 by simp [bernoulliProxy], one_div_one_div,
        div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · -- near `0`, the product is `(1 - 2p) / (1 + log (1 - p) / log (1 / p))`
    have hev : (fun p => (1 - 2 * p) / (1 + Real.log (1 - p) * (Real.log (1 / p))⁻¹)) =ᶠ[𝓝[>] 0]
        fun p => 2 * Real.log (1 / p) * bernoulliProxy p := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
      have hl : 0 < Real.log (1 / p) := by
        rw [one_div, Real.log_inv]; linarith [Real.log_neg hp.1 (by linarith [hp.2] : p < 1)]
      have hL := log_ratio_pos hp.1 hp.2
      rw [proxy_small hp.2]
      have hsum : Real.log ((1 - p) / p) = Real.log (1 - p) + Real.log (1 / p) := by
        rw [div_eq_mul_one_div, Real.log_mul (by linarith [hp.2]) (by simp [hp.1.ne'])]
      rw [hsum] at hL ⊢
      field_simp
      rw [add_comm (Real.log (1 / p)), mul_div_assoc, div_self hL.ne', mul_one]
    refine Tendsto.congr' hev ?_
    have hinv : Tendsto (fun p => (Real.log (1 / p))⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun p => Real.log (1 / p)) (𝓝[>] 0) atTop := by
        refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        simp [one_div, Real.log_inv]
      exact tendsto_inv_atTop_zero.comp this
    have hlog : Tendsto (fun p => Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun p : ℝ => Real.log (1 - p)) (𝓝 0) (𝓝 (Real.log (1 - 0))) :=
        ((continuous_const.sub continuous_id).tendsto 0).log (by norm_num)
      simpa using this.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun p : ℝ => 1 - 2 * p) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun p : ℝ => 1 - 2 * p) (𝓝 0) (𝓝 (1 - 2 * 0)) :=
        (continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have := hnum.div (tendsto_const_nhds.add (hlog.mul hinv)) (by norm_num : (1 : ℝ) + 0 * 0 ≠ 0)
    rw [show (1 : ℝ) / (1 + 0 * 0) = 1 by norm_num] at this
    exact this

/-! ### Random variables with values `0` and `1` -/

section RandomVariables

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **A random variable with values $0$ and $1$, centred at the probability $p$ of the value $1$, is
sub-Gaussian with the variance proxy $\sigma^2(p) = (1 - 2p)/(2 \log((1 - p)/p))$, and $1/4$ for
$p = 1/2$.** Let $X$ be a measurable random variable on a probability space that takes the values
$0$ and $1$ almost surely, and let $p$ be the probability that $X = 1$. Then for every real $t$,
$e^{t(X - p)}$ is integrable and its mean is at most $e^{\sigma^2(p) t^2/2}$. At $p = 0$ and $p = 1$
the proxy is $0$.

Source: derived here. Background: M. Kearns and L. Saul, *Large deviation methods for approximate
probabilistic inference*, UAI 1998 (not read; unverified). -/
theorem hasSubgaussianMGF_sub [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (h01 : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) :
    HasSubgaussianMGF (fun ω => X ω - μ.real {ω | X ω = 1})
      (bernoulliProxy (μ.real {ω | X ω = 1})).toNNReal μ := by
  set q := μ.real {ω | X ω = 1} with hq
  set A := {ω | X ω = 1} with hA
  have hAm : MeasurableSet A := hX (measurableSet_singleton 1)
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  -- `exp (t (X - q))` takes two values
  have hae : ∀ t : ℝ, (fun ω => exp (t * (X ω - q))) =ᵐ[μ]
      fun ω => A.indicator (fun _ => exp (t * (1 - q))) ω +
        Aᶜ.indicator (fun _ => exp (-(t * q))) ω := fun t => by
    filter_upwards [h01] with ω h
    rcases h with h | h
    · have hω : ω ∉ A := by simp [hA, h]
      rw [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), h, zero_add]
      ring_nf
    · have hω : ω ∈ A := by simp [hA, h]
      rw [indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.2 hω), h, add_zero]
  have hint : ∀ t : ℝ, Integrable (fun ω => A.indicator (fun _ => exp (t * (1 - q))) ω +
      Aᶜ.indicator (fun _ => exp (-(t * q))) ω) μ := fun t =>
    ((integrable_const _).indicator hAm).add ((integrable_const _).indicator hAm.compl)
  refine ⟨fun t => (hint t).congr (hae t).symm, fun t => ?_⟩
  rw [mgf, integral_congr_ae (hae t), integral_add ((integrable_const _).indicator hAm)
    ((integrable_const _).indicator hAm.compl), integral_indicator_const _ hAm,
    integral_indicator_const _ hAm.compl, probReal_compl_eq_one_sub hAm, smul_eq_mul,
    smul_eq_mul, Real.coe_toNNReal _ (proxy_nonneg hq0 hq1)]
  have := M_le hq0 hq1 t
  unfold M at this
  linarith

/-- **For $t \ge 0$ the number of successes among $n$ independent trials of probability $p$ is at
least $n(p + t)$, or at most $n(p - t)$, with probability at most $\exp(-nt^2/(2\sigma^2))$ each.**
Let $X_0, X_1, \dots$ be independent measurable random variables on a probability space, each
taking the values $0$ and $1$ almost surely, with the same probability $p$ of the value $1$, and
let $\sigma^2 = (1 - 2p)/(2 \log((1 - p)/p))$ for $p \ne 1/2$ and $\sigma^2 = 1/4$ for $p = 1/2$.
Then for every $n$ and every $t \ge 0$:

1. the probability that $\sum_{i < n} X_i \ge n(p + t)$ is at most $\exp(-n t^2/(2\sigma^2))$;
2. the probability that $\sum_{i < n} X_i \le n(p - t)$ is at most $\exp(-n t^2/(2\sigma^2))$.

At $p = 0$ and $p = 1$, where $\sigma^2 = 0$, the bound is read as $\exp(0) = 1$ by the convention
that a division by $0$ gives $0$, and it is trivial.

Source: derived here. Background: M. Kearns and L. Saul, *Large deviation methods for approximate
probabilistic inference*, UAI 1998 (not read; unverified). -/
theorem measure_sum_ge_le [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hp : ∀ i, μ.real {ω | X i ω = 1} = p) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | n * (p + t) ≤ ∑ i ∈ Finset.range n, X i ω} ≤
      exp (-(n * t ^ 2) / (2 * bernoulliProxy p)) ∧
    μ.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ n * (p - t)} ≤
      exp (-(n * t ^ 2) / (2 * bernoulliProxy p)) := by
  have hp0 : 0 ≤ p := by rw [← hp 0]; exact measureReal_nonneg
  have hp1 : p ≤ 1 := by rw [← hp 0]; exact measureReal_le_one
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => X i ω - p) (bernoulliProxy p).toNNReal μ :=
    fun i => by simpa [hp i] using hasSubgaussianMGF_sub (hX i) (h01 i)
  have hc : ((bernoulliProxy p).toNNReal : ℝ) = bernoulliProxy p :=
    Real.coe_toNNReal _ (proxy_nonneg hp0 hp1)
  have hnt : 0 ≤ n * t := mul_nonneg (Nat.cast_nonneg n) ht
  -- the exponent of Mathlib's bound is that of the statement
  have hexp : -(n * t) ^ 2 / (2 * n * bernoulliProxy p) =
      -(n * t ^ 2) / (2 * bernoulliProxy p) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hn : (n : ℝ) ≠ 0 := by positivity
      rw [show (n * t) ^ 2 = n * (n * t ^ 2) by ring, show 2 * (n : ℝ) * bernoulliProxy p =
        n * (2 * bernoulliProxy p) by ring, neg_div, neg_div, mul_div_mul_left _ _ hn]
  have hsum : ∀ ω, ∑ i ∈ Finset.range n, (X i ω - p) = ∑ i ∈ Finset.range n, X i ω - n * p :=
    fun ω => by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  constructor
  · have hind' : iIndepFun (fun i ω => X i ω - p) μ :=
      hind.comp (fun _ x => x - p) fun _ => measurable_id.sub_const p
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hind'
      (fun i _ => hsub i) hnt
    rw [hc, hexp] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext ω
    simp only [mem_ofPred_eq, hsum]
    constructor <;> intro h' <;> linarith
  · have hind' : iIndepFun (fun i ω => -(X i ω - p)) μ :=
      hind.comp (fun _ x => -(x - p)) fun _ => (measurable_id.sub_const p).neg
    have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hind'
      (fun i _ => (hsub i).neg) hnt
    rw [hc, hexp] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Finset.sum_neg_distrib, hsum]
    constructor <;> intro h' <;> linarith

end RandomVariables

end MathlibExt.Probability.BernoulliSubGaussian
