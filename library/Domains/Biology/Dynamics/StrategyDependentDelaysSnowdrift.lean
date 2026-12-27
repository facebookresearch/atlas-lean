/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StrategyDependentDelays
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Snowdrift-type games with strategy-dependent time delays

For the replicator dynamics with strategy-dependent time delays `τ_C ≠ τ_D` of
`Domains.Biology.Dynamics.StrategyDependentDelays`, take a game with positive payoffs `a, b, c, d`
of Snowdrift type, `a < c` and `d < b`, whose undelayed mixed equilibrium is
`x* = (b - d) / (b - d + c - a) ∈ (0, 1)`. The interior stationary frequencies are the zeros in
`(0, 1)` of the stationary-state function `F` (`stationaryFunction`), and the growth rate there is
`λ(x) = (τ_C - τ_D)⁻¹ log (U_C(x) / U_D(x))` (`growthRate`), with `U_C(x) = a x + b (1 - x)` and
`U_D(x) = c x + d (1 - x)`.

## Main results

* `snowdrift_stationaryFrequency`: with delays `τ_C, τ_D ≥ 0`,
  1. a frequency `x̄ ∈ (0, 1)` with `λ(x̄) > 0` lies below `x*` when `τ_C > τ_D` and above it when
     `τ_C < τ_D`;
  2. for `τ_C > τ_D`, `F(1) > 0` exactly when `a < 1` and `u > u*`, where
     `u = (a / c)^{τ_C / (τ_C - τ_D)} ∈ (0, 1)` and `u* = a τ_C / W₀(a τ_C e^{τ_C})` with `W₀` the
     principal branch of the Lambert function, and `F(1) < 0` when `a ≥ 1`; and `F` has a zero in
     `(0, 1)` whenever `F(0)` and `F(1)` have opposite signs;
  3. if moreover `a < d < c`, `d < a < b`, `a = b` or `c = d`, then `F` is strictly decreasing on
     `[0, 1]` when `τ_C > τ_D` and strictly increasing when `τ_C < τ_D`, so there is at most one
     interior stationary frequency, and exactly one when `F(0) F(1) < 0`.

## Implementation notes

Item 1 uses only the sign of `λ(x̄)`, so it holds for every `x̄ ∈ (0, 1)` with `λ(x̄) > 0`,
stationary or not. For item 2, `F(1) = τ_C⁻¹ log u + 1 - a / u`, which increases strictly in
`u > 0` and vanishes at `u*` by the Lambert equation `W₀(y) e^{W₀(y)} = y`
(`MetaMathlibExt.lambertW_mul_exp`).
For item 3, the ratio `U_C / U_D` decreases strictly on `[0, 1]` because `a d < b c`, so `λ` is
strictly monotone, and `F = λ + 1 - U_D e^{-λ τ_D} = λ + 1 - U_C e^{-λ τ_C}`
(`stationaryFunction_eq`, `payoff_mul_exp_eq`). For `τ_C > τ_D` the first form works when `c ≥ d`,
for `τ_C < τ_D` the second when `a ≤ b`, and each of the four orderings gives both. The stationary
frequencies are the zeros of `F` by `isStationaryFrequency_iff`.

## References

* [J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time
  delays*][miekisz2021delays]
* [J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*,
  Physical Review E 103 (2021), 012414 (not read)][miekisz2021delaysPRE]
-/

@[expose] public section

open Set
open MetaMathlibExt (lambertW lambertW_mul_exp)

namespace Domains.Biology.Dynamics.StrategyDependentDelays

variable {a b c d τC τD : ℝ}

-- The average payoffs are positive on `[0, 1]` when both payoffs are.
private theorem payoff_pos_of_mem_Icc {u v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : x ∈ Icc 0 1) :
    0 < payoff u v x := by
  unfold payoff
  have hm := lt_min hu hv
  nlinarith [mul_nonneg (sub_nonneg.2 (min_le_left u v)) hx.1,
    mul_nonneg (sub_nonneg.2 (min_le_right u v)) (sub_nonneg.2 hx.2)]

-- `a d < b c` for positive payoffs with `a < c` and `d < b`.
private theorem mul_lt_mul_of_snowdrift (ha : 0 < a) (hd : 0 < d) (hac : a < c) (hdb : d < b) :
    a * d < b * c := by
  nlinarith

-- The ratio `U_C / U_D` decreases strictly on `[0, 1]` when `a d < b c`.
private theorem payoff_div_payoff_lt (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (had : a * d < b * c) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    payoff a b y / payoff c d y < payoff a b x / payoff c d x := by
  have hCx := payoff_pos_of_mem_Icc ha hb hx
  have hDx := payoff_pos_of_mem_Icc hc hd hx
  have hDy := payoff_pos_of_mem_Icc hc hd hy
  rw [div_lt_div_iff₀ hDy hDx]
  have key : payoff a b x * payoff c d y - payoff a b y * payoff c d x =
      (b * c - a * d) * (y - x) := by
    unfold payoff; ring
  nlinarith [mul_pos (sub_pos.2 had) (sub_pos.2 hxy)]

-- The growth rate decreases strictly on `[0, 1]` when `τ_C > τ_D`.
private theorem growthRate_strictAntiOn (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (had : a * d < b * c) (hτ : τD < τC) :
    StrictAntiOn (growthRate a b c d τC τD) (Icc 0 1) := by
  intro x hx y hy hxy
  have hs : 0 < 1 / (τC - τD) := one_div_pos.2 (sub_pos.2 hτ)
  have hpos := div_pos (payoff_pos_of_mem_Icc ha hb hy) (payoff_pos_of_mem_Icc hc hd hy)
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log hpos (payoff_div_payoff_lt ha hb hc hd had hx hy hxy)) hs

-- The growth rate increases strictly on `[0, 1]` when `τ_C < τ_D`.
private theorem growthRate_strictMonoOn (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (had : a * d < b * c) (hτ : τC < τD) :
    StrictMonoOn (growthRate a b c d τC τD) (Icc 0 1) := by
  intro x hx y hy hxy
  have hs : 1 / (τC - τD) < 0 := one_div_neg.2 (sub_neg.2 hτ)
  have hpos := div_pos (payoff_pos_of_mem_Icc ha hb hy) (payoff_pos_of_mem_Icc hc hd hy)
  exact mul_lt_mul_of_neg_left
    (Real.log_lt_log hpos (payoff_div_payoff_lt ha hb hc hd had hx hy hxy)) hs

-- The stationary-state function is continuous on `[0, 1]` for positive payoffs.
private theorem continuousOn_stationaryFunction (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : ContinuousOn (stationaryFunction a b c d τC τD) (Icc 0 1) := by
  intro x hx
  have hC := payoff_pos_of_mem_Icc ha hb hx
  have hD := payoff_pos_of_mem_Icc hc hd hx
  have hpC : Continuous (payoff a b) := by unfold payoff; fun_prop
  have hpD : Continuous (payoff c d) := by unfold payoff; fun_prop
  refine ContinuousAt.continuousWithinAt ?_
  unfold stationaryFunction
  refine ((continuousAt_const.mul ((hpC.continuousAt.div hpD.continuousAt hD.ne').log
    (div_pos hC hD).ne')).add continuousAt_const).sub
      ((hpD.continuousAt.rpow_const (Or.inl hD.ne')).div (hpC.continuousAt.rpow_const
        (Or.inl hC.ne')) (Real.rpow_pos_of_pos hC _).ne')

-- A zero of `F` in `(0, 1)` when `F(0)` and `F(1)` have opposite signs.
private theorem exists_stationaryFunction_eq_zero (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d)
    (h : stationaryFunction a b c d τC τD 0 * stationaryFunction a b c d τC τD 1 < 0) :
    ∃ x ∈ Ioo (0 : ℝ) 1, stationaryFunction a b c d τC τD x = 0 := by
  have hcont := continuousOn_stationaryFunction (τC := τC) (τD := τD) ha hb hc hd
  rcases mul_neg_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact intermediate_value_Ioo' zero_le_one hcont ⟨h1, h0⟩
  · exact intermediate_value_Ioo zero_le_one hcont ⟨h0, h1⟩

-- `F(1) = τ_C⁻¹ log u + 1 - a / u` with `u = (a / c)^{τ_C / (τ_C - τ_D)}`, for `τ_C > τ_D ≥ 0`.
private theorem stationaryFunction_one (ha : 0 < a) (hc : 0 < c) (hτD : 0 ≤ τD) (hτ : τD < τC) :
    stationaryFunction a b c d τC τD 1 =
      Real.log ((a / c) ^ (τC / (τC - τD))) / τC + 1 - a / (a / c) ^ (τC / (τC - τD)) := by
  have hs : τC - τD ≠ 0 := (sub_pos.2 hτ).ne'
  have hτC : τC ≠ 0 := (lt_of_le_of_lt hτD hτ).ne'
  have hpq : τC / (τC - τD) = τD / (τC - τD) + 1 := by field_simp; ring
  have hC1 : payoff a b 1 = a := by unfold payoff; ring
  have hD1 : payoff c d 1 = c := by unfold payoff; ring
  rw [stationaryFunction, hC1, hD1, Real.log_rpow (div_pos ha hc), Real.div_rpow ha.le hc.le,
    hpq, Real.rpow_add_one ha.ne']
  congr 1
  · rw [← hpq]
    field_simp
  · have hcq : 0 < c ^ (τD / (τC - τD) + 1) := Real.rpow_pos_of_pos hc _
    have haq : 0 < a ^ (τD / (τC - τD)) := Real.rpow_pos_of_pos ha _
    field_simp

-- The function `v ↦ τ_C⁻¹ log v + 1 - a / v` increases strictly on `(0, ∞)`.
private theorem strictMonoOn_logDiv (ha : 0 < a) (hτC : 0 < τC) :
    StrictMonoOn (fun v : ℝ => Real.log v / τC + 1 - a / v) (Ioi 0) := by
  intro x hx y hy hxy
  have h1 : Real.log x / τC < Real.log y / τC :=
    div_lt_div_of_pos_right (Real.log_lt_log hx hxy) hτC
  have h2 : a / y < a / x := div_lt_div_of_pos_left ha hx hxy
  linarith

-- The root `u* = a τ_C / W₀(a τ_C e^{τ_C})` of `v ↦ τ_C⁻¹ log v + 1 - a / v`.
private theorem logDiv_lambertW (ha : 0 < a) (hτC : 0 < τC) :
    0 < a * τC / lambertW (a * τC * Real.exp τC) ∧
      Real.log (a * τC / lambertW (a * τC * Real.exp τC)) / τC + 1 -
        a / (a * τC / lambertW (a * τC * Real.exp τC)) = 0 := by
  set y := a * τC * Real.exp τC with hy
  have hy0 : 0 < y := by positivity
  have hW := lambertW_mul_exp (x := y) (by linarith [Real.exp_pos (-1)])
  set w := lambertW y
  have hw : 0 < w := by
    by_contra hw
    have : w * Real.exp w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hw) (Real.exp_pos w).le
    linarith
  have haτ : 0 < a * τC := mul_pos ha hτC
  refine ⟨div_pos haτ hw, ?_⟩
  -- Taking logarithms in `w e^w = a τ_C e^{τ_C}` gives `log w + w = log (a τ_C) + τ_C`.
  have hlog : Real.log w + w = Real.log (a * τC) + τC := by
    have := congrArg Real.log hW
    rwa [Real.log_mul hw.ne' (Real.exp_pos w).ne', Real.log_exp, hy,
      Real.log_mul haτ.ne' (Real.exp_pos τC).ne', Real.log_exp] at this
  rw [Real.log_div haτ.ne' hw.ne']
  field_simp
  linarith

/-- **Interior stationary frequencies of Snowdrift-type games with strategy-dependent delays.**
Consider the replicator dynamics with strategy-dependent time delays $\tau_C, \tau_D \ge 0$,
$\tau_C \ne \tau_D$, for a game with positive payoffs $a, b$ to $C$ against $C, D$ and $c, d$ to
$D$ against $C, D$, of Snowdrift type: $a < c$ and $d < b$. Let $U_C(x) = a x + b (1 - x)$ and
$U_D(x) = c x + d (1 - x)$, let $x^* = (b - d) / (b - d + c - a)$ be the undelayed mixed
equilibrium, let

$$\lambda(x) = \frac{1}{\tau_C - \tau_D} \log \frac{U_C(x)}{U_D(x)}$$

be the growth rate, and let

$$F(x) = \frac{1}{\tau_C - \tau_D} \log \frac{U_C(x)}{U_D(x)} + 1
  - \frac{U_D(x)^{\tau_C / (\tau_C - \tau_D)}}{U_C(x)^{\tau_D / (\tau_C - \tau_D)}}$$

be the stationary-state function. A frequency $\bar x$ is stationary when some solution of the
dynamics has frequency $\bar x$ at every time $t \ge 0$. Then $0 < x^* < 1$, and:

1. every $\bar x \in (0, 1)$ with $\lambda(\bar x) > 0$ satisfies $\bar x < x^*$ if
   $\tau_C > \tau_D$ and $\bar x > x^*$ if $\tau_C < \tau_D$;
2. if $\tau_C > \tau_D$, let $u = (a / c)^{\tau_C / (\tau_C - \tau_D)}$ and
   $u^* = a \tau_C / W_0(a \tau_C e^{\tau_C})$, with $W_0$ the principal branch of the Lambert
   function; then $0 < u < 1$, $F(1) > 0$ if and only if $a < 1$ and $u > u^*$, and $F(1) < 0$
   whenever $a \ge 1$; for either order of the delays, $F$ has a zero in $(0, 1)$ whenever
   $F(0) F(1) < 0$;
3. if moreover $a < d < c$, $d < a < b$, $a = b$ or $c = d$, then $F$ is strictly decreasing on
   $[0, 1]$ if $\tau_C > \tau_D$ and strictly increasing on $[0, 1]$ if $\tau_C < \tau_D$; there
   is at most one stationary frequency in $(0, 1)$, and exactly one if $F(0) F(1) < 0$.

Source: [J. Miękisz and M. Bodnar, *Evolution of populations with strategy-dependent time delays*
(Appendix, §1: Proposition A.2, Theorem A.3 (A)(i) and its proof, Corollary A.4 (A)(i), Corollary
A.5, Theorem A.6, Corollary A.7, Remark A.8)][miekisz2021delays]. Proposition A.2 is stated there
for a stationary frequency $\bar x \in (0, 1)$, with $\lambda(\bar x)$ its leading eigenvalue;
item 1 is derived here for every $\bar x \in (0, 1)$. Theorem A.3 states the sign of $F(1)$ by
comparing $c$ with the threshold $c^*(a)$ of (A.3), which is stated there with the factor
$a^{-\tau_D / \tau_C}$; its proof reduces $F(1)$ to $\tau_C^{-1} \log u + 1 - a / u$ with root
$u^*$, which gives item 2, and the sentence of the proof that concludes point (i) writes $a > 1$
where the statement has $a < 1$. Corollary A.4 states $F(1) < 0$ for $a \ge 1$ or $c > c^*(a)$,
with the same threshold, and item 2 takes its case $a \ge 1$. Corollary A.5 states the zero for
$F(0) < 0 < F(1)$ and for $F(1) < 0 < F(0)$. Theorem A.6 states that $F$ is
monotonic, decreasing for $\tau_C > \tau_D$ and increasing for $\tau_C < \tau_D$, when $a < d < c$
or $d < a < b$, and Remark A.8 that Theorems A.3 and A.6 then describe completely the existence
of the unique interior stationary state; Corollary A.7 states that $F$ is monotonic with at most
one zero in $[0, 1]$ when $a = b$ or $c = d$. The bounds on $x^*$ and $u$, the strict
monotonicity, its direction when $a = b$ or $c = d$, and the count of stationary frequencies when
$a = b$ or $c = d$ are derived here. -/
theorem snowdrift_stationaryFrequency (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : a < c) (hdb : d < b) (hτC : 0 ≤ τC) (hτD : 0 ≤ τD) (hτ : τC ≠ τD) :
    (0 < (b - d) / (b - d + c - a) ∧ (b - d) / (b - d + c - a) < 1) ∧
      (∀ xbar ∈ Ioo (0 : ℝ) 1, 0 < growthRate a b c d τC τD xbar →
        (τD < τC → xbar < (b - d) / (b - d + c - a)) ∧
          (τC < τD → (b - d) / (b - d + c - a) < xbar)) ∧
      (τD < τC →
        (0 < (a / c) ^ (τC / (τC - τD)) ∧ (a / c) ^ (τC / (τC - τD)) < 1) ∧
          (0 < stationaryFunction a b c d τC τD 1 ↔
            a < 1 ∧ a * τC / lambertW (a * τC * Real.exp τC) < (a / c) ^ (τC / (τC - τD))) ∧
          (1 ≤ a → stationaryFunction a b c d τC τD 1 < 0)) ∧
      (stationaryFunction a b c d τC τD 0 * stationaryFunction a b c d τC τD 1 < 0 →
        ∃ x ∈ Ioo (0 : ℝ) 1, stationaryFunction a b c d τC τD x = 0) ∧
      ((a < d ∧ d < c) ∨ (d < a ∧ a < b) ∨ a = b ∨ c = d →
        (τD < τC → StrictAntiOn (stationaryFunction a b c d τC τD) (Icc 0 1)) ∧
          (τC < τD → StrictMonoOn (stationaryFunction a b c d τC τD) (Icc 0 1)) ∧
          (∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, IsStationaryFrequency a b c d τC τD x →
            IsStationaryFrequency a b c d τC τD y → x = y) ∧
          (stationaryFunction a b c d τC τD 0 * stationaryFunction a b c d τC τD 1 < 0 →
            ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ IsStationaryFrequency a b c d τC τD x)) := by
  have had := mul_lt_mul_of_snowdrift ha hd hac hdb
  have hden : 0 < b - d + c - a := by linarith
  refine ⟨⟨div_pos (by linarith) hden, (div_lt_one hden).2 (by linarith)⟩, ?_, ?_,
    exists_stationaryFunction_eq_zero ha hb hc hd, ?_⟩
  · -- Item 1: the sign of `λ(x̄)` is that of `(τ_C - τ_D) (U_C(x̄) - U_D(x̄))`.
    intro xbar hx hgr
    have hxI : xbar ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hC := payoff_pos_of_mem_Icc ha hb hxI
    have hD := payoff_pos_of_mem_Icc hc hd hxI
    have hdiff : payoff a b xbar - payoff c d xbar = (b - d) - (b - d + c - a) * xbar := by
      unfold payoff; ring
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · have hs : 0 < 1 / (τC - τD) := one_div_pos.2 (sub_pos.2 hlt)
      have hlog : 0 < Real.log (payoff a b xbar / payoff c d xbar) := by
        rw [growthRate] at hgr
        exact pos_of_mul_pos_right hgr hs.le
      have h1 : 1 < payoff a b xbar / payoff c d xbar :=
        (Real.log_pos_iff (div_pos hC hD).le).1 hlog
      rw [one_lt_div hD] at h1
      rw [lt_div_iff₀ hden]
      linarith
    · have hs : 1 / (τC - τD) < 0 := one_div_neg.2 (sub_neg.2 hlt)
      have hlog : Real.log (payoff a b xbar / payoff c d xbar) < 0 := by
        rw [growthRate] at hgr
        by_contra hge
        exact absurd hgr (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hs.le (not_lt.1 hge)))
      have h1 : payoff a b xbar / payoff c d xbar < 1 :=
        (Real.log_neg_iff (div_pos hC hD)).1 hlog
      rw [div_lt_one hD] at h1
      rw [div_lt_iff₀ hden]
      linarith
  · -- Item 2: `F(1) = τ_C⁻¹ log u + 1 - a / u`, which increases strictly in `u` and vanishes at
    -- `u*`.
    intro hlt
    have hτC' : 0 < τC := lt_of_le_of_lt hτD hlt
    have hp : 0 < τC / (τC - τD) := div_pos hτC' (sub_pos.2 hlt)
    have hu0 : 0 < (a / c) ^ (τC / (τC - τD)) := Real.rpow_pos_of_pos (div_pos ha hc) _
    have hu1 : (a / c) ^ (τC / (τC - τD)) < 1 :=
      Real.rpow_lt_one (div_pos ha hc).le ((div_lt_one hc).2 hac) hp
    have hF := stationaryFunction_one (b := b) (d := d) ha hc hτD hlt
    have hmono := strictMonoOn_logDiv ha hτC'
    -- With `a ≥ 1`, `F(1)` is below its value `1 - a ≤ 0` at `u = 1`.
    have hneg : 1 ≤ a → stationaryFunction a b c d τC τD 1 < 0 := by
      intro h1a
      have := hmono (mem_Ioi.2 hu0) (mem_Ioi.2 zero_lt_one) hu1
      simp only [Real.log_one, zero_div, div_one] at this
      rw [hF]
      linarith
    refine ⟨⟨hu0, hu1⟩, ⟨fun hpos => ?_, fun ⟨h1a, hlt'⟩ => ?_⟩, hneg⟩
    · have h1a : a < 1 := by
        by_contra h1a
        exact absurd hpos (not_lt.2 (hneg (not_lt.1 h1a)).le)
      obtain ⟨hs0, hs⟩ := logDiv_lambertW ha hτC'
      refine ⟨h1a, ?_⟩
      rw [hF, ← hs] at hpos
      exact (hmono.lt_iff_lt (mem_Ioi.2 hs0) (mem_Ioi.2 hu0)).1 hpos
    · obtain ⟨hs0, hs⟩ := logDiv_lambertW ha hτC'
      rw [hF, ← hs]
      exact hmono (mem_Ioi.2 hs0) (mem_Ioi.2 hu0) hlt'
  · -- Item 3: strict monotonicity from the two forms of `F`, then the count of zeros.
    intro horder
    have hcd : d ≤ c := by
      rcases horder with ⟨-, h⟩ | ⟨h, -⟩ | h | h
      · exact h.le
      · linarith
      · linarith
      · exact h.symm.le
    have hab : a ≤ b := by
      rcases horder with ⟨h, -⟩ | ⟨-, h⟩ | h | h
      · linarith
      · exact h.le
      · exact h.le
      · linarith
    have hanti : τD < τC → StrictAntiOn (stationaryFunction a b c d τC τD) (Icc 0 1) := by
      intro hlt x hx y hy hxy
      have hgr := growthRate_strictAntiOn ha hb hc hd had hlt hx hy hxy
      rw [stationaryFunction_eq hτ (payoff_pos_of_mem_Icc ha hb hx)
          (payoff_pos_of_mem_Icc hc hd hx),
        stationaryFunction_eq hτ (payoff_pos_of_mem_Icc ha hb hy)
          (payoff_pos_of_mem_Icc hc hd hy)]
      have hU : payoff c d x ≤ payoff c d y := by
        unfold payoff; nlinarith
      have hE : Real.exp (-(growthRate a b c d τC τD x * τD)) ≤
          Real.exp (-(growthRate a b c d τC τD y * τD)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hgr.le hτD))
      have := mul_le_mul hU hE (Real.exp_pos _).le (payoff_pos_of_mem_Icc hc hd hy).le
      linarith
    have hmono : τC < τD → StrictMonoOn (stationaryFunction a b c d τC τD) (Icc 0 1) := by
      intro hlt x hx y hy hxy
      have hgr := growthRate_strictMonoOn ha hb hc hd had hlt hx hy hxy
      rw [stationaryFunction_eq hτ (payoff_pos_of_mem_Icc ha hb hx)
          (payoff_pos_of_mem_Icc hc hd hx),
        stationaryFunction_eq hτ (payoff_pos_of_mem_Icc ha hb hy)
          (payoff_pos_of_mem_Icc hc hd hy),
        ← payoff_mul_exp_eq hτ (payoff_pos_of_mem_Icc ha hb hx) (payoff_pos_of_mem_Icc hc hd hx),
        ← payoff_mul_exp_eq hτ (payoff_pos_of_mem_Icc ha hb hy) (payoff_pos_of_mem_Icc hc hd hy)]
      have hU : payoff a b y ≤ payoff a b x := by
        unfold payoff; nlinarith
      have hE : Real.exp (-(growthRate a b c d τC τD y * τC)) ≤
          Real.exp (-(growthRate a b c d τC τD x * τC)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hgr.le hτC))
      have := mul_le_mul hU hE (Real.exp_pos _).le (payoff_pos_of_mem_Icc ha hb hx).le
      linarith
    have hinj : InjOn (stationaryFunction a b c d τC τD) (Icc 0 1) := by
      rcases lt_or_gt_of_ne hτ with hlt | hlt
      · exact (hmono hlt).injOn
      · exact (hanti hlt).injOn
    -- The stationary frequencies in `(0, 1)` are the zeros of `F` there.
    have hiff : ∀ x ∈ Ioo (0 : ℝ) 1,
        IsStationaryFrequency a b c d τC τD x ↔ stationaryFunction a b c d τC τD x = 0 :=
      fun x hx => isStationaryFrequency_iff hτC hτD hτ hx
        (payoff_pos_of_mem_Icc ha hb (Ioo_subset_Icc_self hx))
        (payoff_pos_of_mem_Icc hc hd (Ioo_subset_Icc_self hx))
    have huniq : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, IsStationaryFrequency a b c d τC τD x →
        IsStationaryFrequency a b c d τC τD y → x = y := fun x hx y hy hsx hsy =>
      hinj (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
        (((hiff x hx).1 hsx).trans ((hiff y hy).1 hsy).symm)
    refine ⟨hanti, hmono, huniq, fun h => ?_⟩
    obtain ⟨x, hx, hFx⟩ := exists_stationaryFunction_eq_zero ha hb hc hd h
    exact ⟨x, ⟨hx, (hiff x hx).2 hFx⟩, fun y ⟨hy, hsy⟩ => huniq y hy x hx hsy ((hiff x hx).2 hFx)⟩

end Domains.Biology.Dynamics.StrategyDependentDelays
