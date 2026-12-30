/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.NumberTheory.Harmonic.Defs
import MathlibExt.Probability.Distributions.BinomialTail
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The time until $n$ of $n + b$ exponential times are over

A task starts $n + b$ independent jobs at once and goes on as soon as $n$ of them are finished;
the $b$ extra jobs are spares. When the running times are independent and exponential with a
common rate $r > 0$, what is the mean waiting time, and how much do the spares save, in waiting
time and in the time during which all $n + b$ machines are taken?

For real values $x_1, \dots, x_{n+b}$ and $n \ge 1$ the waiting time is the $n$-th smallest value
$x_{(n)}$ (`orderStatistic`). Write $H_m = 1 + 1/2 + \dots + 1/m$, with $H_0 = 0$, and
$W(n, b, r) = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$, with $x/0 = 0$.

* `meanWaitingTime n b r`: the number $W(n, b, r)$.
* `waiting_time_eq`: for $n \ge 1$, the times $t$ at which fewer than $n$ of the values are at
  most $t$ form the half-line $t < x_{(n)}$, and its part in $[0, \infty)$ has the length
  $\max(x_{(n)}, 0)$.
* `mean_waiting_time`: for $n \ge 1$ and $n + b$ independent measurable times with the exponential
  law of rate $r > 0$ on a probability space, the mean of the $n$-th smallest is
  $W(n, b, r) = (H_{n+b} - H_b)/r$.
* `log_bounds`: for $r > 0$, $r\,W(n, b, r)$ is at least $\log\frac{n+b+1}{b+1}$, at least
  $\log(n+1)$ for $b = 0$, at most $\log\frac{n+b}{b}$ for $b \ge 1$, and at most
  $\log(1 + 1/\delta)$ when $b \ge \delta n$ with $\delta > 0$.
* `extra_spare`: for $r > 0$, one more spare lowers $W(n, b, r)$ by $\frac{n}{r(b+1)(n+b+1)}$,
  the first spare by $\frac{n}{r(n+1)}$, and for $n \ge 1$ each further spare saves strictly less
  than the one before.
* `machine_time`: for $r > 0$, $(n + b)\,W(n, b, r)$ does not increase with $b$, decreases
  strictly for $n \ge 2$, equals $1/r$ for $n = 1$ and tends to $n/r$ as $b$ grows.

**Reading.** Suppose that a round of training starts $n + b$ answers in parallel, goes on when $n$
of them are ready, and that the times to finish the answers are independent and exponential with a
common rate $r > 0$. Without spares the mean wait $H_n/r$ is at least $\log(n + 1)/r$; with $b \ge
\delta n$ spares, $\delta > 0$, it is at most $\log(1 + 1/\delta)/r$ for every $n$, and with $b = n
\ge 1$ at most $\log 2/r$. Under the same assumptions the mean machine time, $n + b$ times the mean
wait, does not increase with $b$, and it decreases strictly for $n \ge 2$.

**Not claimed:** other laws of the times, machines that start a new answer as soon as one is
finished, or any effect on what is learned.

## References

* A. Rényi, *On the theory of order statistics*, Acta Mathematica Academiae Scientiarum Hungaricae 4
  (1953) (not read; unverified).
* B. A. Alpay and M. M. Desai, *Effects of selection stringency on the outcomes of directed
  evolution*, PLoS ONE 19 (2024) e0311438 (the published version; PubMed Central, PMC11472920),
  Results, section *Diversification can help explore heterogeneous DFEs* (not read; unverified), for
  the case $b = 0$ of the mean.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley
  (1971), Section I.6, Proposition (p. 19) and equations (6.5) (p. 20) and (6.6) (p. 21) (not read;
  unverified), for the mean of the order statistics of independent exponential variables.
-/

@[expose] public section

namespace MathlibExt.Probability.Distributions.ExponentialOrderStatistics

open MeasureTheory ProbabilityTheory Set Filter Topology Finset Real
open MathlibExt.Probability.Statistics.Measurement

/-- **For natural numbers $n$ and $b$ and a real $r$, the number $W(n, b, r)$ is $1/r$ times the sum
of $1/k$ over $k = b + 1, \dots, n + b$.** For natural numbers $n$ and $b$ and a real $r$,

$$W(n, b, r) = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k},$$

with $x/0 = 0$, so $W(n, b, 0) = 0$ and $W(0, b, r) = 0$.

Source: introduced here. -/
noncomputable def meanWaitingTime (n b : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹) / r

/-! ### The waiting time as an order statistic -/

/-- **For $n \ge 1$, $b \ge 0$ and real values $x_1, \dots, x_{n+b}$, the times $t$ at which fewer
than $n$ of the values are at most $t$ are exactly the times below the $n$-th smallest value, and
the nonnegative ones form a set of length the positive part of that value.** Let $n \ge 1$ and
$b \ge 0$ be natural numbers, let $x_1, \dots, x_{n+b}$ be real numbers, let $x_{(n)}$ be the $n$-th
smallest of them, counted with multiplicity, and let
$U = \{t \in \mathbb R : \#\{j : x_j \le t\} < n\}$. Then:

1. $U = \{t : t < x_{(n)}\}$;
2. the Lebesgue measure of $U \cap [0, \infty)$ is $\max(x_{(n)}, 0)$.

Source: derived here. -/
theorem waiting_time_eq {n b : ℕ} (hn : 1 ≤ n) (x : Fin (n + b) → ℝ) :
    {t : ℝ | (univ.filter fun j => x j ≤ t).card < n} =
        Iio (orderStatistic x ⟨n - 1, by omega⟩) ∧
      volume (Ici 0 ∩ {t : ℝ | (univ.filter fun j => x j ≤ t).card < n}) =
        ENNReal.ofReal (orderStatistic x ⟨n - 1, by omega⟩) := by
  have hset : {t : ℝ | (univ.filter fun j => x j ≤ t).card < n} =
      Iio (orderStatistic x ⟨n - 1, by omega⟩) := by
    ext t
    have h := orderStatistic_le_iff x ⟨n - 1, by omega⟩ t
    simp only [Nat.sub_add_cancel hn] at h
    simp only [mem_ofPred_eq, Set.mem_Iio]
    rw [← not_le, ← not_le, h]
  refine ⟨hset, ?_⟩
  rw [hset, Ici_inter_Iio, Real.volume_Ico, sub_zero]

/-! ### The mean waiting time -/

-- Fewer than `n` of `N` successes: the masses below `n` add up to one minus the upper tail.
private theorem one_sub_binomTail {N n : ℕ} (hn : n ≤ N) (p : ℝ) :
    1 - binomTail N n p = ∑ j ∈ range n, (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
  induction n with
  | zero => simp [binomTail_zero]
  | succ n ih =>
    rw [sum_range_succ, ← ih (by omega), binomTail_eq_mass_add_of_le (by omega : n ≤ N)]
    ring

-- `N C(N - 1, j) = (N - j) C(N, j)` for `j < N`.
private theorem mul_choose_pred {N j : ℕ} (hj : j < N) :
    (N : ℝ) * ((N - 1).choose j : ℝ) = ((N : ℝ) - j) * (N.choose j : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := Nat.choose_mul_succ_eq M j
  rw [Nat.add_sub_cancel]
  have h' : ((M.choose j * (M + 1) : ℕ) : ℝ) = (((M + 1).choose j * (M + 1 - j) : ℕ) : ℝ) := by
    rw [h]
  push_cast [Nat.cast_sub (by omega : j ≤ M + 1)] at h'
  push_cast
  linarith

-- The probability that at most `j < N` of the times are over at `t` has the derivative
-- `-r (N - j) C(N, j) p^j (1 - p)^(N - j)`, with `p = 1 - e^{-r t}`.
private theorem hasDerivAt_atMost {N j : ℕ} (hj : j < N) (r t : ℝ) :
    HasDerivAt (fun s => 1 - binomTail N (j + 1) (1 - exp (-(r * s))))
      (-(r * ((N : ℝ) - j) * (N.choose j : ℝ) * (1 - exp (-(r * t))) ^ j *
        (exp (-(r * t))) ^ (N - j))) t := by
  have hp : HasDerivAt (fun s : ℝ => 1 - exp (-(r * s))) (r * exp (-(r * t))) t := by
    have h1 : HasDerivAt (fun s : ℝ => -(r * s)) (-r) t := by
      simpa using ((hasDerivAt_id t).const_mul r).fun_neg
    convert h1.exp.const_sub 1 using 1
    ring
  have hb := (hasDerivAt_binomTail (n := N) (k := j + 1) (by omega) (by omega)
    (1 - exp (-(r * t)))).comp t hp
  have h := hb.const_sub 1
  convert h using 1
  · rfl
  rw [Nat.add_sub_cancel, sub_sub_cancel]
  have he : N - j = N - (j + 1) + 1 := by omega
  rw [he, pow_succ]
  have hc := mul_choose_pred hj
  have : ((N : ℝ) - j) * (N.choose j : ℝ) = N * ((N - 1).choose j : ℝ) := hc.symm
  rw [show r * ((N : ℝ) - j) * (N.choose j : ℝ) = r * (((N : ℝ) - j) * (N.choose j : ℝ)) by ring,
    this]
  ring

-- `∑_{j < n} 1 / (n + b - j) = ∑_{k = b + 1}^{n + b} 1 / k`.
private theorem sum_range_inv (n b : ℕ) :
    ∑ j ∈ range n, ((n + b : ℕ) - (j : ℝ))⁻¹ = ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', show n + 1 + b = (n + b) + 1 by omega,
      sum_Ioc_succ_top (by omega), ← ih]
    push_cast
    congr 1
    · exact sum_congr rfl fun j _ => by ring_nf
    · ring_nf

-- `∑_{k = b + 1}^{n + b} 1 / k = H_{n + b} - H_b`.
private theorem sum_Ioc_inv_eq_harmonic (n b : ℕ) :
    ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ = (harmonic (n + b) : ℝ) - harmonic b := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega, sum_Ioc_succ_top (by omega), harmonic_succ, ih]
    push_cast
    ring

/-- **For $n \ge 1$, $b \ge 0$ and $n + b$ independent measurable random variables with the
exponential law of a common rate $r > 0$ on a probability space, the mean of their $n$-th smallest
value is $\frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k} = (H_{n+b} - H_b)/r$.** Let $n \ge 1$ and
$b \ge 0$ be natural numbers, let $r > 0$, and let $X_1, \dots, X_{n+b}$ be mutually independent
measurable real random variables on a probability space, each with the exponential law of rate $r$.
Let $T$ be the $n$-th smallest of $X_1, \dots, X_{n+b}$, counted with multiplicity, and
$H_m = \sum_{k=1}^{m} \frac{1}{k}$. Then

$$\mathbb E[T] = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k} = \frac{H_{n+b} - H_b}{r}.$$

Source: the first equation is in W. Feller, *An Introduction to Probability Theory and Its
Applications*, Vol. II, 2nd ed., Wiley (1971), Section I.6, equation (6.5), p. 20 (not read;
unverified), for the order statistics of independent exponential variables of a common rate, from
the Proposition on p. 19 (not read; unverified), by which the gaps between successive order
statistics are independent and exponential; this representation by independent exponential gaps is
also in A. Rényi, *On the theory of order statistics*, Acta Mathematica Academiae Scientiarum
Hungaricae 4 (1953) (not read; unverified). For $b = 0$, the mean of the largest of $n$ such
variables, it is also in B. A. Alpay and M. M. Desai, *Effects of selection stringency on the
outcomes of directed evolution*, PLoS ONE 19 (2024) e0311438 (the published version; PubMed Central,
PMC11472920), Results, section *Diversification can help explore heterogeneous DFEs* (not read;
unverified). Derived here: the second equation, and a proof of the first by the layer-cake formula
applied to the tail of the waiting time, which is the binomial tail of equation (6.6), p. 21, of the
book of Feller (not read; unverified). -/
theorem mean_waiting_time {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n b : ℕ} (hn : 1 ≤ n) {X : Fin (n + b) → Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, HasLaw (X j) (expMeasure r) μ)
    (hind : iIndepFun X μ) :
    ∫ ω, orderStatistic (fun j => X j ω) ⟨n - 1, by omega⟩ ∂μ = meanWaitingTime n b r ∧
      meanWaitingTime n b r = ((harmonic (n + b) : ℝ) - harmonic b) / r := by
  set i : Fin (n + b) := ⟨n - 1, by omega⟩
  set T : Ω → ℝ := fun ω => orderStatistic (fun j => X j ω) i with hT
  change ∫ ω, T ω ∂μ = meanWaitingTime n b r ∧ _
  have hTm : Measurable T := (measurable_orderStatistic i).comp (Measurable.of_eval hX)
  -- the waiting time is one of the times, so it is nonnegative and integrable
  have hval : ∀ ω, ∃ j, T ω = X j ω := fun ω => ⟨Tuple.sort (fun j => X j ω) i, rfl⟩
  have hnn : ∀ j, 0 ≤ᵐ[μ] X j := by
    intro j
    have h0 : μ.real {ω | X j ω ≤ 0} = 0 := by
      rw [measureReal_le_of_hasLaw_expMeasure hr (hlaw j) le_rfl]
      simp
    have h0' : μ {ω | X j ω ≤ 0} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0
    refine measure_mono_null (fun ω (hω : ¬ 0 ≤ X j ω) => ?_) h0'
    exact (not_le.1 hω).le
  have hTnn : 0 ≤ᵐ[μ] T := by
    filter_upwards [ae_all_iff.2 hnn] with ω hω
    obtain ⟨j, hj⟩ := hval ω
    rw [Pi.zero_apply, hj]
    exact hω j
  have hint : Integrable T μ := by
    refine Integrable.mono' (integrable_finsetSum univ fun j _ =>
      ((hlaw j).integrable_of_expMeasure hr).abs) hTm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨j, hj⟩ := hval ω
    rw [Real.norm_eq_abs, hj]
    exact single_le_sum (f := fun k => |X k ω|) (fun k _ => abs_nonneg _) (mem_univ j)
  -- the tail of the waiting time
  have htail : ∀ t, 0 ≤ t →
      μ.real {ω | t < T ω} = 1 - binomTail (n + b) n (1 - exp (-(r * t))) := by
    intro t ht
    have hcompl : {ω | t < T ω} = {ω | T ω ≤ t}ᶜ := by
      ext ω
      simp
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hTm measurable_const),
      measureReal_orderStatistic_le hX hind
        (fun j => measureReal_le_of_hasLaw_expMeasure hr (hlaw j) ht) i]
    simp only [i, Nat.sub_add_cancel hn]
  -- an antiderivative of the tail
  set Φ : ℝ → ℝ := fun t => -∑ j ∈ range n,
    (1 - binomTail (n + b) (j + 1) (1 - exp (-(r * t)))) / (r * (((n + b : ℕ) : ℝ) - j)) with hΦ
  have hjN : ∀ j ∈ range n, j < n + b := fun j hj => by rw [Finset.mem_range] at hj; omega
  have hpos : ∀ j ∈ range n, 0 < r * (((n + b : ℕ) : ℝ) - j) := fun j hj => by
    have := hjN j hj
    have : (j : ℝ) < ((n + b : ℕ) : ℝ) := by exact_mod_cast this
    exact mul_pos hr (by linarith)
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt Φ (1 - binomTail (n + b) n (1 - exp (-(r * t)))) t := by
    intro t _
    rw [one_sub_binomTail (by omega)]
    have h := (HasDerivAt.fun_sum fun j hj =>
      (hasDerivAt_atMost (hjN j hj) r t).div_const (r * (((n + b : ℕ) : ℝ) - j))).fun_neg
    convert h using 1
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h1 := (hpos j hj).ne'
    have h2 : (((n + b : ℕ) : ℝ) - j) ≠ 0 := fun h => h1 (by rw [h, mul_zero])
    rw [sub_sub_cancel]
    field_simp
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 - binomTail (n + b) n (1 - exp (-(r * t))) := by
    intro t ht
    rw [one_sub_binomTail (by omega)]
    have h1 : 0 ≤ 1 - exp (-(r * t)) := by
      rw [sub_nonneg, exp_le_one_iff, Left.neg_nonpos_iff]
      exact mul_nonneg hr.le (le_of_lt ht)
    have h2 : 0 ≤ 1 - (1 - exp (-(r * t))) := by
      rw [sub_sub_cancel]; exact (exp_pos _).le
    exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1 _))
      (pow_nonneg h2 _)
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => 1 - exp (-(r * t))) atTop (𝓝 1) := by
      have h := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    have h : Tendsto Φ atTop (𝓝 (-∑ j ∈ range n,
        (1 - binomTail (n + b) (j + 1) 1) / (r * (((n + b : ℕ) : ℝ) - j)))) := by
      refine (tendsto_finsetSum _ fun j _ => ?_).neg
      exact ((tendsto_const_nhds.sub
        (((continuous_binomTail (n + b) (j + 1)).tendsto 1).comp hexp))).div_const _
    have h0 : ∑ j ∈ range n,
        (1 - binomTail (n + b) (j + 1) 1) / (r * (((n + b : ℕ) : ℝ) - j)) = 0 :=
      sum_eq_zero fun j hj => by
        rw [binomTail_one_right (by have := hjN j hj; omega)]
        simp
    rwa [h0, neg_zero] at h
  have hΦ0 : Φ 0 = -∑ j ∈ range n, (r * (((n + b : ℕ) : ℝ) - j))⁻¹ := by
    simp only [hΦ, mul_zero, neg_zero, exp_zero, sub_self]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [binomTail_zero_right (by omega)]
    simp
  have hmean : ∫ ω, T ω ∂μ = meanWaitingTime n b r := by
    rw [hint.integral_eq_integral_meas_lt hTnn]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => htail t (le_of_lt ht))]
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, hΦ0, zero_sub, neg_neg,
      meanWaitingTime, ← sum_range_inv, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_inv, div_eq_mul_inv, mul_comm]
  exact ⟨hmean, by rw [meanWaitingTime, sum_Ioc_inv_eq_harmonic]⟩

/-! ### Bounds with the logarithm -/

-- `r` times the mean waiting time is the sum of the inverses.
private theorem mul_meanWaitingTime {n b : ℕ} {r : ℝ} (hr : 0 < r) :
    r * meanWaitingTime n b r = ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ := by
  rw [meanWaitingTime]
  field_simp

-- `log (n + b + 1) - log (b + 1) ≤ ∑_{k = b + 1}^{n + b} 1 / k`.
private theorem log_sub_le_sum (n b : ℕ) :
    log ((n + b : ℕ) + 1) - log ((b : ℝ) + 1) ≤ ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega, sum_Ioc_succ_top (by omega)]
    have hk : (0 : ℝ) < (m + b : ℕ) + 1 := by positivity
    have h := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + b : ℕ) + 1 + 1) /
      ((m + b : ℕ) + 1))
    rw [log_div (by positivity) hk.ne'] at h
    have e : ((m + b : ℕ) + 1 + 1 : ℝ) / ((m + b : ℕ) + 1) - 1 = (((m + b + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e] at h
    push_cast at h ih ⊢
    linarith

-- `∑_{k = b + 1}^{n + b} 1 / k ≤ log (n + b) - log b` for `b ≥ 1`.
private theorem sum_le_log_sub {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ ≤ log ((n + b : ℕ) : ℝ) - log (b : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega, sum_Ioc_succ_top (by omega)]
    have hk : (0 : ℝ) < (m + b : ℕ) := by
      have : 1 ≤ m + b := by omega
      exact_mod_cast this
    have h := one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < ((m + b : ℕ) + 1) /
      ((m + b : ℕ) : ℝ))
    rw [log_div (by positivity) hk.ne', inv_div] at h
    have e : 1 - ((m + b : ℕ) : ℝ) / ((m + b : ℕ) + 1) = (((m + b + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e] at h
    push_cast at h ih ⊢
    linarith

/-- **For natural numbers $n$ and $b$ and a real $r > 0$, $r$ times
$W = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$ is at least $\log\frac{n+b+1}{b+1}$, at least
$\log(n+1)$ for $b = 0$, at most $\log\frac{n+b}{b}$ for $b \ge 1$, and at most $\log(1 + 1/\delta)$
whenever $b \ge \delta n$ with $\delta > 0$.** Let $n$ and $b$ be natural numbers, let $r > 0$ and
let $W(n, b) = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$. Then:

1. $\log\frac{n+b+1}{b+1} \le r\,W(n, b)$;
2. if $b \ge 1$, then $r\,W(n, b) \le \log\frac{n+b}{b}$;
3. $\log(n+1) \le r\,W(n, 0)$;
4. for every real $\delta > 0$ with $\delta n \le b$, $r\,W(n, b) \le \log(1 + 1/\delta)$.

Source: item 3 is the bound $\log(n + 1) \le 1 + \frac12 + \dots + \frac1n$ on the harmonic numbers,
proved in Mathlib. Derived here: items 1, 2 and 4, with their proofs. -/
theorem log_bounds (n b : ℕ) {r : ℝ} (hr : 0 < r) :
    log (((n + b : ℕ) + 1) / ((b : ℝ) + 1)) ≤ r * meanWaitingTime n b r ∧
      (1 ≤ b → r * meanWaitingTime n b r ≤ log (((n + b : ℕ) : ℝ) / b)) ∧
      log ((n : ℝ) + 1) ≤ r * meanWaitingTime n 0 r ∧
      ∀ δ : ℝ, 0 < δ → δ * n ≤ b → r * meanWaitingTime n b r ≤ log (1 + 1 / δ) := by
  have hlow : ∀ b, log (((n + b : ℕ) + 1) / ((b : ℝ) + 1)) ≤ r * meanWaitingTime n b r :=
    fun b => by
      rw [mul_meanWaitingTime hr, log_div (by positivity) (by positivity)]
      exact log_sub_le_sum n b
  have hup : ∀ b, 1 ≤ b → r * meanWaitingTime n b r ≤ log (((n + b : ℕ) : ℝ) / b) :=
    fun b hb => by
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have hnb : (0 : ℝ) < (n + b : ℕ) := by
        have : 1 ≤ n + b := by omega
        exact_mod_cast this
      rw [mul_meanWaitingTime hr, log_div hnb.ne' hb'.ne']
      exact sum_le_log_sub hb n
  refine ⟨hlow b, hup b, ?_, fun δ hδ hnb => ?_⟩
  · rw [mul_meanWaitingTime hr, sum_Ioc_inv_eq_harmonic, harmonic_zero, Rat.cast_zero, sub_zero,
      add_zero]
    exact_mod_cast log_add_one_le_harmonic n
  · rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      rw [mul_meanWaitingTime hr]
      simp only [zero_add, Finset.Ioc_self, sum_empty]
      have h1 : 0 < 1 / δ := by positivity
      exact (log_pos (by linarith)).le
    · have hb : 1 ≤ b := by
        have : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hnb
        exact_mod_cast this
      refine (hup b hb).trans (log_le_log (by positivity) ?_)
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      rw [div_le_iff₀ hb']
      push_cast
      have : (n : ℝ) ≤ b / δ := by rw [le_div_iff₀ hδ]; linarith
      have e : (1 + 1 / δ) * b = b + b / δ := by field_simp
      rw [e]
      linarith

/-! ### One more spare -/

-- One more spare removes `1/(n + b + 1)` and adds `1/(b + 1)`.
private theorem sum_sub_sum_succ (n b : ℕ) :
    ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ - ∑ k ∈ Ioc (b + 1) (n + (b + 1)), (k : ℝ)⁻¹ =
      ((b : ℝ) + 1)⁻¹ - (((n + b : ℕ) : ℝ) + 1)⁻¹ := by
  rw [sum_Ioc_inv_eq_harmonic, sum_Ioc_inv_eq_harmonic, show n + (b + 1) = (n + b) + 1 by omega,
    harmonic_succ, harmonic_succ]
  push_cast
  ring

/-- **For natural numbers $n$ and $b$ and a real $r > 0$, raising $b$ to $b + 1$ lowers
$W = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$ by $\frac{n}{r(b+1)(n+b+1)}$, raising $0$ to $1$
lowers it by $\frac{n}{r(n+1)}$, and for $n \ge 1$ the decrease from $b + 1$ to $b + 2$ is strictly
smaller than the decrease from $b$ to $b + 1$.** Let $n$ and $b$ be natural numbers, let $r > 0$ and
let $W(n, b) = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$. Then:

1. $W(n, b) - W(n, b+1) = \frac{n}{r(b+1)(n+b+1)}$;
2. if $n \ge 1$, then $W(n, b+1) - W(n, b+2) < W(n, b) - W(n, b+1)$;
3. $W(n, 0) - W(n, 1) = \frac{n}{r(n+1)}$.

Source: derived here. -/
theorem extra_spare (n b : ℕ) {r : ℝ} (hr : 0 < r) :
    meanWaitingTime n b r - meanWaitingTime n (b + 1) r =
        n / (r * ((b : ℝ) + 1) * ((n : ℝ) + b + 1)) ∧
      (1 ≤ n → meanWaitingTime n (b + 1) r - meanWaitingTime n (b + 2) r <
        meanWaitingTime n b r - meanWaitingTime n (b + 1) r) ∧
      meanWaitingTime n 0 r - meanWaitingTime n 1 r = n / (r * ((n : ℝ) + 1)) := by
  have hd : ∀ b : ℕ, meanWaitingTime n b r - meanWaitingTime n (b + 1) r =
      n / (r * ((b : ℝ) + 1) * ((n : ℝ) + b + 1)) := fun b => by
    rw [meanWaitingTime, meanWaitingTime, ← sub_div, sum_sub_sum_succ]
    push_cast
    field_simp
    ring
  refine ⟨hd b, fun hn => ?_, ?_⟩
  · rw [hd b, hd (b + 1)]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((b : ℝ) + 1) * ((n : ℝ) + b + 1) <
        ((b : ℝ) + 1 + 1) * ((n : ℝ) + (b + 1) + 1) := by
      nlinarith
    have : r * ((b : ℝ) + 1) * ((n : ℝ) + b + 1) <
        r * ((b : ℝ) + 1 + 1) * ((n : ℝ) + (b + 1) + 1) := by
      nlinarith
    nlinarith
  · rw [hd 0]
    push_cast
    ring_nf

/-! ### Machine time -/

-- The sum of the inverses with `b + 1` spares is at most `n / (b + 2)`.
private theorem sum_succ_le (n b : ℕ) :
    ∑ k ∈ Ioc (b + 1) (n + (b + 1)), (k : ℝ)⁻¹ ≤ n / ((b : ℝ) + 2) := by
  have h : ∀ k ∈ Finset.Ioc (b + 1) (n + (b + 1)), (k : ℝ)⁻¹ ≤ ((b : ℝ) + 2)⁻¹ := fun k hk => by
    have := (Finset.mem_Ioc.1 hk).1
    have hk' : (b : ℝ) + 2 ≤ k := by
      have : b + 2 ≤ k := by omega
      exact_mod_cast this
    exact inv_anti₀ (by positivity) hk'
  calc ∑ k ∈ Ioc (b + 1) (n + (b + 1)), (k : ℝ)⁻¹ ≤
        ∑ _k ∈ Finset.Ioc (b + 1) (n + (b + 1)), ((b : ℝ) + 2)⁻¹ := sum_le_sum h
    _ = n / ((b : ℝ) + 2) := by
      rw [sum_const, Nat.card_Ioc, show n + (b + 1) - (b + 1) = n by omega, nsmul_eq_mul,
        div_eq_mul_inv]

-- The sum of the inverses as a sum over the `n` needed times.
private theorem sum_Ioc_eq_sum_range (n b : ℕ) :
    ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ = ∑ j ∈ range n, ((b : ℝ) + 1 + j)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega, sum_Ioc_succ_top (by omega), ih, sum_range_succ]
    push_cast
    ring_nf

/-- **For natural numbers $n$ and $b$ and a real $r > 0$, the product $(n + b)\,W$ with
$W = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$ does not increase when $b$ grows by one, decreases
strictly for $n \ge 2$, equals $1/r$ for $n = 1$ and every $b$, and tends to $n/r$ as $b$ tends to
infinity.** Let $n$ and $b$ be natural numbers, let $r > 0$, let
$W(n, b) = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$ and $M(n, b) = (n + b)\,W(n, b)$. Then:

1. $M(n, b+1) \le M(n, b)$;
2. if $n \ge 2$, then $M(n, b+1) < M(n, b)$;
3. $M(1, b) = 1/r$;
4. $M(n, b) \to n/r$ as $b \to \infty$.

Source: derived here. -/
theorem machine_time (n b : ℕ) {r : ℝ} (hr : 0 < r) :
    ((n + (b + 1) : ℕ) : ℝ) * meanWaitingTime n (b + 1) r ≤
        ((n + b : ℕ) : ℝ) * meanWaitingTime n b r ∧
      (2 ≤ n → ((n + (b + 1) : ℕ) : ℝ) * meanWaitingTime n (b + 1) r <
        ((n + b : ℕ) : ℝ) * meanWaitingTime n b r) ∧
      ((1 + b : ℕ) : ℝ) * meanWaitingTime 1 b r = 1 / r ∧
      Tendsto (fun b : ℕ => ((n + b : ℕ) : ℝ) * meanWaitingTime n b r) atTop (𝓝 (n / r)) := by
  -- the key inequality on the sums, with its strict form
  have hkey : ∀ b : ℕ, ((n + (b + 1) : ℕ) : ℝ) * ∑ k ∈ Ioc (b + 1) (n + (b + 1)), (k : ℝ)⁻¹ +
      (n - 1) * n / (((b : ℝ) + 1) * ((n : ℝ) + b + 1) * ((b : ℝ) + 2)) ≤
        ((n + b : ℕ) : ℝ) * ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹ := fun b => by
    have hd := sum_sub_sum_succ n b
    have hs := sum_succ_le n b
    set S := ∑ k ∈ Ioc b (n + b), (k : ℝ)⁻¹
    set S' := ∑ k ∈ Ioc (b + 1) (n + (b + 1)), (k : ℝ)⁻¹
    have e : S = S' + ((b : ℝ) + 1)⁻¹ - (((n + b : ℕ) : ℝ) + 1)⁻¹ := by linarith
    rw [e]
    push_cast at hs ⊢
    have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hnb : (0 : ℝ) < (n : ℝ) + b + 1 := by positivity
    have hb2 : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have e2 : ((b : ℝ) + 1)⁻¹ - ((n : ℝ) + b + 1)⁻¹ = n / (((b : ℝ) + 1) * ((n : ℝ) + b + 1)) := by
      field_simp
      ring
    rw [show ((n : ℝ) + b + 1)⁻¹ = ((n : ℝ) + b + 1)⁻¹ from rfl, add_sub_assoc, e2]
    have e3 : (n - 1) * n / (((b : ℝ) + 1) * ((n : ℝ) + b + 1) * ((b : ℝ) + 2)) =
        (n + b) * (n / (((b : ℝ) + 1) * ((n : ℝ) + b + 1))) - n / ((b : ℝ) + 2) := by
      field_simp
      ring
    rw [e3]
    nlinarith
  refine ⟨?_, fun hn => ?_, ?_, ?_⟩
  · have h := hkey b
    have hn0 : 0 ≤ ((n : ℝ) - 1) * n / (((b : ℝ) + 1) * ((n : ℝ) + b + 1) * ((b : ℝ) + 2)) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · simp [h0]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    rw [meanWaitingTime, meanWaitingTime, mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  · have h := hkey b
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < ((n : ℝ) - 1) * n / (((b : ℝ) + 1) * ((n : ℝ) + b + 1) * ((b : ℝ) + 2)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    rw [meanWaitingTime, meanWaitingTime, mul_div_assoc', mul_div_assoc']
    exact div_lt_div_of_pos_right (by linarith) hr
  · rw [meanWaitingTime, sum_Ioc_eq_sum_range]
    simp only [range_one, sum_singleton, CharP.cast_eq_zero, add_zero]
    push_cast
    field_simp
    ring
  · have h : Tendsto (fun b : ℕ => ∑ j ∈ range n, ((n + b : ℕ) : ℝ) * ((b : ℝ) + 1 + j)⁻¹)
        atTop (𝓝 (∑ _j ∈ range n, (1 : ℝ))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have e : (fun b : ℕ => ((n + b : ℕ) : ℝ) * ((b : ℝ) + 1 + j)⁻¹) =
          fun b : ℕ => 1 + ((n : ℝ) - 1 - j) / ((b : ℝ) + (1 + j)) := by
        funext b
        push_cast
        field_simp
        ring
      rw [e]
      have h0 : Tendsto (fun b : ℕ => ((n : ℝ) - 1 - j) / ((b : ℝ) + (1 + j))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    rw [sum_const, card_range, nsmul_eq_mul, mul_one] at h
    have h2 := h.div_const r
    refine h2.congr fun b => ?_
    rw [meanWaitingTime, sum_Ioc_eq_sum_range, mul_div_assoc', mul_sum]

end MathlibExt.Probability.Distributions.ExponentialOrderStatistics
