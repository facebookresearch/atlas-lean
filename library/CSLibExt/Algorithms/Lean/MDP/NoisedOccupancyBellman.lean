/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinMixture
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Noised occupancy measures are the fixed point of a Bellman operator

Let $P$ be a Markov chain on a finite set $S$ (for instance the state–action pairs under a fixed
policy) and $0 \le \gamma < 1$. From $x \in S$, the discounted law of the future states is
$M(x, \cdot) = (1 - \gamma) \sum_{k \ge 0} \gamma^k P^{k+1}(x, \cdot)$. Each state $z$ is observed
through a noisy law $\kappa(z)$ on a measurable space $X$, and the noised occupancy measure from
$x$ is $\bar m(x) = \sum_z M(x, z)\, \kappa(z)$. For a family $m = (m(x))_{x \in S}$ of probability
measures on $X$, the Bellman operator is
$$(B m)(x) = (1 - \gamma) \sum_y P(x, y)\, \kappa(y) + \gamma \sum_y P(x, y)\, m(y).$$
In temporal-difference flows, a generative model of the future states trained by temporal
differences follows the iteration $m \mapsto B m$ at each time of the flow, with $\kappa(z)$ the
law of the noised state at that time.

* `noisedOccupancy_bellman`: $\bar m$ is the only fixed point of $B$, and the iterates of $B$
  from any family give every measurable set its mass under $\bar m$ up to an error $\gamma^n$.
* `bellman_wasserstein`: on a metric space, $B$ multiplies the Wasserstein distance of order $p$ by
  at most $\gamma^{1/p}$, uniformly over the states, so the iterates converge to $\bar m$ at the
  rate $\gamma^{n/p}$ when the initial distance is finite.
* `bellman_wasserstein_sharp`: the factor $\gamma^{1/p}$ is attained, with one state.

## Implementation notes

The operator $B$ and the measure $\bar m$ are finite mixtures of probability measures
(`Wasserstein.mixture`); $M(x, z) = \sum_y P(x, y)\, d(y, z)$ with the discounted visitation
$d = (1 - \gamma) \sum_t \gamma^t P^t$ of the chain. For a measurable set $E$, the masses
$x \mapsto m(x)(E)$ of a fixed point solve the scalar Bellman equation
$V = c + \gamma P V$ with $c(x) = (1 - \gamma) \sum_y P(x, y)\, \kappa(y)(E)$, and so do the
masses of $\bar m$, since $\sum_z d(y, z) f(z) = (1 - \gamma) V_f(y)$ for the value $V_f$ of $f$.
This equation has one solution, which gives existence and uniqueness without moments; the
differences of the masses along the iteration satisfy $D_{n+1} = \gamma P D_n$. The operator
mixes the noise laws and the laws of $m$ with the same weights for $m$ and $m'$; the convexity of
the transport cost under mixtures with common weights, with the noise laws coupled to themselves
at cost zero, gives the contraction. In the example of the third theorem, every coupling of
$\delta_0$ with $(1 - \gamma)\delta_0 + \gamma\delta_1$ charges the pair $(0, 1)$ with mass
$\gamma$, and the product coupling costs exactly $\gamma$.

## References

* [J. Farebrother, M. Pirotta, A. Tirinzoni, R. Munos, A. Lazaric and A. Touati, *Temporal
  Difference Flows* (read: Section 4 and Appendix E)][farebrother2025flows]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.NoisedOccupancy

open MeasureTheory Matrix Finset
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal NNReal

variable {S : Type*} [Fintype S] [DecidableEq S] {X : Type*} [MeasurableSpace X]
variable {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The Bellman operator on families of laws:
-- `(B m)(x) = (1 - γ) ∑ y, P x y κ(y) + γ ∑ y, P x y m(y)`, a mixture over two copies of `S`.
@[nolint docBlame]
noncomputable def bellman (κ m : S → ProbabilityMeasure X) (x : S) : ProbabilityMeasure X :=
  mixture (fun j : S ⊕ S => Sum.elim (fun y => ((1 - γ) * P x y).toNNReal)
    (fun y => (γ * P x y).toNNReal) j) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Real.toNNReal_sum_of_nonneg fun y _ => mul_nonneg (by linarith)
          (nonneg_of_mem_rowStochastic hP),
        ← Real.toNNReal_sum_of_nonneg fun y _ => mul_nonneg hγ0 (nonneg_of_mem_rowStochastic hP),
        ← mul_sum, ← mul_sum, sum_row_of_mem_rowStochastic hP, ← Real.toNNReal_add
          (by linarith) (by linarith)]
      simp) (Sum.elim κ m)

-- The noised occupancy measure `∑ z, M(x, z) κ(z)`, with the discounted law of the future states
-- `M(x, z) = ∑ y, P x y d(y, z)`, where `d` is the discounted visitation `(1 - γ) ∑ₜ γᵗ Pᵗ`.
@[nolint docBlame]
noncomputable def noisedOccupancy (κ : S → ProbabilityMeasure X) (x : S) : ProbabilityMeasure X :=
  mixture (fun z => (∑ y, P x y * visitation hP hγ0 hγ1 y z).toNNReal) (by
      rw [← Real.toNNReal_sum_of_nonneg fun z _ => sum_nonneg fun y _ => mul_nonneg
        (nonneg_of_mem_rowStochastic hP) (visitation_nonneg hP hγ0 hγ1 y z), sum_comm]
      simp only [← mul_sum, sum_visitation hP hγ0 hγ1, mul_one, sum_row_of_mem_rowStochastic hP]
      simp) κ

/-! ### The masses of measurable sets -/

section Masses

-- The mass of a set under a mixture, as a real number.
private lemma mixture_apply_toReal {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (ν : ι → ProbabilityMeasure X) (E : Set X) :
    ((mixture w hw ν : Measure X) E).toReal = ∑ i, (w i : ℝ) * ((ν i : Measure X) E).toReal := by
  rw [toMeasure_mixture]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

include hP hγ0 hγ1 in
-- The mass of a set under the Bellman operator.
private lemma bellman_apply (κ m : S → ProbabilityMeasure X) (x : S) (E : Set X) :
    ((bellman hP hγ0 hγ1 κ m x : Measure X) E).toReal =
      (1 - γ) * ∑ y, P x y * ((κ y : Measure X) E).toReal +
        γ * ∑ y, P x y * ((m y : Measure X) E).toReal := by
  rw [bellman, mixture_apply_toReal, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_sum]
  congr 1
  · refine sum_congr rfl fun y _ => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg (by linarith) (nonneg_of_mem_rowStochastic hP))]
    ring
  · refine sum_congr rfl fun y _ => ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hγ0 (nonneg_of_mem_rowStochastic hP))]
    ring

include hP hγ0 hγ1 in
-- The masses of the noised occupancy measure satisfy the scalar Bellman equation.
private lemma noisedOccupancy_apply_eq (κ : S → ProbabilityMeasure X) (E : Set X) (x : S) :
    ((noisedOccupancy hP hγ0 hγ1 κ x : Measure X) E).toReal =
      (1 - γ) * ∑ y, P x y * ((κ y : Measure X) E).toReal +
        γ * ∑ y, P x y * ((noisedOccupancy hP hγ0 hγ1 κ y : Measure X) E).toReal := by
  set f : S → ℝ := fun z => ((κ z : Measure X) E).toReal with hf
  set V : S → ℝ := fun y => (1 - γ) * mrpValue P hP hγ0 hγ1 f y with hV
  -- The masses of the noised occupancy measure are `∑ y, P x y V y`.
  have hmass : ∀ x, ((noisedOccupancy hP hγ0 hγ1 κ x : Measure X) E).toReal =
      ∑ y, P x y * V y := by
    intro x
    rw [noisedOccupancy, mixture_apply_toReal]
    have h1 : ∀ z, ((∑ y, P x y * visitation hP hγ0 hγ1 y z).toNNReal : ℝ) =
        ∑ y, P x y * visitation hP hγ0 hγ1 y z := fun z =>
      Real.coe_toNNReal _ (sum_nonneg fun y _ => mul_nonneg (nonneg_of_mem_rowStochastic hP)
        (visitation_nonneg hP hγ0 hγ1 y z))
    simp only [h1, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [mul_assoc, ← mul_sum]
    rw [show (∑ z, visitation hP hγ0 hγ1 y z * ((κ z : Measure X) E).toReal) =
      ∑ z, visitation hP hγ0 hγ1 y z * f z from rfl, sum_visitation_mul hP hγ0 hγ1 f y]
  have hVeq : ∀ y, V y = (1 - γ) * f y + γ * ∑ y', P y y' * V y' := fun y => by
    have e : ∑ y', P y y' * V y' = (1 - γ) * ∑ y', P y y' * mrpValue P hP hγ0 hγ1 f y' := by
      rw [mul_sum]
      exact sum_congr rfl fun y' _ => by simp only [hV]; ring
    rw [e]
    simp only [hV]
    rw [mrpValue_eq hP hγ0 hγ1 f y]
    ring
  rw [hmass x]
  simp only [hmass]
  calc ∑ y, P x y * V y = ∑ y, P x y * ((1 - γ) * f y + γ * ∑ y', P y y' * V y') :=
        sum_congr rfl fun y _ => by rw [← hVeq y]
    _ = (1 - γ) * ∑ y, P x y * f y + γ * ∑ y, P x y * ∑ y', P y y' * V y' := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring

end Masses

-- Two laws that give every measurable set the same mass are equal.
private lemma ext_of_toReal {μ ν : ProbabilityMeasure X}
    (h : ∀ E, MeasurableSet E → ((μ : Measure X) E).toReal = ((ν : Measure X) E).toReal) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  ext E hE
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h E hE)

/-! ### The fixed point -/

/-- **The noised occupancy measure is the unique fixed point of the Bellman operator.** Let $S$ be a
finite set, $P$ a stochastic matrix on $S$ and $0 \le \gamma < 1$. Let $X$ be a measurable space
and, for each $z \in S$, let $\kappa(z)$ be a probability measure on $X$. For a family
$m = (m(x))_{x \in S}$ of probability measures on $X$, let
$$(B m)(x) = (1 - \gamma) \sum_{y \in S} P(x, y)\, \kappa(y) + \gamma \sum_{y \in S} P(x, y)\,
m(y),$$
and let $\bar m(x) = \sum_{z \in S} M(x, z)\, \kappa(z)$ with
$M(x, z) = (1 - \gamma) \sum_{k \ge 0} \gamma^k P^{k+1}(x, z)$. Then:

1. $B \bar m = \bar m$;
2. every family $m$ of probability measures with $B m = m$ is $\bar m$;
3. for every family $m_0$ of probability measures, every $n \ge 0$, every $x \in S$ and every
   measurable set $E \subseteq X$, $|(B^n m_0)(x)(E) - \bar m(x)(E)| \le \gamma^n$.

Source: [J. Farebrother, M. Pirotta, A. Tirinzoni, R. Munos, A. Lazaric and A. Touati, *Temporal
Difference Flows* (read: Section 4 and Appendix E)][farebrother2025flows], who identify the fixed
point. Derived here: the uniqueness without moments and the convergence on every measurable set at
the rate $\gamma^n$ from any start. -/
theorem noisedOccupancy_bellman (κ : S → ProbabilityMeasure X) :
    bellman hP hγ0 hγ1 κ (noisedOccupancy hP hγ0 hγ1 κ) = noisedOccupancy hP hγ0 hγ1 κ ∧
    (∀ m, bellman hP hγ0 hγ1 κ m = m → m = noisedOccupancy hP hγ0 hγ1 κ) ∧
    ∀ (m₀ : S → ProbabilityMeasure X) (n : ℕ) (x : S) (E : Set X), MeasurableSet E →
      |(((bellman hP hγ0 hγ1 κ)^[n] m₀ x : Measure X) E).toReal -
        ((noisedOccupancy hP hγ0 hγ1 κ x : Measure X) E).toReal| ≤ γ ^ n := by
  refine ⟨?_, fun m hm => ?_, fun m₀ n => ?_⟩
  · funext x
    refine ext_of_toReal fun E _ => ?_
    rw [bellman_apply hP hγ0 hγ1]
    exact (noisedOccupancy_apply_eq hP hγ0 hγ1 κ E x).symm
  · funext x
    refine ext_of_toReal fun E _ => ?_
    set c : S → ℝ := fun x => (1 - γ) * ∑ y, P x y * ((κ y : Measure X) E).toReal
    have h1 : (fun x => ((m x : Measure X) E).toReal) = mrpValue P hP hγ0 hγ1 c := by
      refine eq_mrpValue hP hγ0 hγ1 fun x => ?_
      have := bellman_apply hP hγ0 hγ1 κ m x E
      rw [hm] at this
      exact this
    have h2 : (fun x => ((noisedOccupancy hP hγ0 hγ1 κ x : Measure X) E).toReal) =
        mrpValue P hP hγ0 hγ1 c :=
      eq_mrpValue hP hγ0 hγ1 fun x => noisedOccupancy_apply_eq hP hγ0 hγ1 κ E x
    exact congrFun (h1.trans h2.symm) x
  · induction n with
    | zero =>
      intro x E _
      simp only [Function.iterate_zero, id_eq, pow_zero]
      have h1 := (m₀ x).prop
      have ha : ((m₀ x : Measure X) E).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have hb : ((noisedOccupancy hP hγ0 hγ1 κ x : Measure X) E).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      rw [abs_le]
      constructor <;> linarith [ENNReal.toReal_nonneg (a := (m₀ x : Measure X) E),
        ENNReal.toReal_nonneg (a := (noisedOccupancy hP hγ0 hγ1 κ x : Measure X) E)]
    | succ n ih =>
      intro x E hE
      rw [Function.iterate_succ_apply', bellman_apply hP hγ0 hγ1,
        noisedOccupancy_apply_eq hP hγ0 hγ1 κ E x]
      have e : (1 - γ) * ∑ y, P x y * ((κ y : Measure X) E).toReal +
          γ * ∑ y, P x y * (((bellman hP hγ0 hγ1 κ)^[n] m₀ y : Measure X) E).toReal -
          ((1 - γ) * ∑ y, P x y * ((κ y : Measure X) E).toReal +
          γ * ∑ y, P x y * ((noisedOccupancy hP hγ0 hγ1 κ y : Measure X) E).toReal) =
          γ * ∑ y, P x y * ((((bellman hP hγ0 hγ1 κ)^[n] m₀ y : Measure X) E).toReal -
            ((noisedOccupancy hP hγ0 hγ1 κ y : Measure X) E).toReal) := by
        simp only [mul_sub, sum_sub_distrib]
        ring
      rw [e, abs_mul, abs_of_nonneg hγ0, pow_succ, mul_comm (γ ^ n) γ]
      refine mul_le_mul_of_nonneg_left ?_ hγ0
      calc |∑ y, P x y * ((((bellman hP hγ0 hγ1 κ)^[n] m₀ y : Measure X) E).toReal -
            ((noisedOccupancy hP hγ0 hγ1 κ y : Measure X) E).toReal)|
          ≤ ∑ y, |P x y * ((((bellman hP hγ0 hγ1 κ)^[n] m₀ y : Measure X) E).toReal -
            ((noisedOccupancy hP hγ0 hγ1 κ y : Measure X) E).toReal)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, P x y * γ ^ n := sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
            exact mul_le_mul_of_nonneg_left (ih y E hE) (nonneg_of_mem_rowStochastic hP)
        _ = γ ^ n := by rw [← sum_mul, sum_row_of_mem_rowStochastic hP, one_mul]

/-! ### Wasserstein contraction -/

section Wasserstein

variable {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]

omit [Fintype S] [DecidableEq S] in
-- A law is at Wasserstein distance zero from itself (the diagonal coupling).
private lemma wasserstein_self_eq_zero {p : ℝ} (hp : 0 < p) (μ : ProbabilityMeasure Y) :
    wasserstein p μ μ = 0 := by
  have h := transportCost_le_of_isCoupling (p := p) (isCoupling_diag μ)
  rw [ProbabilityMeasure.toMeasure_map] at h
  have h2 := lintegral_map_le (fun z : Y × Y => edist z.1 z.2 ^ p)
    (μ := (μ : Measure Y)) (by fun_prop : Measurable fun x : Y => (x, x)).aemeasurable
  simp only [edist_self, ENNReal.zero_rpow_of_pos hp, lintegral_zero] at h2
  have h0 : transportCost p μ μ = 0 := le_antisymm (h.trans h2) bot_le
  rw [wasserstein, h0, ENNReal.zero_rpow_of_pos (by positivity)]

include hP hγ0 hγ1 in
-- One step: `W_p((B m)(x), (B m')(x)) ≤ γ^{1/p} sup_y W_p(m(y), m'(y))`.
private lemma bellman_contract {p : ℝ} (hp : 0 < p) (κ m m' : S → ProbabilityMeasure Y) (x : S) :
    wasserstein p (bellman hP hγ0 hγ1 κ m x) (bellman hP hγ0 hγ1 κ m' x) ≤
      ENNReal.ofReal γ ^ (1 / p) * ⨆ y, wasserstein p (m y) (m' y) := by
  set s := ⨆ y, wasserstein p (m y) (m' y) with hs
  have hmix : wasserstein p (bellman hP hγ0 hγ1 κ m x) (bellman hP hγ0 hγ1 κ m' x) ^ p ≤
      ∑ i : S ⊕ S, ((Sum.elim (fun y => ((1 - γ) * P x y).toNNReal)
        (fun y => (γ * P x y).toNNReal) i : ℝ≥0) : ℝ≥0∞) *
          wasserstein p (Sum.elim κ m i) (Sum.elim κ m' i) ^ p :=
    wasserstein_rpow_mixture_le hp _ _ _ _
  have hR : ∑ i : S ⊕ S, ((Sum.elim (fun y => ((1 - γ) * P x y).toNNReal)
        (fun y => (γ * P x y).toNNReal) i : ℝ≥0) : ℝ≥0∞) *
          wasserstein p (Sum.elim κ m i) (Sum.elim κ m' i) ^ p =
      ∑ y, (((γ * P x y).toNNReal : ℝ≥0) : ℝ≥0∞) * wasserstein p (m y) (m' y) ^ p := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, wasserstein_self_eq_zero hp,
      ENNReal.zero_rpow_of_pos hp, mul_zero, sum_const_zero, zero_add]
  rw [hR] at hmix
  -- The rest of the sum is at most `γ s^p`.
  have hsum : ∑ y, (((γ * P x y).toNNReal : ℝ≥0) : ℝ≥0∞) * wasserstein p (m y) (m' y) ^ p ≤
      ENNReal.ofReal γ * s ^ p := by
    calc ∑ y, (((γ * P x y).toNNReal : ℝ≥0) : ℝ≥0∞) * wasserstein p (m y) (m' y) ^ p
        ≤ ∑ y, ENNReal.ofReal (γ * P x y) * s ^ p := sum_le_sum fun y _ => by
          have := ENNReal.rpow_le_rpow (le_iSup (fun y => wasserstein p (m y) (m' y)) y) hp.le
          exact mul_le_mul_of_nonneg_left this bot_le
      _ = ENNReal.ofReal γ * s ^ p := by
          rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ =>
            mul_nonneg hγ0 (nonneg_of_mem_rowStochastic hP), ← mul_sum,
            sum_row_of_mem_rowStochastic hP, mul_one]
  have hle := hmix.trans hsum
  have hp' : 0 ≤ 1 / p := by positivity
  calc wasserstein p (bellman hP hγ0 hγ1 κ m x) (bellman hP hγ0 hγ1 κ m' x)
      = (wasserstein p (bellman hP hγ0 hγ1 κ m x) (bellman hP hγ0 hγ1 κ m' x) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal γ * s ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hle hp'
    _ = ENNReal.ofReal γ ^ (1 / p) * s := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
          ENNReal.rpow_one]

/-- **The Bellman operator of noised occupancy measures is a $\gamma^{1/p}$-contraction for the
Wasserstein distance of order $p$.** Let $S$ be a finite set, $P$ a stochastic matrix on $S$ and
$0 \le \gamma < 1$. Let $X$ be an extended pseudometric space with a $\sigma$-algebra, let $p > 0$
and let $W_p(\mu, \nu) = \bigl(\inf_\pi \int d(u, v)^p \, d\pi(u, v)\bigr)^{1/p} \in [0, \infty]$,
the infimum over the couplings $\pi$ of the probability measures $\mu$ and $\nu$; when $d^p$ is not
measurable, the integral is the lower Lebesgue integral, the supremum of the integrals of the
measurable functions below $d^p$. For each $z \in S$ let $\kappa(z)$ be a probability measure on
$X$, and for families $m = (m(x))_{x \in S}$ of probability measures on $X$ let
$$(B m)(x) = (1 - \gamma) \sum_{y \in S} P(x, y)\, \kappa(y) + \gamma \sum_{y \in S} P(x, y)\,
m(y), \qquad \bar m(x) = \sum_{z \in S} M(x, z)\, \kappa(z),$$
with $M(x, z) = (1 - \gamma) \sum_{k \ge 0} \gamma^k P^{k+1}(x, z)$. Then:

1. for all families $m, m'$ and every $x \in S$,
   $W_p((B m)(x), (B m')(x)) \le \gamma^{1/p} \sup_{y \in S} W_p(m(y), m'(y))$;
2. for every family $m_0$, every $n \ge 0$ and every $x \in S$,
   $W_p((B^n m_0)(x), \bar m(x)) \le \gamma^{n/p} \sup_{y \in S} W_p(m_0(y), \bar m(y))$.

Products and powers in $[0, \infty]$ follow the conventions $0 \cdot \infty = 0$ and $0^0 = 1$,
which matter only when $\gamma = 0$.

Source: [J. Farebrother, M. Pirotta, A. Tirinzoni, R. Munos, A. Lazaric and A. Touati, *Temporal
Difference Flows* (read: Section 4 and Appendix E)][farebrother2025flows], who show the contraction
for $p \ge 1$. Derived here: the form for every $p > 0$, with values in $[0, \infty]$ and no moment
assumption. -/
theorem bellman_wasserstein {p : ℝ} (hp : 0 < p) (κ : S → ProbabilityMeasure Y) :
    (∀ (m m' : S → ProbabilityMeasure Y) (x : S),
      wasserstein p (bellman hP hγ0 hγ1 κ m x) (bellman hP hγ0 hγ1 κ m' x) ≤
        ENNReal.ofReal γ ^ (1 / p) * ⨆ y, wasserstein p (m y) (m' y)) ∧
    ∀ (m₀ : S → ProbabilityMeasure Y) (n : ℕ) (x : S),
      wasserstein p ((bellman hP hγ0 hγ1 κ)^[n] m₀ x) (noisedOccupancy hP hγ0 hγ1 κ x) ≤
        ENNReal.ofReal γ ^ (n / p) *
          ⨆ y, wasserstein p (m₀ y) (noisedOccupancy hP hγ0 hγ1 κ y) := by
  refine ⟨fun m m' x => bellman_contract hP hγ0 hγ1 hp κ m m' x, fun m₀ n => ?_⟩
  have hfix := (noisedOccupancy_bellman hP hγ0 hγ1 κ).1
  suffices h : ⨆ x, wasserstein p ((bellman hP hγ0 hγ1 κ)^[n] m₀ x)
      (noisedOccupancy hP hγ0 hγ1 κ x) ≤ ENNReal.ofReal γ ^ (n / p) *
        ⨆ y, wasserstein p (m₀ y) (noisedOccupancy hP hγ0 hγ1 κ y) from
    fun x => (le_iSup (fun x => wasserstein p ((bellman hP hγ0 hγ1 κ)^[n] m₀ x)
      (noisedOccupancy hP hγ0 hγ1 κ x)) x).trans h
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_div, ENNReal.rpow_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    refine iSup_le fun x => ?_
    have hx : noisedOccupancy hP hγ0 hγ1 κ x =
        bellman hP hγ0 hγ1 κ (noisedOccupancy hP hγ0 hγ1 κ) x := (congrFun hfix x).symm
    have hit : (bellman hP hγ0 hγ1 κ)^[n + 1] m₀ x =
        bellman hP hγ0 hγ1 κ ((bellman hP hγ0 hγ1 κ)^[n] m₀) x := by
      rw [Function.iterate_succ_apply']
    rw [hit, hx]
    refine (bellman_contract hP hγ0 hγ1 hp κ _ _ x).trans ?_
    calc ENNReal.ofReal γ ^ (1 / p) * ⨆ y, wasserstein p ((bellman hP hγ0 hγ1 κ)^[n] m₀ y)
          (noisedOccupancy hP hγ0 hγ1 κ y)
        ≤ ENNReal.ofReal γ ^ (1 / p) * (ENNReal.ofReal γ ^ (n / p) *
          ⨆ y, wasserstein p (m₀ y) (noisedOccupancy hP hγ0 hγ1 κ y)) := by gcongr
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        congr 2
        push_cast
        ring

end Wasserstein

/-! ### The factor is attained -/

/-- **The contraction factor $\gamma^{1/p}$ is attained.** Let $S$ have a single state, so that
the stochastic matrix is $P = 1$, let $0 \le \gamma < 1$ and $p > 0$, and on the real line let
the noise law be $\delta_0$. With $W_p$ the Wasserstein distance of order $p$ and
$(B m) = (1 - \gamma)\, \delta_0 + \gamma\, m$, the laws $m = \delta_0$ and $m' = \delta_1$ satisfy
$W_p(m, m') = 1$ and $W_p(B m, B m') = \gamma^{1/p}$.

Source: derived here. Background: [J. Farebrother, M. Pirotta, A. Tirinzoni, R. Munos, A. Lazaric
and A. Touati, *Temporal Difference Flows* (read: Section 4 and Appendix E)][farebrother2025flows].
-/
theorem bellman_wasserstein_sharp {P : Matrix Unit Unit ℝ} (hP : P ∈ rowStochastic ℝ Unit)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p : ℝ} (hp : 0 < p) :
    wasserstein p (diracProba (0 : ℝ)) (diracProba 1) = 1 ∧
    wasserstein p
      (bellman hP hγ0 hγ1 (fun _ => diracProba (0 : ℝ)) (fun _ => diracProba (0 : ℝ)) ())
      (bellman hP hγ0 hγ1 (fun _ => diracProba (0 : ℝ)) (fun _ => diracProba (1 : ℝ)) ()) =
        ENNReal.ofReal γ ^ (1 / p) := by
  have hP1 : P () () = 1 := by simpa using sum_row_of_mem_rowStochastic hP ()
  refine ⟨?_, ?_⟩
  · have h := wasserstein_dirac hp (0 : ℝ) 1
    simp only [edist_dist, dist_zero_left, norm_one, ENNReal.ofReal_one] at h
    exact h
  -- The first law is the Dirac mass at `0`.
  have hA : bellman hP hγ0 hγ1 (fun _ => diracProba (0 : ℝ)) (fun _ => diracProba 0) () =
      diracProba 0 := by
    refine ext_of_toReal fun E _ => ?_
    rw [bellman_apply hP hγ0 hγ1]
    simp only [Fintype.univ_unit, sum_singleton, hP1, one_mul]
    ring
  rw [hA]
  set B := bellman hP hγ0 hγ1 (fun _ => diracProba (0 : ℝ)) (fun _ => diracProba 1) () with hB
  -- The masses of the second law.
  have hB1 : (B : Measure ℝ) {1} = ENNReal.ofReal γ := by
    have h := bellman_apply hP hγ0 hγ1 (fun _ => diracProba (0 : ℝ)) (fun _ => diracProba 1) ()
      {1}
    simp only [Fintype.univ_unit, sum_singleton, hP1, one_mul] at h
    have h0 : ((diracProba (0 : ℝ) : Measure ℝ) {1}).toReal = 0 := by
      simp [diracProba]
    have h1 : ((diracProba (1 : ℝ) : Measure ℝ) {1}).toReal = 1 := by
      simp [diracProba]
    rw [h0, h1] at h
    have hγ' : ((B : Measure ℝ) {1}).toReal = γ := by rw [hB, h]; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top (B : Measure ℝ) {1}), hγ']
  have hcost : transportCost p (diracProba 0) B = ENNReal.ofReal γ := by
    refine le_antisymm ?_ ?_
    · -- The product coupling.
      refine (transportCost_le_of_isCoupling (isCoupling_prod _ _)).trans (le_of_eq ?_)
      rw [ProbabilityMeasure.toMeasure_prod]
      rw [lintegral_prod _
        (by fun_prop : Measurable fun z : ℝ × ℝ => edist z.1 z.2 ^ p).aemeasurable]
      rw [show (diracProba (0 : ℝ) : Measure ℝ) = Measure.dirac 0 from rfl, lintegral_dirac]
      have e0 : ∫⁻ x, edist (0 : ℝ) x ^ p ∂(diracProba (0 : ℝ) : Measure ℝ) = 0 := by
        rw [show (diracProba (0 : ℝ) : Measure ℝ) = Measure.dirac 0 from rfl, lintegral_dirac,
          edist_self, ENNReal.zero_rpow_of_pos hp]
      have e1 : ∫⁻ x, edist (0 : ℝ) x ^ p ∂(diracProba (1 : ℝ) : Measure ℝ) = 1 := by
        rw [show (diracProba (1 : ℝ) : Measure ℝ) = Measure.dirac 1 from rfl, lintegral_dirac,
          edist_dist, dist_zero_left, norm_one, ENNReal.ofReal_one, ENNReal.one_rpow]
      rw [hB, bellman, lintegral_mixture, Fintype.sum_sum_type]
      simp only [Fintype.univ_unit, sum_singleton, Sum.elim_inl, Sum.elim_inr, hP1, mul_one]
      rw [e0, e1, mul_zero, zero_add, mul_one]
      rfl
    · -- Every coupling charges the pairs `(0, 1)` with mass at least `γ`.
      refine le_iInf₂ fun π hπ => ?_
      set T : Set (ℝ × ℝ) := {z | z.1 = 0 ∧ z.2 = 1} with hT
      have hTm : MeasurableSet T :=
        (measurable_fst (measurableSet_singleton 0)).inter
          (measurable_snd (measurableSet_singleton 1))
      have h1 : (π : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' {1}) = ENNReal.ofReal γ := by
        rw [← Measure.map_apply measurable_snd (measurableSet_singleton 1), ← hπ.2, hB1]
      have h2 : (π : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' {0}ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_fst (measurableSet_singleton 0).compl, ← hπ.1]
        simp [diracProba]
      have h3 : Prod.snd ⁻¹' {1} ⊆ T ∪ Prod.fst ⁻¹' {0}ᶜ := by
        intro z hz
        by_cases h : z.1 = 0
        · exact Or.inl ⟨h, hz⟩
        · exact Or.inr h
      have h4 : ENNReal.ofReal γ ≤ (π : Measure (ℝ × ℝ)) T := by
        rw [← h1]
        refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
        rw [h2, add_zero]
      refine h4.trans ?_
      rw [← lintegral_indicator_one hTm]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ T
      · rw [Set.indicator_of_mem hz, Pi.one_apply, hz.1, hz.2, edist_dist, dist_zero_left,
          norm_one, ENNReal.ofReal_one, ENNReal.one_rpow]
      · rw [Set.indicator_of_notMem hz]
        exact bot_le
  rw [wasserstein, hcost]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.NoisedOccupancy
