/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedSensitivity
public import MathlibExt.Probability.FiniteProbability

/-!
# Optimizing a proxy reward

A policy is optimized for a learned reward `R`, the proxy, with a relative-entropy penalty, while
the quality of a response is measured by a true reward `U`. For a real strength `λ` let
`π_λ(y) = π_ref(y) e^{λ R(y)} / Z(λ)` be the tilt of the reference distribution by `e^{λ R}`. For
`λ > 0` it is the optimal policy of KL-regularized maximization of `R` with penalty coefficient
`1 / λ`; at `λ = 0` it is the reference distribution, and for `λ < 0` it is a tilt towards low
proxy reward. The true reward `E_{π_λ}[U]` changes with `λ` at the rate `Cov_{π_λ}(U, R)`, the
covariance under the tilt itself, and as `λ → ∞` the tilt tends to the reference distribution
conditioned on the responses of largest proxy reward in its support. When the proxy is the true
reward plus a noise that depends on an independent part of the response, the true reward under the
tilt by the proxy is the same as under the tilt by the true reward, at every strength, and the
divergence from the reference distribution grows by the divergence of the noise part, which is
nonnegative.

## Statements

* `proxyOptimization_rate_and_limit`: the rate of change of the true reward and the limit of the
  tilt.
* `proxyOptimization_independent_noise`: independent noise in the proxy at a fixed strength.

## References

* L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model Overoptimization*,
  Proceedings of the 40th International Conference on Machine Learning (ICML 2023) (not read;
  unverified).
-/

@[expose] public section

open MeasureTheory InformationTheory Finset Filter Topology
open MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} [Fintype Y]

/-! ### The tilt at strength `λ` -/

-- The tilt at strength `λ`, as a quotient of exponential sums.
private theorem optimalPolicy_inv_toReal (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) (l : ℝ)
    (y : Y) :
    (optimalPolicy r πref l⁻¹ x y).toReal =
      (πref x y).toReal * Real.exp (l * r (x, y)) /
        ∑ y', (πref x y').toReal * Real.exp (l * r (x, y')) := by
  rw [optimalPolicy_toReal]
  unfold partitionFunction
  simp only [div_inv_eq_mul, mul_comm (r _) l]

-- The derivative in `l` of `∑ y, q y * f y * exp (l * a y)`.
private theorem hasDerivAt_sum_mul_exp (q f a : Y → ℝ) (l : ℝ) :
    HasDerivAt (fun l' ↦ ∑ y, q y * f y * Real.exp (l' * a y))
      (∑ y, q y * f y * a y * Real.exp (l * a y)) l := by
  have h : ∀ y ∈ (univ : Finset Y), HasDerivAt (fun l' ↦ q y * f y * Real.exp (l' * a y))
      (q y * f y * a y * Real.exp (l * a y)) l := fun y _ ↦ by
    have := ((hasDerivAt_mul_const (a y) (x := l)).exp).const_mul (q y * f y)
    convert this using 1
    ring
  exact HasDerivAt.fun_sum h

-- For weights `w` and functions `a`, `f` on a finite set, the expectation of `f` under the
-- normalized tilted weights `w(y) e^{l a(y)} / ∑_{y'} w(y') e^{l a(y')}` has derivative in `l`
-- the covariance of `f` and `a` under them, at every `l` where the normalizing sum is not zero.
private theorem hasDerivAt_expectation_tilt (w a f : Y → ℝ) {l : ℝ}
    (hZ : ∑ y, w y * Real.exp (l * a y) ≠ 0) :
    HasDerivAt (fun l' ↦ expectation
        (fun y ↦ w y * Real.exp (l' * a y) / ∑ y', w y' * Real.exp (l' * a y')) f)
      (covariance (fun y ↦ w y * Real.exp (l * a y) / ∑ y', w y' * Real.exp (l * a y')) f a)
      l := by
  have hfun : (fun l' ↦ expectation
      (fun y ↦ w y * Real.exp (l' * a y) / ∑ y', w y' * Real.exp (l' * a y')) f) =
      fun l' ↦ (∑ y, w y * f y * Real.exp (l' * a y)) / ∑ y, w y * 1 * Real.exp (l' * a y) := by
    funext l'
    rw [expectation_div_sum]
    congr 1
    · exact Finset.sum_congr rfl fun y _ ↦ by ring
    · exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hZe : ∑ y, w y * 1 * Real.exp (l * a y) = ∑ y, w y * Real.exp (l * a y) :=
    Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfun]
  refine ((hasDerivAt_sum_mul_exp w f a l).div (hasDerivAt_sum_mul_exp w (fun _ ↦ 1) a l)
    (by rw [hZe]; exact hZ)).congr_deriv ?_
  rw [covariance_eq_sub (sum_div_sum_eq_one hZ), expectation_div_sum, expectation_div_sum,
    expectation_div_sum, hZe]
  set Z := ∑ y, w y * Real.exp (l * a y)
  have e1 : ∑ y, w y * 1 * a y * Real.exp (l * a y) = ∑ y, w y * Real.exp (l * a y) * a y :=
    Finset.sum_congr rfl fun y _ ↦ by ring
  have e2 : ∑ y, w y * f y * a y * Real.exp (l * a y) =
      ∑ y, w y * Real.exp (l * a y) * (f y * a y) := Finset.sum_congr rfl fun y _ ↦ by ring
  have e3 : ∑ y, w y * f y * Real.exp (l * a y) = ∑ y, w y * Real.exp (l * a y) * f y :=
    Finset.sum_congr rfl fun y _ ↦ by ring
  rw [e1, e2, e3]
  field_simp

-- The rate for the tilt by `e^{λ R}` of a reference distribution: the expectation of `U` has
-- derivative in `λ` the covariance of `U` and `R` under the tilt.
private theorem hasDerivAt_expectation_optimalPolicy (R U : X × Y → ℝ) (πref : X → PMF Y)
    (x : X) (l : ℝ) :
    HasDerivAt (fun l' ↦ expectation (fun y ↦ (optimalPolicy R πref l'⁻¹ x y).toReal)
        fun y ↦ U (x, y))
      (covariance (fun y ↦ (optimalPolicy R πref l⁻¹ x y).toReal) (fun y ↦ U (x, y))
        fun y ↦ R (x, y)) l := by
  have hfun : (fun l' y ↦ (optimalPolicy R πref l'⁻¹ x y).toReal) = fun l' y ↦
      (πref x y).toReal * Real.exp (l' * R (x, y)) /
        ∑ y', (πref x y').toReal * Real.exp (l' * R (x, y')) :=
    funext fun l' ↦ funext fun y ↦ optimalPolicy_inv_toReal R πref x l' y
  have hZ : ∑ y', (πref x y').toReal * Real.exp (l * R (x, y')) ≠ 0 := by
    have := partitionFunction_pos R πref l⁻¹ x
    unfold partitionFunction at this
    simp only [div_inv_eq_mul, mul_comm (R _) l] at this
    exact this.ne'
  have h := hasDerivAt_expectation_tilt (fun y ↦ (πref x y).toReal) (fun y ↦ R (x, y))
    (fun y ↦ U (x, y)) hZ
  have e : (fun l' ↦ expectation (fun y ↦ (optimalPolicy R πref l'⁻¹ x y).toReal)
      fun y ↦ U (x, y)) = fun l' ↦ expectation (fun y ↦ (πref x y).toReal *
        Real.exp (l' * R (x, y)) / ∑ y', (πref x y').toReal * Real.exp (l' * R (x, y')))
      fun y ↦ U (x, y) := funext fun l' ↦ by rw [congrFun hfun l']
  rw [e, congrFun hfun l]
  exact h

/-- **The true reward under proxy optimization moves at the rate of its covariance with the
proxy.** Let $Y$ be a finite set of responses to a prompt $x$, $\pi_{\mathrm{ref}}(\cdot \mid x)$ a
reference distribution on $Y$, and $R$ and $U$ real rewards on pairs of a prompt and a response,
the proxy and the true reward. For a real strength $\lambda$ let
$$\pi_\lambda(y) = \frac{\pi_{\mathrm{ref}}(y \mid x)\, e^{\lambda R(x, y)}}
{\sum_{y'} \pi_{\mathrm{ref}}(y' \mid x)\, e^{\lambda R(x, y')}}$$
be the tilt of the reference distribution by $e^{\lambda R(x, \cdot)}$; for $\lambda > 0$ it is
the optimal policy of KL-regularized maximization of $R$ with penalty coefficient $1/\lambda$.
Let $M$ be the largest value of $R(x, \cdot)$ on the support of $\pi_{\mathrm{ref}}(\cdot \mid x)$.
Then:

1. $\lambda \mapsto \sum_y \pi_\lambda(y) U(x, y)$ is differentiable at every real $\lambda$,
   with derivative the covariance
   $\sum_y \pi_\lambda(y) (U(x, y) - \bar U_\lambda)(R(x, y) - \bar R_\lambda)$, where
   $\bar U_\lambda$ and $\bar R_\lambda$ are the expectations of $U(x, \cdot)$ and $R(x, \cdot)$
   under $\pi_\lambda$;
2. as $\lambda \to \infty$, $\pi_\lambda(y)$ tends to
   $q(y) / \sum_{y'} q(y')$ for every $y$, where $q(y) = \pi_{\mathrm{ref}}(y \mid x)$ if
   $R(x, y) = M$ and $q(y) = 0$ otherwise: the reference distribution conditioned on the
   responses of its support of largest proxy reward.

Source: derived here. Background: L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward
Model Overoptimization*, ICML 2023 (not read; unverified). -/
theorem proxyOptimization_rate_and_limit {X Y : Type*} [Fintype Y] (R U : X × Y → ℝ)
    (πref : X → PMF Y) (x : X) :
    let π : ℝ → Y → ℝ := fun l y ↦ (optimalPolicy R πref l⁻¹ x y).toReal
    let M := ⨆ y : {y // πref x y ≠ 0}, R (x, y.1)
    let q : Y → ℝ := {y | R (x, y) = M}.indicator fun y ↦ (πref x y).toReal
    (∀ l, HasDerivAt (fun l' ↦ expectation (π l') fun y ↦ U (x, y))
      (covariance (π l) (fun y ↦ U (x, y)) fun y ↦ R (x, y)) l) ∧
    ∀ y, Tendsto (fun l ↦ π l y) atTop (𝓝 (q y / ∑ y', q y')) := by
  intro π M q
  set w : Y → ℝ := fun y ↦ (πref x y).toReal with hw
  set a : Y → ℝ := fun y ↦ R (x, y) with ha
  have hπ : ∀ l y, π l y = w y * Real.exp (l * a y) / ∑ y', w y' * Real.exp (l * a y') :=
    fun l y ↦ optimalPolicy_inv_toReal R πref x l y
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ ENNReal.toReal_nonneg
  refine ⟨fun l ↦ hasDerivAt_expectation_optimalPolicy R U πref x l, fun y ↦ ?_⟩
  · -- The limit: shift the exponents by the largest proxy reward on the support.
    have hne : ∀ y, w y ≠ 0 ↔ πref x y ≠ 0 := fun y ↦ by
      simp only [hw, ne_eq, ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top, or_false]
    have hS : Nonempty {y // πref x y ≠ 0} := by
      obtain ⟨y, hy⟩ := (πref x).support_nonempty
      exact ⟨⟨y, (PMF.mem_support_iff _ _).1 hy⟩⟩
    have hbdd : BddAbove (Set.range fun y : {y // πref x y ≠ 0} ↦ R (x, y.1)) :=
      (Set.finite_range _).bddAbove
    have hle : ∀ y, πref x y ≠ 0 → a y ≤ M := fun y hy ↦
      le_ciSup hbdd (⟨y, hy⟩ : {y // πref x y ≠ 0})
    obtain ⟨⟨y0, hy0⟩, hy0M⟩ := exists_eq_ciSup_of_finite (f := fun y : {y // πref x y ≠ 0} ↦
      R (x, y.1))
    set g : ℝ → Y → ℝ := fun l y ↦ w y * Real.exp (l * (a y - M)) with hg
    have hπg : ∀ l y, π l y = g l y / ∑ y', g l y' := fun l y ↦ by
      rw [hπ]
      have e : ∀ y', g l y' = w y' * Real.exp (l * a y') * Real.exp (-(l * M)) := fun y' ↦ by
        simp only [hg]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [e, Finset.sum_congr rfl fun y' _ ↦ e y', ← Finset.sum_mul,
        mul_div_mul_right _ _ (Real.exp_pos _).ne']
    have hlim : ∀ y, Tendsto (fun l ↦ g l y) atTop (𝓝 (q y)) := by
      intro y
      by_cases hw0' : w y = 0
      · have hq : q y = 0 := by
          simp only [q, Set.indicator_apply]
          split_ifs
          · exact hw0'
          · rfl
        simp only [hg, hw0', zero_mul, hq]
        exact tendsto_const_nhds
      · have hπy : πref x y ≠ 0 := (hne y).1 hw0'
        rcases (hle y hπy).lt_or_eq with hlt | heq
        · have hq : q y = 0 := by
            simp only [q, Set.indicator_apply, Set.mem_ofPred_eq]
            simp only [ha] at hlt
            simp only [hlt.ne, ↓reduceIte]
          rw [hq]
          have h1 : Tendsto (fun l : ℝ ↦ l * (a y - M)) atTop atBot :=
            tendsto_id.atTop_mul_const_of_neg (by linarith)
          simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (w y)
        · have hq : q y = w y := by
            simp only [q, Set.indicator_apply, Set.mem_ofPred_eq]
            simp only [ha] at heq
            simp only [heq, ↓reduceIte, hw]
          simp only [hg, heq, sub_self, mul_zero, Real.exp_zero, mul_one, hq]
          exact tendsto_const_nhds
    have hden : 0 < ∑ y', q y' := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y' _ ↦ ?_) (mem_univ y0))
      · have hq0 : q y0 = w y0 := by
          simp only [q, Set.indicator_apply, Set.mem_ofPred_eq]
          have : R (x, y0) = M := hy0M
          simp only [this, ↓reduceIte, hw]
        rw [hq0]
        exact lt_of_le_of_ne (hw0 y0) (Ne.symm ((hne y0).2 hy0))
      · exact Set.indicator_nonneg (fun y _ ↦ hw0 y) _
    have hsum : Tendsto (fun l ↦ ∑ y', g l y') atTop (𝓝 (∑ y', q y')) :=
      tendsto_finsetSum _ fun y' _ ↦ hlim y'
    simp_rw [hπg]
    exact (hlim y).div hsum hden.ne'

/-! ### Independent noise -/

section Noise

variable {A B : Type*} [Fintype A] [Fintype B]

-- With a product reference distribution, the partition function of `u(a) + N(b)` is the product
-- of the partition functions of `u` and `N`.
private theorem partitionFunction_prod (u : X × A → ℝ) (N : X × B → ℝ) (μA : X → PMF A)
    (μB : X → PMF B) (πref : X → PMF (A × B)) (x : X)
    (hπ : ∀ a b, πref x (a, b) = μA x a * μB x b) (β : ℝ) :
    partitionFunction (fun p ↦ u (p.1, p.2.1) + N (p.1, p.2.2)) πref β x =
      partitionFunction u μA β x * partitionFunction N μB β x := by
  unfold partitionFunction
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hπ, ENNReal.toReal_mul, add_div, Real.exp_add]
  ring

-- With a product reference distribution, the tilt by `u(a) + N(b)` is the product of the tilts
-- by `u` and by `N`.
private theorem optimalPolicy_prod_toReal (u : X × A → ℝ) (N : X × B → ℝ) (μA : X → PMF A)
    (μB : X → PMF B) (πref : X → PMF (A × B)) (x : X)
    (hπ : ∀ a b, πref x (a, b) = μA x a * μB x b) (β : ℝ) (a : A) (b : B) :
    (optimalPolicy (fun p ↦ u (p.1, p.2.1) + N (p.1, p.2.2)) πref β x (a, b)).toReal =
      (optimalPolicy u μA β x a).toReal * (optimalPolicy N μB β x b).toReal := by
  rw [optimalPolicy_toReal, optimalPolicy_toReal, optimalPolicy_toReal,
    partitionFunction_prod u N μA μB πref x hπ, hπ, ENNReal.toReal_mul]
  simp only [add_div, Real.exp_add]
  have hA := partitionFunction_pos u μA β x
  have hB := partitionFunction_pos N μB β x
  field_simp

end Noise

-- The divergence of the tilt by `e^{λ r}` from the reference distribution is nondecreasing in
-- `λ ≥ 0`.
private theorem monotoneOn_klDiv [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : X × Y → ℝ) (πref : X → PMF Y) (x : X) :
    MonotoneOn (fun l ↦ (klDiv (optimalPolicy r πref l⁻¹ x).toMeasure (πref x).toMeasure).toReal)
      (Set.Ici 0) := by
  intro a ha b hb hab
  rcases (Set.mem_Ici.1 ha).lt_or_eq with ha0 | ha0
  · have hanti := (antitoneOn_expectedReward_klDiv_optimalPolicy r πref x).1.2
    exact hanti (Set.mem_Ioi.2 (inv_pos.2 (ha0.trans_le hab))) (Set.mem_Ioi.2 (inv_pos.2 ha0))
      (inv_anti₀ ha0 hab)
  · subst ha0
    have h0 : (klDiv (optimalPolicy r πref (0 : ℝ)⁻¹ x).toMeasure (πref x).toMeasure).toReal =
        0 := by
      rw [(klDiv_optimalPolicy r πref x _).2, inv_zero, div_zero, zero_sub, neg_eq_zero]
      unfold partitionFunction
      simp only [div_zero, Real.exp_zero, mul_one,
        MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one, Real.log_one]
    simp only
    rw [h0]
    exact ENNReal.toReal_nonneg

/-- **Independent noise in the proxy does not change the true reward at a fixed strength.** Let
the responses to a prompt $x$ be pairs $(a, b)$ of elements of finite sets $A$ and $B$, in which
every subset is measurable, and let the reference distribution be a product:
$\pi_{\mathrm{ref}}((a, b) \mid x) = \mu_A(a \mid x)\, \mu_B(b \mid x)$. Let the true reward
$U(x, (a, b)) = u(x, a)$ depend on $a$ only, and the proxy $R(x, (a, b)) = u(x, a) + N(x, b)$ add
a noise that depends on $b$ only. For a real strength $\lambda$ and a reward $r$, let
$\pi^r_\lambda$ be the tilt of the reference distribution by $e^{\lambda r(x, \cdot)}$ (for
$\lambda > 0$, the optimal policy of KL-regularized maximization of $r$ with penalty coefficient
$1/\lambda$), and let $E_r(\lambda) = \sum_y \pi^r_\lambda(y) U(x, y)$ be the true reward under
it. Then:

1. $E_R(\lambda) = E_U(\lambda)$ for every $\lambda$: the true reward under the tilt by the proxy
   is the same as under the tilt by the true reward;
2. $E_U$ is nondecreasing;
3. the Kullback–Leibler divergence of $\pi^R_\lambda$ from the reference distribution is
   $k_A(\lambda) + k_B(\lambda)$, where $k_A(\lambda)$ is the divergence of the tilt of
   $\mu_A(\cdot \mid x)$ by $e^{\lambda u(x, \cdot)}$ from $\mu_A(\cdot \mid x)$ and
   $k_B(\lambda)$ that of the tilt of $\mu_B(\cdot \mid x)$ by $e^{\lambda N(x, \cdot)}$ from
   $\mu_B(\cdot \mid x)$;
4. $k_A$ and $k_B$ are nondecreasing on $[0, \infty)$.

The three divergences are finite, because a tilt charges exactly the responses that its reference
distribution charges, so they are taken as real numbers without loss.

Source: derived here. Background: L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward
Model Overoptimization*, ICML 2023 (not read; unverified). -/
theorem proxyOptimization_independent_noise {X A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (u : X × A → ℝ) (N : X × B → ℝ) (μA : X → PMF A)
    (μB : X → PMF B) (πref : X → PMF (A × B)) (x : X)
    (hπ : ∀ a b, πref x (a, b) = μA x a * μB x b) :
    let U : X × (A × B) → ℝ := fun p ↦ u (p.1, p.2.1)
    let R : X × (A × B) → ℝ := fun p ↦ u (p.1, p.2.1) + N (p.1, p.2.2)
    let E : (X × (A × B) → ℝ) → ℝ → ℝ := fun r l ↦
      expectation (fun y ↦ (optimalPolicy r πref l⁻¹ x y).toReal) fun y ↦ U (x, y)
    let kA : ℝ → ℝ := fun l ↦
      (klDiv (optimalPolicy u μA l⁻¹ x).toMeasure (μA x).toMeasure).toReal
    let kB : ℝ → ℝ := fun l ↦
      (klDiv (optimalPolicy N μB l⁻¹ x).toMeasure (μB x).toMeasure).toReal
    (∀ l, E R l = E U l) ∧ Monotone (E U) ∧
    (∀ l, (klDiv (optimalPolicy R πref l⁻¹ x).toMeasure (πref x).toMeasure).toReal =
      kA l + kB l) ∧
    MonotoneOn kA (Set.Ici 0) ∧ MonotoneOn kB (Set.Ici 0) := by
  intro U R E kA kB
  set πA : ℝ → A → ℝ := fun l a ↦ (optimalPolicy u μA l⁻¹ x a).toReal with hπA
  have hA1 : ∀ l, ∑ a, πA l a = 1 := fun l ↦ sum_toReal_eq_one _
  have hB1 : ∀ l, ∑ b, (optimalPolicy N μB l⁻¹ x b).toReal = 1 := fun l ↦ sum_toReal_eq_one _
  -- The tilt by `u(a) + N'(b)` is a product.
  have hfac : ∀ (N' : X × B → ℝ) l,
      (fun y ↦ (optimalPolicy (fun p ↦ u (p.1, p.2.1) + N' (p.1, p.2.2)) πref l⁻¹ x y).toReal) =
        fun z ↦ πA l z.1 * (optimalPolicy N' μB l⁻¹ x z.2).toReal := fun N' l ↦ funext fun z ↦
    optimalPolicy_prod_toReal u N' μA μB πref x hπ l⁻¹ z.1 z.2
  -- The true reward under the tilt by `u(a) + N'(b)` is its expectation under the tilt by `u`.
  have hE : ∀ (N' : X × B → ℝ) l, expectation
      (fun y ↦ (optimalPolicy (fun p ↦ u (p.1, p.2.1) + N' (p.1, p.2.2)) πref l⁻¹ x y).toReal)
      (fun y ↦ U (x, y)) = expectation (πA l) fun a ↦ u (x, a) := fun N' l ↦ by
    rw [hfac N' l]
    exact expectation_prod_fst (πA l) (sum_toReal_eq_one _) fun a ↦ u (x, a)
  have hU : U = fun p ↦ u (p.1, p.2.1) + (fun _ ↦ (0 : ℝ)) (p.1, p.2.2) := by
    funext p; simp [U]
  have hEU : ∀ l, E U l = expectation (πA l) fun a ↦ u (x, a) := fun l ↦ by
    have h := hE (fun _ ↦ 0) l
    rw [← hU] at h
    exact h
  refine ⟨fun l ↦ (hE N l).trans (hEU l).symm, ?_, fun l ↦ ?_, monotoneOn_klDiv u μA x,
    monotoneOn_klDiv N μB x⟩
  · -- The tilt by the true reward: the derivative is a variance.
    have hd := fun l ↦ hasDerivAt_expectation_optimalPolicy U U πref x l
    refine monotone_of_deriv_nonneg (fun l ↦ (hd l).differentiableAt) fun l ↦ ?_
    rw [(hd l).deriv, covariance_self]
    exact variance_nonneg (fun _ ↦ ENNReal.toReal_nonneg) _
  · -- The divergence splits.
    rw [(klDiv_optimalPolicy R πref x l⁻¹).2]
    change _ = (klDiv (optimalPolicy u μA l⁻¹ x).toMeasure (μA x).toMeasure).toReal +
      (klDiv (optimalPolicy N μB l⁻¹ x).toMeasure (μB x).toMeasure).toReal
    rw [(klDiv_optimalPolicy u μA x l⁻¹).2, (klDiv_optimalPolicy N μB x l⁻¹).2,
      partitionFunction_prod u N μA μB πref x hπ,
      Real.log_mul (partitionFunction_pos u μA l⁻¹ x).ne' (partitionFunction_pos N μB l⁻¹ x).ne']
    have hsum : expectation (fun y ↦ (optimalPolicy R πref l⁻¹ x y).toReal)
        (fun y ↦ R (x, y)) = expectation (πA l) (fun a ↦ u (x, a)) +
          expectation (fun b ↦ (optimalPolicy N μB l⁻¹ x b).toReal) fun b ↦ N (x, b) := by
      rw [hfac N l, show (fun y : A × B ↦ R (x, y)) =
        fun z ↦ (fun z : A × B ↦ u (x, z.1)) z + (fun z : A × B ↦ N (x, z.2)) z from rfl,
        expectation_add, expectation_prod_fst (πA l) (hB1 l) (fun a ↦ u (x, a)),
        expectation_prod_snd (fun b ↦ (optimalPolicy N μB l⁻¹ x b).toReal) (hA1 l)
          (fun b ↦ N (x, b))]
    change expectation _ _ / _ - _ = expectation _ _ / _ - _ + (expectation _ _ / _ - _)
    rw [hsum, add_div]
    ring

end Cslib.MachineLearning.KLRegularizedReward
