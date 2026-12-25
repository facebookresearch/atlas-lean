/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Set.Finite.Range

/-!
# A squared loss in a policy and a value

For a finite set of responses, a reference policy $\pi_{\mathrm{ref}}$, a sampling distribution
$\mu$, a reward $r$ and a temperature $\tau \ne 0$, the loss
$L(\pi, V) = \frac12 \sum_y \mu(y) (r(y) - V - \tau \log(\pi(y)/\pi_{\mathrm{ref}}(y)))^2$ is a
loss in a policy $\pi$ and a value $V$ that needs one sampled response per prompt.

* `valuePolicyLoss_eq_zero_iff`: the loss, summed over prompts with nonnegative weights, is
  nonnegative and vanishes exactly at the KL-regularized optimal policy and its soft value.
* `valuePolicyLoss_policy_error`: a policy that minimizes the loss for a fixed value $V$ solves a
  first-order equation, and its log-ratio to the optimal policy is bounded by the error of $V$
  times the oscillation of $\pi/\mu$.

## References

* [P. H. Richemond, Y. Tang, D. Guo, D. Calandriello, M. Gheshlaghi Azar, R. Rafailov,
  B. Avila Pires, E. Tarassov, L. Spangher, W. Ellsworth, A. Severyn, J. Mallinson, L. Shani,
  G. Shamir, R. Joshi, T. Liu, R. Munos and B. Piot, *Offline Regularised Reinforcement Learning
  for Large Language Models Alignment* (§3.1, Theorem 1 and its proof, p. 4; §3.2,
  Proposition 1, p. 5; Appendix A, pp. 17–18)][richemond2024offline]
-/

@[expose] public section

namespace Cslib.MachineLearning.ValuePolicyLoss

open Finset

-- The derivative at `0` of one term of the loss along the direction `c`.
private lemma hasDerivAt_term (a b p q c τ : ℝ) (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (fun t => a * (b - τ * Real.log ((p + t * c) / q)) ^ 2 / 2)
      (-(τ * a * (b - τ * Real.log (p / q)) * c / p)) 0 := by
  have h1 : HasDerivAt (fun t => (p + t * c) / q) (1 * c / q) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add p).div_const q
  have hne : (p + 0 * c) / q ≠ 0 := by rw [zero_mul, add_zero]; exact (div_pos hp hq).ne'
  have h2 := ((h1.log hne).const_mul τ).const_sub b
  have h3 := ((h2.pow 2).const_mul a).div_const 2
  convert h3 using 1
  · rw [zero_mul, add_zero]
    field_simp
    ring

-- First-order condition: `μ y e y / π y` does not depend on `y` at a minimizing `π`.
private lemma foc {Y : Type*} [Fintype Y] {τ : ℝ} (hτ : τ ≠ 0) {πref μ r π : Y → ℝ}
    (hπref : ∀ y, 0 < πref y) (hπ : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1) {V : ℝ}
    (hmin : ∀ q : Y → ℝ, (∀ y, 0 < q y) → ∑ y, q y = 1 →
      ∑ y, μ y * (r y - V - τ * Real.log (π y / πref y)) ^ 2 / 2 ≤
        ∑ y, μ y * (r y - V - τ * Real.log (q y / πref y)) ^ 2 / 2) (y z : Y) :
    μ y * (r y - V - τ * Real.log (π y / πref y)) / π y =
      μ z * (r z - V - τ * Real.log (π z / πref z)) / π z := by
  classical
  by_cases hyz : y = z
  · rw [hyz]
  set c : Y → ℝ := fun w => (if w = y then 1 else 0) - (if w = z then 1 else 0) with hc
  set g : ℝ → ℝ := fun t => ∑ w, μ w * (r w - V - τ * Real.log ((π w + t * c w) / πref w)) ^ 2 / 2
  have hderiv : HasDerivAt g (∑ w, -(τ * μ w * (r w - V - τ * Real.log (π w / πref w)) * c w /
      π w)) 0 :=
    HasDerivAt.fun_sum fun w _ => hasDerivAt_term (μ w) (r w - V) (π w) (πref w) (c w) τ (hπ w)
      (hπref w)
  have hmin' : IsLocalMin g 0 := by
    have hδ : 0 < min (π y) (π z) := lt_min (hπ y) (hπ z)
    refine Metric.eventually_nhds_iff.2 ⟨min (π y) (π z), hδ, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    have hty : -π y < t := by
      have := (abs_lt.1 ht).1; linarith [min_le_left (π y) (π z)]
    have htz : t < π z := by
      have := (abs_lt.1 ht).2; linarith [min_le_right (π y) (π z)]
    have hq : ∀ w, 0 < π w + t * c w := by
      intro w
      simp only [hc]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hyz
      · subst h1; linarith
      · subst h2; linarith
      · simpa using hπ w
    have hsum : ∑ w, (π w + t * c w) = 1 := by
      rw [sum_add_distrib, hπ1, ← mul_sum]
      simp [hc, sum_sub_distrib]
    have := hmin (fun w => π w + t * c w) hq hsum
    simpa [g, zero_mul, add_zero] using this
  have h0 := hmin'.hasDerivAt_eq_zero hderiv
  have key : ∑ w, -(τ * μ w * (r w - V - τ * Real.log (π w / πref w)) * c w / π w) =
      -τ * (μ y * (r y - V - τ * Real.log (π y / πref y)) / π y -
        μ z * (r z - V - τ * Real.log (π z / πref z)) / π z) := by
    have e : ∀ w, -(τ * μ w * (r w - V - τ * Real.log (π w / πref w)) * c w / π w) =
        -τ * ((if w = y then μ w * (r w - V - τ * Real.log (π w / πref w)) / π w else 0) -
          (if w = z then μ w * (r w - V - τ * Real.log (π w / πref w)) / π w else 0)) := by
      intro w
      simp only [hc]
      split_ifs <;> ring
    rw [sum_congr rfl fun w _ => e w, ← mul_sum, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
    simp
  rw [key] at h0
  have h1 : τ * (μ y * (r y - V - τ * Real.log (π y / πref y)) / π y -
      μ z * (r z - V - τ * Real.log (π z / πref z)) / π z) = 0 := by
    linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hτ)


/-- **The loss vanishes exactly at the regularized optimal policy and its soft value.** Let $X$
and $Y$ be finite sets of prompts and responses, $\rho(x) \ge 0$ weights on the prompts and
$\tau \ne 0$ a real number. For every prompt $x$ let $\pi_{\mathrm{ref}}(\cdot \mid x)$ and
$\mu(\cdot \mid x)$ be nonnegative weights on $Y$ with $\mu(y \mid x) = 0$ exactly when
$\pi_{\mathrm{ref}}(y \mid x) = 0$, and let $r(x, y)$ be real rewards. Let
$V^*(x) = \tau \log \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\tau}$ and
$\pi^*(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{(r(x, y) - V^*(x))/\tau}$. Let
$\pi(\cdot \mid x)$ be a probability vector on $Y$ for every prompt $x$, with
$\pi(y \mid x) > 0$ when $\pi_{\mathrm{ref}}(y \mid x) > 0$ and $\pi(y \mid x) = 0$ when
$\pi_{\mathrm{ref}}(y \mid x) = 0$, and let $V(x)$ be real numbers. Let
$$L(\pi, V) = \sum_x \rho(x)\, \frac12 \sum_y \mu(y \mid x) \Bigl(r(x, y) - V(x) -
  \tau \log \frac{\pi(y \mid x)}{\pi_{\mathrm{ref}}(y \mid x)}\Bigr)^2,$$
with the natural logarithm, $0 / 0 = 0$ and $\log 0 = 0$. Then $L(\pi, V) \ge 0$, and
$L(\pi, V) = 0$ if and only if $V(x) = V^*(x)$ and $\pi(\cdot \mid x) = \pi^*(\cdot \mid x)$ for
every prompt $x$ with $\rho(x) > 0$.

The policies are supported in the support of $\pi_{\mathrm{ref}}(\cdot \mid x)$: without this, a
policy that puts mass outside that support also has loss $0$ for a suitable $V$, since the loss
does not see that mass.

Source: [P. H. Richemond, Y. Tang, D. Guo, D. Calandriello, M. Gheshlaghi Azar, R. Rafailov, B.
Avila Pires, E. Tarassov, L. Spangher, W. Ellsworth, A. Severyn, J. Mallinson, L. Shani, G. Shamir,
R. Joshi, T. Liu, R. Munos and B. Piot, *Offline Regularised Reinforcement Learning for Large
Language Models Alignment* (§3.1, Theorem 1 and its proof, p. 4)][richemond2024offline], by the
argument of that proof. Theorem 1 there assumes only that $\mu(\cdot \mid x)$ and
$\pi_{\mathrm{ref}}(\cdot \mid x)$ have the same support; its proof uses that $\pi(\cdot \mid x)$
has its whole mass on that support, and this hypothesis is added here. -/
theorem valuePolicyLoss_eq_zero_iff {X Y : Type*} [Fintype X] [Fintype Y] {ρ : X → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) {τ : ℝ} (hτ : τ ≠ 0) {πref μ r π : X → Y → ℝ}
    (hπref : ∀ x y, 0 ≤ πref x y) (hμ0 : ∀ x y, 0 ≤ μ x y)
    (hμ : ∀ x y, μ x y = 0 ↔ πref x y = 0) (hπ0 : ∀ x y, πref x y ≠ 0 → 0 < π x y)
    (hπ1 : ∀ x y, πref x y = 0 → π x y = 0) (hπs : ∀ x, ∑ y, π x y = 1) (V : X → ℝ)
    {Vs : X → ℝ} (hVs : ∀ x, Vs x = τ * Real.log (∑ y, πref x y * Real.exp (r x y / τ)))
    {πs : X → Y → ℝ} (hπs' : ∀ x y, πs x y = πref x y * Real.exp ((r x y - Vs x) / τ)) :
    0 ≤ ∑ x, ρ x * (∑ y, μ x y * (r x y - V x - τ * Real.log (π x y / πref x y)) ^ 2 / 2) ∧
    (∑ x, ρ x * (∑ y, μ x y * (r x y - V x - τ * Real.log (π x y / πref x y)) ^ 2 / 2) = 0 ↔
      ∀ x, 0 < ρ x → V x = Vs x ∧ ∀ y, π x y = πs x y) := by
  have hS : ∀ x, 0 ≤ ∑ y, μ x y * (r x y - V x - τ * Real.log (π x y / πref x y)) ^ 2 / 2 :=
    fun x => sum_nonneg fun y _ => div_nonneg (mul_nonneg (hμ0 x y) (sq_nonneg _)) zero_le_two
  have hT : ∀ x, 0 ≤ ρ x *
      ∑ y, μ x y * (r x y - V x - τ * Real.log (π x y / πref x y)) ^ 2 / 2 :=
    fun x => mul_nonneg (hρ x) (hS x)
  refine ⟨sum_nonneg fun x _ => hT x, fun h x hx => ?_, fun h => ?_⟩
  · have hx0 := (sum_eq_zero_iff_of_nonneg fun x _ => hT x).1 h x (mem_univ x)
    have hSx := (mul_eq_zero.1 hx0).resolve_left hx.ne'
    have he : ∀ y, πref x y ≠ 0 → r x y - V x - τ * Real.log (π x y / πref x y) = 0 := by
      intro y hy
      have h1 := (sum_eq_zero_iff_of_nonneg fun y _ =>
        div_nonneg (mul_nonneg (hμ0 x y) (sq_nonneg _)) zero_le_two).1 hSx y (mem_univ y)
      have hμy : μ x y ≠ 0 := fun h' => hy ((hμ x y).1 h')
      rw [div_eq_zero_iff, mul_eq_zero] at h1
      rcases h1 with (h1 | h1) | h1
      · exact absurd h1 hμy
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
      · norm_num at h1
    have hform : ∀ y, π x y = πref x y * Real.exp ((r x y - V x) / τ) := by
      intro y
      by_cases hy : πref x y = 0
      · rw [hy, zero_mul]; exact hπ1 x y hy
      · have hpos : 0 < πref x y := lt_of_le_of_ne (hπref x y) (Ne.symm hy)
        have hlog : Real.log (π x y / πref x y) = (r x y - V x) / τ := by
          field_simp
          linarith [he y hy]
        rw [← hlog, Real.exp_log (div_pos (hπ0 x y hy) hpos)]
        field_simp
    have hZ : ∑ y, πref x y * Real.exp (r x y / τ) = Real.exp (V x / τ) := by
      have h1 : ∑ y, πref x y * Real.exp ((r x y - V x) / τ) = 1 := by
        rw [← hπs x]; exact sum_congr rfl fun y _ => (hform y).symm
      have h2 : ∑ y, πref x y * Real.exp ((r x y - V x) / τ) =
          (∑ y, πref x y * Real.exp (r x y / τ)) * Real.exp (-(V x / τ)) := by
        rw [sum_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [h2] at h1
      calc ∑ y, πref x y * Real.exp (r x y / τ)
          = (∑ y, πref x y * Real.exp (r x y / τ)) * Real.exp (-(V x / τ)) *
              Real.exp (V x / τ) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = Real.exp (V x / τ) := by rw [h1, one_mul]
    have hV : V x = Vs x := by
      rw [hVs, hZ, Real.log_exp]
      field_simp
    exact ⟨hV, fun y => by rw [hform y, hπs', hV]⟩
  · refine sum_eq_zero fun x _ => ?_
    rcases eq_or_lt_of_le (hρ x) with hx | hx
    · rw [← hx, zero_mul]
    obtain ⟨hV, hπ⟩ := h x hx
    refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
    by_cases hy : πref x y = 0
    · rw [(hμ x y).2 hy, zero_mul, zero_div]
    · rw [hπ y, hπs', hV, mul_div_cancel_left₀ _ hy, Real.log_exp]
      have : τ * ((r x y - Vs x) / τ) = r x y - Vs x := by field_simp
      rw [this]
      ring

/-- **A policy that minimizes the loss for a wrong value is near the optimal policy.** Let $Y$ be
a finite set and $\tau \ne 0$ a real number, let $\pi_{\mathrm{ref}}(y) > 0$ be weights on $Y$, let
$\mu$ be a probability vector on $Y$ with $\mu(y) > 0$ for every $y$, let $r(y)$ be real rewards
and $V$ a real number. Let $V^* = \tau \log \sum_y \pi_{\mathrm{ref}}(y)\, e^{r(y)/\tau}$ and
$\pi^*(y) = \pi_{\mathrm{ref}}(y)\, e^{(r(y) - V^*)/\tau}$. Let $\pi$ be a probability vector with
$\pi(y) > 0$ for every $y$ that minimizes
$$L(q) = \frac12 \sum_y \mu(y)
  \Bigl(r(y) - V - \tau \log \frac{q(y)}{\pi_{\mathrm{ref}}(y)}\Bigr)^2$$
over the probability vectors $q$ with $q(y) > 0$ for every $y$, where $\log$ is the natural
logarithm, and let
$D = \sum_y \mu(y) \bigl(r(y) - \tau \log(\pi(y)/\pi_{\mathrm{ref}}(y))\bigr) - V$. Then:

1. $r(y) - V - \tau \log(\pi(y)/\pi_{\mathrm{ref}}(y)) = (\pi(y)/\mu(y))\, D$ for every $y$;
2. $|\log(\pi(y)/\pi^*(y))| \le (|D| / |\tau|)\,(M - m)$ for every $y$, where $M$ and $m$ are the
   largest and the smallest values of $\pi(z)/\mu(z)$ over $z \in Y$;
3. $|\log(\pi(y)/\pi^*(y))| \le (2 |D| / |\tau|) \max_z |1 - \pi(z)/\mu(z)|$ for every $y$.

Source: [P. H. Richemond, Y. Tang, D. Guo, D. Calandriello, M. Gheshlaghi Azar, R. Rafailov, B.
Avila Pires, E. Tarassov, L. Spangher, W. Ellsworth, A. Severyn, J. Mallinson, L. Shani, G. Shamir,
R. Joshi, T. Liu, R. Munos and B. Piot, *Offline Regularised Reinforcement Learning for Large
Language Models Alignment* (§3.2, Proposition 1, p. 5, and its proof in Appendix A, (9)–(14), pp.
17–18)][richemond2024offline]: item 1 is (11) in that proof, which gives (5), and item 3 is (6).
There (11) comes from a Lagrangian; here it comes from minimality along the directions $e_y - e_z$.
Derived here: item 2 and its proof, and item 3 as its consequence. -/
theorem valuePolicyLoss_policy_error {Y : Type*} [Fintype Y] {τ : ℝ} (hτ : τ ≠ 0)
    {πref μ r π : Y → ℝ} (hπref : ∀ y, 0 < πref y) (hμ : ∀ y, 0 < μ y) (hμ1 : ∑ y, μ y = 1)
    (hπ : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1) {V : ℝ}
    (hmin : ∀ q : Y → ℝ, (∀ y, 0 < q y) → ∑ y, q y = 1 →
      ∑ y, μ y * (r y - V - τ * Real.log (π y / πref y)) ^ 2 / 2 ≤
        ∑ y, μ y * (r y - V - τ * Real.log (q y / πref y)) ^ 2 / 2)
    {D : ℝ} (hD : D = ∑ y, μ y * (r y - τ * Real.log (π y / πref y)) - V)
    {Vs : ℝ} (hVs : Vs = τ * Real.log (∑ y, πref y * Real.exp (r y / τ)))
    {πs : Y → ℝ} (hπs : ∀ y, πs y = πref y * Real.exp ((r y - Vs) / τ)) :
    (∀ y, r y - V - τ * Real.log (π y / πref y) = π y / μ y * D) ∧
    (∀ y, |Real.log (π y / πs y)| ≤ |D| / |τ| * ((⨆ z, π z / μ z) - ⨅ z, π z / μ z)) ∧
    ∀ y, |Real.log (π y / πs y)| ≤ 2 * |D| / |τ| * ⨆ z, |1 - π z / μ z| := by
  have hne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hπ1
  obtain ⟨y₀⟩ := hne
  have : Nonempty Y := ⟨y₀⟩
  set e : Y → ℝ := fun y => r y - V - τ * Real.log (π y / πref y) with he
  set k := μ y₀ * e y₀ / π y₀
  have hk : ∀ y, e y = k * π y / μ y := by
    intro y
    have h : μ y * e y / π y = k := foc hτ hπref hπ hπ1 hmin y y₀
    rw [← h]
    field_simp [(hπ y).ne', (hμ y).ne']
  have hkD : k = D := by
    have h1 : ∑ y, μ y * e y = k := by
      rw [sum_congr rfl fun y _ => by rw [hk y]]
      have : ∀ y, μ y * (k * π y / μ y) = k * π y := fun y => by
        field_simp [(hμ y).ne']
      rw [sum_congr rfl fun y _ => this y, ← mul_sum, hπ1, mul_one]
    have h2 : ∑ y, μ y * e y = D := by
      rw [hD]
      have : ∀ y, μ y * e y = μ y * (r y - τ * Real.log (π y / πref y)) - V * μ y :=
        fun y => by simp only [he]; ring
      rw [sum_congr rfl fun y _ => this y, sum_sub_distrib, ← mul_sum, hμ1, mul_one]
    rw [← h1, h2]
  have item1 : ∀ y, e y = π y / μ y * D := fun y => by
    rw [hk y, hkD]; ring
  have item2 : ∀ y, |Real.log (π y / πs y)| ≤
      |D| / |τ| * ((⨆ z, π z / μ z) - ⨅ z, π z / μ z) := by
    intro y
    -- The logarithm of the ratio to the optimal policy.
    have hZ : 0 < ∑ y, πref y * Real.exp (r y / τ) :=
      sum_pos (fun y _ => mul_pos (hπref y) (Real.exp_pos _)) ⟨y₀, mem_univ _⟩
    have hπsp : ∀ y, 0 < πs y := fun y => by rw [hπs]; exact mul_pos (hπref y) (Real.exp_pos _)
    have hf : ∀ y, Real.log (π y / πs y) = (Vs - V) / τ - π y / μ y * D / τ := by
      intro y
      have h1 := item1 y
      simp only [he] at h1
      rw [Real.log_div (hπ y).ne' (hπsp y).ne', hπs, Real.log_mul (hπref y).ne'
        (Real.exp_pos _).ne', Real.log_exp]
      rw [Real.log_div (hπ y).ne' (hπref y).ne'] at h1
      have h2 : Real.log (π y) - Real.log (πref y) = (r y - V - π y / μ y * D) / τ := by
        rw [eq_div_iff hτ]
        linear_combination -h1
      rw [show Real.log (π y) - (Real.log (πref y) + (r y - Vs) / τ) =
        (Real.log (π y) - Real.log (πref y)) - (r y - Vs) / τ by ring, h2]
      ring
    have hsum : ∑ y, πs y = 1 := by
      have e1 : ∀ y, πs y = πref y * Real.exp (r y / τ) / Real.exp (Vs / τ) := fun y => by
        rw [hπs, mul_div_assoc, ← Real.exp_sub]
        congr 2
        ring
      rw [sum_congr rfl fun y _ => e1 y, ← sum_div, hVs, mul_div_cancel_left₀ _ hτ,
        Real.exp_log hZ, div_self hZ.ne']
    obtain ⟨y₁, -, hy₁⟩ := exists_le_of_sum_le univ_nonempty (f := πs) (g := π)
      (by rw [hsum, hπ1])
    obtain ⟨y₂, -, hy₂⟩ := exists_le_of_sum_le univ_nonempty (f := π) (g := πs)
      (by rw [hsum, hπ1])
    have hf1 : 0 ≤ Real.log (π y₁ / πs y₁) :=
      Real.log_nonneg ((one_le_div (hπsp y₁)).2 hy₁)
    have hf2 : Real.log (π y₂ / πs y₂) ≤ 0 :=
      Real.log_nonpos (div_nonneg (hπ y₂).le (hπsp y₂).le) ((div_le_one (hπsp y₂)).2 hy₂)
    have hbdd : BddAbove (Set.range fun z => π z / μ z) := (Set.finite_range _).bddAbove
    have hbdd' : BddBelow (Set.range fun z => π z / μ z) := (Set.finite_range _).bddBelow
    have hosc : ∀ a b, |π a / μ a - π b / μ b| ≤ (⨆ z, π z / μ z) - ⨅ z, π z / μ z := by
      intro a b
      have ha1 := le_ciSup hbdd a
      have ha2 := ciInf_le hbdd' a
      have hb1 := le_ciSup hbdd b
      have hb2 := ciInf_le hbdd' b
      rw [abs_le]
      constructor <;> linarith
    have hdiff : ∀ a b, Real.log (π a / πs a) - Real.log (π b / πs b) =
        (π b / μ b - π a / μ a) * (D / τ) := by
      intro a b
      rw [hf a, hf b]
      ring
    have hbound : ∀ a b, Real.log (π a / πs a) - Real.log (π b / πs b) ≤
        |D| / |τ| * ((⨆ z, π z / μ z) - ⨅ z, π z / μ z) := by
      intro a b
      rw [hdiff a b]
      calc (π b / μ b - π a / μ a) * (D / τ) ≤ |(π b / μ b - π a / μ a) * (D / τ)| := le_abs_self _
        _ = |π b / μ b - π a / μ a| * (|D| / |τ|) := by rw [abs_mul, abs_div]
        _ ≤ ((⨆ z, π z / μ z) - ⨅ z, π z / μ z) * (|D| / |τ|) :=
            mul_le_mul_of_nonneg_right (hosc b a) (by positivity)
        _ = _ := by ring
    rw [abs_le]
    constructor
    · linarith [hbound y₁ y]
    · linarith [hbound y y₂]
  refine ⟨item1, item2, fun y => ?_⟩
  have hS : ∀ z, |1 - π z / μ z| ≤ ⨆ z, |1 - π z / μ z| :=
    fun z => le_ciSup (f := fun z => |1 - π z / μ z|) (Set.finite_range _).bddAbove z
  have hM : (⨆ z, π z / μ z) ≤ 1 + ⨆ z, |1 - π z / μ z| :=
    ciSup_le fun z => by linarith [(abs_le.1 (hS z)).1]
  have hm : 1 - (⨆ z, |1 - π z / μ z|) ≤ ⨅ z, π z / μ z :=
    le_ciInf fun z => by linarith [(abs_le.1 (hS z)).2]
  calc |Real.log (π y / πs y)| ≤ |D| / |τ| * ((⨆ z, π z / μ z) - ⨅ z, π z / μ z) := item2 y
    _ ≤ |D| / |τ| * (2 * ⨆ z, |1 - π z / μ z|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * |D| / |τ| * ⨆ z, |1 - π z / μ z| := by ring

end Cslib.MachineLearning.ValuePolicyLoss
