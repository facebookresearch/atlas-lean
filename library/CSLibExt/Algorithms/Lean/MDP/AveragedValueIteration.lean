/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.FiniteHorizonTerminal
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum

/-!
# Averaged value iteration: error propagation and total variance

Averaged value iteration keeps a discounted sum `s_k = q_k + γ s_{k-1}` of action-value estimates
`q_k` and the values `v_k(x) = max_a s_k(x, a) - γ max_a s_{k-1}(x, a)`; it returns the
non-stationary policy that plays the greedy policies of `s_K, s_{K-1}, …, s_1` in this order and
then the greedy policy of `s_0` for ever. As Kozuno et al. (2022) note, it is the limit of
mirror-descent value iteration with KL and entropy regularization when both coefficients tend to
zero with a fixed ratio.

For rewards in `[-1, 1]` and `0 ≤ γ < 1`, the first theorem bounds a discounted sum of standard
deviations along any sequence of deterministic policies by `3 H^{3/2}`, with `H = 1/(1 - γ)`, for
values `u_k` with `|u_0| ≤ H` obtained by the Bellman operators of the policies. The second bounds
the suboptimality of the returned policy in terms of the errors of the estimates `q_k`, for any
estimates. The sample complexity with a generative model, which uses both, is in
`CSLibExt.Algorithms.Lean.MDP.AveragedValueIterationSamples`.

## References

* [T. Kozuno, W. Yang, N. Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi Azar,
  M. Valko, R. Munos, O. Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with a
  Generative Model is Minimax Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and
  Appendices C to E)][kozuno2022kl]
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S]

/-- **Iterates of averaged value iteration with a given update rule.** Let $S$ be a set of states,
$A$ a finite nonempty set of actions and $\gamma \in \mathbb{R}$, and for every $k$ let $Q_k$ map a
function $v : S \to \mathbb{R}$ to action values $Q_k(v) : S \times A \to \mathbb{R}$. The iterates
are $s_0 = 0$, $v_0 = 0$ and $$s_{k+1} = Q_k(v_k) + \gamma s_k, \qquad v_{k+1}(x) = \max_a
s_{k+1}(x, a) - \gamma \max_a s_k(x, a).$$

Source: [T. Kozuno, W. Yang, N. Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi
Azar, M. Valko, R. Munos, O. Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with
a Generative Model is Minimax Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and
Appendices C to E)][kozuno2022kl], for this iteration with a generative model; here with any update
rule. -/
noncomputable def avgIter [Fintype A] [Nonempty A] (γ : ℝ) (Q : ℕ → (S → ℝ) → S → A → ℝ) :
    ℕ → (S → A → ℝ) × (S → ℝ)
  | 0 => (0, 0)
  | k + 1 =>
    (fun x a => Q k (avgIter γ Q k).2 x a + γ * (avgIter γ Q k).1 x a,
      fun x => univ.sup' univ_nonempty
          (fun a => Q k (avgIter γ Q k).2 x a + γ * (avgIter γ Q k).1 x a) -
        γ * univ.sup' univ_nonempty ((avgIter γ Q k).1 x))

/-- **Value of a non-stationary policy that ends with a stationary one.** Let $M$ be a Markov
decision process with finitely many states, stochastic transition probabilities $P$ and real rewards
$r$, let $0 \le \gamma < 1$, and let $\pi_0, \pi_1, \dots$ be deterministic policies. The value of
the policy that plays $\pi_k, \pi_{k-1}, \dots, \pi_1$ and then $\pi_0$ for ever is $u_k$, where
$u_0$ is the value of $\pi_0$ and $$u_{k+1}(x) = r(x, \pi_{k+1} x) + \gamma \sum_y P(y \mid x,
\pi_{k+1} x)\, u_k(y).$$

Source: the value of the non-stationary policy returned by the algorithm of [T. Kozuno, W. Yang, N.
Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi Azar, M. Valko, R. Munos, O.
Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with a Generative Model is Minimax
Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and Appendices C to E)][kozuno2022kl]. -/
noncomputable def nonstationaryValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : ℕ → S → A) : ℕ → S → ℝ :=
  FiniteHorizon.finiteHorizonPolicyValueTerminal M γ (policyValue M γ hM hγ0 hγ1 (π 0)) π

/-- **Standard deviation of a function under a transition law.** Let $M$ have finitely many states
and real transition weights $P(y \mid x, a)$. For $f : S \to \mathbb{R}$ let $$\sigma(f)(x, a) =
\sqrt{\sum_y P(y \mid x, a) \Bigl(f(y) - \sum_z P(z \mid x, a) f(z)\Bigr)^2},$$ with $\sqrt t = 0$
for $t < 0$.

Source: introduced here as notation. -/
noncomputable def stdDev (M : MDP S A ℝ) (f : S → ℝ) (x : S) (a : A) : ℝ :=
  √(∑ y, M.prob x a y * (f y - ∑ z, M.prob x a z * f z) ^ 2)

/-- **Discounted sum of standard deviations along a sequence of deterministic policies.** Let $M$
have finitely many states and real transition weights $P(y \mid x, a)$, let $\gamma \in \mathbb{R}$,
let $\pi_1, \pi_2, \dots$ be deterministic policies and $u_0, u_1, \dots$ functions on the states.
For $f : S \to \mathbb{R}$ let $$\sigma(f)(x, a) = \sqrt{\sum_y P(y \mid x, a) \Bigl(f(y) - \sum_z
P(z \mid x, a) f(z)\Bigr)^2},$$ with $\sqrt t = 0$ for $t < 0$. Then $g_0 = 0$ and $$g_{k+1}(x) =
\sigma(u_k)(x, \pi_{k+1} x) + \gamma \sum_y P(y \mid x, \pi_{k+1} x)\, g_k(y).$$

Source: a sum of this kind, along the policies of the algorithm, is bounded in [T. Kozuno, W. Yang,
N. Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi Azar, M. Valko, R. Munos, O.
Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with a Generative Model is Minimax
Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and Appendices C to E)][kozuno2022kl]; here
along any sequence of deterministic policies. -/
noncomputable def accumulatedStd (M : MDP S A ℝ) (γ : ℝ) (π : ℕ → S → A) (u : ℕ → S → ℝ) :
    ℕ → S → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x => stdDev M (u k) x (π (k + 1) x) +
      γ * ∑ y, M.prob x (π (k + 1) x) y * accumulatedStd M γ π u k y

/-! ### Weighted sums under a transition law -/

section Weighted

variable {M : MDP S A ℝ} (hM : M.Stochastic)
include hM

-- Weighted sums are monotone.
private theorem wsum_mono {x : S} {a : A} {f g : S → ℝ} (h : ∀ y, f y ≤ g y) :
    ∑ y, M.prob x a y * f y ≤ ∑ y, M.prob x a y * g y :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hM.1 x a y)

-- A weighted sum of a function bounded above by `c` is at most `c`.
private theorem wsum_le_const {x : S} {a : A} {f : S → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c) :
    ∑ y, M.prob x a y * f y ≤ c := by
  calc ∑ y, M.prob x a y * f y ≤ ∑ y, M.prob x a y * c := wsum_mono hM h
    _ = c := by rw [← sum_mul, hM.2 x a, one_mul]

-- A weighted sum of a function bounded below by `c` is at least `c`.
private theorem const_le_wsum {x : S} {a : A} {f : S → ℝ} {c : ℝ} (h : ∀ y, c ≤ f y) :
    c ≤ ∑ y, M.prob x a y * f y := by
  calc c = ∑ y, M.prob x a y * c := by rw [← sum_mul, hM.2 x a, one_mul]
    _ ≤ ∑ y, M.prob x a y * f y := wsum_mono hM h

-- The weighted sum of a constant.
private theorem wsum_const (x : S) (a : A) (c : ℝ) : ∑ y, M.prob x a y * c = c := by
  rw [← sum_mul, hM.2 x a, one_mul]

-- The variance is the second moment minus the squared mean.
private theorem var_eq (x : S) (a : A) (f : S → ℝ) :
    ∑ y, M.prob x a y * (f y - ∑ z, M.prob x a z * f z) ^ 2 =
      ∑ y, M.prob x a y * f y ^ 2 - (∑ z, M.prob x a z * f z) ^ 2 := by
  set m := ∑ z, M.prob x a z * f z
  have e : ∀ y, M.prob x a y * (f y - m) ^ 2 =
      M.prob x a y * f y ^ 2 - 2 * m * (M.prob x a y * f y) + M.prob x a y * m ^ 2 := fun y => by
    ring
  rw [sum_congr rfl fun y _ => e y, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    wsum_const hM]
  ring

-- The variance is nonnegative.
private theorem var_nonneg (x : S) (a : A) (f : S → ℝ) :
    0 ≤ ∑ y, M.prob x a y * (f y - ∑ z, M.prob x a z * f z) ^ 2 :=
  sum_nonneg fun y _ => mul_nonneg (hM.1 x a y) (sq_nonneg _)

-- The squared mean is at most the second moment.
private theorem sq_wsum_le (x : S) (a : A) (f : S → ℝ) :
    (∑ y, M.prob x a y * f y) ^ 2 ≤ ∑ y, M.prob x a y * f y ^ 2 := by
  have := var_nonneg hM x a f
  rw [var_eq hM] at this
  linarith

-- The variance is at most the second moment.
private theorem var_le (x : S) (a : A) (f : S → ℝ) :
    ∑ y, M.prob x a y * (f y - ∑ z, M.prob x a z * f z) ^ 2 ≤ ∑ y, M.prob x a y * f y ^ 2 := by
  rw [var_eq hM]
  nlinarith [sq_nonneg (∑ z, M.prob x a z * f z)]

-- Weighted sums of affine functions.
private theorem wsum_affine (x : S) (a : A) (c R : ℝ) (f : S → ℝ) :
    ∑ y, M.prob x a y * (c * f y + R) = c * ∑ y, M.prob x a y * f y + R := by
  rw [show (fun y => M.prob x a y * (c * f y + R)) = fun y => c * (M.prob x a y * f y) +
    M.prob x a y * R from funext fun y => by ring, sum_add_distrib, ← mul_sum, wsum_const hM]

end Weighted

/-! ### The total variance bound -/

section TotalVariance

variable {M : MDP S A ℝ} {γ : ℝ}

-- The discounted sum of variances along the policies: `h_0 = 0` and
-- `h_{k+1}(x) = Var(u_k)(x, π_{k+1} x) + γ ∑_y P(y | x, π_{k+1} x) h_k(y)`.
private noncomputable def accVar (M : MDP S A ℝ) (γ : ℝ) (π : ℕ → S → A) (u : ℕ → S → ℝ) :
    ℕ → S → ℝ
  | 0 => fun _ => 0
  | k + 1 => fun x =>
      ∑ y, M.prob x (π (k + 1) x) y *
          (u k y - ∑ z, M.prob x (π (k + 1) x) z * u k z) ^ 2 +
        γ * ∑ y, M.prob x (π (k + 1) x) y * accVar M γ π u k y

variable (hM : M.Stochastic) (hr : ∀ x a, |M.reward x a| ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  {π : ℕ → S → A} {u : ℕ → S → ℝ} (hu0 : ∀ x, |u 0 x| ≤ 1 / (1 - γ))
  (hu : ∀ k x, u (k + 1) x = policyBellman M γ (π (k + 1)) (u k) x)

include hγ0 hγ1 in
-- `H (1 - γ) = 1`, `1 ≤ H` and `γ H = H - 1`.
private theorem horizon_facts : 1 / (1 - γ) * (1 - γ) = 1 ∧ 1 ≤ 1 / (1 - γ) ∧
    γ * (1 / (1 - γ)) = 1 / (1 - γ) - 1 := by
  have h : 0 < 1 - γ := by linarith
  refine ⟨by field_simp, by rw [le_div_iff₀ h]; linarith, by field_simp; ring⟩

include hM hr hγ0 hγ1 hu0 hu in
-- The values `u_k` are bounded by `H`.
private theorem abs_u_le : ∀ k x, |u k x| ≤ 1 / (1 - γ) := by
  obtain ⟨-, hH1, hγH⟩ := horizon_facts hγ0 hγ1
  intro k
  induction k with
  | zero => exact hu0
  | succ k ih =>
    intro x
    rw [hu, policyBellman, qValue]
    have h1 := abs_le.1 (hr x (π (k + 1) x))
    have h2 : |∑ y, M.prob x (π (k + 1) x) y * u k y| ≤ 1 / (1 - γ) := by
      rw [abs_le]
      exact ⟨const_le_wsum hM fun y => (abs_le.1 (ih y)).1,
        wsum_le_const hM fun y => (abs_le.1 (ih y)).2⟩
    have h3 := abs_le.1 h2
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]

include hM hγ0 in
-- The accumulated variances are nonnegative.
private theorem accVar_nonneg : ∀ k x, 0 ≤ accVar M γ π u k x := by
  intro k
  induction k with
  | zero => intro x; exact le_rfl
  | succ k ih =>
    intro x
    exact add_nonneg (var_nonneg hM _ _ _)
      (mul_nonneg hγ0 (sum_nonneg fun y _ => mul_nonneg (hM.1 _ _ y) (ih y)))

include hM hγ0 hγ1 in
-- The square of the accumulated standard deviation is at most `H` times the accumulated variance.
private theorem accStd_sq_le : ∀ k x,
    accumulatedStd M γ π u k x ^ 2 ≤ 1 / (1 - γ) * accVar M γ π u k x := by
  obtain ⟨hH, hH1, -⟩ := horizon_facts hγ0 hγ1
  intro k
  induction k with
  | zero => intro x; simp [accumulatedStd, accVar]
  | succ k ih =>
    intro x
    set a := π (k + 1) x
    set σ := stdDev M (u k) x a
    set y := ∑ z, M.prob x a z * accumulatedStd M γ π u k z
    have hσ : σ ^ 2 = ∑ y, M.prob x a y * (u k y - ∑ z, M.prob x a z * u k z) ^ 2 :=
      Real.sq_sqrt (var_nonneg hM _ _ _)
    have hy : y ^ 2 ≤ 1 / (1 - γ) * ∑ z, M.prob x a z * accVar M γ π u k z := by
      calc y ^ 2 ≤ ∑ z, M.prob x a z * accumulatedStd M γ π u k z ^ 2 := sq_wsum_le hM _ _ _
        _ ≤ ∑ z, M.prob x a z * (1 / (1 - γ) * accVar M γ π u k z) := wsum_mono hM ih
        _ = 1 / (1 - γ) * ∑ z, M.prob x a z * accVar M γ π u k z := by
          rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    have hconv : (σ + γ * y) ^ 2 ≤ 1 / (1 - γ) * σ ^ 2 + γ * y ^ 2 := by
      have e : σ = (1 - γ) * (1 / (1 - γ) * σ) := by
        rw [← mul_assoc, mul_comm (1 - γ), hH, one_mul]
      have hd : 0 ≤ γ * (1 - γ) * (1 / (1 - γ) * σ - y) ^ 2 :=
        mul_nonneg (mul_nonneg hγ0 (by linarith)) (sq_nonneg _)
      have e2 : 1 / (1 - γ) * σ ^ 2 = (1 - γ) * (1 / (1 - γ) * σ) ^ 2 := by
        have h1 : (1 - γ) ≠ 0 := by linarith
        field_simp
      rw [e2]
      nth_rewrite 1 [e]
      nlinarith [hd]
    change (σ + γ * y) ^ 2 ≤ 1 / (1 - γ) * (∑ y, M.prob x a y *
      (u k y - ∑ z, M.prob x a z * u k z) ^ 2 + γ * ∑ z, M.prob x a z * accVar M γ π u k z)
    rw [← hσ]
    nlinarith [hconv, hy]

include hM hr hγ0 hγ1 hu0 hu in
-- The total variance identity, as an inequality: `γ² h_k ≤ 2H² - u_k²`.
private theorem accVar_le_sq : ∀ k x,
    γ ^ 2 * accVar M γ π u k x ≤ 2 * (1 / (1 - γ)) ^ 2 - u k x ^ 2 := by
  obtain ⟨-, hH1, hγH⟩ := horizon_facts hγ0 hγ1
  have hb := abs_u_le hM hr hγ0 hγ1 hu0 hu
  intro k
  induction k with
  | zero =>
    intro x
    have := abs_le.1 (hb 0 x)
    simp only [accVar, mul_zero]
    nlinarith
  | succ k ih =>
    intro x
    set a := π (k + 1) x
    set m := ∑ z, M.prob x a z * u k z
    have hux : u (k + 1) x = M.reward x a + γ * m := by rw [hu]; rfl
    have hvar := var_eq hM x a (u k)
    have hP : ∑ z, M.prob x a z * (γ ^ 2 * accVar M γ π u k z) ≤
        ∑ z, M.prob x a z * (2 * (1 / (1 - γ)) ^ 2 - u k z ^ 2) := wsum_mono hM ih
    rw [show ∑ z, M.prob x a z * (2 * (1 / (1 - γ)) ^ 2 - u k z ^ 2) =
        2 * (1 / (1 - γ)) ^ 2 - ∑ z, M.prob x a z * u k z ^ 2 by
      simp only [mul_sub, sum_sub_distrib]; rw [wsum_const hM]] at hP
    have hP' : ∑ z, M.prob x a z * (γ ^ 2 * accVar M γ π u k z) =
        γ ^ 2 * ∑ z, M.prob x a z * accVar M γ π u k z := by
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    rw [hP'] at hP
    have hsq : 0 ≤ ∑ z, M.prob x a z * u k z ^ 2 :=
      sum_nonneg fun z _ => mul_nonneg (hM.1 x a z) (sq_nonneg _)
    have hr1 := abs_le.1 (hr x a)
    have hu1 := abs_le.1 (hb (k + 1) x)
    have hγ1' : γ ^ 2 ≤ γ := by nlinarith
    change γ ^ 2 * (∑ y, M.prob x a y * (u k y - m) ^ 2 +
      γ * ∑ z, M.prob x a z * accVar M γ π u k z) ≤ 2 * (1 / (1 - γ)) ^ 2 - u (k + 1) x ^ 2
    rw [hvar]
    -- `γ² Var = γ² E u² - (u_{k+1} - r)²` and `|u_{k+1}|, |r| ≤ H, 1`.
    have hrm : γ * m = u (k + 1) x - M.reward x a := by rw [hux]; ring
    have key : γ ^ 2 * (∑ y, M.prob x a y * u k y ^ 2 - m ^ 2) =
        γ ^ 2 * ∑ y, M.prob x a y * u k y ^ 2 - (u (k + 1) x - M.reward x a) ^ 2 := by
      rw [← hrm]; ring
    have h2H : 2 * (1 / (1 - γ)) + γ * (2 * (1 / (1 - γ)) ^ 2) = 2 * (1 / (1 - γ)) ^ 2 := by
      nlinarith [hγH]
    have hur : u (k + 1) x * M.reward x a ≤ 1 / (1 - γ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      nlinarith [abs_nonneg (u (k + 1) x), abs_nonneg (M.reward x a), hr x a, hb (k + 1) x]
    have hcross : -(u (k + 1) x - M.reward x a) ^ 2 ≤
        -u (k + 1) x ^ 2 + 2 * (1 / (1 - γ)) := by
      nlinarith [sq_nonneg (M.reward x a)]
    nlinarith [key, hP, hcross, h2H, mul_le_mul_of_nonneg_right hγ1' hsq]

include hM hr hγ0 hγ1 hu0 hu in
-- The accumulated variances are at most `H³`.
private theorem accVar_le_cube : ∀ k x, accVar M γ π u k x ≤ (1 / (1 - γ)) ^ 3 := by
  obtain ⟨-, hH1, hγH⟩ := horizon_facts hγ0 hγ1
  have hb := abs_u_le hM hr hγ0 hγ1 hu0 hu
  intro k
  induction k with
  | zero => intro x; simp only [accVar]; positivity
  | succ k ih =>
    intro x
    set a := π (k + 1) x
    have h1 : ∑ y, M.prob x a y * (u k y - ∑ z, M.prob x a z * u k z) ^ 2 ≤ (1 / (1 - γ)) ^ 2 :=
      (var_le hM x a (u k)).trans (wsum_le_const hM fun y => by
        have := abs_le.1 (hb k y); nlinarith)
    have h2 : ∑ y, M.prob x a y * accVar M γ π u k y ≤ (1 / (1 - γ)) ^ 3 := wsum_le_const hM ih
    change _ + γ * _ ≤ _
    have e : (1 / (1 - γ)) ^ 2 + γ * (1 / (1 - γ)) ^ 3 = (1 / (1 - γ)) ^ 3 := by
      have : γ * (1 / (1 - γ)) ^ 3 = (1 / (1 - γ) - 1) * (1 / (1 - γ)) ^ 2 := by rw [← hγH]; ring
      rw [this]; ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hγ0]

include hM hr hγ0 hγ1 hu0 hu in
/-- **Total variance bound for a sequence of deterministic policies.** Let $M$ be a Markov
decision process with finitely many states, stochastic transition probabilities $P$ and rewards
$|r| \le 1$, let $0 \le \gamma < 1$ and $H = 1/(1-\gamma)$. Let $\pi_1, \pi_2, \dots$ be
deterministic policies, and let $u_0, u_1, \dots$ satisfy $|u_0| \le H$ and
$u_k(x) = r(x, \pi_k x) + \gamma \sum_y P(y \mid x, \pi_k x)\, u_{k-1}(y)$ for $k \ge 1$. Write
$\sigma(f)(x, a)$ for the standard deviation of $f$ under $P(\cdot \mid x, a)$, and let $g_0 = 0$
and $g_k(x) = \sigma(u_{k-1})(x, \pi_k x) + \gamma \sum_y P(y \mid x, \pi_k x)\, g_{k-1}(y)$.
Then $g_k(x) \le 3 H^{3/2}$ for every $k$ and every state $x$.

The proof needs no stochastic process. With $h_k$ defined like $g_k$ from the variances, convexity
gives $g_k^2 \le H h_k$, and an induction gives $\gamma^2 h_k \le 2H^2 - u_k^2$. The theorem applies
to the values of non-stationary policies and to the optimal value with a greedy policy.

Source: [T. Kozuno, W. Yang, N. Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi
Azar, M. Valko, R. Munos, O. Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with
a Generative Model is Minimax Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and
Appendices C to E)][kozuno2022kl], who bound $\gamma$ times such a sum by $\sqrt{2 H^3}$, through
the variance of the discounted return of the non-stationary policy. Derived here: the bound with the
constant $3$ and without the factor $\gamma$, with its proof, which uses no stochastic process. -/
theorem accumulatedStd_le (k : ℕ) (x : S) :
    accumulatedStd M γ π u k x ≤ 3 * (1 / (1 - γ)) * √(1 / (1 - γ)) := by
  obtain ⟨hH, hH1, hγH⟩ := horizon_facts hγ0 hγ1
  set H := 1 / (1 - γ) with hHdef
  have hsq := accStd_sq_le hM hγ0 hγ1 (π := π) (u := u) k x
  have hle : accumulatedStd M γ π u k x ^ 2 ≤ 9 * H ^ 3 := by
    by_cases hγh : 1 / 2 ≤ γ
    · have h2 := accVar_le_sq hM hr hγ0 hγ1 hu0 hu k x
      have hu2 := sq_nonneg (u k x)
      have hv := accVar_nonneg hM hγ0 (π := π) (u := u) k x
      have hγ2 : 1 / 4 ≤ γ ^ 2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right hγ2 hv
      have : accVar M γ π u k x ≤ 8 * H ^ 2 := by linarith
      have hH0 : 0 ≤ H := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hH0]
    · push Not at hγh
      have hH2 : H ≤ 2 := by
        rw [hHdef, div_le_iff₀ (by linarith)]; linarith
      have h3 := accVar_le_cube hM hr hγ0 hγ1 hu0 hu k x
      have : H * H ^ 3 ≤ 9 * H ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < H) 3]
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ H)]
  calc accumulatedStd M γ π u k x ≤ |accumulatedStd M γ π u k x| := le_abs_self _
    _ = √(accumulatedStd M γ π u k x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(9 * H ^ 3) := Real.sqrt_le_sqrt hle
    _ = 3 * H * √H := by
      rw [show 9 * H ^ 3 = (3 * H) ^ 2 * H by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by linarith)]

end TotalVariance

/-! ### The standard deviation is a seminorm -/

section StdDev

variable {M : MDP S A ℝ} (hM : M.Stochastic)
include hM

-- `σ(f) ≤ σ(g) + d` when `|f - g| ≤ d`.
private theorem stdDev_le_add {f h : S → ℝ} {d : ℝ} (hd : ∀ y, |f y - h y| ≤ d) (x : S) (a : A) :
    stdDev M f x a ≤ stdDev M h x a + d := by
  set p := M.prob x a
  set X : S → ℝ := fun y => h y - ∑ z, p z * h z
  set Y : S → ℝ := fun y => (f y - h y) - ∑ z, p z * (f z - h z)
  have hXY : ∀ y, f y - ∑ z, p z * f z = X y + Y y := fun y => by
    simp only [X, Y, mul_sub, sum_sub_distrib]; ring
  have hp : ∀ y, 0 ≤ p y := hM.1 x a
  set a2 := ∑ y, p y * X y ^ 2
  set b2 := ∑ y, p y * Y y ^ 2
  have ha : 0 ≤ a2 := sum_nonneg fun y _ => mul_nonneg (hp y) (sq_nonneg _)
  have hb : 0 ≤ b2 := sum_nonneg fun y _ => mul_nonneg (hp y) (sq_nonneg _)
  have hcs : (∑ y, p y * (X y * Y y)) ^ 2 ≤ a2 * b2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun y => √(p y) * X y) (fun y => √(p y) * Y y)
    have e1 : ∀ y, √(p y) * X y * (√(p y) * Y y) = p y * (X y * Y y) := fun y => by
      rw [show √(p y) * X y * (√(p y) * Y y) = (√(p y) * √(p y)) * (X y * Y y) by ring,
        Real.mul_self_sqrt (hp y)]
    have e2 : ∀ (Z : S → ℝ) y, (√(p y) * Z y) ^ 2 = p y * Z y ^ 2 := fun Z y => by
      rw [mul_pow, Real.sq_sqrt (hp y)]
    simp only [e1, e2] at this
    exact this
  have hcross : ∑ y, p y * (X y * Y y) ≤ √a2 * √b2 := by
    rw [← Real.sqrt_mul ha]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  have hsum : ∑ y, p y * (f y - ∑ z, p z * f z) ^ 2 ≤ (√a2 + √b2) ^ 2 := by
    have e : ∑ y, p y * (f y - ∑ z, p z * f z) ^ 2 = a2 + 2 * ∑ y, p y * (X y * Y y) + b2 := by
      simp only [hXY, a2, b2, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  have hb2 : b2 ≤ d ^ 2 := by
    calc b2 ≤ ∑ y, p y * (f y - h y) ^ 2 := var_le hM x a (fun y => f y - h y)
      _ ≤ d ^ 2 := wsum_le_const hM fun y => by
        have := hd y
        have h0 : 0 ≤ d := (abs_nonneg _).trans this
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd x)
  calc stdDev M f x a = √(∑ y, p y * (f y - ∑ z, p z * f z) ^ 2) := rfl
    _ ≤ √a2 + √b2 := (Real.sqrt_le_sqrt hsum).trans (Real.sqrt_sq (by positivity)).le
    _ ≤ stdDev M h x a + d := by
        have : √b2 ≤ d := by
          rw [← Real.sqrt_sq hd0]; exact Real.sqrt_le_sqrt hb2
        exact add_le_add le_rfl this

end StdDev

/-! ### Error propagation -/

section Propagation

variable [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hr : ∀ x a, |M.reward x a| ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
  (Q : ℕ → (S → ℝ) → S → A → ℝ) {g : (S → A → ℝ) → S → A}
  (hg : ∀ (f : S → A → ℝ) (x : S) (b : A), f x b ≤ f x (g f x))

omit [Fintype S] in
include hg in
-- The greedy selector attains the maximum.
private theorem sup'_eq_greedy (f : S → A → ℝ) (x : S) :
    univ.sup' univ_nonempty (f x) = f x (g f x) :=
  le_antisymm (sup'_le _ _ fun b _ => hg f x b) (le_sup' _ (mem_univ _))

-- The geometric sums `A_k = ∑_{i < k} γ^i`.
private theorem geom_succ (k : ℕ) :
    ∑ i ∈ range (k + 1), γ ^ i = 1 + γ * ∑ i ∈ range k, γ ^ i := by
  rw [sum_range_succ', pow_zero, mul_sum]
  simp only [pow_succ']
  ring

include hγ1 in
-- `A_k = H (1 - γ^k)`.
private theorem geom_eq (k : ℕ) :
    ∑ i ∈ range k, γ ^ i = 1 / (1 - γ) * (1 - γ ^ k) := by
  have h1 : γ - 1 ≠ 0 := by linarith
  have h2 : 1 - γ ≠ 0 := by linarith
  rw [geom_sum_eq (by linarith : γ ≠ 1), div_eq_iff h1]
  field_simp
  ring

-- Discounted sums: `∑_{j ≤ k} γ^{k-j} t_j = γ ∑_{j < k} γ^{k-1-j} t_j + t_k`.
private theorem dsum_succ (t : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), γ ^ (k - j) * t j = γ * ∑ j ∈ range k, γ ^ (k - 1 - j) * t j + t k := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [← mul_assoc, ← pow_succ']
  congr 2
  omega

omit [Fintype A] [Nonempty A] in
include hM hr hγ0 hγ1 in
-- The value of a deterministic stationary policy is bounded by `H`.
private theorem abs_policyValue_le (σ : S → A) (x : S) :
    |policyValue M γ hM hγ0 hγ1 σ x| ≤ 1 / (1 - γ) := by
  obtain ⟨-, hH1, hγH⟩ := horizon_facts hγ0 hγ1
  set W := policyValue M γ hM hγ0 hγ1 σ
  obtain ⟨x0, -, hx0⟩ := univ.exists_max_image (fun y => |W y|) ⟨x, mem_univ x⟩
  have hfix : W x0 = M.reward x0 (σ x0) + γ * ∑ y, M.prob x0 (σ x0) y * W y := by
    have := congrFun (policyBellman_policyValue hM hγ0 hγ1 σ) x0
    exact this.symm
  have hb : |∑ y, M.prob x0 (σ x0) y * W y| ≤ |W x0| := by
    rw [abs_le]
    exact ⟨const_le_wsum hM fun y => (abs_le.1 (hx0 y (mem_univ y))).1,
      wsum_le_const hM fun y => (abs_le.1 (hx0 y (mem_univ y))).2⟩
  have h0 : |W x0| ≤ 1 + γ * |W x0| := by
    calc |W x0| = |M.reward x0 (σ x0) + γ * ∑ y, M.prob x0 (σ x0) y * W y| := by rw [← hfix]
      _ ≤ |M.reward x0 (σ x0)| + |γ * ∑ y, M.prob x0 (σ x0) y * W y| := abs_add_le _ _
      _ ≤ 1 + γ * |W x0| := by
        rw [abs_mul, abs_of_nonneg hγ0]
        exact add_le_add (hr _ _) (mul_le_mul_of_nonneg_left hb hγ0)
  have h1 : |W x0| ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  exact (hx0 x (mem_univ x)).trans h1

omit [Fintype S] in
include hg in
-- `v_{k+1}(x) = s_{k+1}(x, π_{k+1} x) - γ s_k(x, π_k x)`.
private theorem avg_snd_succ (k : ℕ) (x : S) :
    (avgIter γ Q (k + 1)).2 x = (avgIter γ Q (k + 1)).1 x (g (avgIter γ Q (k + 1)).1 x) -
      γ * (avgIter γ Q k).1 x (g (avgIter γ Q k).1 x) := by
  rw [← sup'_eq_greedy hg (avgIter γ Q (k + 1)).1 x, ← sup'_eq_greedy hg (avgIter γ Q k).1 x]
  rfl

omit [Fintype S] in
-- `s_{k+1} = Q_k(v_k) + γ s_k`.
private theorem avg_fst_succ (k : ℕ) (x : S) (a : A) :
    (avgIter γ Q (k + 1)).1 x a = Q k (avgIter γ Q k).2 x a + γ * (avgIter γ Q k).1 x a := rfl

omit [Fintype S] in
include hg in
-- `v_{k+1}(x) ≥ q_{k+1}(x, π_k x)`.
private theorem q_le_avg_snd (k : ℕ) (x : S) :
    Q k (avgIter γ Q k).2 x (g (avgIter γ Q k).1 x) ≤ (avgIter γ Q (k + 1)).2 x := by
  rw [avg_snd_succ Q hg]
  have := hg (avgIter γ Q (k + 1)).1 x (g (avgIter γ Q k).1 x)
  rw [avg_fst_succ] at this
  linarith

omit [Fintype S] in
include hγ0 hg in
-- `v_{k+1}(x) ≤ q_{k+1}(x, π_{k+1} x)`.
private theorem avg_snd_le_q (k : ℕ) (x : S) :
    (avgIter γ Q (k + 1)).2 x ≤ Q k (avgIter γ Q k).2 x (g (avgIter γ Q (k + 1)).1 x) := by
  rw [avg_snd_succ Q hg, avg_fst_succ]
  have := hg (avgIter γ Q k).1 x (g (avgIter γ Q (k + 1)).1 x)
  nlinarith

omit [Fintype S] in
-- `s_0 = 0`.
private theorem avg_fst_zero (x : S) (a : A) : (avgIter γ Q 0).1 x a = 0 := rfl

omit [Fintype S] in
-- `v_0 = 0`.
private theorem avg_snd_zero (x : S) : (avgIter γ Q 0).2 x = 0 := rfl

include hg in
-- `s_{k+1} = A_{k+1} r + γ P w_k + E_{k+1}`, with `w_k(y) = s_k(y, π_k y)`.
private theorem avg_fst_eq (k : ℕ) (x : S) (a : A) :
    (avgIter γ Q (k + 1)).1 x a = (∑ i ∈ range (k + 1), γ ^ i) * M.reward x a +
      γ * ∑ y, M.prob x a y * (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y) +
      ∑ j ∈ range (k + 1), γ ^ (k - j) *
        (Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a) := by
  induction k generalizing x a with
  | zero =>
    have h0 : (avgIter γ Q 0).2 = fun _ => 0 := rfl
    simp [avg_fst_succ, avg_fst_zero, qValue, h0]
  | succ k ih =>
    rw [avg_fst_succ, ih, geom_succ (k := k + 1), dsum_succ (fun j =>
      Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a) (k + 1)]
    have hw : ∀ y, (avgIter γ Q (k + 1)).1 y (g (avgIter γ Q (k + 1)).1 y) =
        (avgIter γ Q (k + 1)).2 y + γ * (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y) := fun y => by
      rw [avg_snd_succ Q hg]; ring
    simp only [hw, qValue, mul_add, sum_add_distrib, Nat.add_sub_cancel]
    have e : ∑ y, M.prob x a y * (γ * (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y)) =
        γ * ∑ y, M.prob x a y * (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y) := by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [e]
    ring

include hM hγ0 hγ1 in
-- The optimal value is the value of the greedy policy for it and is bounded by `H`.
private theorem optimalValue_facts (hr : ∀ x a, |M.reward x a| ≤ 1) (x : S) :
    optimalValue M γ hM hγ0 hγ1 x = qValue M γ (optimalValue M γ hM hγ0 hγ1) x
      (greedy M γ (optimalValue M γ hM hγ0 hγ1) x) ∧
    |optimalValue M γ hM hγ0 hγ1 x| ≤ 1 / (1 - γ) := by
  refine ⟨?_, ?_⟩
  · rw [qValue_greedy, bellman_optimalValue hM hγ0 hγ1]
  · rw [← policyValue_greedy hM hγ0 hγ1]
    exact abs_policyValue_le hM hr hγ0 hγ1 _ x

include hM hγ0 hγ1 in
-- Every action value of the optimal value is at most the optimal value.
private theorem qValue_le_optimalValue (x : S) (b : A) :
    qValue M γ (optimalValue M γ hM hγ0 hγ1) x b ≤ optimalValue M γ hM hγ0 hγ1 x := by
  conv_rhs => rw [← bellman_optimalValue hM hγ0 hγ1]
  exact le_sup' _ (mem_univ b)

include hM hr hγ0 hγ1 in
-- The non-stationary values are bounded by `H` and at most the optimal value.
private theorem nonstationaryValue_facts (π : ℕ → S → A) (k : ℕ) (x : S) :
    |nonstationaryValue M γ hM hγ0 hγ1 π k x| ≤ 1 / (1 - γ) ∧
      nonstationaryValue M γ hM hγ0 hγ1 π k x ≤ optimalValue M γ hM hγ0 hγ1 x := by
  refine ⟨abs_u_le hM hr hγ0 hγ1 (fun x => abs_policyValue_le hM hr hγ0 hγ1 _ x)
    (fun k x => rfl) k x, ?_⟩
  induction k generalizing x with
  | zero => exact policyValue_le_optimalValue hM hγ0 hγ1 (π 0) x
  | succ k ih =>
    calc nonstationaryValue M γ hM hγ0 hγ1 π (k + 1) x
        = qValue M γ (nonstationaryValue M γ hM hγ0 hγ1 π k) x (π (k + 1) x) := rfl
      _ ≤ qValue M γ (optimalValue M γ hM hγ0 hγ1) x (π (k + 1) x) :=
        qValue_mono hM hγ0 (fun y => ih y) x _
      _ ≤ optimalValue M γ hM hγ0 hγ1 x := qValue_le_optimalValue hM hγ0 hγ1 x _

include hM hr hγ0 hγ1 hg in
-- The one-sided recursion for `D_k = A_k V* - w_k`.
private theorem D_succ (k : ℕ) (x : S) :
    (∑ i ∈ range (k + 1), γ ^ i) * optimalValue M γ hM hγ0 hγ1 x -
        (avgIter γ Q (k + 1)).1 x (g (avgIter γ Q (k + 1)).1 x) ≤
      γ * ∑ y, M.prob x (greedy M γ (optimalValue M γ hM hγ0 hγ1) x) y *
          ((∑ i ∈ range k, γ ^ i) * optimalValue M γ hM hγ0 hγ1 y -
            (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y)) +
        γ ^ (k + 1) * (1 / (1 - γ)) +
        |∑ j ∈ range (k + 1), γ ^ (k - j) *
          (Q j (avgIter γ Q j).2 x (greedy M γ (optimalValue M γ hM hγ0 hγ1) x) -
            qValue M γ (avgIter γ Q j).2 x (greedy M γ (optimalValue M γ hM hγ0 hγ1) x))| := by
  have hs := avg_fst_eq Q hg (M := M) (γ := γ) k x
    (greedy M γ (optimalValue M γ hM hγ0 hγ1) x)
  have hw := hg (avgIter γ Q (k + 1)).1 x (greedy M γ (optimalValue M γ hM hγ0 hγ1) x)
  have hV := (optimalValue_facts hM hγ0 hγ1 hr x).1
  have hPV : ∑ y, M.prob x (greedy M γ (optimalValue M γ hM hγ0 hγ1) x) y *
      optimalValue M γ hM hγ0 hγ1 y ≤ 1 / (1 - γ) :=
    wsum_le_const hM fun y => (abs_le.1 (optimalValue_facts hM hγ0 hγ1 hr y).2).2
  have hA := sum_range_succ (fun i => γ ^ i) k
  set V := optimalValue M γ hM hγ0 hγ1
  set b := greedy M γ V x
  set p := M.prob x b
  set w : S → ℝ := fun y => (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y)
  set E := ∑ j ∈ range (k + 1), γ ^ (k - j) *
    (Q j (avgIter γ Q j).2 x b - qValue M γ (avgIter γ Q j).2 x b)
  set Ak := ∑ i ∈ range k, γ ^ i
  have hlin : ∑ y, p y * (Ak * V y - w y) = Ak * ∑ y, p y * V y - ∑ y, p y * w y := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  have hVx : V x = M.reward x b + γ * ∑ y, p y * V y := hV
  have hE := neg_abs_le E
  have hγk : 0 ≤ γ ^ (k + 1) := pow_nonneg hγ0 _
  have e1 : γ ^ (k + 1) = γ * γ ^ k := pow_succ' γ k
  have hpw : ∑ y, p y * (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y) = ∑ y, p y * w y := rfl
  rw [hlin, hA]
  rw [hA, hpw] at hs
  have hexp : (Ak + γ ^ k) * V x = (Ak + γ ^ k) * M.reward x b +
      γ * Ak * ∑ y, p y * V y + γ ^ (k + 1) * ∑ y, p y * V y := by rw [hVx, e1]; ring
  nlinarith [mul_le_mul_of_nonneg_left hPV hγk]

include hM hr hγ0 hγ1 hg in
-- The one-sided recursion for `F_k = w_k - A_k u_k`.
private theorem F_succ (k : ℕ) (x : S) :
    (avgIter γ Q (k + 1)).1 x (g (avgIter γ Q (k + 1)).1 x) -
        (∑ i ∈ range (k + 1), γ ^ i) *
          nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) (k + 1) x ≤
      γ * ∑ y, M.prob x (g (avgIter γ Q (k + 1)).1 x) y *
          ((avgIter γ Q k).1 y (g (avgIter γ Q k).1 y) - (∑ i ∈ range k, γ ^ i) *
            nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) k y) +
        γ ^ (k + 1) * (1 / (1 - γ)) +
        |∑ j ∈ range (k + 1), γ ^ (k - j) *
          (Q j (avgIter γ Q j).2 x (g (avgIter γ Q (k + 1)).1 x) -
            qValue M γ (avgIter γ Q j).2 x (g (avgIter γ Q (k + 1)).1 x))| := by
  have hs := avg_fst_eq Q hg (M := M) (γ := γ) k x (g (avgIter γ Q (k + 1)).1 x)
  have hPu : -(1 / (1 - γ)) ≤ ∑ y, M.prob x (g (avgIter γ Q (k + 1)).1 x) y *
      nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) k y :=
    const_le_wsum hM fun y => (abs_le.1 (nonstationaryValue_facts hM hr hγ0 hγ1 _ k y).1).1
  have hA := sum_range_succ (fun i => γ ^ i) k
  set u := nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1)
  set b := g (avgIter γ Q (k + 1)).1 x
  set p := M.prob x b
  set w : S → ℝ := fun y => (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y)
  set E := ∑ j ∈ range (k + 1), γ ^ (k - j) *
    (Q j (avgIter γ Q j).2 x b - qValue M γ (avgIter γ Q j).2 x b)
  set Ak := ∑ i ∈ range k, γ ^ i
  have hu : u (k + 1) x = M.reward x b + γ * ∑ y, p y * u k y := rfl
  have hlin : ∑ y, p y * (w y - Ak * u k y) = ∑ y, p y * w y - Ak * ∑ y, p y * u k y := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  have hE := le_abs_self E
  have hγk : 0 ≤ γ ^ (k + 1) := pow_nonneg hγ0 _
  have e1 : γ ^ (k + 1) = γ * γ ^ k := pow_succ' γ k
  have hpw : ∑ y, p y * (avgIter γ Q k).1 y (g (avgIter γ Q k).1 y) = ∑ y, p y * w y := rfl
  rw [hlin, hA, hu]
  rw [hA, hpw] at hs
  change (avgIter γ Q (k + 1)).1 x b - _ ≤ _
  rw [hs]
  have hexp : (Ak + γ ^ k) * (M.reward x b + γ * ∑ y, p y * u k y) =
      (Ak + γ ^ k) * M.reward x b + γ * Ak * ∑ y, p y * u k y +
        γ ^ (k + 1) * ∑ y, p y * u k y := by rw [e1]; ring
  nlinarith [mul_le_mul_of_nonneg_left hPu hγk]

include hM hr hγ0 hγ1 in
-- `V* - u_k ≤ (D_k + F_k)/H + 2Hγ^k`, where `D_k + F_k = A_k (V* - u_k)`.
private theorem gap_le_DF (π : ℕ → S → A) (k : ℕ) (x : S) :
    optimalValue M γ hM hγ0 hγ1 x - nonstationaryValue M γ hM hγ0 hγ1 π k x ≤
      (∑ i ∈ range k, γ ^ i) * (optimalValue M γ hM hγ0 hγ1 x -
        nonstationaryValue M γ hM hγ0 hγ1 π k x) / (1 / (1 - γ)) +
        2 * (1 / (1 - γ)) * γ ^ k := by
  obtain ⟨hH, hH1, -⟩ := horizon_facts hγ0 hγ1
  have hu := nonstationaryValue_facts hM hr hγ0 hγ1 π k x
  have hV := (optimalValue_facts hM hγ0 hγ1 hr x).2
  rw [geom_eq hγ1]
  set d := optimalValue M γ hM hγ0 hγ1 x - nonstationaryValue M γ hM hγ0 hγ1 π k x
  have hd : d ≤ 2 * (1 / (1 - γ)) := by
    have := abs_le.1 hu.1; have := abs_le.1 hV; linarith
  have hk : 0 ≤ γ ^ k := pow_nonneg hγ0 k
  have e : 1 / (1 - γ) * (1 - γ ^ k) * d / (1 / (1 - γ)) = (1 - γ ^ k) * d := by
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hd hk]

include hM hr hγ0 hγ1 hg in
-- Item (b) of the propagation theorem: `D_k, F_k ≤ e A_k + k γ^k H` when `|E_j| ≤ e` for `j ≤ k`.
private theorem DF_le_of_abs_le {K : ℕ} {e : ℝ}
    (hE : ∀ k ≤ K, ∀ x a, |∑ j ∈ range k, γ ^ (k - 1 - j) *
      (Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a)| ≤ e) :
    ∀ k ≤ K, ∀ x,
      (∑ i ∈ range k, γ ^ i) * optimalValue M γ hM hγ0 hγ1 x -
          (avgIter γ Q k).1 x (g (avgIter γ Q k).1 x) ≤
        e * ∑ i ∈ range k, γ ^ i + k * γ ^ k * (1 / (1 - γ)) ∧
      (avgIter γ Q k).1 x (g (avgIter γ Q k).1 x) - (∑ i ∈ range k, γ ^ i) *
          nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) k x ≤
        e * ∑ i ∈ range k, γ ^ i + k * γ ^ k * (1 / (1 - γ)) := by
  intro k
  induction k with
  | zero => intro _ x; simp [avg_fst_zero]
  | succ k ih =>
    intro hk x
    have ih' := ih (by omega)
    have hEk : ∀ a, |∑ j ∈ range (k + 1), γ ^ (k - j) *
        (Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a)| ≤ e := fun a => by
      have := hE (k + 1) hk x a
      simpa only [Nat.add_sub_cancel] using this
    have hsucc : e * ∑ i ∈ range (k + 1), γ ^ i + (k + 1 : ℕ) * γ ^ (k + 1) * (1 / (1 - γ)) =
        γ * (e * ∑ i ∈ range k, γ ^ i + k * γ ^ k * (1 / (1 - γ))) +
          γ ^ (k + 1) * (1 / (1 - γ)) + e := by
      rw [geom_succ]; push_cast; ring
    constructor
    · refine (D_succ hM hr hγ0 hγ1 Q hg k x).trans ?_
      rw [hsucc]
      have := wsum_le_const hM (x := x) (a := greedy M γ (optimalValue M γ hM hγ0 hγ1) x)
        fun y => (ih' y).1
      nlinarith [hEk (greedy M γ (optimalValue M γ hM hγ0 hγ1) x)]
    · refine (F_succ hM hr hγ0 hγ1 Q hg k x).trans ?_
      rw [hsucc]
      have := wsum_le_const hM (x := x) (a := g (avgIter γ Q (k + 1)).1 x) fun y => (ih' y).2
      nlinarith [hEk (g (avgIter γ Q (k + 1)).1 x)]

include hM hr hγ0 hγ1 hg in
-- Item (c) of the propagation theorem: `D_k ≤ c g*_k + R*_k` and `F_k ≤ c g_k + R_k`.
private theorem DF_le_of_abs_le_std {K : ℕ} {c : ℝ} {β z : ℕ → ℝ} (hc : 0 ≤ c)
    (hE : ∀ k, 1 ≤ k → k ≤ K → ∀ x a, |∑ j ∈ range k, γ ^ (k - 1 - j) *
      (Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a)| ≤
        c * stdDev M (optimalValue M γ hM hγ0 hγ1) x a + β k)
    (hz : ∀ j < K, ∀ x, optimalValue M γ hM hγ0 hγ1 x -
      nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) j x ≤ z j) :
    ∀ k ≤ K, ∀ x,
      (∑ i ∈ range k, γ ^ i) * optimalValue M γ hM hγ0 hγ1 x -
          (avgIter γ Q k).1 x (g (avgIter γ Q k).1 x) ≤
        c * accumulatedStd M γ (fun _ => greedy M γ (optimalValue M γ hM hγ0 hγ1))
            (fun _ => optimalValue M γ hM hγ0 hγ1) k x +
          ∑ j ∈ range k, γ ^ (k - 1 - j) * (β (j + 1) + γ ^ (j + 1) * (1 / (1 - γ))) ∧
      (avgIter γ Q k).1 x (g (avgIter γ Q k).1 x) - (∑ i ∈ range k, γ ^ i) *
          nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) k x ≤
        c * accumulatedStd M γ (fun j => g (avgIter γ Q j).1)
            (nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1)) k x +
          ∑ j ∈ range k, γ ^ (k - 1 - j) *
            (c * z j + β (j + 1) + γ ^ (j + 1) * (1 / (1 - γ))) := by
  intro k
  induction k with
  | zero => intro _ x; simp [avg_fst_zero, accumulatedStd]
  | succ k ih =>
    intro hk x
    have ih' := ih (by omega)
    have hEk : ∀ a, |∑ j ∈ range (k + 1), γ ^ (k - j) *
        (Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a)| ≤
          c * stdDev M (optimalValue M γ hM hγ0 hγ1) x a + β (k + 1) := fun a => by
      have := hE (k + 1) (by omega) hk x a
      simpa only [Nat.add_sub_cancel] using this
    constructor
    · refine (D_succ hM hr hγ0 hγ1 Q hg k x).trans ?_
      set b := greedy M γ (optimalValue M γ hM hγ0 hγ1) x
      have hP := wsum_mono hM (x := x) (a := b) fun y => (ih' y).1
      rw [wsum_affine hM] at hP
      have hR := dsum_succ (γ := γ) (fun j => β (j + 1) + γ ^ (j + 1) * (1 / (1 - γ))) k
      simp only [Nat.add_sub_cancel]
      rw [hR]
      change _ ≤ c * (stdDev M (optimalValue M γ hM hγ0 hγ1) x b + γ * ∑ y, M.prob x b y *
        accumulatedStd M γ (fun _ => greedy M γ (optimalValue M γ hM hγ0 hγ1))
          (fun _ => optimalValue M γ hM hγ0 hγ1) k y) + _
      nlinarith [hEk b]
    · refine (F_succ hM hr hγ0 hγ1 Q hg k x).trans ?_
      set b := g (avgIter γ Q (k + 1)).1 x
      have hP := wsum_mono hM (x := x) (a := b) fun y => (ih' y).2
      rw [wsum_affine hM] at hP
      have hR := dsum_succ (γ := γ)
        (fun j => c * z j + β (j + 1) + γ ^ (j + 1) * (1 / (1 - γ))) k
      simp only [Nat.add_sub_cancel]
      rw [hR]
      have hstd : stdDev M (optimalValue M γ hM hγ0 hγ1) x b ≤
          stdDev M (nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) k) x b +
            z k := by
        refine stdDev_le_add hM (fun y => ?_) x b
        rw [abs_of_nonneg (sub_nonneg.2 (nonstationaryValue_facts hM hr hγ0 hγ1 _ k y).2)]
        exact hz k (by omega) y
      change _ ≤ c * (stdDev M (nonstationaryValue M γ hM hγ0 hγ1
        (fun j => g (avgIter γ Q j).1) k) x b + γ * ∑ y, M.prob x b y *
        accumulatedStd M γ (fun j => g (avgIter γ Q j).1)
          (nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1)) k y) + _
      nlinarith [hEk b, mul_le_mul_of_nonneg_left hstd hc]

include hM hr hγ0 hγ1 hg in
-- Item (a) of the propagation theorem: the values `v_{k+1}` stay close to `u_k` and `u_{k+1}`.
private theorem v_bounds {k : ℕ} {e : ℝ}
    (hε : ∀ j ≤ k, ∀ x a, |Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a| ≤ e) :
    (∀ j ≤ k, ∀ x, -(e * ∑ i ∈ range (j + 1), γ ^ i + γ ^ (j + 1) * (1 / (1 - γ))) ≤
      (avgIter γ Q (j + 1)).2 x -
        nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) j x) ∧
    (∀ j ≤ k + 1, ∀ x, (avgIter γ Q j).2 x -
        nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1) j x ≤
      e * ∑ i ∈ range j, γ ^ i + γ ^ j * (1 / (1 - γ))) := by
  set u := nonstationaryValue M γ hM hγ0 hγ1 (fun j => g (avgIter γ Q j).1)
  have hub := fun j y => (nonstationaryValue_facts hM hr hγ0 hγ1
    (fun j => g (avgIter γ Q j).1) j y).1
  have hqv : ∀ j x a, Q j (avgIter γ Q j).2 x a = qValue M γ (avgIter γ Q j).2 x a +
      (Q j (avgIter γ Q j).2 x a - qValue M γ (avgIter γ Q j).2 x a) := fun j x a => by ring
  have hdiff : ∀ (f h : S → ℝ) x a, qValue M γ f x a - qValue M γ h x a =
      γ * ∑ y, M.prob x a y * (f y - h y) := fun f h x a => by
    simp only [qValue, mul_sub, sum_sub_distrib]; ring
  constructor
  · intro j
    induction j with
    | zero =>
      intro _ x
      have h1 := q_le_avg_snd (γ := γ) Q hg 0 x
      have hu0 : u 0 x = qValue M γ (u 0) x (g (avgIter γ Q 0).1 x) :=
        (congrFun (policyBellman_policyValue hM hγ0 hγ1 _) x).symm
      have he := abs_le.1 (hε 0 (Nat.zero_le _) x (g (avgIter γ Q 0).1 x))
      have hd := hdiff (avgIter γ Q 0).2 (u 0) x (g (avgIter γ Q 0).1 x)
      have hP : ∑ y, M.prob x (g (avgIter γ Q 0).1 x) y * ((avgIter γ Q 0).2 y - u 0 y) ≥
          -(1 / (1 - γ)) := const_le_wsum hM fun y => by
        have := abs_le.1 (hub 0 y); rw [avg_snd_zero]; linarith
      rw [hqv] at h1
      simp only [zero_add, range_one, sum_singleton, pow_zero, pow_one]
      nlinarith
    | succ j ih =>
      intro hj x
      have ih' := ih (by omega)
      have h1 := q_le_avg_snd (γ := γ) Q hg (j + 1) x
      have hu1 : u (j + 1) x = qValue M γ (u j) x (g (avgIter γ Q (j + 1)).1 x) := rfl
      have he := abs_le.1 (hε (j + 1) hj x (g (avgIter γ Q (j + 1)).1 x))
      have hd := hdiff (avgIter γ Q (j + 1)).2 (u j) x (g (avgIter γ Q (j + 1)).1 x)
      have hP := const_le_wsum hM (x := x) (a := g (avgIter γ Q (j + 1)).1 x) ih'
      rw [hqv] at h1
      rw [geom_succ (k := j + 1), pow_succ' γ (j + 1)]
      nlinarith
  · intro j
    induction j with
    | zero =>
      intro _ x
      have := abs_le.1 (hub 0 x)
      simp only [avg_snd_zero, range_zero, sum_empty, mul_zero, pow_zero, one_mul, zero_add]
      linarith
    | succ j ih =>
      intro hj x
      have ih' := ih (by omega)
      have h1 := avg_snd_le_q hγ0 Q hg j x
      have hu1 : u (j + 1) x = qValue M γ (u j) x (g (avgIter γ Q (j + 1)).1 x) := rfl
      have he := abs_le.1 (hε j (by omega) x (g (avgIter γ Q (j + 1)).1 x))
      have hd := hdiff (avgIter γ Q j).2 (u j) x (g (avgIter γ Q (j + 1)).1 x)
      have hP := wsum_le_const hM (x := x) (a := g (avgIter γ Q (j + 1)).1 x) ih'
      rw [hqv] at h1
      rw [geom_succ, pow_succ' γ j]
      nlinarith

include hM hr hγ0 hγ1 hg in
/-- **Error propagation for averaged value iteration.** Let $M$ be a Markov decision process with
finitely many states, a finite nonempty set of actions, stochastic transition probabilities $P$
and rewards $|r| \le 1$, let $0 \le \gamma < 1$, $H = 1/(1-\gamma)$ and let $V^*$ be the optimal
value. For update rules $Q_k$, averaged value iteration sets $s_0 = 0$, $v_0 = 0$,
$s_{k+1} = Q_k(v_k) + \gamma s_k$ and $v_{k+1}(x) = \max_a s_{k+1}(x, a) - \gamma \max_a s_k(x, a)$.
Let $\pi_k$ be greedy for $s_k$, with any tie rule, and let $u_k$ be the value of the
non-stationary policy that plays $\pi_k, \pi_{k-1}, \dots, \pi_1$ and then $\pi_0$ for ever. Write
$\varepsilon_j = Q_j(v_j) - r - \gamma P v_j$ for the error of iteration $j + 1$,
$E_k = \sum_{j < k} \gamma^{k-1-j} \varepsilon_j$ for the discounted sum of the first $k$ errors,
and $\sigma(V^*)(x, a)$ for the standard deviation of $V^*$ under $P(\cdot \mid x, a)$. Then, at
every state:

1. if $|\varepsilon_j| \le e$ for $j \le k$, then
   $|V^* - v_{k+1}| \le V^* - u_k + \gamma^{k+1} H + H e$;
2. if $|E_k| \le e$ for $k \le K$, then $V^* - u_K \le 2e + 2(H + K)\gamma^K$;
3. if $c \ge 0$, $|E_k| \le c\, \sigma(V^*) + \beta_k$ for $1 \le k \le K$ and
   $V^* - u_j \le z_j$ for $j < K$, then $V^* - u_K$ is at most
   $6c\sqrt H + \frac 2H \sum_{j < K} \gamma^{K-1-j} \beta_{j+1} +
   \frac cH \sum_{j < K} \gamma^{K-1-j} z_j + 2(H + K)\gamma^K$.

The proof uses two one-sided recursions, for $D_k = A_k V^* - \max_a s_k$ and
$F_k = \max_a s_k - A_k u_k$ with $A_k = \sum_{i < k} \gamma^i$, and the total variance bound for
the policies $\pi_k$ and for a greedy policy of $V^*$; no product of matrices appears.

Source: [T. Kozuno, W. Yang, N. Vieillard, T. Kitamura, Y. Tang, J. Mei, P. Ménard, M. Gheshlaghi
Azar, M. Valko, R. Munos, O. Pietquin, M. Geist and Cs. Szepesvári, *KL-Entropy-Regularized RL with
a Generative Model is Minimax Optimal*, arXiv:2205.14211, 2022 (read: Sections 4 and 5 and
Appendices C to E)][kozuno2022kl], who bound the loss of the non-stationary policy by the errors of
the estimates, first roughly and then with the standard deviation of $V^*$. Derived here: the bounds
with these constants, with their proofs by two one-sided recursions. -/
theorem averagedValueIteration_error_propagation :
    let H := 1 / (1 - γ)
    let V := optimalValue M γ hM hγ0 hγ1
    let v : ℕ → S → ℝ := fun k => (avgIter γ Q k).2
    let u := nonstationaryValue M γ hM hγ0 hγ1 (fun k => g (avgIter γ Q k).1)
    let ε : ℕ → S → A → ℝ := fun k x a => Q k (v k) x a - qValue M γ (v k) x a
    let E : ℕ → S → A → ℝ := fun k x a => ∑ j ∈ range k, γ ^ (k - 1 - j) * ε j x a
    (∀ (k : ℕ) (e : ℝ), (∀ j ≤ k, ∀ x a, |ε j x a| ≤ e) → ∀ x,
        |V x - v (k + 1) x| ≤ V x - u k x + γ ^ (k + 1) * H + H * e) ∧
    (∀ (K : ℕ) (e : ℝ), (∀ k ≤ K, ∀ x a, |E k x a| ≤ e) → ∀ x,
        V x - u K x ≤ 2 * e + 2 * (H + K) * γ ^ K) ∧
    (∀ (K : ℕ) (c : ℝ) (β z : ℕ → ℝ), 0 ≤ c →
      (∀ k, 1 ≤ k → k ≤ K → ∀ x a, |E k x a| ≤ c * stdDev M V x a + β k) →
      (∀ j < K, ∀ x, V x - u j x ≤ z j) → ∀ x,
      V x - u K x ≤ 6 * c * √H + 2 / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * β (j + 1) +
        c / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j + 2 * (H + K) * γ ^ K) := by
  dsimp only
  obtain ⟨hH, hH1, hγH⟩ := horizon_facts hγ0 hγ1
  set H := 1 / (1 - γ) with hHdef
  set V := optimalValue M γ hM hγ0 hγ1 with hVdef
  set u := nonstationaryValue M γ hM hγ0 hγ1 (fun k => g (avgIter γ Q k).1) with hudef
  have hH0 : 0 < H := by linarith
  have hgeom : ∀ k, ∑ i ∈ range k, γ ^ i ≤ H ∧ 0 ≤ ∑ i ∈ range k, γ ^ i := fun k => by
    rw [geom_eq hγ1]
    have h1 : γ ^ k ≤ 1 := pow_le_one₀ hγ0 hγ1.le
    have h0 : 0 ≤ γ ^ k := pow_nonneg hγ0 k
    exact ⟨by nlinarith, by nlinarith⟩
  have hfacts := fun k x => nonstationaryValue_facts hM hr hγ0 hγ1
    (fun j => g (avgIter γ Q j).1) k x
  refine ⟨fun k e hε x => ?_, fun K e hE x => ?_, fun K c β z hc hE hz x => ?_⟩
  · -- Item (a).
    obtain ⟨hlow, hup⟩ := v_bounds hM hr hγ0 hγ1 Q hg hε
    have l := hlow k le_rfl x
    have up := hup (k + 1) le_rfl x
    have he : 0 ≤ e := (abs_nonneg _).trans (hε 0 (Nat.zero_le _) x (Classical.arbitrary A))
    have hA := hgeom (k + 1)
    have hu1 := (hfacts (k + 1) x).2
    have hu0 := (hfacts k x).2
    have hAe : e * ∑ i ∈ range (k + 1), γ ^ i ≤ H * e := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · -- Item (b).
    have he : 0 ≤ e := (abs_nonneg _).trans (hE 0 (Nat.zero_le _) x (Classical.arbitrary A))
    obtain ⟨hD, hF⟩ := DF_le_of_abs_le hM hr hγ0 hγ1 Q hg hE K le_rfl x
    have hgap := gap_le_DF hM hr hγ0 hγ1 (fun j => g (avgIter γ Q j).1) K x
    have hA := hgeom K
    have hsum : (∑ i ∈ range K, γ ^ i) * (V x - u K x) ≤
        2 * (e * ∑ i ∈ range K, γ ^ i + K * γ ^ K * H) := by
      have e1 : (∑ i ∈ range K, γ ^ i) * (V x - u K x) =
          ((∑ i ∈ range K, γ ^ i) * V x - (avgIter γ Q K).1 x (g (avgIter γ Q K).1 x)) +
          ((avgIter γ Q K).1 x (g (avgIter γ Q K).1 x) - (∑ i ∈ range K, γ ^ i) * u K x) := by
        ring
      rw [e1]; linarith
    have hdiv : (∑ i ∈ range K, γ ^ i) * (V x - u K x) / H ≤ 2 * e + 2 * K * γ ^ K := by
      rw [div_le_iff₀ hH0]
      have : e * ∑ i ∈ range K, γ ^ i ≤ e * H := mul_le_mul_of_nonneg_left hA.1 he
      nlinarith
    rw [← hHdef] at hgap
    change V x - u K x ≤ _
    linarith [hgap, hdiv]
  · -- Item (c).
    obtain ⟨hD, hF⟩ := DF_le_of_abs_le_std hM hr hγ0 hγ1 Q hg hc hE hz K le_rfl x
    have hgap := gap_le_DF hM hr hγ0 hγ1 (fun j => g (avgIter γ Q j).1) K x
    have hV := fun y => optimalValue_facts hM hγ0 hγ1 hr y
    have hg1 := accumulatedStd_le hM hr hγ0 hγ1 (π := fun _ => greedy M γ V) (u := fun _ => V)
      (fun y => (hV y).2) (fun k y => (hV y).1) K x
    have hg2 := accumulatedStd_le hM hr hγ0 hγ1 (π := fun j => g (avgIter γ Q j).1) (u := u)
      (fun y => (hfacts 0 y).1) (fun k y => rfl) K x
    have hsplit : ∑ j ∈ range K, γ ^ (K - 1 - j) * (β (j + 1) + γ ^ (j + 1) * H) +
        ∑ j ∈ range K, γ ^ (K - 1 - j) * (c * z j + β (j + 1) + γ ^ (j + 1) * H) =
        2 * ∑ j ∈ range K, γ ^ (K - 1 - j) * β (j + 1) +
          c * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j + 2 * (K * γ ^ K * H) := by
      have hpow : ∀ j ∈ range K, γ ^ (K - 1 - j) * γ ^ (j + 1) = γ ^ K := fun j hj => by
        rw [mem_range] at hj; rw [← pow_add]; congr 1; omega
      have h3 : ∑ j ∈ range K, γ ^ (K - 1 - j) * (γ ^ (j + 1) * H) = K * γ ^ K * H := by
        rw [sum_congr rfl fun j hj => by rw [← mul_assoc, hpow j hj], sum_const, card_range,
          nsmul_eq_mul]
        ring
      rw [← h3]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have hsum : (∑ i ∈ range K, γ ^ i) * (V x - u K x) ≤
        c * (2 * (3 * H * √H)) + (2 * ∑ j ∈ range K, γ ^ (K - 1 - j) * β (j + 1) +
          c * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j + 2 * (K * γ ^ K * H)) := by
      have e1 : (∑ i ∈ range K, γ ^ i) * (V x - u K x) =
          ((∑ i ∈ range K, γ ^ i) * V x - (avgIter γ Q K).1 x (g (avgIter γ Q K).1 x)) +
          ((avgIter γ Q K).1 x (g (avgIter γ Q K).1 x) - (∑ i ∈ range K, γ ^ i) * u K x) := by
        ring
      rw [e1, ← hsplit]
      nlinarith [mul_le_mul_of_nonneg_left hg1 hc, mul_le_mul_of_nonneg_left hg2 hc]
    have hdiv : (∑ i ∈ range K, γ ^ i) * (V x - u K x) / H ≤
        6 * c * √H + 2 / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * β (j + 1) +
          c / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j + 2 * K * γ ^ K := by
      rw [div_le_iff₀ hH0]
      have e2 : (6 * c * √H + 2 / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * β (j + 1) +
          c / H * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j + 2 * K * γ ^ K) * H =
          c * (2 * (3 * H * √H)) + (2 * ∑ j ∈ range K, γ ^ (K - 1 - j) * β (j + 1) +
          c * ∑ j ∈ range K, γ ^ (K - 1 - j) * z j + 2 * (K * γ ^ K * H)) := by
        field_simp
        ring
      rw [e2]; exact hsum
    rw [← hHdef] at hgap
    change V x - u K x ≤ _
    linarith [hgap, hdiv]

end Propagation

end Cslib.Algorithms.Lean.MarkovDecision
