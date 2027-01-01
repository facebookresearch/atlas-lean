/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SoftmaxBanditGradients
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential

/-!
# Sampled policy gradient with a constant step size

A softmax policy is updated from answers sampled one at a time from the current policy, each step
with the reward of the sampled answer and no baseline. Each step depends on one random answer. Can a
constant step size still raise the value of the policy on average?

**Setting.** A nonempty finite set $A$ of $K$ answers has fixed rewards $r(a) \in [-1, 1]$, one per
answer, pairwise at distance at least $D$. Preferences $\theta \in \mathbb{R}^A$ give the softmax
policy $\pi_\theta(b) = e^{\theta_b}/\sum_c e^{\theta_c}$, its value $J(\theta) = \sum_b
\pi_\theta(b) r(b)$ and the vector $\nabla J(\theta)$ with coordinates $\pi_\theta(i)(r(i) -
J(\theta))$. An answer $a$ drawn from $\pi_\theta$ gives the sampled gradient $\hat g(a) =
r(a)(e_a - \pi_\theta)$, where $e_a$ is the indicator vector of $a$. The new preferences are
$\theta'(a) = \theta + \eta \hat g(a)$.

* `valueGradient`, `sampledStep`: the vector $\nabla J(\theta)$ and the step $\theta'(a)$.
* `noise_le_gradient`: for rewards in $[-1, 1]$ the expected squared norm of $\hat g(a)$ is at most
  $1 - \sum_i \pi_\theta(i)^2$; for rewards at pairwise distance at least $D$, $D(1 - \sum_i
  \pi_\theta(i)^2) \le 2 \sum_i \pi_\theta(i)|r(i) - J(\theta)|$; $\sum_i \pi_\theta(i)|r(i) -
  J(\theta)| \le \sqrt K \|\nabla J(\theta)\|$; and for rewards in $[-1, 1]$ at pairwise distance at
  least $D > 0$ the expected squared norm of $\hat g(a)$ is at most $(2\sqrt K/D) \|\nabla
  J(\theta)\|$.
* `expected_progress`: for rewards in $[-1, 1]$ at pairwise distance at least $D$ and $0 \le \eta
  \le D/(24K)$, $\sum_a \pi_\theta(a) J(\theta'(a)) \ge J(\theta) + (\eta/2)\|\nabla J(\theta)\|^2$.
* `runParams`, `runMass`: the preferences after the steps from a sequence of sampled answers, and
  the probability of that sequence.
* `runMass_spec`: these probabilities are nonnegative and sum to $1$.
* `run_progress`: under the hypotheses of `expected_progress`, the average value along the run does
  not decrease, and $\eta/2$ times the sum over the rounds of the average of $\|\nabla
  J(\theta_t)\|^2$ is at most $\max_a r(a) - J(\theta_0)$, for every number of rounds.
* `large_step_example`: for two answers with the rewards $(1, 1/2)$, the preferences $(\log 9, 0)$
  and the step size $10 \log 2$, the average value after the step is below the value.

**Reading.** For rewards in $[-1, 1]$ at pairwise distance at least $D > 0$, the expected squared
norm of the sampled gradient $\hat g(a)$ is at most $(2\sqrt K/D)\|\nabla J(\theta)\|$. With a
constant step size $0 \le \eta \le D/(24K)$, the expected value after one step is at least
$J(\theta) + (\eta/2)\|\nabla J(\theta)\|^2$. For every number of rounds, $\eta/2$ times the sum of
the expected squared gradient norms is at most $\max_a r(a) - J(\theta_0)$. For the step size $10
\log 2$ in the example with two answers, the average value after the step is below the value.



## References

* J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic gradient
  succeeds for bandits*, International Conference on Machine Learning (ICML 2023), 2023.
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018,
  Section 2.8.
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.SampledPolicyGradientProgress

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Gradient of the value of a softmax policy.** For a finite set $A$ of answers, rewards $r : A
\to \mathbb{R}$ and preferences $\theta \in \mathbb{R}^A$, with the softmax policy $\pi_\theta(b) =
e^{\theta_b} / \sum_c e^{\theta_c}$ and its value $J(\theta) = \sum_b \pi_\theta(b) r(b)$, the
vector $\nabla J(\theta)$ with coordinates $\pi_\theta(i)(r(i) - J(\theta))$, which stands for the
gradient of $J$ at $\theta$.

Source: the gradient of the expected reward of a softmax policy, as in J. Mei, Z. Zhong, B. Dai, A.
Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic gradient succeeds for bandits*, International
Conference on Machine Learning (ICML 2023), 2023; written here in coordinates. -/
noncomputable abbrev valueGradient (r θ : A → ℝ) (i : A) : ℝ :=
  SoftmaxBandit.gradient 0 r θ i

omit [DecidableEq A] in
/-- **Coordinates of the gradient.** The coordinates of $\nabla J(\theta)$ are
$\pi_\theta(i)(r(i) - J(\theta))$. This is the formula for the partial derivatives in
`SoftmaxBandit.gradientBandit_update`, with the value written as a dot product.

Source: derived here. -/
theorem valueGradient_eq (r θ : A → ℝ) (i : A) :
    valueGradient r θ i = softmax θ i * (r i - r ⬝ᵥ softmax θ) := by
  classical
  have : Nonempty A := ⟨i⟩
  have h : ∑ a, softmax θ a * r a = r ⬝ᵥ softmax θ := sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hg := (SoftmaxBandit.gradientBandit_update r θ 0 0
    (fun a ↦ MeasureTheory.Measure.dirac (r a))
    (fun a ↦ MeasureTheory.integrable_dirac (by simp)) (fun a ↦ by simp)).2.1 i
  rw [valueGradient, hg, h]

/-- **One policy-gradient step from a sampled answer, without a baseline.** For a finite set $A$ of
answers, a step size $\eta$, rewards $r : A \to \mathbb{R}$, preferences $\theta \in \mathbb{R}^A$
with the softmax policy $\pi_\theta$, and an answer $a$, the preferences $\theta'(a) = \theta + \eta
\, r(a)(e_a - \pi_\theta)$, where $e_a$ is the indicator vector of $a$. The step uses the reward
$r(a)$ of the sampled answer itself, without a baseline.

Source: the update of the gradient-bandit algorithm, with the baseline $0$: R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018, Section 2.8. -/
noncomputable def sampledStep (η : ℝ) (r θ : A → ℝ) (a : A) : A → ℝ :=
  θ + (η * r a) • (Pi.single a 1 - softmax θ)

omit [DecidableEq A] in
-- The softmax of tilted preferences.
private theorem softmax_add_eq [Nonempty A] (θ v : A → ℝ) (i : A) :
    softmax (θ + v) i = softmax θ i * exp (v i) / ∑ j, softmax θ j * exp (v j) := by
  have hS := sum_exp_pos θ
  simp only [softmax, Pi.add_apply, exp_add, div_mul_eq_mul_div, ← sum_div]
  field_simp

omit [DecidableEq A] in
-- One step of exponential tilting: the value after the tilt by a centred vector `v` with
-- coordinates in `[-1, 1]` is at least the first-order value minus a second-order term.
private theorem value_tilt_ge [Nonempty A] (r θ v : A → ℝ)
    (hv0 : ∑ i, softmax θ i * v i = 0) (hv1 : ∀ i, |v i| ≤ 1) :
    r ⬝ᵥ softmax θ + ∑ i, v i * valueGradient r θ i -
        ∑ i, softmax θ i * v i ^ 2 * (|r i - r ⬝ᵥ softmax θ| + |∑ j, v j * valueGradient r θ j|)
      ≤ r ⬝ᵥ softmax (θ + v) := by
  set p := softmax θ with hp
  set J := r ⬝ᵥ p with hJ
  set G := ∑ j, v j * valueGradient r θ j with hG
  set Z := ∑ j, p j * exp (v j) with hZ
  have hp0 : ∀ i, 0 < p i := softmax_pos θ
  have hp1 : ∑ i, p i = 1 := sum_softmax θ
  have hw0 : ∀ i, 0 ≤ exp (v i) - 1 - v i := fun i ↦ by linarith [add_one_le_exp (v i)]
  have hw1 : ∀ i, exp (v i) - 1 - v i ≤ v i ^ 2 := fun i ↦
    (abs_le.mp (abs_exp_sub_one_sub_id_le (hv1 i))).2
  have hZw : Z = 1 + ∑ i, p i * (exp (v i) - 1 - v i) := by
    have : ∑ i, p i * (exp (v i) - 1 - v i) = Z - ∑ i, p i - ∑ i, p i * v i := by
      rw [hZ, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [this, hp1, hv0]
    ring
  have hW0 : 0 ≤ ∑ i, p i * (exp (v i) - 1 - v i) :=
    sum_nonneg fun i _ ↦ mul_nonneg (hp0 i).le (hw0 i)
  have hZ1 : 1 ≤ Z := by linarith
  have hJ' : r ⬝ᵥ softmax (θ + v) * Z = ∑ i, r i * (p i * exp (v i)) := by
    simp only [dotProduct, softmax_add_eq, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← hp, ← hZ]
    field_simp
  have hGp : G = ∑ i, p i * v i * r i - J * ∑ i, p i * v i := by
    rw [hG, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by simp only [valueGradient_eq, ← hp, ← hJ]; ring
  have hJp : J = ∑ i, p i * r i := by
    rw [hJ, dotProduct]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  -- the exact error
  set W := ∑ i, p i * (exp (v i) - 1 - v i) with hW
  have h1 : ∑ i, r i * (p i * exp (v i)) =
      J + ∑ i, p i * v i * r i + ∑ i, p i * (exp (v i) - 1 - v i) * r i := by
    rw [hJp, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ i, p i * (exp (v i) - 1 - v i) * ((r i - J) - G) =
      ∑ i, p i * (exp (v i) - 1 - v i) * r i - J * W - G * W := by
    rw [hW, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hX : (r ⬝ᵥ softmax (θ + v) - J - G) * Z =
      ∑ i, p i * (exp (v i) - 1 - v i) * ((r i - J) - G) := by
    rw [h2]
    have hG' : G = ∑ i, p i * v i * r i := by rw [hGp, hv0, mul_zero, sub_zero]
    linear_combination hJ' + h1 + (-J - G) * hZw - hG'
  have hterm : ∀ i, -(p i * v i ^ 2 * (|r i - J| + |G|)) ≤
      p i * (exp (v i) - 1 - v i) * ((r i - J) - G) := fun i ↦ by
    have a := neg_abs_le (r i - J - G)
    have b := abs_sub (r i - J) G
    have c : 0 ≤ p i * (exp (v i) - 1 - v i) := mul_nonneg (hp0 i).le (hw0 i)
    have d : p i * (exp (v i) - 1 - v i) ≤ p i * v i ^ 2 :=
      mul_le_mul_of_nonneg_left (hw1 i) (hp0 i).le
    have e : 0 ≤ |r i - J| + |G| := by positivity
    nlinarith
  have hE0 : 0 ≤ ∑ i, p i * v i ^ 2 * (|r i - J| + |G|) :=
    sum_nonneg fun i _ ↦ by have := (hp0 i).le; positivity
  have hXE : -∑ i, p i * v i ^ 2 * (|r i - J| + |G|) ≤ (r ⬝ᵥ softmax (θ + v) - J - G) * Z := by
    rw [hX, ← sum_neg_distrib]
    exact sum_le_sum fun i _ ↦ hterm i
  rcases le_or_gt 0 (r ⬝ᵥ softmax (θ + v) - J - G) with hy | hy
  · linarith
  · nlinarith

/-! ### Sums against the softmax weights -/

-- Picking one coordinate with an indicator vector.
private theorem sum_single_mul (f : A → ℝ) (i : A) :
    ∑ a, f a * (Pi.single a (1 : ℝ) : A → ℝ) i = f i := by
  rw [sum_eq_single i (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simp

-- Picking one coordinate with an indicator vector.
private theorem sum_mul_single (f : A → ℝ) (a : A) :
    ∑ i, (Pi.single a (1 : ℝ) : A → ℝ) i * f i = f a := by
  simpa [dotProduct] using single_dotProduct (v := f) (1 : ℝ) a

omit [DecidableEq A] in
-- The weights of the softmax are at most one.
private theorem softmax_le_one [Nonempty A] (θ : A → ℝ) (j : A) : softmax θ j ≤ 1 := by
  rw [← sum_softmax θ]
  exact single_le_sum (fun k _ ↦ (softmax_pos θ k).le) (mem_univ j)

omit [DecidableEq A] in
-- The squared weights of the softmax sum to at most one.
private theorem sum_softmax_sq_le_one [Nonempty A] (θ : A → ℝ) : ∑ j, softmax θ j ^ 2 ≤ 1 := by
  calc ∑ j, softmax θ j ^ 2 ≤ ∑ j, softmax θ j := sum_le_sum fun j _ ↦ by
        have h0 := (softmax_pos θ j).le
        have h1 := softmax_le_one θ j
        nlinarith
    _ = 1 := sum_softmax θ

-- The variance of the indicator of `i` under the softmax law.
private theorem sum_softmax_mul_sq [Nonempty A] (θ : A → ℝ) (i : A) :
    ∑ a, softmax θ a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 =
      softmax θ i * (1 - softmax θ i) := by
  have h : ∀ a, softmax θ a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 =
      softmax θ a * (Pi.single a (1 : ℝ) : A → ℝ) i * (1 - 2 * softmax θ i) +
        softmax θ a * softmax θ i ^ 2 := fun a ↦ by
    by_cases ha : a = i
    · subst ha; simp; ring
    · simp [Ne.symm ha]
  simp only [h, sum_add_distrib, ← sum_mul, sum_single_mul, sum_softmax]
  ring

-- The covariance of the indicator of `i` and of the weight of the sampled answer.
private theorem sum_softmax_mul_mul [Nonempty A] (θ : A → ℝ) (i : A) :
    ∑ a, softmax θ a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) *
        (softmax θ a - ∑ j, softmax θ j ^ 2) =
      softmax θ i * (softmax θ i - ∑ j, softmax θ j ^ 2) := by
  have h : ∀ a, softmax θ a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) *
      (softmax θ a - ∑ j, softmax θ j ^ 2) =
      (softmax θ a * (softmax θ a - ∑ j, softmax θ j ^ 2)) * (Pi.single a (1 : ℝ) : A → ℝ) i -
        softmax θ i * (softmax θ a ^ 2 - softmax θ a * ∑ j, softmax θ j ^ 2) := fun a ↦ by ring
  simp only [h, sum_sub_distrib, sum_single_mul, ← mul_sum, sum_softmax, ← sum_mul, one_mul,
    sub_self, mul_zero, sub_zero]

-- The softmax-weighted mean of the coordinates of the indicator vector minus the policy.
private theorem sum_softmax_mul_single_sub (θ : A → ℝ) (a : A) :
    ∑ i, softmax θ i * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) =
      softmax θ a - ∑ j, softmax θ j ^ 2 := by
  simp only [mul_sub, sum_sub_distrib, sq]
  rw [← sum_mul_single (softmax θ) a]
  exact congrArg (· - _) (sum_congr rfl fun i _ ↦ mul_comm _ _)

omit [DecidableEq A] in
-- The coordinates of the gradient of the value sum to zero.
private theorem sum_valueGradient [Nonempty A] (r θ : A → ℝ) : ∑ i, valueGradient r θ i = 0 := by
  simp only [valueGradient_eq, mul_sub, sum_sub_distrib, ← sum_mul, sum_softmax, one_mul]
  rw [dotProduct]
  simp [mul_comm]

/-! ### One sampled step -/

-- The sampled step from the answer `a`, shifted by a constant so that its mean under the
-- softmax law is zero.
private noncomputable def centredStep (η : ℝ) (r θ : A → ℝ) (a : A) (i : A) : ℝ :=
  η * r a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i - (softmax θ a - ∑ j, softmax θ j ^ 2))

-- The centred step has mean zero under the softmax law.
private theorem sum_softmax_mul_centredStep [Nonempty A] (η : ℝ) (r θ : A → ℝ) (a : A) :
    ∑ i, softmax θ i * centredStep η r θ a i = 0 := by
  have h : ∀ i, softmax θ i * centredStep η r θ a i = η * r a *
      (softmax θ i * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) -
        softmax θ i * (softmax θ a - ∑ j, softmax θ j ^ 2)) := fun i ↦ by
    simp only [centredStep]; ring
  simp only [h, ← mul_sum, sum_sub_distrib, sum_softmax_mul_single_sub, ← sum_mul, sum_softmax,
    one_mul, sub_self, mul_zero]

-- The sampled step and the centred step give the same softmax policy.
private theorem softmax_sampledStep (η : ℝ) (r θ : A → ℝ) (a : A) :
    softmax (sampledStep η r θ a) = softmax (θ + centredStep η r θ a) := by
  funext i
  have h : sampledStep η r θ a = fun j ↦ (θ + centredStep η r θ a) j +
      η * r a * (softmax θ a - ∑ k, softmax θ k ^ 2) := by
    funext j
    simp only [sampledStep, centredStep, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [h, softmax_add_const]

-- The first-order change along the centred step.
private theorem centredStep_inner [Nonempty A] (η : ℝ) (r θ : A → ℝ) (a : A) :
    ∑ i, centredStep η r θ a i * valueGradient r θ i =
      η * r a * (valueGradient r θ a - ∑ i, softmax θ i * valueGradient r θ i) := by
  have h : ∀ i, centredStep η r θ a i * valueGradient r θ i = η * r a *
      ((Pi.single a (1 : ℝ) : A → ℝ) i * valueGradient r θ i -
        softmax θ i * valueGradient r θ i -
          (softmax θ a - ∑ j, softmax θ j ^ 2) * valueGradient r θ i) := fun i ↦ by
    simp only [centredStep]; ring
  simp only [h, ← mul_sum, sum_sub_distrib, sum_mul_single, sum_valueGradient, mul_zero,
    sub_zero]

-- The coordinates of the centred step lie in `[-1, 1]` for `0 ≤ η ≤ 1/2`.
private theorem abs_centredStep_le [Nonempty A] {r : A → ℝ} (hr : ∀ a, |r a| ≤ 1) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (θ : A → ℝ) (a i : A) : |centredStep η r θ a i| ≤ 1 := by
  have hpi0 := (softmax_pos θ i).le
  have hpi1 := softmax_le_one θ i
  have hpa0 := (softmax_pos θ a).le
  have hpa1 := softmax_le_one θ a
  have hs0 : 0 ≤ ∑ j, softmax θ j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  have hs1 := sum_softmax_sq_le_one θ
  have hδ0 : 0 ≤ (Pi.single a (1 : ℝ) : A → ℝ) i := by
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  have hδ1 : (Pi.single a (1 : ℝ) : A → ℝ) i ≤ 1 := by
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  have hx : |(Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i - (softmax θ a - ∑ j, softmax θ j ^ 2)|
      ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [centredStep, abs_mul, abs_mul, abs_of_nonneg hη0]
  calc η * |r a| * |(Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i -
        (softmax θ a - ∑ j, softmax θ j ^ 2)| ≤ η * 1 * 2 := by
        gcongr
        exact hr a
    _ ≤ 1 := by linarith

-- The value after the sampled step from `a` is at least the first-order value minus the
-- second-order term of the centred step.
private theorem value_sampledStep_ge [Nonempty A] {r : A → ℝ} (hr : ∀ a, |r a| ≤ 1) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (θ : A → ℝ) (a : A) :
    r ⬝ᵥ softmax θ + ∑ i, centredStep η r θ a i * valueGradient r θ i -
        ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
          (|r i - r ⬝ᵥ softmax θ| + |∑ j, centredStep η r θ a j * valueGradient r θ j|)
      ≤ r ⬝ᵥ softmax (sampledStep η r θ a) := by
  rw [softmax_sampledStep]
  exact value_tilt_ge r θ _ (sum_softmax_mul_centredStep η r θ a)
    (abs_centredStep_le hr hη0 hη1 θ a)

/-! ### Averages over the sampled answer -/

-- The average first-order change is `η` times the squared norm of the gradient.
private theorem sum_softmax_mul_centredStep_inner [Nonempty A] (η : ℝ) (r θ : A → ℝ) :
    ∑ a, softmax θ a * ∑ i, centredStep η r θ a i * valueGradient r θ i =
      η * ∑ i, valueGradient r θ i ^ 2 := by
  simp only [centredStep_inner]
  have hJ : r ⬝ᵥ softmax θ = ∑ a, softmax θ a * r a := by
    rw [dotProduct]; exact sum_congr rfl fun a _ ↦ mul_comm _ _
  have hg : ∑ i, valueGradient r θ i ^ 2 = ∑ a, softmax θ a * r a * valueGradient r θ a -
      (r ⬝ᵥ softmax θ) * ∑ a, softmax θ a * valueGradient r θ a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ by simp only [sq, valueGradient_eq]; ring
  rw [hg, hJ, mul_sub, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ by ring

-- The average second-order term of the centred step against the distances to the value.
private theorem sum_centredStep_sq_abs_le [Nonempty A] {r : A → ℝ} (hr : ∀ a, |r a| ≤ 1)
    (η : ℝ) (θ : A → ℝ) :
    ∑ a, softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 * |r i - r ⬝ᵥ softmax θ| ≤
      η ^ 2 * ∑ i, softmax θ i * |r i - r ⬝ᵥ softmax θ| *
        (3 * (softmax θ i * (1 - softmax θ i)) +
          ∑ a, softmax θ a * (softmax θ a - ∑ j, softmax θ j ^ 2) ^ 2) := by
  set s₂ := ∑ j, softmax θ j ^ 2 with hs₂
  have hsq : ∀ a i, centredStep η r θ a i ^ 2 ≤
      η ^ 2 * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i - (softmax θ a - s₂)) ^ 2 :=
    fun a i ↦ by
      have h1 : r a ^ 2 ≤ 1 := by
        have := hr a
        rw [← sq_abs]
        nlinarith [abs_nonneg (r a)]
      rw [centredStep, ← hs₂, mul_pow, mul_pow]
      calc η ^ 2 * r a ^ 2 * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i -
            (softmax θ a - s₂)) ^ 2
          = (η ^ 2 * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i -
            (softmax θ a - s₂)) ^ 2) * r a ^ 2 := by ring
        _ ≤ (η ^ 2 * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i -
            (softmax θ a - s₂)) ^ 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := mul_one _
  have hT : ∀ i, ∑ a, softmax θ a *
      ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i - (softmax θ a - s₂)) ^ 2 ≤
        3 * (softmax θ i * (1 - softmax θ i)) + ∑ a, softmax θ a * (softmax θ a - s₂) ^ 2 := by
    intro i
    have e : ∑ a, softmax θ a *
        ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i - (softmax θ a - s₂)) ^ 2 =
        ∑ a, softmax θ a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 -
          2 * ∑ a, softmax θ a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) *
            (softmax θ a - s₂) + ∑ a, softmax θ a * (softmax θ a - s₂) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    rw [e, sum_softmax_mul_sq, sum_softmax_mul_mul]
    have := (softmax_pos θ i).le
    have := sum_softmax_sq_le_one θ
    have := softmax_le_one θ i
    nlinarith
  calc ∑ a, softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 * |r i - r ⬝ᵥ softmax θ|
      ≤ ∑ a, softmax θ a * ∑ i, softmax θ i * (η ^ 2 *
          ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i - (softmax θ a - s₂)) ^ 2) *
            |r i - r ⬝ᵥ softmax θ| := by
        refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_)
          (softmax_pos θ a).le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hsq a i) (softmax_pos θ i).le) (abs_nonneg _)
    _ = η ^ 2 * ∑ i, softmax θ i * |r i - r ⬝ᵥ softmax θ| * ∑ a, softmax θ a *
          ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i - (softmax θ a - s₂)) ^ 2 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ by ring
    _ ≤ _ := by
        gcongr with i
        · have := (softmax_pos θ i).le
          positivity
        · exact hT i

-- The average second-order term of the centred step against the first-order change.
private theorem sum_centredStep_sq_inner_le [Nonempty A] {r : A → ℝ} (hr : ∀ a, |r a| ≤ 1)
    {η : ℝ} (hη0 : 0 ≤ η) (θ : A → ℝ) :
    ∑ a, softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
        |∑ j, centredStep η r θ a j * valueGradient r θ j| ≤
      2 * η ^ 3 * (∑ i, |valueGradient r θ i|) * ∑ i, softmax θ i * (1 - softmax θ i) := by
  set s₂ := ∑ j, softmax θ j ^ 2 with hs₂
  set G1 := ∑ i, |valueGradient r θ i| with hG1
  have hr2 : ∀ a, r a ^ 2 ≤ 1 := fun a ↦ by
    have := hr a
    rw [← sq_abs]
    nlinarith [abs_nonneg (r a)]
  -- the mean square of the centred step is at most that of the step
  have hmsq : ∀ a, ∑ i, softmax θ i * centredStep η r θ a i ^ 2 ≤
      η ^ 2 * ∑ i, softmax θ i * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 := by
    intro a
    have e : ∑ i, softmax θ i * centredStep η r θ a i ^ 2 = η ^ 2 * r a ^ 2 *
        (∑ i, softmax θ i * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 -
          (softmax θ a - s₂) ^ 2) := by
      have e1 : ∑ i, softmax θ i * centredStep η r θ a i ^ 2 = η ^ 2 * r a ^ 2 *
          ∑ i, (softmax θ i * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 -
            2 * (softmax θ a - s₂) *
              (softmax θ i * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)) +
            (softmax θ a - s₂) ^ 2 * softmax θ i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by simp only [centredStep, ← hs₂]; ring
      rw [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        sum_softmax_mul_single_sub, sum_softmax, ← hs₂]
      ring
    rw [e]
    have h0 : 0 ≤ ∑ i, softmax θ i * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 :=
      sum_nonneg fun i _ ↦ mul_nonneg (softmax_pos θ i).le (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (hr2 a) (mul_nonneg (sq_nonneg η) h0)
    have h2 : 0 ≤ η ^ 2 * r a ^ 2 * (softmax θ a - s₂) ^ 2 := by positivity
    nlinarith
  -- the first-order change is at most `2 η G1` in absolute value
  have hinner : ∀ a, |∑ j, centredStep η r θ a j * valueGradient r θ j| ≤ 2 * η * G1 := by
    intro a
    rw [centredStep_inner, abs_mul, abs_mul, abs_of_nonneg hη0]
    have h1 : |valueGradient r θ a| ≤ G1 :=
      single_le_sum (f := fun i ↦ |valueGradient r θ i|) (fun i _ ↦ abs_nonneg _) (mem_univ a)
    have h2 : |∑ i, softmax θ i * valueGradient r θ i| ≤ G1 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_pos (softmax_pos θ i)]
      exact mul_le_of_le_one_left (abs_nonneg _) (softmax_le_one θ i)
    have h3 := abs_sub (valueGradient r θ a) (∑ i, softmax θ i * valueGradient r θ i)
    have h4 := hr a
    have h5 : 0 ≤ |valueGradient r θ a - ∑ i, softmax θ i * valueGradient r θ i| := abs_nonneg _
    have h6 := abs_nonneg (r a)
    nlinarith [mul_le_mul h4 (h3.trans (add_le_add h1 h2)) h5 zero_le_one]
  have hG10 : 0 ≤ G1 := sum_nonneg fun i _ ↦ abs_nonneg _
  calc ∑ a, softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
        |∑ j, centredStep η r θ a j * valueGradient r θ j|
      = ∑ a, softmax θ a * ((∑ i, softmax θ i * centredStep η r θ a i ^ 2) *
          |∑ j, centredStep η r θ a j * valueGradient r θ j|) := by
        simp only [sum_mul]
    _ ≤ ∑ a, softmax θ a * ((η ^ 2 * ∑ i, softmax θ i *
          ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2) * (2 * η * G1)) := by
        refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (softmax_pos θ a).le
        exact mul_le_mul (hmsq a) (hinner a) (abs_nonneg _)
          (mul_nonneg (sq_nonneg η) (sum_nonneg fun i _ ↦
            mul_nonneg (softmax_pos θ i).le (sq_nonneg _)))
    _ = 2 * η ^ 3 * G1 * ∑ i, softmax θ i * ∑ a, softmax θ a *
          ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ by ring
    _ ≤ _ := by
        simp only [sum_softmax_mul_sq]
        have h : ∑ i, softmax θ i * (softmax θ i * (1 - softmax θ i)) ≤
            ∑ i, softmax θ i * (1 - softmax θ i) := sum_le_sum fun i _ ↦ by
          have h0 := (softmax_pos θ i).le
          have h1 : 0 ≤ 1 - softmax θ i := by linarith [softmax_le_one θ i]
          nlinarith [mul_nonneg (mul_nonneg h0 h1) h1]
        exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### The answer closest to the value -/

omit [DecidableEq A] in
-- For a pairwise reward gap of at least `D ≥ 0`, each of the three terms multiplied by `D`
-- is at most `2K`, `4K` or `8K` times the squared gradient norm, respectively.
private theorem gap_bounds [Nonempty A] {r : A → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ a b, a ≠ b → D ≤ |r a - r b|) (θ : A → ℝ) :
    D * ∑ i, |valueGradient r θ i| * (softmax θ i * (1 - softmax θ i)) ≤
        2 * Fintype.card A * ∑ i, valueGradient r θ i ^ 2 ∧
      D * (∑ a, softmax θ a * (softmax θ a - ∑ j, softmax θ j ^ 2) ^ 2) *
          ∑ i, |valueGradient r θ i| ≤ 4 * Fintype.card A * ∑ i, valueGradient r θ i ^ 2 ∧
      D * (∑ i, |valueGradient r θ i|) * ∑ i, softmax θ i * (1 - softmax θ i) ≤
        8 * Fintype.card A * ∑ i, valueGradient r θ i ^ 2 := by
  classical
  set p := softmax θ with hp
  set J := r ⬝ᵥ p with hJ
  set g := valueGradient r θ with hg
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ (softmax_pos θ i).le
  have hp1 : ∀ i, p i ≤ 1 := softmax_le_one θ
  have hgabs : ∀ i, |g i| = p i * |r i - J| := fun i ↦ by
    rw [hg, valueGradient_eq, abs_mul, abs_of_nonneg (hp0 i)]
  obtain ⟨i₀, -, hmin⟩ := exists_min_image univ (fun i ↦ |r i - J|) univ_nonempty
  have hi₀ : i₀ ∈ (univ : Finset A) := mem_univ i₀
  set E := univ.erase i₀ with hE
  set S := ∑ j ∈ E, |g j| with hS
  set N' := ∑ j ∈ E, g j ^ 2 with hN'
  set N := ∑ i, g i ^ 2 with hN
  -- the answers other than `i₀` are at distance at least `D/2` from the value
  have hfar : ∀ j ∈ E, D * p j ≤ 2 * |g j| := by
    intro j hj
    have hj0 : j ≠ i₀ := ne_of_mem_erase hj
    have h1 : D ≤ |r j - r i₀| := hD j i₀ hj0
    have h2 : |r j - r i₀| ≤ |r j - J| + |r i₀ - J| := by
      rw [show r j - r i₀ = (r j - J) - (r i₀ - J) by ring]
      exact abs_sub _ _
    have h3 : |r i₀ - J| ≤ |r j - J| := hmin j (mem_univ j)
    rw [hgabs]
    nlinarith [hp0 j]
  have hsplit : ∀ f : A → ℝ, ∑ i, f i = f i₀ + ∑ j ∈ E, f j := fun f ↦
    (add_sum_erase univ f hi₀).symm
  have hmass : 1 - p i₀ = ∑ j ∈ E, p j := by
    have := hsplit p
    rw [hp, sum_softmax] at this
    rw [hp]
    linarith
  have hDmass : D * (1 - p i₀) ≤ 2 * S := by
    rw [hmass, mul_sum, hS, mul_sum]
    exact sum_le_sum hfar
  have hg₀ : |g i₀| ≤ S := by
    have h := hsplit g
    rw [hg, sum_valueGradient] at h
    rw [show g i₀ = -∑ j ∈ E, g j by rw [hg]; linarith, abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hS0 : 0 ≤ S := sum_nonneg fun j _ ↦ abs_nonneg _
  have hSsq : S ^ 2 ≤ (#E : ℝ) * N' := by
    have := sq_sum_le_card_mul_sum_sq (s := E) (f := fun j ↦ |g j|)
    simpa only [sq_abs] using this
  have hcard : (#E : ℝ) + 1 = Fintype.card A := by
    have := card_erase_add_one hi₀
    rw [card_univ] at this
    exact_mod_cast this
  have hNN : N = g i₀ ^ 2 + N' := hsplit fun i ↦ g i ^ 2
  have hN'0 : 0 ≤ N' := sum_nonneg fun j _ ↦ sq_nonneg _
  have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
  have hKN : (#E : ℝ) * N' + N' ≤ Fintype.card A * N := by
    rw [← hcard, hNN]
    nlinarith [sq_nonneg (g i₀)]
  have hG1 : ∑ i, |g i| ≤ 2 * S := by rw [hsplit]; linarith
  have hG10 : 0 ≤ ∑ i, |g i| := sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · -- the term `Q`
    rw [hsplit, mul_add]
    have h1 : D * (|g i₀| * (p i₀ * (1 - p i₀))) ≤ 2 * S ^ 2 := by
      have := hp0 i₀
      have := hp1 i₀
      have := abs_nonneg (g i₀)
      have hq : D * (|g i₀| * (p i₀ * (1 - p i₀))) ≤ |g i₀| * (D * (1 - p i₀)) := by
        nlinarith [mul_nonneg hD0 (mul_nonneg (abs_nonneg (g i₀)) (sub_nonneg.mpr (hp1 i₀)))]
      nlinarith
    have h2 : D * ∑ j ∈ E, |g j| * (p j * (1 - p j)) ≤ 2 * N' := by
      rw [mul_sum, hN', mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      have := hfar j hj
      have := hp0 j
      have := hp1 j
      have := abs_nonneg (g j)
      have e : D * (|g j| * (p j * (1 - p j))) = (1 - p j) * |g j| * (D * p j) := by ring
      rw [e, ← sq_abs (g j)]
      have h3 : 0 ≤ (1 - p j) * |g j| := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (hfar j hj) h3]
    nlinarith
  · -- the term with the variance of the weight of the sampled answer
    set s₂ := ∑ j, p j ^ 2 with hs₂
    have hvar : ∑ a, p a * (p a - s₂) ^ 2 ≤ 1 - p i₀ := by
      have h0 : ∑ a, p a * (p a - s₂) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, sum_softmax, one_mul, hs₂, sq,
          sub_self]
      have e : ∑ a, p a * (p a - p i₀) ^ 2 = ∑ a, p a * (p a - s₂) ^ 2 +
          2 * (s₂ - p i₀) * ∑ a, p a * (p a - s₂) + (s₂ - p i₀) ^ 2 * ∑ a, p a := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by ring
      rw [h0, hp, sum_softmax, ← hp] at e
      have h1 : ∑ a, p a * (p a - p i₀) ^ 2 ≤ 1 - p i₀ := by
        rw [hsplit, sub_self, sq, mul_zero, mul_zero, zero_add, hmass]
        refine sum_le_sum fun j _ ↦ ?_
        have : (p j - p i₀) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]
          constructor <;> linarith [hp0 j, hp1 j, hp0 i₀, hp1 i₀]
        nlinarith [hp0 j]
      nlinarith [sq_nonneg (s₂ - p i₀)]
    have hV0 : 0 ≤ ∑ a, p a * (p a - s₂) ^ 2 :=
      sum_nonneg fun a _ ↦ mul_nonneg (hp0 a) (sq_nonneg _)
    have hm0 : 0 ≤ 1 - p i₀ := by linarith [hp1 i₀]
    calc D * (∑ a, p a * (p a - s₂) ^ 2) * ∑ i, |g i| ≤ D * (1 - p i₀) * (2 * S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hvar hD0) hG1 hG10 (mul_nonneg hD0 hm0)
      _ ≤ 2 * S * (2 * S) := mul_le_mul_of_nonneg_right hDmass (by linarith)
      _ = 4 * S ^ 2 := by ring
      _ ≤ 4 * Fintype.card A * N := by nlinarith
  · -- the term with the variance of the indicator of the sampled answer
    have hP : ∑ i, p i * (1 - p i) ≤ 2 * (1 - p i₀) := by
      rw [hsplit]
      have h1 : p i₀ * (1 - p i₀) ≤ 1 - p i₀ := by nlinarith [hp0 i₀, hp1 i₀]
      have h2 : ∑ j ∈ E, p j * (1 - p j) ≤ 1 - p i₀ := by
        rw [hmass]
        exact sum_le_sum fun j _ ↦ by nlinarith [hp0 j, hp1 j]
      linarith
    calc D * (∑ i, |g i|) * ∑ i, p i * (1 - p i) ≤ (∑ i, |g i|) * (2 * (D * (1 - p i₀))) := by
          have := mul_le_mul_of_nonneg_left hP (mul_nonneg hD0 hG10)
          linarith
      _ ≤ 2 * S * (2 * (2 * S)) :=
          mul_le_mul hG1 (by linarith) (by nlinarith [hp1 i₀]) (by linarith)
      _ = 8 * S ^ 2 := by ring
      _ ≤ 8 * Fintype.card A * N := by nlinarith

omit [DecidableEq A] in
-- On a set with one answer the softmax policy plays it with probability one.
private theorem softmax_subsingleton [Nonempty A] [Subsingleton A] (z : A → ℝ) (i : A) :
    softmax z i = 1 := by
  have := sum_softmax z
  rwa [Fintype.sum_subsingleton _ i] at this

/-! ### The noise of the sampled gradient -/

-- The three inequalities behind the bound on the noise of the step.
private theorem noise_steps [Nonempty A] {r : A → ℝ} (θ : A → ℝ) :
    ((∀ a, |r a| ≤ 1) → ∑ a, softmax θ a * ∑ i, (r a * ((Pi.single a (1 : ℝ) : A → ℝ) i -
        softmax θ i)) ^ 2 ≤ 1 - ∑ i, softmax θ i ^ 2) ∧
    (∀ D, (∀ a b, a ≠ b → D ≤ |r a - r b|) →
      D * (1 - ∑ i, softmax θ i ^ 2) ≤ 2 * ∑ i, softmax θ i * |r i - r ⬝ᵥ softmax θ|) ∧
    ∑ i, softmax θ i * |r i - r ⬝ᵥ softmax θ| ≤
      √(Fintype.card A) * √(∑ i, valueGradient r θ i ^ 2) := by
  set p := softmax θ with hp
  set J := r ⬝ᵥ p with hJ
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ (softmax_pos θ i).le
  have hvar : 1 - ∑ i, p i ^ 2 = ∑ a, p a * (1 - p a) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hp, sum_softmax, sq]
  refine ⟨fun hr ↦ ?_, fun D hD ↦ ?_, ?_⟩
  · -- the expected squared norm of the sampled gradient
    have h1 : ∀ a, ∑ i, (r a * ((Pi.single a (1 : ℝ) : A → ℝ) i - p i)) ^ 2 ≤
        ∑ i, ((Pi.single a (1 : ℝ) : A → ℝ) i - p i) ^ 2 := fun a ↦ by
      refine sum_le_sum fun i _ ↦ ?_
      rw [mul_pow]
      have : r a ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [hr a, abs_nonneg (r a)]
      nlinarith [sq_nonneg ((Pi.single a (1 : ℝ) : A → ℝ) i - p i)]
    calc ∑ a, p a * ∑ i, (r a * ((Pi.single a (1 : ℝ) : A → ℝ) i - p i)) ^ 2
        ≤ ∑ a, p a * ∑ i, ((Pi.single a (1 : ℝ) : A → ℝ) i - p i) ^ 2 :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h1 a) (hp0 a)
      _ = ∑ i, ∑ a, p a * ((Pi.single a (1 : ℝ) : A → ℝ) i - p i) ^ 2 := by
          simp only [mul_sum]
          exact sum_comm
      _ = 1 - ∑ i, p i ^ 2 := by
          rw [hvar]
          exact sum_congr rfl fun i _ ↦ sum_softmax_mul_sq θ i
  · -- the probability that two independent answers differ
    have hsplit : ∀ a, 1 - p a = ∑ b ∈ univ.erase a, p b := fun a ↦ by
      have := add_sum_erase univ p (mem_univ a)
      rw [hp, sum_softmax] at this
      rw [hp]
      linarith
    calc D * (1 - ∑ i, p i ^ 2) = ∑ a, p a * ∑ b ∈ univ.erase a, p b * D := by
          rw [hvar, mul_sum]
          refine sum_congr rfl fun a _ ↦ ?_
          rw [hsplit a, ← sum_mul]
          ring
      _ ≤ ∑ a, p a * ∑ b ∈ univ.erase a, p b * |r a - r b| := by
          refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun b hb ↦ ?_)
            (hp0 a)
          exact mul_le_mul_of_nonneg_left (hD a b (Ne.symm (ne_of_mem_erase hb))) (hp0 b)
      _ ≤ ∑ a, p a * ∑ b, p b * |r a - r b| := by
          refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 a)
          exact sum_le_sum_of_subset_of_nonneg (erase_subset a univ) fun b _ _ ↦
            mul_nonneg (hp0 b) (abs_nonneg _)
      _ ≤ ∑ a, p a * ∑ b, p b * (|r a - J| + |r b - J|) := by
          refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 b)) (hp0 a)
          rw [show r a - r b = (r a - J) - (r b - J) by ring]
          exact abs_sub _ _
      _ = 2 * ∑ i, p i * |r i - J| := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hp, sum_softmax, one_mul]
          ring
  · -- Cauchy–Schwarz
    have hgabs : ∀ i, p i * |r i - J| = |valueGradient r θ i| := fun i ↦ by
      rw [valueGradient_eq, abs_mul, abs_of_nonneg (hp0 i)]
    simp only [hgabs]
    have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ |valueGradient r θ i|)
    simp only [sq_abs, card_univ] at h
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    have h0 : 0 ≤ ∑ i, |valueGradient r θ i| := sum_nonneg fun i _ ↦ abs_nonneg _
    calc ∑ i, |valueGradient r θ i| = abs (∑ i, |valueGradient r θ i|) :=
        (abs_of_nonneg h0).symm
      _ ≤ _ := Real.abs_le_sqrt h

/-- **For a softmax policy on a nonempty finite set of $K$ answers, the expected squared norm of the
sampled gradient without a baseline is at most $1 - \sum_i \pi_\theta(i)^2$ for rewards in $[-1,
1]$; $D(1 - \sum_i \pi_\theta(i)^2)$ is at most $2 \sum_i \pi_\theta(i)|r(i) - J(\theta)|$ for
rewards at pairwise distance at least $D$; $\sum_i \pi_\theta(i)|r(i) - J(\theta)| \le \sqrt K \,
\|\nabla J(\theta)\|$; and for rewards in $[-1, 1]$ at pairwise distance at least $D > 0$ the
expected squared norm of the sampled gradient is at most $(2 \sqrt K / D) \|\nabla J(\theta)\|$.**

Let $A$ be a nonempty finite set of $K$ answers, $r : A \to \mathbb{R}$ rewards, $\theta \in
\mathbb{R}^A$ preferences, $\pi_\theta(b) = e^{\theta_b}/\sum_c e^{\theta_c}$ the softmax policy,
$J(\theta) = \sum_b \pi_\theta(b) r(b)$ its value and $\nabla J(\theta)$ the vector with coordinates
$\pi_\theta(i)(r(i) - J(\theta))$. For an answer $a$ drawn from $\pi_\theta$, the sampled gradient
is $r(a)(e_a - \pi_\theta)$, where $e_a$ is the indicator vector of $a$. The norm is the Euclidean
norm. Then

1. if $|r(a)| \le 1$ for every answer $a$, then $\sum_a \pi_\theta(a) \|r(a)(e_a - \pi_\theta)\|^2
   \le 1 - \sum_i \pi_\theta(i)^2$;
2. for every real $D$ with $D \le |r(a) - r(b)|$ for all answers $a \ne b$, $D (1 - \sum_i
   \pi_\theta(i)^2) \le 2 \sum_i \pi_\theta(i) |r(i) - J(\theta)|$;
3. $\sum_i \pi_\theta(i) |r(i) - J(\theta)| \le \sqrt K \, \|\nabla J(\theta)\|$;
4. if $|r(a)| \le 1$ for every answer $a$ and $D > 0$ is a real number with $D \le |r(a) - r(b)|$
   for all answers $a \ne b$, then $\sum_a \pi_\theta(a) \|r(a)(e_a - \pi_\theta)\|^2 \le (2\sqrt K
   / D) \|\nabla J(\theta)\|$.

Item 2 allows any real lower bound $D$ on the pairwise distances, whereas item 4 requires $D > 0$.

Source: in substance, the growth condition of J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári
and D. Schuurmans, *Stochastic gradient succeeds for bandits*, International Conference on Machine
Learning (ICML 2023), 2023, which bounds the second moment of the sampled gradient by a multiple of
the norm of the value gradient. Derived here: the constants, for fixed rewards. -/
theorem noise_le_gradient [Nonempty A] {r : A → ℝ} (θ : A → ℝ) :
    ((∀ a, |r a| ≤ 1) → ∑ a, softmax θ a * ∑ i, (r a * ((Pi.single a (1 : ℝ) : A → ℝ) i -
        softmax θ i)) ^ 2 ≤ 1 - ∑ i, softmax θ i ^ 2) ∧
    (∀ D, (∀ a b, a ≠ b → D ≤ |r a - r b|) →
      D * (1 - ∑ i, softmax θ i ^ 2) ≤ 2 * ∑ i, softmax θ i * |r i - r ⬝ᵥ softmax θ|) ∧
    ∑ i, softmax θ i * |r i - r ⬝ᵥ softmax θ| ≤
      √(Fintype.card A) * √(∑ i, valueGradient r θ i ^ 2) ∧
    ((∀ a, |r a| ≤ 1) → ∀ D, 0 < D → (∀ a b, a ≠ b → D ≤ |r a - r b|) →
      ∑ a, softmax θ a * ∑ i, (r a * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i)) ^ 2 ≤
        2 * √(Fintype.card A) / D * √(∑ i, valueGradient r θ i ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := noise_steps (r := r) θ
  refine ⟨h1, h2, h3, fun hr D hD0 hD ↦ ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hD0]
  nlinarith [mul_le_mul_of_nonneg_right (h1 hr) hD0.le, h2 D hD]

/-! ### Progress -/

/-- **For a softmax policy on a nonempty finite set of $K$ answers with rewards in $[-1, 1]$ at
pairwise distance at least $D$, and a step size $0 \le \eta \le D/(24K)$, the value after one
policy-gradient step from an answer sampled from the policy, with its reward and no baseline, is on
average at least the value plus $\eta/2$ times the squared norm of the gradient of the value.**

Let $A$ be a nonempty finite set of $K$ answers, $r : A \to \mathbb{R}$ rewards, $\theta \in
\mathbb{R}^A$ preferences, $\pi_\theta(b) = e^{\theta_b}/\sum_c e^{\theta_c}$ the softmax policy,
$J(\theta) = \sum_b \pi_\theta(b) r(b)$ its value and $\nabla J(\theta)$ the vector with coordinates
$\pi_\theta(i)(r(i) - J(\theta))$. Let $e_a$ be the indicator vector of the answer $a$. For a step
size $\eta$ and an answer $a$, let $\theta'(a) = \theta + \eta \, r(a)(e_a - \pi_\theta)$ be the
preferences after the step from the sampled answer $a$, with its reward and no baseline. Assume
$|r(a)| \le 1$ for every answer $a$, $D \le |r(a) - r(b)|$ for all answers $a \ne b$, and $0 \le
\eta \le D/(24K)$. Then

$$\sum_a \pi_\theta(a) \, J(\theta'(a)) \ge J(\theta) + \frac{\eta}{2} \|\nabla J(\theta)\|^2,$$

with the Euclidean norm.

Source: in substance, the expected increase proportional to the squared gradient norm for a
sufficiently small constant step size is in J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári and
D. Schuurmans, *Stochastic gradient succeeds for bandits*, International Conference on Machine
Learning (ICML 2023), 2023; their constants differ. Derived here: the bound $D/(24K)$ on the step
size, with the proof. -/
theorem expected_progress [Nonempty A] {r : A → ℝ} (hr : ∀ a, |r a| ≤ 1) {D : ℝ}
    (hD : ∀ a b, a ≠ b → D ≤ |r a - r b|) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ D / (24 * Fintype.card A)) (θ : A → ℝ) :
    r ⬝ᵥ softmax θ + η / 2 * ∑ i, valueGradient r θ i ^ 2 ≤
      ∑ a, softmax θ a * (r ⬝ᵥ softmax (sampledStep η r θ a)) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · -- one answer: both sides are its reward
    have hg : ∀ i, valueGradient r θ i = 0 := fun i ↦ by
      simp [valueGradient_eq, dotProduct, softmax_subsingleton, Fintype.sum_subsingleton _ i]
    obtain ⟨i⟩ := ‹Nonempty A›
    simp only [hg, dotProduct, Fintype.sum_subsingleton _ i, softmax_subsingleton, mul_one,
      one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      le_refl]
  rcases eq_or_lt_of_le hη0 with hη' | hηpos
  · -- the step size zero
    subst hη'
    have h : ∀ a, sampledStep 0 r θ a = θ := fun a ↦ by simp [sampledStep]
    simp only [h, ← sum_mul, sum_softmax, one_mul, zero_div, zero_mul, add_zero, le_refl]
  -- the step sizes and the gap
  have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hK2 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨a₀, b₀, hab⟩ := exists_pair_ne A
  have hD2 : D ≤ 2 := by
    have h := hD a₀ b₀ hab
    have := abs_sub (r a₀) (r b₀)
    linarith [hr a₀, hr b₀]
  have hηK : η * (24 * Fintype.card A) ≤ D := by
    rwa [le_div_iff₀ (by positivity)] at hη
  have hDpos : 0 < D := by nlinarith
  have hη24 : η ≤ 1 / 24 := by nlinarith
  -- the value after each step
  set N := ∑ i, valueGradient r θ i ^ 2 with hN
  set J := r ⬝ᵥ softmax θ with hJ
  have hstep := fun a ↦ value_sampledStep_ge hr hη0 (by linarith) θ a
  set Aerr := ∑ a, softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 * |r i - J|
  set Berr := ∑ a, softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
    |∑ j, centredStep η r θ a j * valueGradient r θ j|
  have hsum : J + η * N - (Aerr + Berr) ≤
      ∑ a, softmax θ a * (r ⬝ᵥ softmax (sampledStep η r θ a)) := by
    have h := sum_le_sum fun a (_ : a ∈ univ) ↦
      mul_le_mul_of_nonneg_left (hstep a) (softmax_pos θ a).le
    have e : ∀ a, softmax θ a * (J + ∑ i, centredStep η r θ a i * valueGradient r θ i -
        ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
          (|r i - J| + |∑ j, centredStep η r θ a j * valueGradient r θ j|)) =
        softmax θ a * J + softmax θ a * ∑ i, centredStep η r θ a i * valueGradient r θ i -
          (softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 * |r i - J| +
            softmax θ a * ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
              |∑ j, centredStep η r θ a j * valueGradient r θ j|) := fun a ↦ by
      have k : ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
          (|r i - J| + |∑ j, centredStep η r θ a j * valueGradient r θ j|) =
          ∑ i, softmax θ i * centredStep η r θ a i ^ 2 * |r i - J| +
            ∑ i, softmax θ i * centredStep η r θ a i ^ 2 *
              |∑ j, centredStep η r θ a j * valueGradient r θ j| := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [k]
      ring
    rw [sum_congr rfl fun a _ ↦ e a, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      ← sum_mul, sum_softmax, one_mul, sum_softmax_mul_centredStep_inner] at h
    exact h
  -- the second-order terms
  have hA' := sum_centredStep_sq_abs_le hr η θ
  have hB' := sum_centredStep_sq_inner_le hr hη0 θ
  obtain ⟨hQ, hV, hP⟩ := gap_bounds hDpos.le hD θ
  have hAg : ∑ i, softmax θ i * |r i - J| * (3 * (softmax θ i * (1 - softmax θ i)) +
      ∑ a, softmax θ a * (softmax θ a - ∑ j, softmax θ j ^ 2) ^ 2) =
      3 * ∑ i, |valueGradient r θ i| * (softmax θ i * (1 - softmax θ i)) +
        (∑ a, softmax θ a * (softmax θ a - ∑ j, softmax θ j ^ 2) ^ 2) *
          ∑ i, |valueGradient r θ i| := by
    have hgabs : ∀ i, |valueGradient r θ i| = softmax θ i * |r i - J| := fun i ↦ by
      rw [valueGradient_eq, abs_mul, abs_of_pos (softmax_pos θ i)]
    simp only [hgabs, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hAg] at hA'
  set Q := ∑ i, |valueGradient r θ i| * (softmax θ i * (1 - softmax θ i))
  set V := ∑ a, softmax θ a * (softmax θ a - ∑ j, softmax θ j ^ 2) ^ 2
  set G1 := ∑ i, |valueGradient r θ i|
  set P := ∑ i, softmax θ i * (1 - softmax θ i)
  have hN0 : 0 ≤ N := sum_nonneg fun i _ ↦ sq_nonneg _
  have herr : D * (η ^ 2 * (3 * Q + V * G1) + 2 * η ^ 3 * G1 * P) ≤
      D * (η / 2 * N) := by
    have e1 : D * (η ^ 2 * (3 * Q + V * G1) + 2 * η ^ 3 * G1 * P) =
        η ^ 2 * (3 * (D * Q) + D * V * G1) + 2 * η ^ 3 * (D * G1 * P) := by ring
    rw [e1]
    have h1 : η ^ 2 * (3 * (D * Q) + D * V * G1) + 2 * η ^ 3 * (D * G1 * P) ≤
        η ^ 2 * (Fintype.card A * N) * (10 + 16 * η) := by
      have := sq_nonneg η
      have := pow_nonneg hη0 3
      nlinarith
    have h2 : η ^ 2 * (Fintype.card A * N) * (10 + 16 * η) ≤ D * (η / 2 * N) := by
      have e2 : η ^ 2 * (Fintype.card A * N) * (10 + 16 * η) =
          (η * (24 * Fintype.card A)) * (η * N) * ((10 + 16 * η) / 24) := by ring
      rw [e2]
      have h3 : (10 + 16 * η) / 24 ≤ 1 / 2 := by linarith
      have h4 : 0 ≤ η * N := mul_nonneg hη0 hN0
      calc (η * (24 * Fintype.card A)) * (η * N) * ((10 + 16 * η) / 24)
          ≤ D * (η * N) * (1 / 2) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hηK h4) h3 (by linarith)
            positivity
        _ = D * (η / 2 * N) := by ring
    linarith
  have herr' : η ^ 2 * (3 * Q + V * G1) + 2 * η ^ 3 * G1 * P ≤ η / 2 * N :=
    le_of_mul_le_mul_left herr hDpos
  linarith

/-! ### Many rounds -/

/-- **Preferences after $t$ rounds of sampled policy gradient without a baseline.** For a finite set
$A$ of answers, a step size $\eta$, rewards $r : A \to \mathbb{R}$, initial preferences $\theta_0
\in \mathbb{R}^A$ and answers $h(0), \dots, h(t - 1)$, the preferences $\theta_t(h)$ given by
$\theta_0(h) = \theta_0$ and $\theta_{s+1}(h) = \theta_s(h) + \eta \, r(h(s))(e_{h(s)} -
\pi_{\theta_s(h)})$, where $\pi_\theta$ is the softmax policy and $e_a$ the indicator vector of $a$.

Source: the gradient-bandit algorithm with the baseline $0$ of R. S. Sutton and A. G. Barto,
*Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018, Section 2.8; written here as a
function of the sampled answers. -/
noncomputable def runParams (η : ℝ) (r θ₀ : A → ℝ) : (t : ℕ) → (Fin t → A) → A → ℝ
  | 0, _ => θ₀
  | t + 1, h => sampledStep η r (runParams η r θ₀ t (Fin.init h)) (h (Fin.last t))

/-- **Probability of the answers sampled in $t$ rounds.** For a finite set $A$ of answers, a step
size $\eta$, rewards $r : A \to \mathbb{R}$, initial preferences $\theta_0 \in \mathbb{R}^A$ and
answers $h(0), \dots, h(t - 1)$, the product $\prod_{s < t} \pi_{\theta_s(h)}(h(s))$, where
$\pi_\theta$ is the softmax policy and $\theta_s(h)$ are the preferences after the policy-gradient
steps without a baseline from the first $s$ answers.

Source: introduced here as notation. -/
noncomputable def runMass (η : ℝ) (r θ₀ : A → ℝ) : (t : ℕ) → (Fin t → A) → ℝ
  | 0, _ => 1
  | t + 1, h => runMass η r θ₀ t (Fin.init h) *
      softmax (runParams η r θ₀ t (Fin.init h)) (h (Fin.last t))

-- Sums over the runs of `t + 1` rounds, split at the last round.
private theorem sum_runMass_succ (η : ℝ) (r θ₀ : A → ℝ) (t : ℕ) (F : (Fin (t + 1) → A) → ℝ) :
    ∑ h, runMass η r θ₀ (t + 1) h * F h =
      ∑ h : Fin t → A, runMass η r θ₀ t h *
        ∑ a, softmax (runParams η r θ₀ t h) a * F (Fin.snoc h a) := by
  rw [← (Fin.snocEquiv fun _ ↦ A).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Fin.snocEquiv_apply, runMass, Fin.init_snoc, Fin.snoc_last]
  ring

/-- **For a nonempty finite set of answers, every step size, all rewards, all initial preferences
and every number $t$ of rounds, the masses of the runs of $t$ rounds of sampled policy gradient
without a baseline are nonnegative and sum to $1$.**

Let $A$ be a nonempty finite set of answers, $\eta$ real, $r : A \to \mathbb{R}$, $\theta_0 \in
\mathbb{R}^A$ and $t \ge 0$. For a sequence $h$ of $t$ answers, let $m_t(h) = \prod_{s < t}
\pi_{\theta_s(h)}(h(s))$, where $\pi_\theta$ is the softmax policy and $\theta_s(h)$ are the
preferences after the policy-gradient steps without a baseline from the first $s$ answers. Then
$m_t(h) \ge 0$ for every $h$ and $\sum_h m_t(h) = 1$: the masses are a probability law on the
sequences of $t$ answers.

Source: derived here, with its proof. -/
theorem runMass_spec [Nonempty A] (η : ℝ) (r θ₀ : A → ℝ) :
    ∀ t : ℕ, (∀ h, 0 ≤ runMass η r θ₀ t h) ∧ ∑ h, runMass η r θ₀ t h = 1
  | 0 => ⟨fun _ ↦ zero_le_one, by simp [runMass]⟩
  | t + 1 => by
    obtain ⟨h0, h1⟩ := runMass_spec η r θ₀ t
    refine ⟨fun h ↦ mul_nonneg (h0 _) (softmax_pos _ _).le, ?_⟩
    have := sum_runMass_succ η r θ₀ t fun _ ↦ 1
    simp only [mul_one] at this
    rw [this]
    simp only [sum_softmax, mul_one, h1]

-- One round of the run: the average value grows by at least `η/2` times the average squared
-- norm of the gradient.
private theorem run_step [Nonempty A] {r : A → ℝ} (hr : ∀ a, |r a| ≤ 1) {D : ℝ}
    (hD : ∀ a b, a ≠ b → D ≤ |r a - r b|) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ D / (24 * Fintype.card A)) (θ₀ : A → ℝ) (t : ℕ) :
    ∑ h : Fin t → A, runMass η r θ₀ t h * (r ⬝ᵥ softmax (runParams η r θ₀ t h)) +
        η / 2 * ∑ h : Fin t → A, runMass η r θ₀ t h *
          ∑ i, valueGradient r (runParams η r θ₀ t h) i ^ 2 ≤
      ∑ h : Fin (t + 1) → A, runMass η r θ₀ (t + 1) h *
        (r ⬝ᵥ softmax (runParams η r θ₀ (t + 1) h)) := by
  rw [sum_runMass_succ, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun h _ ↦ ?_
  simp only [runParams, Fin.init_snoc, Fin.snoc_last]
  have := mul_le_mul_of_nonneg_left (expected_progress hr hD hη0 hη (runParams η r θ₀ t h))
    ((runMass_spec η r θ₀ t).1 h)
  linarith

/-- **For a softmax policy on a nonempty finite set of $K$ answers with rewards in $[-1, 1]$ at
pairwise distance at least $D$, and a step size $0 \le \eta \le D/(24K)$, along a run of
policy-gradient steps from answers sampled one at a time from the current policy, with their rewards
and no baseline, the average value does not decrease, and $\eta/2$ times the sum over the rounds of
the average squared norm of the gradient is at most the largest reward minus the initial value.**

Let $A$ be a nonempty finite set of $K$ answers, $r : A \to \mathbb{R}$ rewards with $|r(a)| \le 1$
for every answer $a$ and $D \le |r(a) - r(b)|$ for all answers $a \ne b$, $0 \le \eta \le D/(24K)$
and $\theta_0 \in \mathbb{R}^A$. For a sequence $h$ of $t$ answers let $\theta_t(h)$ be the
preferences after the steps $\theta \mapsto \theta + \eta \, r(a)(e_a - \pi_\theta)$ from its
answers, starting from $\theta_0$, where $\pi_\theta$ is the softmax policy and $e_a$ the indicator
vector of $a$, and let $m_t(h) = \prod_{s < t} \pi_{\theta_s(h)}(h(s))$. With $J(\theta) = \sum_b
\pi_\theta(b) r(b)$ and $\nabla J(\theta)$ the vector with coordinates $\pi_\theta(i)(r(i) -
J(\theta))$, let $E_t = \sum_h m_t(h) J(\theta_t(h))$ and $G_t = \sum_h m_t(h) \|\nabla
J(\theta_t(h))\|^2$, with the Euclidean norm. Then

1. $E_t \le E_{t+1}$ for every $t$;
2. $(\eta/2) \sum_{t < T} G_t \le \max_a r(a) - J(\theta_0)$ for every $T$.

The bound in item 2 is uniform in $T$ for the sum multiplied by $\eta/2$, including when $\eta = 0$.

Source: in substance, the expected increase in one step for a sufficiently small constant step size
is in J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic gradient
succeeds for bandits*, International Conference on Machine Learning (ICML 2023), 2023; their
constants differ. Derived here: this form for finite runs, with the proof. -/
theorem run_progress [Nonempty A] {r : A → ℝ} (hr : ∀ a, |r a| ≤ 1) {D : ℝ}
    (hD : ∀ a b, a ≠ b → D ≤ |r a - r b|) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ D / (24 * Fintype.card A)) (θ₀ : A → ℝ) :
    (∀ t, ∑ h : Fin t → A, runMass η r θ₀ t h * (r ⬝ᵥ softmax (runParams η r θ₀ t h)) ≤
      ∑ h : Fin (t + 1) → A, runMass η r θ₀ (t + 1) h *
        (r ⬝ᵥ softmax (runParams η r θ₀ (t + 1) h))) ∧
    ∀ T, η / 2 * ∑ t ∈ range T, ∑ h : Fin t → A, runMass η r θ₀ t h *
        ∑ i, valueGradient r (runParams η r θ₀ t h) i ^ 2 ≤
      univ.sup' univ_nonempty r - r ⬝ᵥ softmax θ₀ := by
  have hM0 : ∀ t, 0 ≤ ∑ h : Fin t → A, runMass η r θ₀ t h *
      ∑ i, valueGradient r (runParams η r θ₀ t h) i ^ 2 := fun t ↦
    sum_nonneg fun h _ ↦ mul_nonneg ((runMass_spec η r θ₀ t).1 h)
      (sum_nonneg fun i _ ↦ sq_nonneg _)
  refine ⟨fun t ↦ ?_, fun T ↦ ?_⟩
  · have := run_step hr hD hη0 hη θ₀ t
    have := mul_nonneg (div_nonneg hη0 zero_le_two) (hM0 t)
    linarith
  · -- the value of a softmax policy is at most the largest reward
    have hmax : ∀ θ : A → ℝ, r ⬝ᵥ softmax θ ≤ univ.sup' univ_nonempty r := fun θ ↦ by
      calc r ⬝ᵥ softmax θ ≤ ∑ i, univ.sup' univ_nonempty r * softmax θ i :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_sup' r (mem_univ i))
              (softmax_pos θ i).le
        _ = univ.sup' univ_nonempty r := by rw [← mul_sum, sum_softmax, mul_one]
    -- telescoping
    have htel : ∀ T, r ⬝ᵥ softmax θ₀ + η / 2 * ∑ t ∈ range T, ∑ h : Fin t → A,
        runMass η r θ₀ t h * ∑ i, valueGradient r (runParams η r θ₀ t h) i ^ 2 ≤
        ∑ h : Fin T → A, runMass η r θ₀ T h * (r ⬝ᵥ softmax (runParams η r θ₀ T h)) := by
      intro T
      induction T with
      | zero => simp [runMass, runParams]
      | succ T ih =>
        rw [sum_range_succ, mul_add]
        linarith [run_step hr hD hη0 hη θ₀ T]
    have hT : ∑ h : Fin T → A, runMass η r θ₀ T h * (r ⬝ᵥ softmax (runParams η r θ₀ T h)) ≤
        univ.sup' univ_nonempty r := by
      calc _ ≤ ∑ h : Fin T → A, runMass η r θ₀ T h * univ.sup' univ_nonempty r :=
            sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hmax _) ((runMass_spec η r θ₀ T).1 h)
        _ = _ := by rw [← sum_mul, (runMass_spec η r θ₀ T).2, one_mul]
    linarith [htel T]

/-! ### A large step on two answers -/

-- On two answers the second softmax weight is one minus the first.
private theorem softmax_one_eq_one_sub (z : Fin 2 → ℝ) : softmax z 1 = 1 - softmax z 0 := by
  have := sum_softmax z
  rw [Fin.sum_univ_two] at this
  linarith

/-- **For two answers with the rewards $(1, 1/2)$, the preferences $(\log 9, 0)$ and the step size
$10 \log 2$, the value after one policy-gradient step from an answer sampled from the policy, with
its reward and no baseline, is on average below the value.**

Let two answers $1$ and $2$ have the rewards $r(1) = 1$ and $r(2) = 1/2$, let $\theta = (\log 9,
0)$, with the softmax policy $\pi_\theta$ and the value $J(\theta) = \sum_b \pi_\theta(b) r(b)$, and
let $\theta'(a) = \theta + \eta \, r(a)(e_a - \pi_\theta)$ with $\eta = 10 \log 2$, where $e_a$ is
the indicator vector of $a$. Then

1. $\pi_\theta(1) = 9/10$;
2. $\pi_{\theta'(1)}(1) = 36/37$;
3. $\pi_{\theta'(2)}(1) = 9/521$;
4. $\sum_a \pi_\theta(a) J(\theta'(a)) < J(\theta)$.

Source: derived here, with its proof. -/
theorem large_step_example :
    softmax ![log 9, 0] 0 = 9 / 10 ∧
    softmax (sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] 0) 0 = 36 / 37 ∧
    softmax (sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] 1) 0 = 9 / 521 ∧
    ∑ a, softmax ![log 9, 0] a *
        (![1, 1 / 2] ⬝ᵥ softmax (sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] a)) <
      ![1, 1 / 2] ⬝ᵥ softmax ![log 9, 0] := by
  have h9 : exp (log 9) = 9 := exp_log (by norm_num)
  have h4 : exp (2 * log 2) = 4 := by
    rw [show (2 : ℝ) * log 2 = log (2 ^ 2) by rw [log_pow]; norm_num, exp_log (by norm_num)]
    norm_num
  have h512 : exp (9 * log 2) = 512 := by
    rw [show (9 : ℝ) * log 2 = log (2 ^ 9) by rw [log_pow]; norm_num, exp_log (by norm_num)]
    norm_num
  have hπ1 : softmax ![log 9, 0] 1 = 1 / 10 := by
    rw [softmax_pair, sigmoid_def, zero_sub, neg_neg, h9]
    norm_num
  have hπ0 : softmax ![log 9, 0] 0 = 9 / 10 := by
    rw [softmax_one_eq_one_sub ![log 9, 0]] at hπ1
    linarith
  have hz0 : sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] 0 = ![log 9 + log 2, -log 2] := by
    funext i
    fin_cases i <;> simp [sampledStep, hπ0, hπ1] <;> ring
  have hz1 : sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] 1 =
      ![log 9 - 9 / 2 * log 2, 9 / 2 * log 2] := by
    funext i
    fin_cases i <;> simp [sampledStep, hπ0, hπ1] <;> ring
  have hs0 : softmax (sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] 0) 0 = 36 / 37 := by
    rw [hz0]
    have h := softmax_one_eq_one_sub ![log 9 + log 2, -log 2]
    rw [softmax_pair, sigmoid_def,
      show -(-log 2 - (log 9 + log 2)) = log 9 + 2 * log 2 by ring, exp_add, h9, h4] at h
    norm_num at h
    linarith
  have hs1 : softmax (sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] 1) 0 = 9 / 521 := by
    rw [hz1]
    have h := softmax_one_eq_one_sub ![log 9 - 9 / 2 * log 2, 9 / 2 * log 2]
    rw [softmax_pair, sigmoid_def,
      show -(9 / 2 * log 2 - (log 9 - 9 / 2 * log 2)) = log 9 - 9 * log 2 by ring, exp_sub, h9,
      h512] at h
    norm_num at h
    linarith
  refine ⟨hπ0, hs0, hs1, ?_⟩
  simp only [Fin.sum_univ_two, dotProduct, softmax_one_eq_one_sub, hπ0, hπ1, hs0, hs1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Cslib.MachineLearning.SampledPolicyGradientProgress
