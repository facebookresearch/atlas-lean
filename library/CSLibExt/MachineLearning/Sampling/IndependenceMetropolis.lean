/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sampling.MCMCConvergence
public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import Mathlib.Tactic

/-!
# The independence Metropolis chain for the KL-regularized optimal policy

To sample from the KL-regularized optimal policy
$\pi(y) \propto \pi_{\mathrm{ref}}(y)\, e^{r(y)/\beta}$ at test time, one can propose answers from
the reference and accept them with rejection sampling, or run the independence Metropolis chain,
which proposes from the reference and accepts a move with probability
$\min(1, e^{(r(y) - r(z))/\beta})$. How many steps does the chain need?

As many as rejection sampling. Let $\alpha = \sum_y \pi_{\mathrm{ref}}(y)\, e^{(r(y) - M)/\beta}$ be
the acceptance probability of one trial of rejection sampling with an envelope $M \ge \max r$. One
step of the chain costs one proposal and one checker call, as one trial of rejection sampling. After
$n$ proposals, rejection sampling has failed with probability $(1 - \alpha)^n$, and the chain is
within the same $(1 - \alpha)^n$ of the target in total variation, from every start when the
reference gives every answer a positive probability. When $M$ is the largest reward, the distance
from a best answer is exactly $(1 - \alpha)^n (1 - \pi(y^*))$. The difference is that the chain
always has an answer, and that it needs no bound $M$, which enters only the analysis.

* `mul_le_indepMH`: for a reference of full support, $\beta > 0$ and an upper bound $M$ of the
  rewards, $\alpha\, \pi(y) \le P(z, y)$ for all $z$ and $y$.
* `tvDist_indepMH_pow_le`: under the same hypotheses, the total variation distance of
  $P^n(z, \cdot)$ from $\pi$ is at most $(1 - \alpha)^n$, for every start $z$ and every $n$.
* `indepMH_pow_apply_of_best`: under the same hypotheses and $r(z) = M$,
  $P^n(z, \cdot) = (1 - \alpha)^n \delta_z + (1 - (1 - \alpha)^n)\, \pi$.
* `tvDist_indepMH_pow_of_best`: under the same hypotheses and $r(z) = M$, the distance is exactly
  $(1 - \alpha)^n (1 - \pi(z))$.
* `success_indepMH_pow_of_binary`: for a reference of full support, $\beta > 0$ and rewards in
  $\{0, 1\}$, with $M = 1$, the probability of a right answer after $n$ steps from $z$ is
  $\pi(R) + (1 - \alpha)^n (\mathbf{1}\{z \in R\} - \pi(R))$.

## References

K. L. Mengersen and R. L. Tweedie, *Rates of convergence of the Hastings and Metropolis algorithms*,
Annals of Statistics 24 (1996).

J. S. Liu, *Metropolized independent sampling with comparisons to rejection sampling and importance
sampling*, Statistics and Computing 6 (1996).

R. L. Smith and L. Tierney, *Exact transition probabilities for the independence Metropolis
sampler*, technical report, University of North Carolina (1996).

G. Wang, *Exact convergence analysis of the independent Metropolis–Hastings algorithms*, Bernoulli
(2022).
-/

@[expose] public section

namespace Cslib.MachineLearning.Sampling

open Cslib.MachineLearning.KLRegularizedReward MathlibExt.Probability.MarkovMixing
  MathlibExt.Probability.FiniteMarkovChainConvergence Finset
open scoped ENNReal

variable {X Y : Type*} [Fintype Y]

-- The values of the optimal policy, as reals.
private lemma pol_eq (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) (y : Y) :
    (optimalPolicy r πref β x y).toReal =
      (πref x y).toReal * Real.exp (r (x, y) / β) / partitionFunction r πref β x :=
  optimalPolicy_toReal r πref β x y

-- Off the diagonal, the chain moves from `z` to `y` with probability
-- `q(y) min(1, e^{(r(y) - r(z))/β})`.
private lemma indepMH_apply_of_ne (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (hq : ∀ y, πref x y ≠ 0) {z y : Y} (hzy : z ≠ y) :
    mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y =
      (πref x y).toReal * min 1 (Real.exp ((r (x, y) - r (x, z)) / β)) := by
  have hZ := partitionFunction_pos r πref β x
  have hqpos : ∀ y, 0 < (πref x y).toReal := fun y =>
    ENNReal.toReal_pos (hq y) (PMF.apply_ne_top _ _)
  have hπpos : ∀ y, optimalPolicy r πref β x y ≠ 0 := fun y => by
    rw [Ne, optimalPolicy_eq_zero_iff]
    exact hq y
  have hden : optimalPolicy r πref β x z * πref x y ≠ 0 := mul_ne_zero (hπpos z) (hq y)
  have hden' : optimalPolicy r πref β x z * πref x y ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hnum : optimalPolicy r πref β x y * πref x z ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp only [mhMatrix, Matrix.of_apply]
  rw [mhStep_apply_of_ne hzy, mhAccept, ENNReal.toReal_mul,
    ENNReal.toReal_min ENNReal.one_ne_top (ENNReal.div_ne_top hnum hden), ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul, pol_eq, pol_eq]
  congr 2
  have hez := Real.exp_pos (r (x, z) / β)
  have hey := Real.exp_pos (r (x, y) / β)
  have hqz := (hqpos z).ne'
  have hqy := (hqpos y).ne'
  rw [sub_div, Real.exp_sub]
  field_simp

-- The rejection acceptance times the optimal policy is `q(y) e^{(r(y) - M)/β}`.
private lemma accept_mul_pol (r : X × Y → ℝ) (πref : X → PMF Y) (β M : ℝ) (x : X) (y : Y) :
    (∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) *
        (optimalPolicy r πref β x y).toReal =
      (πref x y).toReal * Real.exp ((r (x, y) - M) / β) := by
  have hZ := partitionFunction_pos r πref β x
  have hZe : partitionFunction r πref β x =
      Real.exp (M / β) * ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β) := by
    rw [partitionFunction, mul_sum]
    refine sum_congr rfl fun y' _ => ?_
    rw [show r (x, y') / β = M / β + (r (x, y') - M) / β by ring, Real.exp_add]
    ring
  have hα : 0 < ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β) := by
    have := hZe ▸ hZ
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  rw [pol_eq, hZe, show r (x, y) / β = M / β + (r (x, y) - M) / β by ring, Real.exp_add]
  have := Real.exp_pos (M / β)
  field_simp

-- The rows of the chain sum to one.
private lemma sum_indepMH (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) (z : Y) :
    ∑ y, mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y = 1 := by
  classical
  exact Matrix.sum_row_of_mem_rowStochastic (mhMatrix_mem_rowStochastic _ _) z

-- The reference probabilities sum to one.
private lemma sum_ref (πref : X → PMF Y) (x : X) : ∑ y, (πref x y).toReal = 1 :=
  sum_toReal_pmf _

-- The diagonal entry is one minus the others.
private lemma indepMH_diag [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X)
    (z : Y) :
    mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z z =
      1 - ∑ y ∈ univ.erase z, mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y := by
  rw [← sum_indepMH r πref β x z, ← add_sum_erase _ _ (mem_univ z)]
  ring

-- The statement of `mul_le_indepMH` with the sum written out.
private theorem mul_le_indepMH_aux (r : X × Y → ℝ) (πref : X → PMF Y) {β M : ℝ} (hβ : 0 < β) (x : X)
    (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) (z y : Y) :
    (∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) *
        (optimalPolicy r πref β x y).toReal ≤
      mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y := by
  classical
  rw [accept_mul_pol]
  have hq0 : ∀ y, 0 ≤ (πref x y).toReal := fun _ => ENNReal.toReal_nonneg
  have hle1 : ∀ y, Real.exp ((r (x, y) - M) / β) ≤ 1 := fun y =>
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [hM y]) hβ.le)
  by_cases hzy : z = y
  · subst hzy
    rw [indepMH_diag]
    have hsum : ∑ y ∈ univ.erase z, mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y ≤
        ∑ y ∈ univ.erase z, (πref x y).toReal := by
      refine sum_le_sum fun y hy => ?_
      rw [indepMH_apply_of_ne r πref β x hq (Ne.symm (ne_of_mem_erase hy))]
      exact mul_le_of_le_one_right (hq0 y) (min_le_left _ _)
    have h1 := sum_ref πref x
    rw [← add_sum_erase _ _ (mem_univ z)] at h1
    nlinarith [hle1 z, hq0 z]
  · rw [indepMH_apply_of_ne r πref β x hq hzy]
    refine mul_le_mul_of_nonneg_left (le_min (hle1 y) ?_) (hq0 y)
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith [hM z]) hβ.le)

/-- **Every row of the chain dominates $\alpha$ times the target.** Let $X$ be a set of prompts, $Y$
a finite set of answers, $\pi_{\mathrm{ref}}$ a reference policy, $r$ a real reward, $\beta > 0$ and
$x$ a prompt at which $\pi_{\mathrm{ref}}(\cdot \mid x)$ gives every answer a positive probability.
The target is the KL-regularized optimal policy
$\pi(y) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}$. The independence Metropolis chain
proposes an answer $y$ from $\pi_{\mathrm{ref}}(\cdot \mid x)$, whatever the current answer $z$, and
accepts it with probability $\min\bigl(1, e^{(r(x, y) - r(x, z))/\beta}\bigr)$; $P(z, y)$ is its
probability of moving from $z$ to $y$. The reference is assumed to charge every answer because the
Metropolis–Hastings step used here never leaves an answer of target probability $0$; with full
support the statements hold from every start. For a real $M$ with $r(x, y) \le M$ for every answer
$y$, let $\alpha = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{(r(x, y) - M)/\beta}$, the probability
that one trial of rejection sampling with envelope $M$ accepts. Then $\alpha\, \pi(y) \le P(z, y)$
for all answers $z$ and $y$. Only the upper bound $M$ on the rewards is needed.

Source: in substance, K. L. Mengersen and R. L. Tweedie, *Rates of convergence of the Hastings and
Metropolis algorithms*, Annals of Statistics 24 (1996), for the uniform rate $1 - 1/\sup(\pi/q)$ of
the independence sampler with proposal $q$, and J. S. Liu, *Metropolized independent sampling with
comparisons to rejection sampling and importance sampling*, Statistics and Computing 6 (1996), for
its comparison with rejection sampling; written here for the KL-regularized optimal policy, where
$1/\sup(\pi/q)$ is at least the acceptance probability $\alpha$ of rejection sampling, and the proof
is derived here. -/
theorem mul_le_indepMH (r : X × Y → ℝ) (πref : X → PMF Y) {β M : ℝ} (hβ : 0 < β) (x : X)
    (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) (z y : Y) :
    let α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)
    α * (optimalPolicy r πref β x y).toReal ≤
      mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y := by
  intro α
  exact mul_le_indepMH_aux r πref hβ x hq hM z y

-- The statement of `tvDist_indepMH_pow_le` with the sum written out.
private theorem tvDist_indepMH_pow_le_aux [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y)
    {β M : ℝ} (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) (n : ℕ)
    (z : Y) :
    tvDist (fun y => (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y)
        (fun y => (optimalPolicy r πref β x y).toReal) ≤
      (1 - ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) ^ n := by
  classical
  have h := tvDist_pow_le_of_minorization (mhMatrix_mem_rowStochastic _ _)
    (fun y => ENNReal.toReal_nonneg) (sum_toReal_pmf _) (vecMul_mhMatrix _ _) (r := 1)
    (δ := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β))
    (fun z y => by rw [pow_one]; exact mul_le_indepMH r πref hβ x hq hM z y) n z
  rwa [Nat.div_one] at h

/-- **After $n$ steps the chain is within $(1 - \alpha)^n$ of the target, from every start.** Let
$X$ be a set of prompts, $Y$ a finite set of answers, $\pi_{\mathrm{ref}}$ a reference policy, $r$ a
real reward, $\beta > 0$ and $x$ a prompt at which $\pi_{\mathrm{ref}}(\cdot \mid x)$ gives every
answer a positive probability. The target is the KL-regularized optimal policy
$\pi(y) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}$. The independence Metropolis chain
proposes an answer $y$ from $\pi_{\mathrm{ref}}(\cdot \mid x)$, whatever the current answer $z$, and
accepts it with probability $\min\bigl(1, e^{(r(x, y) - r(x, z))/\beta}\bigr)$; $P(z, y)$ is its
probability of moving from $z$ to $y$. The reference is assumed to charge every answer because the
Metropolis–Hastings step used here never leaves an answer of target probability $0$; with full
support the statements hold from every start. For a real $M$ with $r(x, y) \le M$ for every answer
$y$, let $\alpha = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{(r(x, y) - M)/\beta}$, the probability
that one trial of rejection sampling with envelope $M$ accepts. Then for every start $z$ and every
$n$, the total variation distance between the law $P^n(z, \cdot)$ of the chain after $n$ steps and
$\pi$ is at most $(1 - \alpha)^n$. Only the upper bound $M$ on the rewards is needed.

Source: in substance, K. L. Mengersen and R. L. Tweedie, *Rates of convergence of the Hastings and
Metropolis algorithms*, Annals of Statistics 24 (1996), for the uniform rate $1 - 1/\sup(\pi/q)$ of
the independence sampler with proposal $q$, and J. S. Liu, *Metropolized independent sampling with
comparisons to rejection sampling and importance sampling*, Statistics and Computing 6 (1996), for
its comparison with rejection sampling; written here for the KL-regularized optimal policy, where
$1/\sup(\pi/q)$ is at least the acceptance probability $\alpha$ of rejection sampling, and the proof
is derived here. -/
theorem tvDist_indepMH_pow_le [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y) {β M : ℝ}
    (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) (n : ℕ) (z : Y) :
    let α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)
    tvDist (fun y => (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y)
        (fun y => (optimalPolicy r πref β x y).toReal) ≤ (1 - α) ^ n := by
  intro α
  exact tvDist_indepMH_pow_le_aux r πref hβ x hq hM n z

-- From a best answer, one step is `(1 - α) δ_z + α π`.
private lemma indepMH_apply_of_best [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y) {β M : ℝ}
    (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) {z : Y}
    (hz : r (x, z) = M) (y : Y) :
    mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y =
      (1 - ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) *
          (if y = z then 1 else 0) +
        (∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) *
          (optimalPolicy r πref β x y).toReal := by
  set α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β) with hα
  -- off the diagonal the move is accepted with probability `e^{(r(y) - M)/β}`
  have hoff : ∀ y, y ≠ z → mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) z y =
      α * (optimalPolicy r πref β x y).toReal := fun y hy => by
    rw [indepMH_apply_of_ne r πref β x hq (Ne.symm hy), hz, hα, accept_mul_pol,
      min_eq_right (Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hM y]) hβ.le))]
  by_cases hyz : y = z
  · subst hyz
    rw [indepMH_diag, sum_congr rfl fun y' hy' => hoff y' (ne_of_mem_erase hy'), ← mul_sum]
    have h1 := sum_toReal_pmf (optimalPolicy r πref β x)
    rw [← add_sum_erase _ _ (mem_univ y)] at h1
    simp only [↓reduceIte]
    linear_combination (-α) * h1
  · rw [hoff y hyz]
    simp only [hyz, ↓reduceIte]
    ring

-- The statement of `indepMH_pow_apply_of_best` with the sum written out.
private theorem indepMH_pow_apply_of_best_aux [DecidableEq Y] (r : X × Y → ℝ)
    (πref : X → PMF Y) {β M : ℝ} (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0)
    (hM : ∀ y, r (x, y) ≤ M) {z : Y} (hz : r (x, z) = M) (n : ℕ) (y : Y) :
    (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y =
      (1 - ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) ^ n *
          (if y = z then 1 else 0) +
        (1 - (1 - ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) ^ n) *
          (optimalPolicy r πref β x y).toReal := by
  set α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β) with hα
  set P := mhMatrix (optimalPolicy r πref β x) (fun _ => πref x)
  set π : Y → ℝ := fun y => (optimalPolicy r πref β x y).toReal
  have hstat : ∀ y, ∑ w, π w * P w y = π y := fun y => by
    have h := congrFun (vecMul_mhMatrix (optimalPolicy r πref β x) (fun _ => πref x)) y
    simpa [Matrix.vecMul, dotProduct] using h
  induction n generalizing y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, sub_self, zero_mul, add_zero, one_mul]
    by_cases h : z = y
    · simp [h]
    · simp [h, Ne.symm h]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    have hb : P z y = (1 - α) * (if y = z then 1 else 0) + α * π y :=
      indepMH_apply_of_best r πref hβ x hq hM hz y
    rw [hstat y, hb]
    ring

/-- **From a best answer the law after $n$ steps is a mixture of the start and the target.** Let $X$
be a set of prompts, $Y$ a finite set of answers, $\pi_{\mathrm{ref}}$ a reference policy, $r$ a
real reward, $\beta > 0$ and $x$ a prompt at which $\pi_{\mathrm{ref}}(\cdot \mid x)$ gives every
answer a positive probability. The target is the KL-regularized optimal policy
$\pi(y) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}$. The independence Metropolis chain
proposes an answer $y$ from $\pi_{\mathrm{ref}}(\cdot \mid x)$, whatever the current answer $z$, and
accepts it with probability $\min\bigl(1, e^{(r(x, y) - r(x, z))/\beta}\bigr)$; $P(z, y)$ is its
probability of moving from $z$ to $y$. The reference is assumed to charge every answer because the
Metropolis–Hastings step used here never leaves an answer of target probability $0$; with full
support the statements hold from every start. For a real $M$ with $r(x, y) \le M$ for every answer
$y$, let $\alpha = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{(r(x, y) - M)/\beta}$, the probability
that one trial of rejection sampling with envelope $M$ accepts. If moreover $r(x, z) = M$, so that
$M$ is the largest reward and $z$ a best answer, then for every $n$ and every answer $y$,

$$P^n(z, y) = (1 - \alpha)^n\, \mathbf{1}\{y = z\} + \bigl(1 - (1 - \alpha)^n\bigr)\, \pi(y).$$

Source: in substance, the exact $n$-step transition probabilities of the independence sampler are in
R. L. Smith and L. Tierney, *Exact transition probabilities for the independence Metropolis
sampler*, technical report, University of North Carolina (1996), and its eigenvalues, of which
$1 - \alpha$ is the largest one below $1$ when $M$ is the largest reward, are in J. S. Liu,
*Metropolized independent sampling with comparisons to rejection sampling and importance sampling*,
Statistics and Computing 6 (1996); written here from a best answer for the KL-regularized optimal
policy, and the proof is derived here. -/
theorem indepMH_pow_apply_of_best [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y) {β M : ℝ}
    (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) {z : Y}
    (hz : r (x, z) = M) (n : ℕ) (y : Y) :
    let α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)
    (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y =
      (1 - α) ^ n * (if y = z then 1 else 0) +
        (1 - (1 - α) ^ n) * (optimalPolicy r πref β x y).toReal := by
  intro α
  exact indepMH_pow_apply_of_best_aux r πref hβ x hq hM hz n y

-- The statement of `tvDist_indepMH_pow_of_best` with the sum written out.
private theorem tvDist_indepMH_pow_of_best_aux [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y)
    {β M : ℝ} (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) {z : Y}
    (hz : r (x, z) = M) (n : ℕ) :
    tvDist (fun y => (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y)
        (fun y => (optimalPolicy r πref β x y).toReal) =
      (1 - ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)) ^ n *
        (1 - (optimalPolicy r πref β x z).toReal) := by
  set α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β) with hα
  have hα1 : α ≤ 1 := by
    rw [hα, ← sum_ref πref x]
    exact sum_le_sum fun y _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [hM y]) hβ.le))
  have hθ : 0 ≤ (1 - α) ^ n := pow_nonneg (by linarith) n
  have hπ1 := sum_toReal_pmf (optimalPolicy r πref β x)
  have hπz : (optimalPolicy r πref β x z).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ z)
  rw [tvDist]
  rw [sum_congr rfl fun y _ => by rw [indepMH_pow_apply_of_best r πref hβ x hq hM hz n y]]
  rw [← hα]
  have hterm : ∀ y, |(1 - α) ^ n * (if y = z then 1 else 0) +
      (1 - (1 - α) ^ n) * (optimalPolicy r πref β x y).toReal -
        (optimalPolicy r πref β x y).toReal| =
      (1 - α) ^ n * |(if y = z then 1 else 0) - (optimalPolicy r πref β x y).toReal| := by
    intro y
    rw [← abs_of_nonneg hθ, ← abs_mul, abs_of_nonneg hθ]
    congr 1
    ring
  simp only [hterm, ← mul_sum]
  have habs : ∀ y ∈ univ.erase z,
      |(if y = z then (1 : ℝ) else 0) - (optimalPolicy r πref β x y).toReal| =
        (optimalPolicy r πref β x y).toReal := fun y hy => by
    simp only [ne_of_mem_erase hy, ↓reduceIte]
    rw [zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [← add_sum_erase _ _ (mem_univ z), sum_congr rfl habs]
  simp only [↓reduceIte]
  rw [← add_sum_erase _ _ (mem_univ z)] at hπ1
  rw [abs_of_nonneg (by linarith)]
  linear_combination (1 - α) ^ n / 2 * hπ1

/-- **From a best answer the rate $(1 - \alpha)^n$ is exact.** Let $X$ be a set of prompts, $Y$ a
finite set of answers, $\pi_{\mathrm{ref}}$ a reference policy, $r$ a real reward, $\beta > 0$ and
$x$ a prompt at which $\pi_{\mathrm{ref}}(\cdot \mid x)$ gives every answer a positive probability.
The target is the KL-regularized optimal policy
$\pi(y) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}$. The independence Metropolis chain
proposes an answer $y$ from $\pi_{\mathrm{ref}}(\cdot \mid x)$, whatever the current answer $z$, and
accepts it with probability $\min\bigl(1, e^{(r(x, y) - r(x, z))/\beta}\bigr)$; $P(z, y)$ is its
probability of moving from $z$ to $y$. The reference is assumed to charge every answer because the
Metropolis–Hastings step used here never leaves an answer of target probability $0$; with full
support the statements hold from every start. For a real $M$ with $r(x, y) \le M$ for every answer
$y$, let $\alpha = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{(r(x, y) - M)/\beta}$, the probability
that one trial of rejection sampling with envelope $M$ accepts. If moreover $r(x, z) = M$, so that
$M$ is the largest reward and $z$ a best answer, then for every $n$ the total variation distance
between $P^n(z, \cdot)$ and $\pi$ equals $(1 - \alpha)^n\,(1 - \pi(z))$.

Source: in substance, the exact convergence rate of the independence sampler in total variation is
in G. Wang, *Exact convergence analysis of the independent Metropolis–Hastings algorithms*,
Bernoulli (2022), and its eigenvalues, of which $1 - \alpha$ is the largest one below $1$ when $M$
is the largest reward, are in J. S. Liu, *Metropolized independent sampling with comparisons to
rejection sampling and importance sampling*, Statistics and Computing 6 (1996); written here from a
best answer for the KL-regularized optimal policy, and the proof is derived here. -/
theorem tvDist_indepMH_pow_of_best [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y)
    {β M : ℝ} (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0) (hM : ∀ y, r (x, y) ≤ M) {z : Y}
    (hz : r (x, z) = M) (n : ℕ) :
    let α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - M) / β)
    tvDist (fun y => (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y)
        (fun y => (optimalPolicy r πref β x y).toReal) =
      (1 - α) ^ n * (1 - (optimalPolicy r πref β x z).toReal) := by
  intro α
  exact tvDist_indepMH_pow_of_best_aux r πref hβ x hq hM hz n

-- The statement of `success_indepMH_pow_of_binary` with the sum written out.
private theorem success_indepMH_pow_of_binary_aux [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y)
    {β : ℝ} (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0)
    (hr : ∀ y, r (x, y) = 0 ∨ r (x, y) = 1) (n : ℕ) (z : Y) :
    ∑ y ∈ univ.filter (fun y => r (x, y) = 1),
        (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y =
      ∑ y ∈ univ.filter (fun y => r (x, y) = 1), (optimalPolicy r πref β x y).toReal +
        (1 - ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - 1) / β)) ^ n *
          ((if r (x, z) = 1 then 1 else 0) -
            ∑ y ∈ univ.filter (fun y => r (x, y) = 1), (optimalPolicy r πref β x y).toReal) := by
  set α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - 1) / β) with hα
  set R := univ.filter (fun y => r (x, y) = 1) with hRdef
  set P := mhMatrix (optimalPolicy r πref β x) (fun _ => πref x)
  set πR := ∑ y ∈ R, (optimalPolicy r πref β x y).toReal with hπR
  have hM : ∀ y, r (x, y) ≤ 1 := fun y => by rcases hr y with h | h <;> linarith
  -- one step into the right answers
  have hstep : ∀ w, ∑ y ∈ R, P w y = (1 - α) * (if r (x, w) = 1 then 1 else 0) + α * πR := by
    intro w
    by_cases hw : r (x, w) = 1
    · have hb : ∀ y, P w y = (1 - α) * (if y = w then 1 else 0) +
          α * (optimalPolicy r πref β x y).toReal :=
        indepMH_apply_of_best r πref hβ x hq hM hw
      simp only [hb, sum_add_distrib, ← mul_sum, hπR]
      rw [sum_ite_eq']
      simp [R, hw]
    · have hw0 : r (x, w) = 0 := (hr w).resolve_right hw
      have hterm : ∀ y ∈ R, P w y = α * (optimalPolicy r πref β x y).toReal := by
        intro y hy
        have hy1 : r (x, y) = 1 := (mem_filter.1 hy).2
        have hne : w ≠ y := fun h => hw (h ▸ hy1)
        have h1 : P w y = (πref x y).toReal * min 1 (Real.exp ((r (x, y) - r (x, w)) / β)) :=
          indepMH_apply_of_ne r πref β x hq hne
        rw [h1, hα, accept_mul_pol, hy1, hw0, sub_self, zero_div, Real.exp_zero, mul_one,
          min_eq_left (Real.one_le_exp (by rw [sub_zero]; positivity))]
        exact mul_one _
      rw [sum_congr rfl hterm, ← mul_sum]
      simp only [hw, ↓reduceIte, mul_zero, zero_add, hπR]
  have hrow : ∀ m w, ∑ y, (P ^ m) w y = 1 := fun m w =>
    Matrix.sum_row_of_mem_rowStochastic (pow_mem (mhMatrix_mem_rowStochastic _ _) m) w
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, sum_ite_eq, R, mem_filter, mem_univ,
      true_and]
    split_ifs <;> ring
  | succ n ih =>
    have e1 : ∑ w, (P ^ n) z w * ((1 - α) * (if r (x, w) = 1 then 1 else 0)) =
        (1 - α) * ∑ y ∈ R, (P ^ n) z y := by
      rw [hRdef, sum_filter, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    have e2 : ∑ w, (P ^ n) z w * (α * πR) = α * πR := by rw [← sum_mul, hrow n z, one_mul]
    have hS : ∑ y ∈ R, (P ^ (n + 1)) z y =
        (1 - α) * ∑ y ∈ R, (P ^ n) z y + α * πR := by
      calc ∑ y ∈ R, (P ^ (n + 1)) z y = ∑ y ∈ R, ∑ w, (P ^ n) z w * P w y := by
            simp only [pow_succ, Matrix.mul_apply]
        _ = ∑ w, (P ^ n) z w * ∑ y ∈ R, P w y := by
            rw [sum_comm]
            simp only [mul_sum]
        _ = ∑ w, (P ^ n) z w * ((1 - α) * (if r (x, w) = 1 then 1 else 0) + α * πR) := by
            simp only [hstep]
        _ = (1 - α) * ∑ y ∈ R, (P ^ n) z y + α * πR := by
            simp only [mul_add, sum_add_distrib, e1, e2]
    rw [hS, ih z]
    ring

/-- **With a binary verifier the probability of a right answer after $n$ steps is explicit.** Let
$X$ be a set of prompts, $Y$ a finite set of answers, $\pi_{\mathrm{ref}}$ a reference policy, $r$ a
real reward, $\beta > 0$ and $x$ a prompt at which $\pi_{\mathrm{ref}}(\cdot \mid x)$ gives every
answer a positive probability. The target is the KL-regularized optimal policy
$\pi(y) \propto \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x, y)/\beta}$. The independence Metropolis chain
proposes an answer $y$ from $\pi_{\mathrm{ref}}(\cdot \mid x)$, whatever the current answer $z$, and
accepts it with probability $\min\bigl(1, e^{(r(x, y) - r(x, z))/\beta}\bigr)$; $P(z, y)$ is its
probability of moving from $z$ to $y$. The reference is assumed to charge every answer because the
Metropolis–Hastings step used here never leaves an answer of target probability $0$; with full
support the statements hold from every start. For a real $M$ with $r(x, y) \le M$ for every answer
$y$, let $\alpha = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{(r(x, y) - M)/\beta}$, the probability
that one trial of rejection sampling with envelope $M$ accepts. Let the rewards at $x$ take only the
values $0$ and $1$, let $R$ be the set of right answers, those of reward $1$, take $M = 1$, so that
$\alpha = p + (1 - p)\, e^{-1/\beta}$ with $p$ the reference probability of $R$, and let $\pi(R)$ be
the target's probability of a right answer. Then for every start $z$ and every $n$,

$$\sum_{y \in R} P^n(z, y) = \pi(R) + (1 - \alpha)^n \bigl(\mathbf{1}\{z \in R\} - \pi(R)\bigr).$$

From a wrong start this is $\pi(R)\,\bigl(1 - (1 - \alpha)^n\bigr)$.

Source: derived here. -/
theorem success_indepMH_pow_of_binary [DecidableEq Y] (r : X × Y → ℝ) (πref : X → PMF Y)
    {β : ℝ} (hβ : 0 < β) (x : X) (hq : ∀ y, πref x y ≠ 0)
    (hr : ∀ y, r (x, y) = 0 ∨ r (x, y) = 1) (n : ℕ) (z : Y) :
    let α := ∑ y', (πref x y').toReal * Real.exp ((r (x, y') - 1) / β)
    let πR := ∑ y ∈ univ.filter (fun y => r (x, y) = 1), (optimalPolicy r πref β x y).toReal
    ∑ y ∈ univ.filter (fun y => r (x, y) = 1),
        (mhMatrix (optimalPolicy r πref β x) (fun _ => πref x) ^ n) z y =
      πR + (1 - α) ^ n * ((if r (x, z) = 1 then 1 else 0) - πR) := by
  intro α
  exact success_indepMH_pow_of_binary_aux r πref hβ x hq hr n z

end Cslib.MachineLearning.Sampling
