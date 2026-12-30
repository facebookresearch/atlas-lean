/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ImportanceSamplingEstimators
public import MathlibExt.LinearAlgebra.Matrix.RowSumGrowthRate
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds

/-!
# The second moment of trajectory importance weights

For a finite Markov decision process, a target policy `π` and a behavior policy `β` such that
`π(a | s) = 0` whenever `β(a | s) = 0`, the importance weight
`W_H = ∏_{t<H} π(a_t | s_t) / β(a_t | s_t)` of `H` steps of `β` (a quotient by `0` read as `0`)
has mean `1`, and its second moment from `s` is the row sum `∑ s', C^H(s, s')` of the powers of the
nonnegative matrix `C(s, s') = ∑ a, π(a | s)² / β(a | s) P(s' | s, a)`, whose row sums are the
one-step second moments `c(s) ≥ 1`. It is also the mean of `∏_{t<H} c(S_t)` along the policy
proportional to `π² / β` (`secondMoment_eq`). The largest second moment over the starting states
grows exactly at the rate of the spectral radius `λ ≥ 1` of `C` (`secondMoment_rate`).

## Main results

* `secondMoment_eq`: the mean of the weight and the two expressions of its second moment.
* `secondMoment_rate`: the bounds, the rate, and the cases `λ = 1`.

## Implementation notes

Trajectories are the library's `trajectoryLaw` from a point mass, and the weight is
`OffPolicyEvaluation.cumRatio` of all the steps. An expectation along the path of a product of
one-step factors is a row sum of a matrix power, by splitting off the first step. The rate and the
row-sum bounds are `Matrix.tendsto_maxRowSum_pow_spectralRadius`; the bounds on `λ` are
`Matrix.ofReal_inf'_rowSum_le_spectralRadius` and `Matrix.spectralRadius_le_ofReal_sup'_rowSum`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 8.1.
* Q. Liu, L. Li, Z. Tang and D. Zhou, *Breaking the Curse of Horizon: Infinite-Horizon Off-Policy
  Estimation*, Advances in Neural Information Processing Systems 31, 2018.
* D. Precup, R. S. Sutton and S. Singh, *Eligibility Traces for Off-Policy Policy Evaluation*,
  International Conference on Machine Learning (ICML 2000).
-/

@[expose] public section

universe u

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.ImportanceWeightSecondMoment

open Finset Filter Topology Matrix OffPolicyEvaluation
open scoped ENNReal NNReal

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]

/-- **Importance weight of a finite sequence of states and actions.** For finite sets $S$ of states
and $A$ of actions and stochastic policies $\pi$ (the target) and $\beta$ (the behavior), with
probabilities $\pi(a \mid s) \ge 0$ and $\beta(a \mid s) \ge 0$ that sum to $1$ over $a$, and a
sequence of states $s_0, \dots, s_H$ and actions $a_0, \dots, a_{H-1}$, the importance weight is
$$W_H = \prod_{t < H} \frac{\pi(a_t \mid s_t)}{\beta(a_t \mid s_t)},$$
with a quotient by $0$ read as $0$; the last state plays no role, and $W_0 = 1$.

Source: the product of per-step target-to-behavior action-probability ratios is the standard
trajectory importance weight used in off-policy evaluation: D. Precup, R. S. Sutton and S. Singh,
*Eligibility Traces for Off-Policy Policy Evaluation*, International Conference on Machine Learning
(ICML), 2000. Here it is the existing cumulative ratio written for a finite sequence of states and
actions, with division by zero read as zero. -/
noncomputable def trajWeight {H : ℕ} (π β : StochasticPolicy S A)
    (p : (Fin (H + 1) → S) × (Fin H → A)) : ℝ :=
  cumRatio π β (⟨p.1, p.2, fun _ => 0⟩ : Trajectory S A H) H

/-- **One-step second moment of the importance ratio.** For finite sets $S$ of states and $A$ of
actions and stochastic policies $\pi$ (the target) and $\beta$ (the behavior), with probabilities
$\pi(a \mid s) \ge 0$ and $\beta(a \mid s) \ge 0$ that sum to $1$ over $a$, and a state $s$,
$c(s) = \sum_{a \in A} \pi(a \mid s)^2 / \beta(a \mid s)$, with a quotient by $0$ read as $0$; when
$\pi(a \mid s) = 0$ whenever $\beta(a \mid s) = 0$, it is the mean of
$(\pi(a \mid s)/\beta(a \mid s))^2$ for an action $a$ drawn from $\beta(\cdot \mid s)$.

Source: introduced here. -/
noncomputable def stepMoment (π β : StochasticPolicy S A) (s : S) : ℝ :=
  ∑ a, π.prob s a ^ 2 / β.prob s a

/-- **Second-moment matrix of the importance ratios.** For a Markov decision process with finite
sets $S$ of states and $A$ of actions and real transition weights $P(s' \mid s, a)$, and stochastic
policies $\pi$ (the target) and $\beta$ (the behavior), with probabilities $\pi(a \mid s) \ge 0$ and
$\beta(a \mid s) \ge 0$ that sum to $1$ over $a$, it is the matrix indexed by $S \times S$
$$C(s, s') = \sum_{a \in A} \frac{\pi(a \mid s)^2}{\beta(a \mid s)}\, P(s' \mid s, a),$$
with a quotient by $0$ read as $0$.

Source: introduced here. -/
noncomputable def secondMomentMatrix (M : MDP S A ℝ) (π β : StochasticPolicy S A) :
    Matrix S S ℝ :=
  fun s s' => ∑ a, π.prob s a ^ 2 / β.prob s a * M.prob s a s'

/-- **Second moment of the importance weight along $H$ steps of the behavior policy.** For a Markov
decision process with finite sets $S$ of states and $A$ of actions whose transition probabilities
$P(s' \mid s, a)$ are nonnegative and sum to $1$ over $s'$, stochastic policies $\pi$ (the target)
and $\beta$ (the behavior), an integer $H \ge 0$ and a state $s$, it is
$$E^\beta_s[W_H^2] = \sum_{\tau} \Pr^\beta_s(\tau)\, W_H(\tau)^2,$$
the sum over the sequences $\tau$ of $H + 1$ states $s_0, \dots, s_H$ and $H$ actions
$a_0, \dots, a_{H-1}$, where $\Pr^\beta_s(\tau)$ is the probability that $H$ steps of $\beta$ from
the state $s$ give $\tau$ and $W_H(\tau) = \prod_{t < H} \pi(a_t \mid s_t)/\beta(a_t \mid s_t)$,
with a quotient by $0$ read as $0$.

Source: introduced here. -/
noncomputable def secondMoment (M : MDP S A ℝ) (hM : M.Stochastic) (π β : StochasticPolicy S A)
    (H : ℕ) (s : S) : ℝ :=
  ∑ p, (trajectoryLaw M hM (PMF.pure s) β H p).toReal * trajWeight π β p ^ 2

/-! ### Sums over paths -/

-- The matrix `∑ a, K(s, a, s')` of a one-step kernel.
private def kmat (K : S → A → S → ℝ) : Matrix S S ℝ := fun s s' => ∑ a, K s a s'

omit [Fintype S] [DecidableEq S] in
-- A sum over sequences of length `n + 1` splits off the first term.
private theorem sum_fin_succ {α : Type*} [Fintype α] {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    ∑ x, f x = ∑ x₀, ∑ x : Fin n → α, f (Fin.cons x₀ x) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp f, Fintype.sum_prod_type]
  rfl

-- Summing the product of a one-step kernel along the paths that start at `s` gives the row sums
-- of the powers of its matrix.
private theorem sum_cons_paths (K : S → A → S → ℝ) : ∀ (H : ℕ) (s : S),
    ∑ x : Fin H → S, ∑ a : Fin H → A, ∏ t : Fin H,
      K ((Fin.cons s x : Fin (H + 1) → S) t.castSucc) (a t)
        ((Fin.cons s x : Fin (H + 1) → S) t.succ) = ∑ s', (kmat K ^ H) s s'
  | 0, s => by simp [Matrix.one_apply]
  | H + 1, s => by
    rw [sum_fin_succ]
    simp_rw [sum_fin_succ (α := A), Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero,
      Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]
    rw [pow_succ']
    simp only [Matrix.mul_apply, Fin.cons_zero]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun s₁ _ => ?_
    rw [← Finset.mul_sum, ← sum_cons_paths K H s₁, kmat, sum_mul]
    conv_lhs => enter [2, x]; rw [Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm

-- An expectation under the trajectory law from `s` of a product along the path.
private theorem sum_trajectoryLaw_prod (M : MDP S A ℝ) (hM : M.Stochastic)
    (σ : StochasticPolicy S A) (g : S → A → ℝ) (H : ℕ) (s : S) :
    ∑ p, (trajectoryLaw M hM (PMF.pure s) σ H p).toReal * ∏ t : Fin H, g (p.1 t.castSucc) (p.2 t) =
      ∑ s', (kmat (fun s a s' => σ.prob s a * g s a * M.prob s a s') ^ H) s s' := by
  rw [← sum_cons_paths, Fintype.sum_prod_type, sum_fin_succ, sum_eq_single s]
  · refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    simp only [trajectoryLaw_toReal_apply, Fin.cons_zero, PMF.pure_apply, ite_true,
      ENNReal.toReal_one, one_mul, ← prod_mul_distrib]
    exact prod_congr rfl fun t _ => by ring
  · intro b _ hb
    refine sum_eq_zero fun x _ => sum_eq_zero fun a _ => ?_
    simp [trajectoryLaw_toReal_apply, PMF.pure_apply, hb]
  · simp

variable {M : MDP S A ℝ} {π β : StochasticPolicy S A}

omit [Fintype S] [Fintype A] [DecidableEq S] in
-- The weight is the product of the per-step ratios.
private theorem trajWeight_eq {H : ℕ} (p : (Fin (H + 1) → S) × (Fin H → A)) :
    trajWeight π β p =
      ∏ t : Fin H, π.prob (p.1 t.castSucc) (p.2 t) / β.prob (p.1 t.castSucc) (p.2 t) := by
  rw [trajWeight, cumRatio, filter_true_of_mem fun t _ => t.isLt]
  rfl

omit [Fintype S] [DecidableEq S] in
-- Under coverage, the one-step second moment is at least `1`: `π² / β - 2π + β = (π - β)² / β`.
private theorem one_le_stepMoment (hcov : ∀ s a, β.prob s a = 0 → π.prob s a = 0) (s : S) :
    1 ≤ stepMoment π β s := by
  have h : ∀ a, 0 ≤ π.prob s a ^ 2 / β.prob s a - 2 * π.prob s a + β.prob s a := fun a => by
    rcases (β.prob_nonneg s a).eq_or_lt with h0 | hpos
    · simp [← h0, hcov s a h0.symm]
    · have e : π.prob s a ^ 2 / β.prob s a - 2 * π.prob s a + β.prob s a =
          (π.prob s a - β.prob s a) ^ 2 / β.prob s a := by
        field_simp
        ring
      rw [e]
      positivity
  have hsum := sum_nonneg fun a (_ : a ∈ univ) => h a
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, π.sum_prob, β.sum_prob] at hsum
  simp only [stepMoment]
  linarith

/-- **Tilted policy of the importance ratios.** For finite sets $S$ of states and $A$ of actions and
stochastic policies $\pi$ (the target) and $\beta$ (the behavior), with probabilities
$\pi(a \mid s) \ge 0$ and $\beta(a \mid s) \ge 0$ that sum to $1$ over $a$, such that
$\pi(a \mid s) = 0$ whenever $\beta(a \mid s) = 0$, the tilted policy is
$$\tilde\pi(a \mid s) = \frac{\pi(a \mid s)^2}{\beta(a \mid s)\, c(s)},$$
where $c(s) = \sum_{b \in A} \pi(b \mid s)^2 / \beta(b \mid s) \ge 1$, with a quotient by $0$ read
as $0$; its probabilities are nonnegative and sum to $1$ over $a$.

Source: introduced here. -/
noncomputable def tilted (π β : StochasticPolicy S A)
    (hcov : ∀ s a, β.prob s a = 0 → π.prob s a = 0) : StochasticPolicy S A := fun s =>
  { weights := Finsupp.equivFunOnFinite.symm fun a => π.prob s a ^ 2 / β.prob s a / stepMoment π β s
    nonneg := fun a => by
      have := β.prob_nonneg s a
      have := one_le_stepMoment hcov s
      simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply]
      positivity
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, ← sum_div]
      exact div_self (lt_of_lt_of_le one_pos (one_le_stepMoment hcov s)).ne' }

omit [Fintype S] [DecidableEq S] in
private theorem tilted_prob (hcov : ∀ s a, β.prob s a = 0 → π.prob s a = 0) (s : S) (a : A) :
    (tilted π β hcov).prob s a = π.prob s a ^ 2 / β.prob s a / stepMoment π β s := by
  simp [tilted, StochasticPolicy.prob]

/-- **Second moment of trajectory importance weights.** Let $S$ and $\mathcal A$ be finite sets of
states and actions, $P(s' \mid s, a)$ transition probabilities, and $\pi$ and $\beta$ stationary
stochastic policies such that $\pi(a \mid s) = 0$ whenever $\beta(a \mid s) = 0$, and read a
quotient by $0$ as $0$. Along the states and actions $s_0, a_0, \dots, s_{H-1}, a_{H-1}, s_H$ of
$H$ steps of $\beta$ from $s$, let $W_H = \prod_{t<H} \pi(a_t \mid s_t) / \beta(a_t \mid s_t)$ be
the importance weight, the product of these ratios. Let
$c(s) = \sum_a \pi(a \mid s)^2 / \beta(a \mid s)$, let
$C(s, s') = \sum_a (\pi(a \mid s)^2 / \beta(a \mid s)) P(s' \mid s, a)$, and let $\tilde\pi$ be
the policy $\tilde\pi(a \mid s) = \pi(a \mid s)^2 / (\beta(a \mid s) c(s))$. Then:

1. $\mathbb E^\beta_s[W_H] = 1$;
2. $\mathbb E^\beta_s[W_H^2] = \sum_{s'} C^H(s, s')$;
3. $\mathbb E^\beta_s[W_H^2] = \mathbb E^{\tilde\pi}_s\bigl[\prod_{t<H} c(S_t)\bigr]$, the
   expectation along $H$ steps of $\tilde\pi$ from $s$.

Source: that the importance ratio of a trajectory has mean $1$ under the behavior policy (item 1) is
the basis of off-policy evaluation by importance sampling: D. Precup, R. S. Sutton and S. Singh,
*Eligibility Traces for Off-Policy Policy Evaluation*, International Conference on Machine Learning
(ICML 2000). Derived here: items 2 and 3, with their proofs. That the variance of the importance
weights of long trajectories can explode is the motivation of Q. Liu, L. Li, Z. Tang and D. Zhou,
*Breaking the Curse of Horizon: Infinite-Horizon Off-Policy Estimation*, Advances in Neural
Information Processing Systems 31, 2018. -/
theorem secondMoment_eq (hM : M.Stochastic) (hcov : ∀ s a, β.prob s a = 0 → π.prob s a = 0)
    (H : ℕ) (s : S) :
    ∑ p, (trajectoryLaw M hM (PMF.pure s) β H p).toReal * trajWeight π β p = 1 ∧
      secondMoment M hM π β H s = ∑ s', (secondMomentMatrix M π β ^ H) s s' ∧
      secondMoment M hM π β H s =
        ∑ p, (trajectoryLaw M hM (PMF.pure s) (tilted π β hcov) H p).toReal *
          ∏ t : Fin H, stepMoment π β (p.1 t.castSucc) := by
  have hC : kmat (fun s a s' => β.prob s a * (π.prob s a / β.prob s a) ^ 2 * M.prob s a s') =
      secondMomentMatrix M π β := by
    ext s s'
    refine sum_congr rfl fun a _ => ?_
    rcases eq_or_ne (β.prob s a) 0 with h0 | h0
    · simp [h0]
    · field_simp
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [trajWeight_eq]
    rw [sum_trajectoryLaw_prod M hM β (fun s a => π.prob s a / β.prob s a)]
    have hK : kmat (fun s a s' => β.prob s a * (π.prob s a / β.prob s a) * M.prob s a s') =
        policyKernel M π := by
      ext s s'
      refine sum_congr rfl fun a _ => ?_
      dsimp only
      rcases eq_or_ne (β.prob s a) 0 with h0 | h0
      · simp [h0, hcov s a h0]
      · field_simp
    rw [hK]
    exact sum_row_of_mem_rowStochastic (pow_mem (policyKernel_mem hM π) H) s
  · simp_rw [secondMoment, trajWeight_eq, ← prod_pow]
    rw [sum_trajectoryLaw_prod M hM β (fun s a => (π.prob s a / β.prob s a) ^ 2), hC]
  · rw [sum_trajectoryLaw_prod M hM (tilted π β hcov) (fun s _ => stepMoment π β s)]
    have hK : kmat (fun s a s' => (tilted π β hcov).prob s a * stepMoment π β s * M.prob s a s') =
        secondMomentMatrix M π β := by
      ext s s'
      refine sum_congr rfl fun a _ => ?_
      have := (lt_of_lt_of_le one_pos (one_le_stepMoment hcov s)).ne'
      dsimp only
      rw [tilted_prob]
      field_simp
    rw [hK]
    simp_rw [secondMoment, trajWeight_eq, ← prod_pow]
    rw [sum_trajectoryLaw_prod M hM β (fun s a => (π.prob s a / β.prob s a) ^ 2), hC]

/-! ### The exponential rate -/

omit [DecidableEq S] in
-- The row sums of the second-moment matrix are the one-step second moments.
private theorem rowSum_secondMomentMatrix (hM : M.Stochastic) (s : S) :
    ∑ s', secondMomentMatrix M π β s s' = stepMoment π β s := by
  simp only [secondMomentMatrix, stepMoment]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [← mul_sum, hM.2 s a, mul_one]

omit [DecidableEq S] in
private theorem secondMomentMatrix_nonneg (hM : M.Stochastic) (s s' : S) :
    0 ≤ secondMomentMatrix M π β s s' :=
  sum_nonneg fun a _ => mul_nonneg (div_nonneg (sq_nonneg _) (β.prob_nonneg s a)) (hM.1 s a s')

/-- **The largest second moment of importance weights grows at the rate of a spectral radius.**
Let $S$ be a finite nonempty set of states, $\mathcal A$ a finite set of actions,
$P(s' \mid s, a)$ transition probabilities, and $\pi$ and $\beta$ stationary stochastic policies
such that $\pi(a \mid s) = 0$ whenever $\beta(a \mid s) = 0$; read a quotient by $0$ as $0$.
Along $H$ steps of $\beta$ from $s$, let $W_H$ be the product of the ratios
$\pi(a_t \mid s_t) / \beta(a_t \mid s_t)$, and let
$m_H(s) = \mathbb E^\beta_s[W_H^2]$. Let $c(s) = \sum_a \pi(a \mid s)^2 / \beta(a \mid s)$, let
$C(s, s') = \sum_a (\pi(a \mid s)^2 / \beta(a \mid s)) P(s' \mid s, a)$, and let $\lambda$ be the
spectral radius of $C$, the largest modulus of a complex eigenvalue. Then:

1. $(\min_{s'} c(s'))^H \le m_H(s) \le (\max_{s'} c(s'))^H$ for every $H$ and $s$;
2. $(\max_s m_H(s))^{1/H} \to \lambda$ as $H \to \infty$;
3. $1 \le \min_s c(s) \le \lambda \le \max_s c(s)$;
4. $\lambda^H \le \max_s m_H(s)$ for every $H$;
5. if $m_H(s)$ is bounded uniformly in $H$ and $s$, then $\lambda = 1$;
6. if $\pi = \beta$, then $m_H(s) = 1$ for every $H$ and $s$, so that $W_H$ has variance $0$,
   and $\lambda = 1$.

Source: the bounds of item 3 on $\lambda$ by the least and the largest row sums of $C$ are the
classical bounds for nonnegative matrices: R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
Cambridge University Press, 2013, Section 8.1; the rate of item 2 rests on Gelfand's formula for the
spectral radius: I. M. Gelfand, *Normierte Ringe*, Rec. Math. [Mat. Sbornik] N.S. 9(51) (1941), pp.
3–24. Derived here: the bound $c(s) \ge 1$ and these statements for the second moments of the
importance weights, with their proof. That the variance of the importance weights of long
trajectories can explode is the motivation of Q. Liu, L. Li, Z. Tang and D. Zhou, *Breaking the
Curse of Horizon: Infinite-Horizon Off-Policy Estimation*, Advances in Neural Information Processing
Systems 31, 2018. -/
theorem secondMoment_rate [Nonempty S] (hM : M.Stochastic)
    (hcov : ∀ s a, β.prob s a = 0 → π.prob s a = 0) :
    (∀ H s, (univ.inf' univ_nonempty (stepMoment π β)) ^ H ≤ secondMoment M hM π β H s ∧
      secondMoment M hM π β H s ≤ (univ.sup' univ_nonempty (stepMoment π β)) ^ H) ∧
    Tendsto (fun H : ℕ => ENNReal.ofReal
        ((univ.sup' univ_nonempty fun s => secondMoment M hM π β H s) ^ (1 / H : ℝ))) atTop
      (𝓝 (spectralRadius ℂ ((secondMomentMatrix M π β).map (algebraMap ℝ ℂ)))) ∧
    1 ≤ univ.inf' univ_nonempty (stepMoment π β) ∧
    ENNReal.ofReal (univ.inf' univ_nonempty (stepMoment π β)) ≤
      spectralRadius ℂ ((secondMomentMatrix M π β).map (algebraMap ℝ ℂ)) ∧
    spectralRadius ℂ ((secondMomentMatrix M π β).map (algebraMap ℝ ℂ)) ≤
      ENNReal.ofReal (univ.sup' univ_nonempty (stepMoment π β)) ∧
    (∀ H, spectralRadius ℂ ((secondMomentMatrix M π β).map (algebraMap ℝ ℂ)) ^ H ≤
      ENNReal.ofReal (univ.sup' univ_nonempty fun s => secondMoment M hM π β H s)) ∧
    ((∃ B, ∀ H s, secondMoment M hM π β H s ≤ B) →
      spectralRadius ℂ ((secondMomentMatrix M π β).map (algebraMap ℝ ℂ)) = 1) ∧
    ((∀ s a, π.prob s a = β.prob s a) →
      (∀ H s, secondMoment M hM π β H s = 1) ∧
        spectralRadius ℂ ((secondMomentMatrix M π β).map (algebraMap ℝ ℂ)) = 1) := by
  set C := secondMomentMatrix M π β
  set ρ := spectralRadius ℂ (C.map (algebraMap ℝ ℂ))
  have hC := secondMomentMatrix_nonneg (π := π) (β := β) hM
  obtain ⟨hlim, hpowC, hbounds⟩ := tendsto_maxRowSum_pow_spectralRadius hC
  have hrow : (fun s => ∑ s', C s s') = stepMoment π β :=
    funext fun s => rowSum_secondMomentMatrix hM s
  have hmom : ∀ H s, secondMoment M hM π β H s = ∑ s', (C ^ H) s s' :=
    fun H s => (secondMoment_eq hM hcov H s).2.1
  have hsup : ∀ H, (univ.sup' univ_nonempty fun s => secondMoment M hM π β H s) =
      univ.sup' univ_nonempty fun s => ∑ s', (C ^ H) s s' :=
    fun H => sup'_congr _ rfl fun s _ => hmom H s
  have hm1 : 1 ≤ univ.inf' univ_nonempty (stepMoment π β) :=
    le_inf' _ _ fun s _ => one_le_stepMoment hcov s
  rw [hrow] at hbounds
  have hlow : ENNReal.ofReal (univ.inf' univ_nonempty (stepMoment π β)) ≤ ρ := by
    have := Matrix.ofReal_inf'_rowSum_le_spectralRadius hC
    rwa [hrow] at this
  have hupp : ρ ≤ ENNReal.ofReal (univ.sup' univ_nonempty (stepMoment π β)) := by
    have := Matrix.spectralRadius_le_ofReal_sup'_rowSum hC
    rwa [hrow] at this
  have hpow : ∀ H, ρ ^ H ≤
      ENNReal.ofReal (univ.sup' univ_nonempty fun s => secondMoment M hM π β H s) :=
    fun H => by rw [hsup]; exact hpowC H
  have hρ1 : 1 ≤ ρ := le_trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hm1)
    hlow
  refine ⟨fun H s => by rw [hmom]; exact hbounds H s, ?_, hm1, hlow, hupp, hpow, ?_, ?_⟩
  · simp_rw [hsup]
    exact hlim
  · -- a uniform bound forces `ρ ≤ 1`, since `ρ ^ H` is at most the bound
    rintro ⟨B, hB⟩
    refine le_antisymm (not_lt.1 fun hlt => ?_) hρ1
    have hρtop : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupp
    have hμ : 1 < ρ.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hρtop).2 hlt
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hB0 : 0 ≤ B := (pow_nonneg (zero_le_one.trans hm1) 0).trans
      (((hmom 0 s₀) ▸ (hbounds 0 s₀).1).trans (hB 0 s₀))
    obtain ⟨H, hH⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hμ).eventually_gt_atTop B).exists
    have h1 : ENNReal.ofReal (ρ.toReal ^ H) ≤ ENNReal.ofReal B := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hρtop]
      exact (hpow H).trans (ENNReal.ofReal_le_ofReal (sup'_le _ _ fun s _ => hB H s))
    linarith [(ENNReal.ofReal_le_ofReal_iff hB0).1 h1]
  · intro hπβ
    have hc : stepMoment π β = fun _ => 1 := funext fun s => by
      rw [stepMoment, ← β.sum_prob s]
      refine sum_congr rfl fun a _ => ?_
      rw [hπβ]
      rcases eq_or_ne (β.prob s a) 0 with h0 | h0
      · simp [h0]
      · field_simp
    refine ⟨fun H s => ?_, ?_⟩
    · have h := hbounds H s
      simp only [hc, inf'_const, sup'_const, one_pow] at h
      rw [hmom]
      exact le_antisymm h.2 h.1
    · refine le_antisymm ?_ hρ1
      simpa [hc] using hupp

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.ImportanceWeightSecondMoment
