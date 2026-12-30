/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Probability.MarkovChain.AbelResolvent

/-! # Expected updates of soft Q(λ) in control with soft-max targets

A finite Markov decision process `M` (`MDP S A ℝ`, stochastic) with discount `0 ≤ γ < 1` is
controlled with soft-max targets at a temperature `τ > 0`. The soft value of a Q-function
`Q : S × A → ℝ` in a state `y` is `F(Q)(y) = τ log ∑_b exp (Q(y, b) / τ)` (`softValue`), its
soft-max policy plays `b` with probability proportional to `exp (Q(y, b) / τ)` (`softPolicy`), and
the soft Bellman operator is `T Q = r + γ P F(Q)` (`softBellman`), a `γ`-contraction with a unique
fixed point `Q*` (`exists_unique_softBellman_fixedPoint`).

The expected update of soft Q(λ) with off-policy corrections, with behavior policy `μ`, trace
parameter `0 ≤ λ ≤ 1` and step `α`, is `Q' = Q + α (1 - λγ P^μ)⁻¹ (T Q - Q)`
(`softQLambdaUpdate`), where `P^μ` is the transition matrix of `μ` on state-action pairs
(`stateActionKernel`). The correction `(1 - λγ P^μ)⁻¹ (T Q - Q)` solves `X = (T Q - Q) + λγ P^μ X`
(`correction_eq`): it is the expected sum, along a trajectory of `μ`, of the soft temporal
differences weighted by `(λγ)^t`. Let `ε` bound the `L¹` distance between `μ` and the soft-max
policy of the current `Q` at every state, and `η = γ (1 - λ + λε) / (1 - λγ)`.

* `norm_residual_softQLambdaUpdate_le`: for a step `0 ≤ α ≤ 1`, one update multiplies the sup norm
  of the Bellman residual `T Q - Q` by at most `1 - α (1 - η) + γ α² ‖T Q - Q‖ / (2τ (1 - λγ)²)`.
* `softQLambdaUpdate_converges`: `η < 1` exactly when `λ γ ε < 1 - γ`; `‖Q_K - Q*‖ ≤ ‖T Q_K - Q_K‖ /
  (1 - γ)`; and, when `λ γ ε < 1 - γ`, for steps `α_k` in `[0, 1]` with `γ α_k ‖T Q_0 - Q_0‖ ≤ (1 -
  η) τ (1 - λγ)²`, the residual after `K` updates is at most `∏_{k < K} (1 - α_k (1 - η) / 2)` times
  the first one, and `Q_K → Q*` when `∑ α_k = ∞`.

These are statements about expected updates, not sampled ones. The temperature is fixed, so the
limit is the fixed point of the soft Bellman operator. The soft fixed point need not be the
unregularized optimum; the sufficient step condition bounds `γ α_k ‖T Q_0 - Q_0‖` by
`(1 - η) τ (1 - λγ)²`. Nothing here is proved for greedy targets (`τ = 0`).

The proof expands the soft value to second order: `F(Q + h) = F(Q) + ⟨π_Q, h⟩ + e` with
`0 ≤ e ≤ ‖h‖² / (2τ)` (Jensen's inequality below, Hoeffding's lemma
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` for the soft-max law above). The linear part of
the new residual is `(1 - α) R + α γ ((1 - λ) P^π + λ (P^π - P^μ)) X` with `X` the correction, of
norm at most `(1 - α + α η) ‖R‖`.

## References

* A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*,
  Algorithmic Learning Theory, 2016
* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML
  2019 (arXiv:1901.11275v2), Proposition 2 (iii) and Definition 3 (not read; unverified).
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
  (4) (not read; unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
  Appendix A.1 (not read; unverified).
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.SoftQLambda

open Simplex

-- Quadratic bounds for log-sum-exp: if `|h i| ≤ c` for every `i`, then
-- `lse (z + h) - lse z` lies between `∑ i, softmax z i * h i` and that sum plus `c ^ 2 / 2`.
-- The lower bound is Jensen's inequality and the upper bound is Hoeffding's lemma for the
-- softmax law.
private theorem logSumExp_add_bounds {ι : Type*} [Fintype ι] [Nonempty ι] (z h : ι → ℝ) {c : ℝ}
    (hc : ∀ i, |h i| ≤ c) :
    ∑ i, Real.softmax z i * h i ≤ Real.logSumExp (z + h) - Real.logSumExp z ∧
      Real.logSumExp (z + h) - Real.logSumExp z ≤ ∑ i, Real.softmax z i * h i + c ^ 2 / 2 := by
  classical
  set w := Real.softmax z with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => (Real.softmax_pos z i).le
  have hw1 : ∑ i, w i = 1 := Real.sum_softmax z
  have hZ := Real.sum_exp_pos z
  have hpos : 0 < ∑ i, w i * Real.exp (h i) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact sum_pos (fun i _ => mul_pos (Real.softmax_pos z i) (Real.exp_pos _)) univ_nonempty
  have hsum : ∑ i, Real.exp ((z + h) i) =
      (∑ i, Real.exp (z i)) * ∑ i, w i * Real.exp (h i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hw, Real.softmax, Pi.add_apply, Real.exp_add]
    field_simp
  have hdiff : Real.logSumExp (z + h) - Real.logSumExp z =
      Real.log (∑ i, w i * Real.exp (h i)) := by
    rw [Real.logSumExp, Real.logSumExp, hsum, Real.log_mul hZ.ne' hpos.ne']
    ring
  rw [hdiff]
  constructor
  · have hJ := convexOn_exp.map_sum_le (t := univ) (w := w) (p := h) (fun i _ => hw0 i) hw1
      (fun i _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    exact (Real.le_log_iff_exp_le hpos).2 hJ
  · let _ : MeasurableSpace ι := ⊤
    have hms : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
    let p : PMF ι := PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw0 i, hw1, ENNReal.ofReal_one])
    have hint : ∀ f : ι → ℝ, ∫ i, f i ∂p.toMeasure = ∑ i, w i * f i := by
      intro f
      rw [PMF.integral_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 i)]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc i₀)
    have hH := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) (X := h)
      (a := -c) (b := c) (measurable_of_finite h).aemeasurable
      (MeasureTheory.ae_of_all _ fun i => ⟨neg_le_of_abs_le (hc i), le_of_abs_le (hc i)⟩)
    have hm := hH.mgf_le 1
    rw [ProbabilityTheory.mgf, hint, hint h] at hm
    have hcoe : (((‖c - -c‖₊ / 2) ^ 2 : NNReal) : ℝ) = c ^ 2 := by
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add,
        NNReal.coe_ofNat]
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [hcoe] at hm
    set m := ∑ i, w i * h i
    have h1 : ∑ i, w i * Real.exp (h i) = Real.exp m * ∑ i, w i * Real.exp (1 * (h i - m)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [one_mul, Real.exp_sub]
      field_simp
    rw [h1, Real.log_mul (Real.exp_pos _).ne' (by
      exact sum_pos (fun i _ => mul_pos (Real.softmax_pos z i) (Real.exp_pos _))
        univ_nonempty |>.ne'), Real.log_exp]
    have h2 : Real.log (∑ i, w i * Real.exp (1 * (h i - m))) ≤ c ^ 2 / 2 := by
      have hp : 0 < ∑ i, w i * Real.exp (1 * (h i - m)) :=
        sum_pos (fun i _ => mul_pos (Real.softmax_pos z i) (Real.exp_pos _)) univ_nonempty
      rw [Real.log_le_iff_le_exp hp]
      simpa using hm
    linarith

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Soft value of a function of states and actions.** For a nonempty finite set of actions, a
function $Q$ of the states and the actions, a state $y$ and a real temperature $\tau$, the soft
value is $F(Q)(y) = \tau \log \sum_b \exp(Q(y, b)/\tau)$; it is $0$ for $\tau = 0$.

Source: introduced here, for the statements on soft Q(λ). For $\tau > 0$ the formula is known up to
a constant: with the uniform reference policy, the reward $Q(y, \cdot)$ and the coefficient $\tau$,
the optimal value of KL-regularized rewards is $F(Q)(y) - \tau \log |A|$: R. Rafailov, A. Sharma, E.
Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model
is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation (4), with its derivation in Appendix
A.1 of the supplementary material; M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024, Appendix A.1. -/
noncomputable def softValue (τ : ℝ) (Q : S × A → ℝ) (y : S) : ℝ :=
  τ * Real.logSumExp (fun b => Q (y, b) / τ)

/-- **Soft-max policy of a function of states and actions.** For a nonempty finite set of actions, a
function $Q$ of the states and the actions and a real temperature $\tau$, the policy plays $b$ in
the state $y$ with probability $\exp(Q(y, b)/\tau) / \sum_c \exp(Q(y, c)/\tau)$, where $Q/0$ is read
as $0$, so that it is uniform for $\tau = 0$.

Source: introduced here, for the statements on soft Q(λ): the softmax policy of the logits $Q/\tau$.
For $\tau > 0$ it is known as a maximizer: with the uniform reference policy, the reward $Q(y,
\cdot)$ and the coefficient $\tau$, the optimal policy of KL-regularized rewards is this one: R.
Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
(4), with its derivation in Appendix A.1 of the supplementary material; M. Gheshlaghi Azar, M.
Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to
Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1. -/
noncomputable def softPolicy (τ : ℝ) (Q : S × A → ℝ) : StochasticPolicy S A :=
  fun y => Real.softmaxDist (fun b => Q (y, b) / τ)

/-- **Soft Bellman operator on functions of states and actions.** For a decision process with
finitely many states, a nonempty finite set of actions, rewards $r(s, a)$ and real transition
weights $P(y \mid s, a)$, a real $\gamma$, a real temperature $\tau$ and a function $Q$ of the
states and the actions, $TQ(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a)\, F(Q)(y)$, where
$F(Q)(y) = \tau \log \sum_b \exp(Q(y, b)/\tau)$ is the soft value.

Source: introduced here, for the statements on soft Q(λ). -/
noncomputable def softBellman (M : MDP S A ℝ) (γ τ : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun p => M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * softValue τ Q y

/-- **Expected update of soft Q(λ) with off-policy corrections.** For a decision process with
finitely many states, a nonempty finite set of actions and transition weights $P(y \mid s, a)$,
reals $\gamma$, $\lambda$, $\tau$ and $\alpha$, a policy $\mu$ and a function $Q$ of the states and
the actions, the update is $Q + \alpha (I - \lambda\gamma P^\mu)^{-1}(TQ - Q)$, where $T$ is the
soft Bellman operator at the temperature $\tau$, $P^\mu((s, a), (y, b)) = P(y \mid s, a)\, \mu(b
\mid y)$, and the inverse of a singular matrix is read as $0$; for transition probabilities and $0
\le \lambda\gamma < 1$ the matrix $I - \lambda\gamma P^\mu$ is invertible.

Source: introduced here, after the off-policy return operator of A. Harutyunyan, M. G. Bellemare, T.
Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*, Algorithmic Learning Theory, 2016, which
is this update with step $1$ and with the Bellman operator of a target policy, or the greedy one, in
place of $T$. -/
noncomputable def softQLambdaUpdate [DecidableEq S] [DecidableEq A] (M : MDP S A ℝ)
    (γ lam τ : ℝ) (μ : StochasticPolicy S A) (α : ℝ) (Q : S × A → ℝ) : S × A → ℝ :=
  Q + α • ((1 - (lam * γ) • stateActionKernel M μ)⁻¹ *ᵥ (softBellman M γ τ Q - Q))

omit [Fintype S] in
-- The soft-max policy takes action `b` in state `y` with probability `softmax (Q (y, ·) / τ) b`.
private theorem softPolicy_prob (τ : ℝ) (Q : S × A → ℝ) (y : S) (b : A) :
    (softPolicy τ Q).prob y b = Real.softmax (fun b => Q (y, b) / τ) b := by
  simp [softPolicy, StochasticPolicy.prob]

omit [Nonempty A] in
-- Entries of a Q-function are bounded by its sup norm.
private theorem abs_le_norm (X : S × A → ℝ) (p : S × A) : |X p| ≤ ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm X p

-- A weighted sum with nonnegative weights of total `1` of numbers of absolute value at most `B`
-- has absolute value at most `B`.
private theorem abs_sum_le_of_weights {ι : Type*} [Fintype ι] (w f : ι → ℝ) (B : ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : ∀ i, |f i| ≤ B) :
    |∑ i, w i * f i| ≤ B := by
  calc |∑ i, w i * f i| ≤ ∑ i, w i * |f i| := by
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
        rw [abs_mul, abs_of_nonneg (hw0 i)]
    _ ≤ ∑ i, w i * B := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw0 i)
    _ = B := by rw [← sum_mul, hw1, one_mul]

-- The second-order remainder of the soft value: for `τ > 0`,
-- `0 ≤ F(Q + h)(y) - F(Q)(y) - ∑ b, π_Q(b | y) h(y, b) ≤ ‖h‖² / (2τ)`, where `F` is `softValue τ`
-- and `π_Q` is `softPolicy τ Q`.
private theorem softValue_add_bounds {τ : ℝ} (hτ : 0 < τ) (Q h : S × A → ℝ) (y : S) :
    0 ≤ softValue τ (Q + h) y - softValue τ Q y - ∑ b, (softPolicy τ Q).prob y b * h (y, b) ∧
      softValue τ (Q + h) y - softValue τ Q y - ∑ b, (softPolicy τ Q).prob y b * h (y, b) ≤
        ‖h‖ ^ 2 / (2 * τ) := by
  have hb := logSumExp_add_bounds (fun b => Q (y, b) / τ) (fun b => h (y, b) / τ)
    (c := ‖h‖ / τ) fun b => by
      rw [abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right (abs_le_norm h (y, b)) hτ.le
  have hz : (fun b => Q (y, b) / τ) + (fun b => h (y, b) / τ) =
      fun b => (Q + h) (y, b) / τ := by
    funext b
    simp only [Pi.add_apply]
    ring
  rw [hz] at hb
  have hs : ∑ b, (softPolicy τ Q).prob y b * h (y, b) =
      τ * ∑ b, Real.softmax (fun b => Q (y, b) / τ) b * (h (y, b) / τ) := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [softPolicy_prob]
    field_simp
  simp only [softValue, hs]
  constructor
  · nlinarith [hb.1]
  · have h1 := mul_le_mul_of_nonneg_left hb.2 hτ.le
    have h2 : τ * ((‖h‖ / τ) ^ 2 / 2) = ‖h‖ ^ 2 / (2 * τ) := by
      field_simp
    nlinarith [h1, h2]

-- The soft value is `1`-Lipschitz for the sup norm: `|F(Q)(y) - F(Q')(y)| ≤ ‖Q - Q'‖`.
private theorem abs_softValue_sub_le {τ : ℝ} (hτ : 0 < τ) (Q Q' : S × A → ℝ) (y : S) :
    |softValue τ Q y - softValue τ Q' y| ≤ ‖Q - Q'‖ := by
  -- Log-sum-exp is monotone and commutes with adding a constant.
  have hmono : ∀ z z' : A → ℝ, (∀ b, z b ≤ z' b) → Real.logSumExp z ≤ Real.logSumExp z' :=
    fun z z' hzz => Real.log_le_log (Real.sum_exp_pos z)
      (sum_le_sum fun b _ => Real.exp_le_exp.2 (hzz b))
  have key : ∀ Q Q' : S × A → ℝ, softValue τ Q y ≤ softValue τ Q' y + ‖Q - Q'‖ := by
    intro Q Q'
    have h1 : Real.logSumExp (fun b => Q (y, b) / τ) ≤
        Real.logSumExp (fun b => Q' (y, b) / τ + ‖Q - Q'‖ / τ) := hmono _ _ fun b => by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hτ.le
      have := abs_le_norm (Q - Q') (y, b)
      rw [Pi.sub_apply] at this
      linarith [le_abs_self (Q (y, b) - Q' (y, b))]
    rw [Real.logSumExp_add_const] at h1
    simp only [softValue]
    have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at h2
    exact h2
  rw [abs_le]
  constructor
  · have := key Q' Q
    rw [norm_sub_rev] at this
    linarith
  · linarith [key Q Q']

-- The soft Bellman operator is a `γ`-contraction for the sup norm when `M` is stochastic and
-- `0 ≤ γ`.
private theorem norm_softBellman_sub_le {M : MDP S A ℝ} (hM : M.Stochastic) {γ τ : ℝ}
    (hγ0 : 0 ≤ γ) (hτ : 0 < τ) (Q Q' : S × A → ℝ) :
    ‖softBellman M γ τ Q - softBellman M γ τ Q'‖ ≤ γ * ‖Q - Q'‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).2 fun p => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  simp only [softBellman]
  have h1 : M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * softValue τ Q y -
      (M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * softValue τ Q' y) =
      γ * ∑ y, M.prob p.1 p.2 y * (softValue τ Q y - softValue τ Q' y) := by
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [h1, abs_mul, abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_of_weights _ _ _ (fun y => hM.1 _ _ y)
    (hM.2 _ _) fun y => abs_softValue_sub_le hτ Q Q' y) hγ0

/-- **For a finite Markov decision process with at least one action, $0 \le \gamma < 1$ and
$\tau > 0$, the soft Bellman operator has exactly one fixed point.** Let $S$ be a finite set of
states and $A$ a nonempty finite set of actions, with rewards $r(s, a)$ and transition probabilities
$P(y \mid s, a)$, and let $0 \le \gamma < 1$ and $\tau > 0$. There is exactly one function $Q$ on
$S \times A$ with
$Q(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a)\, \tau \log \sum_b \exp(Q(y, b)/\tau)$ for all $s$
and $a$.

Source: the existence and the uniqueness also follow from those of the fixed point of the soft
Bellman operator on state values with a reference policy, applied with the uniform reference policy
and the rewards $r + \tau \log |A|$, through $V = \tau \log \sum_b \exp(Q(\cdot, b)/\tau)$ and
$Q = r + \gamma P V$ (not formalized): M. Geist, B. Scherrer and O. Pietquin, *A Theory of
Regularized Markov Decision Processes*, ICML 2019 (arXiv:1901.11275v2), Proposition 2 (iii) and
Definition 3 (not read; unverified), for the Kullback–Leibler regularizer
$\tau\,\mathrm{KL}(\cdot \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s))$ with
$\pi_{\mathrm{ref}}(\cdot \mid s)$ of full support (not read; unverified). The direct proof is
derived here. -/
theorem exists_unique_softBellman_fixedPoint {M : MDP S A ℝ} (hM : M.Stochastic) {γ τ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) : ∃! Q, softBellman M γ τ Q = Q := by
  have hL : LipschitzWith γ.toNNReal (softBellman M γ τ) := LipschitzWith.of_dist_le_mul
    fun Q Q' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal γ hγ0]
      exact norm_softBellman_sub_le hM hγ0 hτ Q Q'
  have hC : ContractingWith γ.toNNReal (softBellman M γ τ) :=
    ⟨Real.toNNReal_lt_one.2 hγ1, hL⟩
  refine ⟨ContractingWith.fixedPoint _ hC, ContractingWith.fixedPoint_isFixedPt hC,
    fun Q hQ => ?_⟩
  have h1 := norm_softBellman_sub_le hM hγ0 hτ Q (ContractingWith.fixedPoint _ hC)
  rw [hQ, ContractingWith.fixedPoint_isFixedPt hC] at h1
  have h2 : ‖Q - ContractingWith.fixedPoint _ hC‖ = 0 := by
    nlinarith [norm_nonneg (Q - ContractingWith.fixedPoint _ hC)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

-- A Q-function is within `‖T Q - Q‖ / (1 - γ)` of every fixed point of the soft Bellman
-- operator `T`.
private theorem norm_sub_fixedPoint_le {M : MDP S A ℝ} (hM : M.Stochastic) {γ τ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) {Qs : S × A → ℝ} (hQs : softBellman M γ τ Qs = Qs)
    (Q : S × A → ℝ) : ‖Q - Qs‖ ≤ ‖softBellman M γ τ Q - Q‖ / (1 - γ) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖Q - Qs‖ ≤ ‖softBellman M γ τ Q - Q‖ + γ * ‖Q - Qs‖ := by
    calc ‖Q - Qs‖ =
        ‖-(softBellman M γ τ Q - Q) + (softBellman M γ τ Q - softBellman M γ τ Qs)‖ := by
          rw [hQs]
          congr 1
          abel
      _ ≤ ‖softBellman M γ τ Q - Q‖ + γ * ‖Q - Qs‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
          exact add_le_add le_rfl (norm_softBellman_sub_le hM hγ0 hτ Q Qs)
  linarith

variable [DecidableEq S] [DecidableEq A]

omit [Nonempty A] [DecidableEq S] [DecidableEq A] in
-- The transition matrix of a stochastic policy on state-action pairs does not increase the sup
-- norm.
private theorem norm_stateActionKernel_mulVec_le {M : MDP S A ℝ} (hM : M.Stochastic)
    (μ : StochasticPolicy S A) (X : S × A → ℝ) : ‖stateActionKernel M μ *ᵥ X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
  rw [Real.norm_eq_abs, (stateActionKernel_mulVec_apply M μ X p.1 p.2).1]
  have h1 : ∑ y, ∑ b, M.prob p.1 p.2 y * μ.prob y b * X (y, b) =
      ∑ y, M.prob p.1 p.2 y * ∑ b, μ.prob y b * X (y, b) := by
    simp only [mul_sum, mul_assoc]
  rw [h1]
  exact abs_sum_le_of_weights _ _ _ (fun y => hM.1 _ _ y) (hM.2 _ _) fun y =>
    abs_sum_le_of_weights _ _ _ (μ.prob_nonneg y) (μ.sum_prob y) fun b => abs_le_norm X (y, b)

omit [Nonempty A] in
/-- **The correction of an expected update solves its fixed-point equation.** Let a Markov decision
process have finitely many states and actions and transition probabilities $P(y \mid s, a)$,
nonnegative and summing to $1$ over $y$, let $\mu$ be a policy, $0 \le c < 1$ and $R$ a function on
the state-action pairs, and let $P^\mu((s, a), (y, b)) = P(y \mid s, a)\, \mu(b \mid y)$. Then $X =
(I - c P^\mu)^{-1} R$ satisfies $X = R + c P^\mu X$.

Source: derived here. -/
theorem correction_eq {M : MDP S A ℝ} (hM : M.Stochastic) (μ : StochasticPolicy S A) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (R : S × A → ℝ) :
    (1 - c • stateActionKernel M μ)⁻¹ *ᵥ R =
      R + c • (stateActionKernel M μ *ᵥ ((1 - c • stateActionKernel M μ)⁻¹ *ᵥ R)) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.isUnit_one_sub_smul_of_mem_rowStochastic (stateActionKernel_mem hM μ)
      (abs_lt.2 ⟨by linarith, hc1⟩))
  have h1 : (1 - c • stateActionKernel M μ) *ᵥ ((1 - c • stateActionKernel M μ)⁻¹ *ᵥ R) = R := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_iff_eq_add] at h1
  exact h1

omit [Nonempty A] in
-- The correction has sup norm at most `‖R‖ / (1 - c)`.
private theorem norm_correction_le {M : MDP S A ℝ} (hM : M.Stochastic) (μ : StochasticPolicy S A)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (R : S × A → ℝ) :
    ‖(1 - c • stateActionKernel M μ)⁻¹ *ᵥ R‖ ≤ ‖R‖ / (1 - c) := by
  set X := (1 - c • stateActionKernel M μ)⁻¹ *ᵥ R
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖X‖ ≤ ‖R‖ + c * ‖X‖ := by
    calc ‖X‖ = ‖R + c • (stateActionKernel M μ *ᵥ X)‖ := by rw [← correction_eq hM μ hc0 hc1 R]
      _ ≤ ‖R‖ + ‖c • (stateActionKernel M μ *ᵥ X)‖ := norm_add_le _ _
      _ ≤ ‖R‖ + c * ‖X‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (norm_stateActionKernel_mulVec_le hM μ X) hc0)
  linarith

/-- **One expected update of soft Q(λ) with a step $0 \le \alpha \le 1$ multiplies the maximum norm
of the Bellman residual by at most $1 - \alpha(1 - \eta) + \gamma\alpha^2\|R\|/(2\tau(1 -
\lambda\gamma)^2)$.** Let a Markov decision process have finitely many states $S$ and a nonempty
finite set of actions $A$, rewards $r(s, a)$ and transition probabilities $P(y \mid s, a)$, and let
$0 \le \gamma < 1$, $0 \le \lambda \le 1$ and $\tau > 0$. For a function $Q$ on $S \times A$, let
$F(Q)(y) = \tau \log \sum_b \exp(Q(y, b) / \tau)$, let $\pi_Q(b \mid y) = \exp(Q(y, b)/\tau) /
\sum_c \exp(Q(y, c)/\tau)$ be the soft-max policy, and let $TQ(s, a) = r(s, a) + \gamma \sum_y P(y
\mid s, a) F(Q)(y)$. For a policy $\mu$, let $P^\mu$ be the matrix $P^\mu((s, a), (y, b)) = P(y \mid
s, a) \mu(b \mid y)$ on state-action pairs. The expected update of soft Q(λ) with behavior $\mu$ and
step $\alpha$ is $$Q' = Q + \alpha (I - \lambda \gamma P^\mu)^{-1} (TQ - Q).$$ Let $\|\cdot\|$ be
the maximum norm, $R = TQ - Q$, and suppose that $\sum_b |\mu(b \mid y) - \pi_Q(b \mid y)| \le
\varepsilon$ for every state $y$. If $0 \le \alpha \le 1$, then with $\eta = \gamma (1 - \lambda +
\lambda \varepsilon)/(1 - \lambda\gamma)$, $$\|TQ' - Q'\| \le \Bigl(1 - \alpha (1 - \eta) +
\frac{\gamma \alpha^2 \|R\|}{2 \tau (1 - \lambda\gamma)^2}\Bigr) \|R\|.$$ The last term bounds the
second-order remainder of $F$.

Source: derived here. For policy evaluation, A. Harutyunyan, M. G. Bellemare, T. Stepleton and R.
Munos, *Q(λ) with Off-Policy Corrections*, Algorithmic Learning Theory, 2016 prove in their Lemma 1
that the expected updates with step $1$ converge at the rate $\eta^k$, with the same $\eta$, when
$\lambda\gamma\varepsilon < 1 - \gamma$, and leave open whether a bound on $\lambda$ that depends on
$\varepsilon$ exists in control, with greedy targets. -/
theorem norm_residual_softQLambdaUpdate_le {M : MDP S A ℝ} (hM : M.Stochastic)
    {γ lam τ α ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hτ : 0 < τ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (μ : StochasticPolicy S A) (Q : S × A → ℝ)
    (hμ : ∀ y, ∑ b, |μ.prob y b - (softPolicy τ Q).prob y b| ≤ ε) :
    ‖softBellman M γ τ (softQLambdaUpdate M γ lam τ μ α Q) -
        softQLambdaUpdate M γ lam τ μ α Q‖ ≤
      (1 - α * (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) +
        γ * α ^ 2 * ‖softBellman M γ τ Q - Q‖ / (2 * τ * (1 - lam * γ) ^ 2)) *
      ‖softBellman M γ τ Q - Q‖ := by
  set R := softBellman M γ τ Q - Q with hR
  set c := lam * γ with hc
  have hc0 : 0 ≤ c := mul_nonneg hlam0 hγ0
  have hc1 : c < 1 := lt_of_le_of_lt (by nlinarith) hγ1
  have h1c : 0 < 1 - c := by linarith
  set K := stateActionKernel M μ
  set X := (1 - c • K)⁻¹ *ᵥ R with hXdef
  set π := softPolicy τ Q
  have hQ' : softQLambdaUpdate M γ lam τ μ α Q = Q + α • X := rfl
  rw [hQ']
  rcases isEmpty_or_nonempty S with hS | hS
  · have h0 : ∀ Z : S × A → ℝ, ‖Z‖ = 0 := fun Z => by
      rw [norm_eq_zero]
      funext p
      exact (IsEmpty.false p.1).elim
    rw [h0, h0]
    simp
  obtain ⟨y₀⟩ := hS
  have hε0 : 0 ≤ ε := (sum_nonneg fun b _ => abs_nonneg _).trans (hμ y₀)
  have hXn := norm_correction_le hM μ hc0 hc1 R
  -- The second-order remainders.
  set e : S → ℝ := fun y => softValue τ (Q + α • X) y - softValue τ Q y -
    ∑ b, π.prob y b * (α • X) (y, b) with he
  have he0 : ∀ y, 0 ≤ e y := fun y => (softValue_add_bounds hτ Q (α • X) y).1
  have he1 : ∀ y, e y ≤ (α * ‖X‖) ^ 2 / (2 * τ) := fun y => by
    have := (softValue_add_bounds hτ Q (α • X) y).2
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0] at this
  -- The residual after the update, at a pair `p`.
  have hrepr : ∀ p : S × A, (softBellman M γ τ (Q + α • X) - (Q + α • X)) p =
      (1 - α) * R p + α * ∑ y, M.prob p.1 p.2 y *
        ∑ b, (γ * π.prob y b - c * μ.prob y b) * X (y, b) +
      γ * ∑ y, M.prob p.1 p.2 y * e y := by
    intro p
    have hXp : X p = R p + c * ∑ y, M.prob p.1 p.2 y * ∑ b, μ.prob y b * X (y, b) := by
      have h := congrFun (correction_eq hM μ hc0 hc1 R) p
      rw [← hXdef] at h
      rw [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (stateActionKernel_mulVec_apply M μ X p.1 p.2).1]
      simp only [mul_sum, mul_assoc]
    have hV : ∀ y, softValue τ (Q + α • X) y =
        softValue τ Q y + α * ∑ b, π.prob y b * X (y, b) + e y := by
      intro y
      simp only [he, Pi.smul_apply, smul_eq_mul, mul_sum]
      have : ∑ b, π.prob y b * (α * X (y, b)) = ∑ b, α * (π.prob y b * X (y, b)) :=
        sum_congr rfl fun b _ => by ring
      rw [this]
      ring
    have hRp : R p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * softValue τ Q y - Q p := rfl
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, softBellman, hV]
    rw [hXp, hRp]
    have hs1 : ∑ x, M.prob p.1 p.2 x * (softValue τ Q x + α * ∑ b, π.prob x b * X (x, b) + e x) =
        ∑ x, M.prob p.1 p.2 x * softValue τ Q x +
          α * ∑ x, M.prob p.1 p.2 x * ∑ b, π.prob x b * X (x, b) +
          ∑ x, M.prob p.1 p.2 x * e x := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    have hs2 : ∑ y, M.prob p.1 p.2 y * ∑ b, (γ * π.prob y b - c * μ.prob y b) * X (y, b) =
        γ * ∑ y, M.prob p.1 p.2 y * ∑ b, π.prob y b * X (y, b) -
          c * ∑ y, M.prob p.1 p.2 y * ∑ b, μ.prob y b * X (y, b) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      have hin : ∑ b, (γ * π.prob y b - c * μ.prob y b) * X (y, b) =
          γ * ∑ b, π.prob y b * X (y, b) - c * ∑ b, μ.prob y b * X (y, b) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun b _ => by ring
      rw [hin]
      ring
    rw [hs1, hs2]
    ring
  -- The bound at every pair.
  set D := γ * (1 - lam + lam * ε) with hD
  have hD0 : 0 ≤ D := mul_nonneg hγ0 (by nlinarith)
  have hmix : ∀ y, |∑ b, (γ * π.prob y b - c * μ.prob y b) * X (y, b)| ≤ D * ‖X‖ := by
    intro y
    have hw : ∑ b, |γ * π.prob y b - c * μ.prob y b| ≤ D := by
      have h1 : ∀ b, |γ * π.prob y b - c * μ.prob y b| ≤
          γ * ((1 - lam) * π.prob y b + lam * |μ.prob y b - π.prob y b|) := fun b => by
        have he : γ * π.prob y b - c * μ.prob y b =
            γ * ((1 - lam) * π.prob y b + lam * (π.prob y b - μ.prob y b)) := by
          rw [hc]
          ring
        rw [he, abs_mul, abs_of_nonneg hγ0]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hγ0
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam),
          abs_of_nonneg (π.prob_nonneg y b), abs_of_nonneg hlam0, abs_sub_comm]
      calc ∑ b, |γ * π.prob y b - c * μ.prob y b| ≤
            ∑ b, γ * ((1 - lam) * π.prob y b + lam * |μ.prob y b - π.prob y b|) :=
            sum_le_sum fun b _ => h1 b
        _ = γ * ((1 - lam) * ∑ b, π.prob y b + lam * ∑ b, |μ.prob y b - π.prob y b|) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
        _ ≤ D := by
            rw [π.sum_prob y, mul_one, hD]
            exact mul_le_mul_of_nonneg_left (by nlinarith [hμ y]) hγ0
    calc |∑ b, (γ * π.prob y b - c * μ.prob y b) * X (y, b)| ≤
          ∑ b, |γ * π.prob y b - c * μ.prob y b| * ‖X‖ := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le_norm X (y, b)) (abs_nonneg _)
      _ = (∑ b, |γ * π.prob y b - c * μ.prob y b|) * ‖X‖ := (sum_mul _ _ _).symm
      _ ≤ D * ‖X‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  have hpt : ∀ p : S × A, |(softBellman M γ τ (Q + α • X) - (Q + α • X)) p| ≤
      (1 - α) * ‖R‖ + α * (D * ‖X‖) + γ * ((α * ‖X‖) ^ 2 / (2 * τ)) := by
    intro p
    rw [hrepr p]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - α)]
      exact mul_le_mul_of_nonneg_left (abs_le_norm R p) (by linarith)
    · rw [abs_mul, abs_of_nonneg hα0]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_of_weights _ _ _ (fun y => hM.1 _ _ y)
        (hM.2 _ _) hmix) hα0
    · rw [abs_mul, abs_of_nonneg hγ0]
      refine mul_le_mul_of_nonneg_left (abs_sum_le_of_weights _ _ _ (fun y => hM.1 _ _ y)
        (hM.2 _ _) fun y => ?_) hγ0
      rw [abs_of_nonneg (he0 y)]
      exact he1 y
  have hRn := norm_nonneg R
  have hXn0 := norm_nonneg X
  have h2 : α * (D * ‖X‖) ≤ α * (D * (‖R‖ / (1 - c))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXn hD0) hα0
  have h3 : γ * ((α * ‖X‖) ^ 2 / (2 * τ)) ≤ γ * ((α * (‖R‖ / (1 - c))) ^ 2 / (2 * τ)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by linarith)) hγ0
    exact pow_le_pow_left₀ (mul_nonneg hα0 hXn0) (mul_le_mul_of_nonneg_left hXn hα0) 2
  have heq : (1 - α * (1 - D / (1 - c)) + γ * α ^ 2 * ‖R‖ / (2 * τ * (1 - c) ^ 2)) * ‖R‖ =
      (1 - α) * ‖R‖ + α * (D * (‖R‖ / (1 - c))) +
        γ * ((α * (‖R‖ / (1 - c))) ^ 2 / (2 * τ)) := by
    field_simp
    ring
  have hfin : ∀ p : S × A, |(softBellman M γ τ (Q + α • X) - (Q + α • X)) p| ≤
      (1 - α * (1 - D / (1 - c)) + γ * α ^ 2 * ‖R‖ / (2 * τ * (1 - c) ^ 2)) * ‖R‖ := by
    intro p
    rw [heq]
    linarith [hpt p]
  have hrhs0 : 0 ≤ (1 - α * (1 - D / (1 - c)) + γ * α ^ 2 * ‖R‖ / (2 * τ * (1 - c) ^ 2)) *
      ‖R‖ := by
    rw [heq]
    have : 0 ≤ D * (‖R‖ / (1 - c)) := mul_nonneg hD0 (div_nonneg hRn h1c.le)
    have : 0 ≤ (1 - α) * ‖R‖ := mul_nonneg (by linarith) hRn
    positivity
  exact (pi_norm_le_iff_of_nonneg hrhs0).2 fun p => by rw [Real.norm_eq_abs]; exact hfin p

/-- **For a finite Markov decision process with $0 \le \gamma < 1$, $0 \le \lambda \le 1$, a
temperature $\tau > 0$ and behavior policies within $\varepsilon$ of the soft-max policies, the
expected updates of soft Q(λ) with small enough steps in $[0, 1]$ of divergent sum converge to the
fixed point of the soft Bellman operator when $\lambda\gamma\varepsilon < 1 - \gamma$.** Let a
Markov decision process have finitely many states $S$ and a nonempty finite set of actions $A$,
rewards $r(s, a)$ and transition probabilities $P(y \mid s, a)$, and let $0 \le \gamma < 1$, $0 \le
\lambda \le 1$ and $\tau > 0$. For a function $Q$ on $S \times A$, let $\pi_Q(b \mid y) = \exp(Q(y,
b)/\tau) / \sum_c \exp(Q(y, c)/\tau)$ be its soft-max policy and $TQ(s, a) = r(s, a) + \gamma \sum_y
P(y \mid s, a)\, \tau \log \sum_b \exp(Q(y, b) / \tau)$ its image under the soft Bellman operator.
For a policy $\mu$, let $P^\mu((s, a), (y, b)) = P(y \mid s, a) \mu(b \mid y)$. Let $Q_0$ be a
function on $S \times A$ and $$Q_{k+1} = Q_k + \alpha_k (I - \lambda\gamma P^{\mu_k})^{-1}(TQ_k -
Q_k),$$ with steps $0 \le \alpha_k \le 1$ and behavior policies $\mu_k$ such that $\sum_b |\mu_k(b
\mid y) - \pi_{Q_k}(b \mid y)| \le \varepsilon$ for every $k$ and every state $y$. Write $\|\cdot\|$
for the maximum norm, $R_k = TQ_k - Q_k$ and $\eta = \gamma (1 - \lambda + \lambda \varepsilon)/(1 -
\lambda\gamma)$. Then:

1. $\eta < 1$ exactly when $\lambda \gamma \varepsilon < 1 - \gamma$;
2. $\|Q_K - Q^*\| \le \|R_K\| / (1 - \gamma)$ for every $K$ and every fixed point $Q^*$ of $T$;
3. if $\lambda \gamma \varepsilon < 1 - \gamma$ and
   $\gamma \alpha_k \|R_0\| \le (1 - \eta) \tau (1 - \lambda\gamma)^2$ for every $k$, then
   $\|R_K\| \le \prod_{k < K} \bigl(1 - \alpha_k (1 - \eta)/2\bigr) \|R_0\|$ for every $K$, and
   $Q_K$ converges to the fixed point $Q^*$ of $T$ when $\sum_k \alpha_k = \infty$.

With a constant step $\alpha > 0$ the convergence is geometric. The distances $\sum_b |\mu_k(b \mid
y) - \pi_{Q_k}(b \mid y)|$ are at most $2$, so every behavior is allowed when $2\lambda\gamma < 1 -
\gamma$, and $\lambda = 1$ is allowed when $\gamma\varepsilon < 1 - \gamma$. These are expected
updates, not sampled ones; the temperature $\tau$ is fixed, so the limit is the fixed point of the
soft Bellman operator. The soft fixed point need not be the unregularized optimum; the sufficient
step condition bounds $\gamma \alpha_k \|R_0\|$ by $(1 - \eta) \tau (1 - \lambda\gamma)^2$. The case
of greedy targets, $\tau = 0$, is not covered.

Source: derived here. For policy evaluation, A. Harutyunyan, M. G. Bellemare, T. Stepleton and R.
Munos, *Q(λ) with Off-Policy Corrections*, Algorithmic Learning Theory, 2016 prove in their Lemma 1
that the expected updates with step $1$ converge at the rate $\eta^k$, with the same $\eta$, when
$\lambda\gamma\varepsilon < 1 - \gamma$, and leave open whether a bound on $\lambda$ that depends on
$\varepsilon$ exists in control, with greedy targets. -/
theorem softQLambdaUpdate_converges {M : MDP S A ℝ} (hM : M.Stochastic) {γ lam τ ε : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hτ : 0 < τ)
    (μ : ℕ → StochasticPolicy S A) (α : ℕ → ℝ) (Q : ℕ → S × A → ℝ)
    (hQ : ∀ k, Q (k + 1) = softQLambdaUpdate M γ lam τ (μ k) (α k) (Q k))
    (hμ : ∀ k y, ∑ b, |(μ k).prob y b - (softPolicy τ (Q k)).prob y b| ≤ ε)
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1) :
    (γ * (1 - lam + lam * ε) / (1 - lam * γ) < 1 ↔ lam * γ * ε < 1 - γ) ∧
    (∀ Qs, softBellman M γ τ Qs = Qs → ∀ K,
      ‖Q K - Qs‖ ≤ ‖softBellman M γ τ (Q K) - Q K‖ / (1 - γ)) ∧
    (lam * γ * ε < 1 - γ →
      (∀ k, γ * α k * ‖softBellman M γ τ (Q 0) - Q 0‖ ≤
        (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) * τ * (1 - lam * γ) ^ 2) →
      (∀ K, ‖softBellman M γ τ (Q K) - Q K‖ ≤
        (∏ k ∈ range K, (1 - α k * (1 - γ * (1 - lam + lam * ε) / (1 - lam * γ)) / 2)) *
          ‖softBellman M γ τ (Q 0) - Q 0‖) ∧
      (Tendsto (fun K => ∑ k ∈ range K, α k) atTop atTop →
        ∀ Qs, softBellman M γ τ Qs = Qs → Tendsto Q atTop (𝓝 Qs))) := by
  have hc1 : lam * γ < 1 := lt_of_le_of_lt (by nlinarith) hγ1
  have h1c : 0 < 1 - lam * γ := by linarith
  set η := γ * (1 - lam + lam * ε) / (1 - lam * γ) with hη
  set R : ℕ → ℝ := fun k => ‖softBellman M γ τ (Q k) - Q k‖ with hR
  have hiff : η < 1 ↔ lam * γ * ε < 1 - γ := by
    rw [hη, div_lt_one h1c]
    have : γ * (1 - lam + lam * ε) = γ - lam * γ + lam * γ * ε := by ring
    rw [this]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, fun Qs hQs K => norm_sub_fixedPoint_le hM hγ0 hγ1 hτ hQs (Q K), ?_⟩
  intro hcond hstep
  have hη1 : η < 1 := hiff.2 hcond
  -- With no state every residual is `0`.
  rcases isEmpty_or_nonempty S with hS | hS
  · have h0 : ∀ Z : S × A → ℝ, ‖Z‖ = 0 := fun Z => by
      rw [norm_eq_zero]
      funext p
      exact (IsEmpty.false p.1).elim
    refine ⟨fun K => by simp [h0], fun _ Qs _ => ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [h0]
    exact tendsto_const_nhds
  obtain ⟨y₀⟩ := hS
  have hε0 : 0 ≤ ε := (sum_nonneg fun b _ => abs_nonneg _).trans (hμ 0 y₀)
  have hη0 : 0 ≤ η := div_nonneg (mul_nonneg hγ0 (by nlinarith)) h1c.le
  set f : ℕ → ℝ := fun k => 1 - α k * (1 - η) / 2 with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    have : α k * (1 - η) ≤ 1 := by nlinarith [hα0 k, hα1 k]
    simp only [hf]
    linarith
  have hf1 : ∀ k, f k ≤ 1 := fun k => by
    have : 0 ≤ α k * (1 - η) := mul_nonneg (hα0 k) (by linarith)
    simp only [hf]
    linarith
  have hprod1 : ∀ K, ∏ k ∈ range K, f k ≤ 1 := fun K =>
    prod_le_one₀ (fun k _ => hf0 k) fun k _ => hf1 k
  -- The induction.
  have hmain : ∀ K, R K ≤ (∏ k ∈ range K, f k) * R 0 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hRK : R K ≤ R 0 := ih.trans (by
        have := hprod1 K
        nlinarith [norm_nonneg (softBellman M γ τ (Q 0) - Q 0)])
      have hone := norm_residual_softQLambdaUpdate_le hM hγ0 hγ1 hlam0 hlam1 hτ (hα0 K)
        (hα1 K) (μ K) (Q K) (hμ K)
      rw [← hQ K] at hone
      change R (K + 1) ≤ _ at hone
      have hquad : γ * α K ^ 2 * R K / (2 * τ * (1 - lam * γ) ^ 2) ≤ α K * (1 - η) / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : γ * α K * R K ≤ γ * α K * R 0 :=
          mul_le_mul_of_nonneg_left hRK (mul_nonneg hγ0 (hα0 K))
        have h2 := hstep K
        have h3 : γ * α K ^ 2 * R K = α K * (γ * α K * R K) := by ring
        rw [h3]
        have h4 : α K * (γ * α K * R K) ≤ α K * ((1 - η) * τ * (1 - lam * γ) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (hα0 K)
        nlinarith [h4]
      have hfac : 1 - α K * (1 - η) + γ * α K ^ 2 * R K / (2 * τ * (1 - lam * γ) ^ 2) ≤ f K := by
        simp only [hf]
        linarith
      have hRK0 : 0 ≤ R K := norm_nonneg _
      calc R (K + 1) ≤ (1 - α K * (1 - η) +
            γ * α K ^ 2 * R K / (2 * τ * (1 - lam * γ) ^ 2)) * R K := hone
        _ ≤ f K * R K := mul_le_mul_of_nonneg_right hfac hRK0
        _ ≤ f K * ((∏ k ∈ range K, f k) * R 0) := mul_le_mul_of_nonneg_left ih (hf0 K)
        _ = (∏ k ∈ range (K + 1), f k) * R 0 := by rw [prod_range_succ]; ring
  refine ⟨hmain, fun hsum Qs hQs => ?_⟩
  -- The product is at most `exp (-(1 - η) / 2 * ∑ k < K, α k)`.
  set κ := (1 - η) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hexp : ∀ K, ∏ k ∈ range K, f k ≤ Real.exp (-(κ * ∑ k ∈ range K, α k)) := by
    intro K
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun k _ => hf0 k) fun k _ => ?_
    have := Real.add_one_le_exp (-(κ * α k))
    simp only [hf, hκ] at this ⊢
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun K => Real.exp (-(κ * ∑ k ∈ range K, α k)) * R 0 / (1 - γ)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun K => Real.exp (-(κ * ∑ k ∈ range K, α k))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hsum.const_mul_atTop hκ0))
    simpa using (h1.mul_const (R 0)).div_const (1 - γ)
  refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_) hlim
  calc ‖Q K - Qs‖ ≤ R K / (1 - γ) := norm_sub_fixedPoint_le hM hγ0 hγ1 hτ hQs (Q K)
    _ ≤ (∏ k ∈ range K, f k) * R 0 / (1 - γ) :=
        div_le_div_of_nonneg_right (hmain K) (by linarith)
    _ ≤ Real.exp (-(κ * ∑ k ∈ range K, α k)) * R 0 / (1 - γ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hexp K) (norm_nonneg _))
          (by linarith)

end Cslib.Algorithms.Lean.MarkovDecision.SoftQLambda
