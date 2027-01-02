/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Value iteration with KL and entropy regularization

In a finite discounted decision process, value iteration with a penalty on the relative entropy (KL
divergence) to the previous policy and a bonus for the entropy of the new policy computes, at each
iteration, the policy that maximizes the action values minus the KL penalty plus the entropy bonus.
The averages of the computed action values follow soft value iteration, the value iteration of the
process with entropy regularization, with errors that are geometric averages of the errors made at
each iteration, plus a term that depends on the start and decreases geometrically. The loss of the
policies, measured in the regularized process, is then controlled by these averaged errors.

## Main statements

* `entropy_kl_value_iteration`: the policies are the softmax policies of the averages, the averages
  follow soft value iteration with averaged errors and a term from the start that decreases
  geometrically, and the loss of the policies is at most $2\gamma/(1 - \gamma)$ times the bound on
  the distance of the averages to the fixed point.

## References

* N. Vieillard, T. Kozuno, B. Scherrer, O. Pietquin, R. Munos and M. Geist, *Leverage the Average:
  an Analysis of KL Regularization in Reinforcement Learning*, Advances in Neural Information
  Processing Systems 33, 2020
* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML
  2019 (arXiv:1901.11275v2) (not read; unverified).
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
  (4) (not read; unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
  Appendix A.1 (not read; unverified).
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Log-sum-exp and softmax -/

-- Log-sum-exp at temperature `τ` moves by at most `c` when every argument moves by at most `c`.
private theorem abs_mul_logSumExp_sub_le [Nonempty A] {τ c : ℝ} (hτ : 0 < τ) {f g : A → ℝ}
    (hfg : ∀ b, |f b - g b| ≤ c) :
    |τ * Real.logSumExp (fun b ↦ f b / τ) - τ * Real.logSumExp (fun b ↦ g b / τ)| ≤ c := by
  have key : ∀ f g : A → ℝ, (∀ b, |f b - g b| ≤ c) →
      τ * Real.logSumExp (fun b ↦ f b / τ) ≤ τ * Real.logSumExp (fun b ↦ g b / τ) + c := by
    intro f g hfg
    have hle : ∑ b, Real.exp (f b / τ) ≤ ∑ b, Real.exp (g b / τ + c / τ) :=
      Finset.sum_le_sum fun b _ ↦ Real.exp_le_exp.2 (by
        have := (abs_le.1 (hfg b)).2
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hτ.le)
    have h2 : Real.logSumExp (fun b ↦ f b / τ) ≤ Real.logSumExp (fun b ↦ g b / τ + c / τ) :=
      Real.log_le_log (Real.sum_exp_pos _) hle
    rw [Real.logSumExp_add_const] at h2
    have := mul_le_mul_of_nonneg_left h2 hτ.le
    rw [mul_add, mul_div_cancel₀ c hτ.ne'] at this
    exact this
  rw [abs_le]
  constructor
  · have := key g f (fun b ↦ by rw [abs_sub_comm]; exact hfg b)
    linarith
  · have := key f g hfg
    linarith

-- The finite Gibbs principle: `⟨p, f⟩ + τ H(p) ≤ τ logSumExp (f / τ)` for every probability
-- vector `p`.
private theorem sum_mul_sub_log_le [Nonempty A] {τ : ℝ} (hτ : 0 < τ) (f p : A → ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) :
    ∑ b, p b * (f b - τ * Real.log (p b)) ≤ τ * Real.logSumExp (fun b ↦ f b / τ) := by
  have h := (Real.softmax_minimizes_entropyRegularizedCost hτ (fun b ↦ -f b) p hp hp1).1
  have hz : (fun i ↦ -(fun b ↦ -f b) i / τ) = fun b ↦ f b / τ := by
    funext b
    simp
  rw [hz] at h
  have hcost : Real.entropyRegularizedCost τ (fun b ↦ -f b) (Real.softmax fun b ↦ f b / τ) =
      -(τ * Real.logSumExp fun b ↦ f b / τ) := by
    simp only [Real.entropyRegularizedCost]
    have : ∀ i, Real.softmax (fun b ↦ f b / τ) i * -f i + τ * (Real.softmax (fun b ↦ f b / τ) i *
        Real.log (Real.softmax (fun b ↦ f b / τ) i)) =
        Real.softmax (fun b ↦ f b / τ) i * (-(τ * Real.logSumExp fun b ↦ f b / τ)) := by
      intro i
      rw [Real.log_softmax]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ this i, ← Finset.sum_mul, Real.sum_softmax, one_mul]
  rw [hcost] at h
  simp only [Real.entropyRegularizedCost] at h
  have e : ∑ b, p b * (f b - τ * Real.log (p b)) =
      -∑ i, (p i * -f i + τ * (p i * Real.log (p i))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

-- At the softmax of `h / τ`, `⟨π, f⟩ + τ H(π) = τ logSumExp (h / τ) + ⟨π, f - h⟩`.
private theorem sum_softmax_mul_sub_log [Nonempty A] {τ : ℝ} (hτ : 0 < τ) (h f : A → ℝ) :
    ∑ b, Real.softmax (fun b ↦ h b / τ) b *
        (f b - τ * Real.log (Real.softmax (fun b ↦ h b / τ) b)) =
      τ * Real.logSumExp (fun b ↦ h b / τ) +
        ∑ b, Real.softmax (fun b ↦ h b / τ) b * (f b - h b) := by
  have : ∀ b, Real.softmax (fun b ↦ h b / τ) b *
      (f b - τ * Real.log (Real.softmax (fun b ↦ h b / τ) b)) =
      Real.softmax (fun b ↦ h b / τ) b * (f b - h b) +
        Real.softmax (fun b ↦ h b / τ) b * (τ * Real.logSumExp (fun b ↦ h b / τ)) := by
    intro b
    rw [Real.log_softmax]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun b _ ↦ this b, Finset.sum_add_distrib, ← Finset.sum_mul,
    Real.sum_softmax, one_mul, add_comm]

/-! ### Functions of states and actions -/

-- A value of a function is at most its maximum norm.
private theorem abs_apply_le_norm (f : S → A → ℝ) (s : S) (a : A) : |f s a| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f s) a).trans (norm_le_pi_norm f s)

-- A bound on every value bounds the maximum norm.
private theorem norm_le_of_abs_le {f : S → A → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s a, |f s a| ≤ c) : ‖f‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).2 fun s ↦ (pi_norm_le_iff_of_nonneg hc).2 fun a ↦ by
    rw [Real.norm_eq_abs]
    exact h s a

-- An average of numbers of absolute value at most `c` has absolute value at most `c`.
private theorem abs_sum_mul_le {ι : Type*} [Fintype ι] {w x : ι → ℝ} {c : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, |x i| ≤ c) : |∑ i, w i * x i| ≤ c := by
  calc |∑ i, w i * x i| ≤ ∑ i, |w i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * c := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hw0 i)]
        exact mul_le_mul_of_nonneg_left (hx i) (hw0 i)
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

-- A map that contracts the maximum norm by `γ < 1` has exactly one fixed point.
private theorem existsUnique_eq_of_norm_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : (S → A → ℝ) → S → A → ℝ) (hU : ∀ f g, ‖U f - U g‖ ≤ γ * ‖f - g‖) :
    ∃! Q, U Q = Q := by
  have hK : ContractingWith ⟨γ, hγ0⟩ U :=
    ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hU f g⟩
  exact ⟨ContractingWith.fixedPoint U hK, hK.fixedPoint_isFixedPt,
    fun Q hQ ↦ hK.fixedPoint_unique hQ⟩

-- If `x ≤ γ P w x + c` at every pair, for stochastic `P` and `w`, then `x ≤ c / (1 - γ)`.
private theorem le_div_of_le_mul_avg {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {P : S → A → S → ℝ} (hP0 : ∀ s a y, 0 ≤ P s a y) (hP1 : ∀ s a, ∑ y, P s a y = 1)
    {w : S → A → ℝ} (hw0 : ∀ y b, 0 ≤ w y b) (hw1 : ∀ y, ∑ b, w y b = 1) {x : S → A → ℝ}
    (hx : ∀ s a, x s a ≤ γ * ∑ y, P s a y * ∑ b, w y b * x y b + c) (s : S) (a : A) :
    x s a ≤ c / (1 - γ) := by
  obtain ⟨⟨s0, a0⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : S × A ↦ x p.1 p.2) ⟨⟨s, a⟩, Finset.mem_univ _⟩
  have havg : ∑ y, P s0 a0 y * ∑ b, w y b * x y b ≤ x s0 a0 := by
    calc ∑ y, P s0 a0 y * ∑ b, w y b * x y b ≤ ∑ y, P s0 a0 y * x s0 a0 := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hP0 s0 a0 y)
          calc ∑ b, w y b * x y b ≤ ∑ b, w y b * x s0 a0 := Finset.sum_le_sum fun b _ ↦
                mul_le_mul_of_nonneg_left (hmax ⟨y, b⟩ (Finset.mem_univ _)) (hw0 y b)
            _ = x s0 a0 := by rw [← Finset.sum_mul, hw1, one_mul]
      _ = x s0 a0 := by rw [← Finset.sum_mul, hP1, one_mul]
  have h0 := hx s0 a0
  have h1 := mul_le_mul_of_nonneg_left havg hγ0
  have hM : x s0 a0 ≤ c / (1 - γ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  exact (hmax ⟨s, a⟩ (Finset.mem_univ _)).trans hM

-- If `d (k + 1) ≤ γ d k + u (k + 1)` and eventually `u k ≤ (1 - γ) c`, then eventually
-- `d k ≤ c + η`.
private theorem eventually_le_of_le_mul_add {γ c η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη : 0 < η) {d u : ℕ → ℝ} (hd : ∀ k, d (k + 1) ≤ γ * d k + u (k + 1))
    (hu : ∀ᶠ k in atTop, u k ≤ (1 - γ) * c) : ∀ᶠ k in atTop, d k ≤ c + η := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hu
  have hstep : ∀ n, d (J + n) - c ≤ γ ^ n * max (d J - c) 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hd (J + n)
      have h2 := hJ (J + n + 1) (by omega)
      rw [show J + (n + 1) = J + n + 1 by ring]
      calc d (J + n + 1) - c ≤ γ * (d (J + n) - c) := by linarith
        _ ≤ γ * (γ ^ n * max (d J - c) 0) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (n + 1) * max (d J - c) 0 := by ring
  have hlim : Tendsto (fun n ↦ γ ^ n * max (d J - c) 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (max (d J - c) 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hη))
  refine eventually_atTop.2 ⟨J + N, fun k hk ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = J + n := ⟨k - J, by omega⟩
  have := hstep n
  have := hN n (by omega)
  linarith

/-! ### The iteration -/

/-- **Value iteration with KL and entropy regularization averages its errors.**
Let $S$ and $A$ be finite sets, $A$ nonempty, with rewards $r(s, a)$ and transition
probabilities $P(y \mid s, a)$, and let $0 \le \gamma < 1$, $\lambda \ge 0$, $\tau > 0$ and
$\beta = \lambda/(\lambda + \tau)$. Norms of functions of states and actions are maximum norms,
$H(p) = -\sum_b p_b \log p_b$ is the entropy and $\mathrm{KL}(p \,\|\, p') =
\sum_b p_b \log(p_b/p'_b)$ the relative entropy of probability vectors on $A$. Let
$$(Tf)(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a)\, \tau \log \sum_b e^{f(y, b)/\tau}$$
be the Bellman operator of the process with entropy regularization of temperature $\tau$, and,
for a policy $\pi$, let $T^\pi f = r + \gamma P(\langle \pi, f\rangle + \tau H(\pi))$, so that
$(T^\pi f)(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a) \sum_b \pi(b \mid y)(f(y, b) -
\tau \log \pi(b \mid y))$.

The scheme starts from any functions $h_{-1}$ and $q_0$ of states and actions, with
$\pi_0(\cdot \mid s)$ the softmax of $h_{-1}(s, \cdot)/\tau$. For $k \ge 0$, the probability
vector $\pi_{k+1}(\cdot \mid s)$ maximizes $\langle p, q_k(s, \cdot)\rangle - \lambda
\mathrm{KL}(p \,\|\, \pi_k(\cdot \mid s)) + \tau H(p)$ over all probability vectors $p$ on $A$;
with $v_k(y)$ the value of this objective at $\pi_{k+1}(\cdot \mid y)$ and arbitrary errors
$\varepsilon_{k+1}$, the next action values are $q_{k+1} = r + \gamma P v_k + \varepsilon_{k+1}$;
and $h_0 = \beta h_{-1} + (1 - \beta) q_0$, $h_{k+1} = \beta h_k + (1 - \beta) q_{k+1}$ are
their averages. Let $E_j = (1 - \beta) \sum_{i=1}^{j} \beta^{j-i} \varepsilon_i$ be the averaged
errors and, for a function $Q$ of states and actions,
$$D_k(Q) = \gamma^k \|h_0 - Q\| + \sum_{j=1}^{k} \gamma^{k-j}
\big(\|E_j\| + \beta^j \|h_0 - T h_{-1}\|\big).$$

1. $\pi_{k+1}(\cdot \mid s)$ is the softmax of $h_k(s, \cdot)/\tau$, and $h_{k+1} = T h_k +
   E_{k+1} + \beta^{k+1}(h_0 - T h_{-1})$: the averages follow soft value iteration with the
   averaged errors and a term from the start that decreases geometrically.
2. $T$ has exactly one fixed point $Q^*$, and each $T^{\pi_{k+1}}$ has exactly one fixed point
   $Q^{\pi_{k+1}}$, the regularized value of the policy $\pi_{k+1}$.
3. For the fixed point $Q^*$ of $T$, the value $Q^{\pi_{k+1}}$ of the policy and every $k$,
   $\|h_k - Q^*\| \le D_k(Q^*)$ and, at every state and action,
   $0 \le Q^* - Q^{\pi_{k+1}} \le \frac{2\gamma}{1 - \gamma} D_k(Q^*)$.
4. If for every $\delta > 0$ eventually $\|E_j\| \le e + \delta$, then for every $\delta > 0$
   eventually $Q^* - Q^{\pi_{k+1}} \le 2\gamma e/(1 - \gamma)^2 + \delta$ at every state and
   action.

For $\lambda = 0$ the scheme is soft value iteration with errors: $\beta = 0$, $h_k = q_k$ and
$E_j = \varepsilon_j$. For $\lambda > 0$ the errors are averaged with weights $(1 - \beta)
\beta^{j-i}$, over about $(\lambda + \tau)/\tau$ iterations. The loss is measured in the
regularized process.

Source: N. Vieillard, T. Kozuno, B. Scherrer, O. Pietquin, R. Munos and M. Geist, *Leverage the
Average: an Analysis of KL Regularization in Reinforcement Learning*, Advances in Neural Information
Processing Systems 33, 2020, for the scheme and the recursion of item 1, with $h_{-1} = 0$ and a
bounded $q_0$; its Theorem 2 bounds the loss with the factor $2/(1 - \gamma)$ in front of
$\sum_{j=1}^{k} \gamma^{k-j} \|E_j\|$. In item 1, that $\pi_{k+1}(\cdot \mid s)$ is the softmax of
$(q_k(s, \cdot) + \lambda \log \pi_k(\cdot \mid s))/(\lambda + \tau)$, a step towards its formula
with $h_k$, also follows from the result on the optimal policy of KL-regularized rewards, with the
reward $q_k + \lambda \log \pi_k$, the coefficient $\lambda + \tau$ and the uniform reference policy
(not formalized): R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4,
equation (4), with its derivation in Appendix A.1 of the supplementary material (not read;
unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R.
Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
Appendix A.1 (not read; unverified). In item 2, that $T$ has exactly one fixed point also follows
from the existence and uniqueness of the fixed point of the soft Bellman operator on state values
with a reference policy, applied with the uniform reference policy and the rewards $r + \tau \log
|A|$, through $V = \tau \log \sum_b e^{f(\cdot, b)/\tau}$ and $f = r + \gamma P V$ (not formalized):
M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML
2019 (arXiv:1901.11275v2), Proposition 2 (iii) and Definition 3 (not read; unverified), for the
Kullback–Leibler regularizer $\tau\,\mathrm{KL}(\cdot \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s))$ with
$\pi_{\mathrm{ref}}(\cdot \mid s)$ of full support (not read; unverified). Derived here: the rest of
items 2 to 4, the factor $2\gamma/(1 - \gamma)$ in place of $2/(1 - \gamma)$, and arbitrary starts
$h_{-1}$ and $q_0$. -/
theorem entropy_kl_value_iteration [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (hP0 : ∀ s a y, 0 ≤ P s a y) (hP1 : ∀ s a, ∑ y, P s a y = 1) {γ lam τ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hτ : 0 < τ) (hβ : β = lam / (lam + τ))
    (hm : S → A → ℝ) (q ε h π : ℕ → S → A → ℝ)
    (hπ0 : ∀ s, π 0 s = Real.softmax fun b ↦ hm s b / τ)
    (hπ : ∀ k s, (∀ b, 0 ≤ π (k + 1) s b) ∧ ∑ b, π (k + 1) s b = 1 ∧
      ∀ p : A → ℝ, (∀ b, 0 ≤ p b) → ∑ b, p b = 1 →
        ∑ b, p b * (q k s b - lam * Real.log (p b / π k s b) - τ * Real.log (p b)) ≤
          ∑ b, π (k + 1) s b * (q k s b - lam * Real.log (π (k + 1) s b / π k s b) -
            τ * Real.log (π (k + 1) s b)))
    (hq : ∀ k s a, q (k + 1) s a = r s a + γ * ∑ y, P s a y * ∑ b, π (k + 1) y b *
      (q k y b - lam * Real.log (π (k + 1) y b / π k y b) - τ * Real.log (π (k + 1) y b)) +
        ε (k + 1) s a)
    (hh0 : h 0 = β • hm + (1 - β) • q 0) (hh : ∀ k, h (k + 1) = β • h k + (1 - β) • q (k + 1)) :
    let T : (S → A → ℝ) → S → A → ℝ := fun f s a ↦
      r s a + γ * ∑ y, P s a y * (τ * Real.logSumExp fun b ↦ f y b / τ)
    let E : ℕ → S → A → ℝ := fun j ↦ (1 - β) • ∑ i ∈ Icc 1 j, β ^ (j - i) • ε i
    let D : (S → A → ℝ) → ℕ → ℝ := fun Q k ↦ γ ^ k * ‖h 0 - Q‖ +
      ∑ j ∈ Icc 1 k, γ ^ (k - j) * (‖E j‖ + β ^ j * ‖h 0 - T hm‖)
    let Tπ : ℕ → (S → A → ℝ) → S → A → ℝ := fun k f s a ↦ r s a + γ * ∑ y, P s a y *
      ∑ b, π (k + 1) y b * (f y b - τ * Real.log (π (k + 1) y b))
    (∀ k s, π (k + 1) s = Real.softmax fun b ↦ h k s b / τ) ∧
    (∀ k, h (k + 1) = T (h k) + E (k + 1) + β ^ (k + 1) • (h 0 - T hm)) ∧
    (∃! Q, T Q = Q) ∧ (∀ k, ∃! V, Tπ k V = V) ∧
    (∀ Q, T Q = Q → ∀ k, ‖h k - Q‖ ≤ D Q k ∧ ∀ V, Tπ k V = V →
      ∀ s a, 0 ≤ Q s a - V s a ∧ Q s a - V s a ≤ 2 * γ / (1 - γ) * D Q k) ∧
    (∀ Q, T Q = Q → ∀ V : ℕ → S → A → ℝ, (∀ k, Tπ k (V k) = V k) → ∀ e : ℝ,
      (∀ δ > 0, ∀ᶠ j in atTop, ‖E j‖ ≤ e + δ) →
      ∀ δ > 0, ∀ᶠ k in atTop, ∀ s a, Q s a - V k s a ≤ 2 * γ * e / (1 - γ) ^ 2 + δ) := by
  intro T E D Tπ
  have hlt : 0 < lam + τ := by linarith
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one hlt]; linarith
  have h1β : 1 - β = τ / (lam + τ) := by rw [hβ]; field_simp; ring
  -- the previous average, with `g 0 = h₋₁`
  set g : ℕ → S → A → ℝ := fun k ↦ if k = 0 then hm else h (k - 1) with hg
  have hg0 : g 0 = hm := by simp [hg]
  have hgs : ∀ k, g (k + 1) = h k := fun k ↦ by simp [hg]
  have hhg : ∀ k, h k = β • g k + (1 - β) • q k := by
    intro k
    cases k with
    | zero => rw [hg0]; exact hh0
    | succ k => rw [hgs]; exact hh k
  -- the policies are softmax policies
  have hsoft : ∀ k s, π k s = Real.softmax fun b ↦ g k s b / τ := by
    intro k
    induction k with
    | zero => intro s; rw [hg0]; exact hπ0 s
    | succ k ih =>
      intro s
      obtain ⟨hp0, hp1, hmax⟩ := hπ k s
      have hpos : ∀ b, 0 < π k s b := fun b ↦ by rw [ih s]; exact Real.softmax_pos _ b
      have hJ : ∀ p : A → ℝ, (∀ b, 0 ≤ p b) →
          ∑ b, p b * (q k s b - lam * Real.log (p b / π k s b) - τ * Real.log (p b)) =
            -Real.entropyRegularizedCost (lam + τ)
              (fun b ↦ -(q k s b + lam * Real.log (π k s b))) p := by
        intro p hp
        simp only [Real.entropyRegularizedCost]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rcases (hp b).eq_or_lt with h0 | h0
        · rw [← h0]
          ring
        · rw [Real.log_div h0.ne' (hpos b).ne']
          ring
      have hsm0 : ∀ b, 0 ≤ Real.softmax (fun i ↦
          -(fun b ↦ -(q k s b + lam * Real.log (π k s b))) i / (lam + τ)) b :=
        fun b ↦ (Real.softmax_pos _ b).le
      obtain ⟨hle, hiff⟩ := Real.softmax_minimizes_entropyRegularizedCost hlt
        (fun b ↦ -(q k s b + lam * Real.log (π k s b))) (π (k + 1) s) hp0 hp1
      have hge := hmax _ hsm0 (Real.sum_softmax _)
      rw [hJ _ hsm0, hJ _ hp0] at hge
      rw [hiff.1 (le_antisymm (by linarith) hle), hgs]
      have hshift : (fun i ↦ -(fun b ↦ -(q k s b + lam * Real.log (π k s b))) i / (lam + τ)) =
          fun i ↦ h k s i / τ + -(lam * Real.logSumExp fun b ↦ g k s b / τ) / (lam + τ) := by
        funext i
        simp only
        rw [ih s, Real.log_softmax, hhg k]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hβ]
        field_simp
        ring
      rw [hshift]
      funext a
      exact Real.softmax_add_const _ _ a
  -- the value of the regularized maximum
  have hval : ∀ k y, ∑ b, π (k + 1) y b * (q k y b - lam * Real.log (π (k + 1) y b / π k y b) -
      τ * Real.log (π (k + 1) y b)) = (lam + τ) * Real.logSumExp (fun b ↦ h k y b / τ) -
        lam * Real.logSumExp (fun b ↦ g k y b / τ) := by
    intro k y
    have hterm : ∀ b, π (k + 1) y b * (q k y b - lam * Real.log (π (k + 1) y b / π k y b) -
        τ * Real.log (π (k + 1) y b)) = π (k + 1) y b *
          ((lam + τ) * Real.logSumExp (fun b ↦ h k y b / τ) -
            lam * Real.logSumExp (fun b ↦ g k y b / τ)) := by
      intro b
      have h1 : 0 < π (k + 1) y b := by rw [hsoft (k + 1) y]; exact Real.softmax_pos _ b
      have h0 : 0 < π k y b := by rw [hsoft k y]; exact Real.softmax_pos _ b
      rw [Real.log_div h1.ne' h0.ne']
      have l1 : Real.log (π (k + 1) y b) = h k y b / τ - Real.logSumExp (fun b ↦ h k y b / τ) := by
        rw [hsoft (k + 1) y, Real.log_softmax, hgs]
      have l0 : Real.log (π k y b) = g k y b / τ - Real.logSumExp (fun b ↦ g k y b / τ) := by
        rw [hsoft k y, Real.log_softmax]
      rw [l1, l0]
      have hk : h k y b = β * g k y b + (1 - β) * q k y b := by
        rw [hhg k]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hk, hβ]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun b _ ↦ hterm b, ← Finset.sum_mul, (hπ k y).2.1, one_mul]
  -- the deviation from the soft Bellman operator follows a geometric average of the errors
  have hδ : ∀ k, h (k + 1) - T (h k) = β • (h k - T (g k)) + (1 - β) • ε (k + 1) := by
    intro k
    funext s a
    simp only [T, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hh k]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hq k s a]
    simp only [hval]
    have e : (1 - β) * (γ * ∑ y, P s a y * ((lam + τ) * Real.logSumExp (fun b ↦ h k y b / τ) -
        lam * Real.logSumExp (fun b ↦ g k y b / τ))) =
        γ * ∑ y, P s a y * (τ * Real.logSumExp (fun b ↦ h k y b / τ)) -
          β * (γ * ∑ y, P s a y * (τ * Real.logSumExp (fun b ↦ g k y b / τ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [h1β, hβ]
      field_simp
    linear_combination e
  have hE0 : E 0 = 0 := by simp [E]
  have hEs : ∀ k, E (k + 1) = β • E k + (1 - β) • ε (k + 1) := by
    intro k
    funext s a
    simp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul]
    have e : ∑ i ∈ Icc 1 k, β ^ (k + 1 - i) * ε i s a =
        β * ∑ i ∈ Icc 1 k, β ^ (k - i) * ε i s a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_Icc.1 hi).2
      rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]
      ring
    rw [e]
    ring
  have hδE : ∀ k, h k - T (g k) = E k + β ^ k • (h 0 - T hm) := by
    intro k
    induction k with
    | zero => rw [hE0, hg0, pow_zero, one_smul, zero_add]
    | succ k ih =>
      rw [hgs, hδ k, ih, hEs k]
      funext s a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hrec : ∀ k, h (k + 1) = T (h k) + E (k + 1) + β ^ (k + 1) • (h 0 - T hm) := by
    intro k
    have e := hδE (k + 1)
    rw [hgs] at e
    rw [add_assoc, ← e, add_sub_cancel]
  -- contractions
  have hTlip : ∀ f f', ‖T f - T f'‖ ≤ γ * ‖f - f'‖ := by
    intro f f'
    refine norm_le_of_abs_le (mul_nonneg hγ0 (norm_nonneg _)) fun s a ↦ ?_
    have e : T f s a - T f' s a = γ * ∑ y, P s a y * (τ * Real.logSumExp (fun b ↦ f y b / τ) -
        τ * Real.logSumExp (fun b ↦ f' y b / τ)) := by
      simp only [T, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [Pi.sub_apply, Pi.sub_apply, e, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (abs_sum_mul_le (hP0 s a) (hP1 s a) fun y ↦ ?_) hγ0
    refine abs_mul_logSumExp_sub_le hτ fun b ↦ ?_
    have := abs_apply_le_norm (f - f') y b
    simpa using this
  have hTπlip : ∀ k f f', ‖Tπ k f - Tπ k f'‖ ≤ γ * ‖f - f'‖ := by
    intro k f f'
    refine norm_le_of_abs_le (mul_nonneg hγ0 (norm_nonneg _)) fun s a ↦ ?_
    have e : Tπ k f s a - Tπ k f' s a =
        γ * ∑ y, P s a y * ∑ b, π (k + 1) y b * (f y b - f' y b) := by
      simp only [Tπ, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [Pi.sub_apply, Pi.sub_apply, e, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (abs_sum_mul_le (hP0 s a) (hP1 s a) fun y ↦ ?_) hγ0
    refine abs_sum_mul_le (hπ k y).1 (hπ k y).2.1 fun b ↦ ?_
    have := abs_apply_le_norm (f - f') y b
    simpa using this
  -- the bound on the distance to the fixed point
  have hDs : ∀ Q k, D Q (k + 1) = γ * D Q k + (‖E (k + 1)‖ + β ^ (k + 1) * ‖h 0 - T hm‖) := by
    intro Q k
    simp only [D]
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul, mul_add,
      Finset.mul_sum]
    have e : ∑ j ∈ Icc 1 k, γ ^ (k + 1 - j) * (‖E j‖ + β ^ j * ‖h 0 - T hm‖) =
        ∑ j ∈ Icc 1 k, γ * (γ ^ (k - j) * (‖E j‖ + β ^ j * ‖h 0 - T hm‖)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk := (Finset.mem_Icc.1 hj).2
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
        ring
    rw [e, pow_succ]
    ring
  have hdist : ∀ Q, T Q = Q → ∀ k, ‖h k - Q‖ ≤ D Q k := by
    intro Q hQ k
    induction k with
    | zero => simp [D]
    | succ k ih =>
      have e : h (k + 1) - Q = (T (h k) - T Q) + E (k + 1) + β ^ (k + 1) • (h 0 - T hm) := by
        conv_lhs => rw [hrec k, ← hQ]
        abel
      calc ‖h (k + 1) - Q‖
          = ‖(T (h k) - T Q) + E (k + 1) + β ^ (k + 1) • (h 0 - T hm)‖ := by rw [e]
        _ ≤ ‖T (h k) - T Q‖ + ‖E (k + 1)‖ + ‖β ^ (k + 1) • (h 0 - T hm)‖ := norm_add₃_le
        _ ≤ γ * ‖h k - Q‖ + ‖E (k + 1)‖ + β ^ (k + 1) * ‖h 0 - T hm‖ := by
            have hn : ‖β ^ (k + 1) • (h 0 - T hm)‖ = β ^ (k + 1) * ‖h 0 - T hm‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hβ0 _)]
            linarith [hTlip (h k) Q]
        _ ≤ γ * D Q k + ‖E (k + 1)‖ + β ^ (k + 1) * ‖h 0 - T hm‖ := by
            linarith [mul_le_mul_of_nonneg_left ih hγ0]
        _ = D Q (k + 1) := by rw [hDs]; ring
  -- the loss of the softmax policy of an average
  have hloss : ∀ Q, T Q = Q → ∀ k V, Tπ k V = V → ∀ s a,
      0 ≤ Q s a - V s a ∧ Q s a - V s a ≤ 2 * γ * ‖h k - Q‖ / (1 - γ) := by
    intro Q hQ k V hV
    set e := ‖h k - Q‖ with he
    have hQsa : ∀ s a, Q s a =
        r s a + γ * ∑ y, P s a y * (τ * Real.logSumExp fun b ↦ Q y b / τ) :=
      fun s a ↦ (congrFun (congrFun hQ s) a).symm
    have hVsa : ∀ s a, V s a = r s a + γ * ∑ y, P s a y *
        ∑ b, π (k + 1) y b * (V y b - τ * Real.log (π (k + 1) y b)) :=
      fun s a ↦ (congrFun (congrFun hV s) a).symm
    have hlow : ∀ y, ∑ b, π (k + 1) y b * (Q y b - τ * Real.log (π (k + 1) y b)) ≤
        τ * Real.logSumExp (fun b ↦ Q y b / τ) := fun y ↦
      sum_mul_sub_log_le hτ (Q y) (π (k + 1) y) (hπ k y).1 (hπ k y).2.1
    have hup : ∀ y, τ * Real.logSumExp (fun b ↦ Q y b / τ) ≤
        ∑ b, π (k + 1) y b * (Q y b - τ * Real.log (π (k + 1) y b)) + 2 * e := by
      intro y
      have hQh : ∀ b, |Q y b - h k y b| ≤ e := fun b ↦ by
        rw [abs_sub_comm]
        have := abs_apply_le_norm (h k - Q) y b
        simpa using this
      have h1 := abs_mul_logSumExp_sub_le hτ hQh
      have hs := hsoft (k + 1) y
      rw [hgs] at hs
      have h2 := sum_softmax_mul_sub_log hτ (h k y) (Q y)
      rw [← hs] at h2
      have h3 := abs_sum_mul_le (hπ k y).1 (hπ k y).2.1 hQh
      linarith [(abs_le.1 h1).2, (abs_le.1 h3).1]
    have hlin : ∀ y, ∑ b, π (k + 1) y b * (V y b - τ * Real.log (π (k + 1) y b)) =
        ∑ b, π (k + 1) y b * (Q y b - τ * Real.log (π (k + 1) y b)) -
          ∑ b, π (k + 1) y b * (Q y b - V y b) := by
      intro y
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hsplit : ∀ s a, Q s a - V s a = γ * ∑ y, P s a y *
        (τ * Real.logSumExp (fun b ↦ Q y b / τ) -
          ∑ b, π (k + 1) y b * (V y b - τ * Real.log (π (k + 1) y b))) := by
      intro s a
      rw [hQsa s a, hVsa s a]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    -- the policy is no better than optimal
    have hx1 : ∀ s a, V s a - Q s a ≤
        γ * ∑ y, P s a y * ∑ b, π (k + 1) y b * (V y b - Q y b) + 0 := by
      intro s a
      have key : ∀ y, -(τ * Real.logSumExp (fun b ↦ Q y b / τ) -
          ∑ b, π (k + 1) y b * (V y b - τ * Real.log (π (k + 1) y b))) ≤
          ∑ b, π (k + 1) y b * (V y b - Q y b) := by
        intro y
        have e1 : ∑ b, π (k + 1) y b * (V y b - Q y b) =
            -∑ b, π (k + 1) y b * (Q y b - V y b) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hlin y, e1]
        linarith [hlow y]
      have e2 : V s a - Q s a = γ * ∑ y, P s a y *
          -(τ * Real.logSumExp (fun b ↦ Q y b / τ) -
            ∑ b, π (k + 1) y b * (V y b - τ * Real.log (π (k + 1) y b))) := by
        rw [show V s a - Q s a = -(Q s a - V s a) by ring, hsplit s a]
        simp only [mul_neg, Finset.sum_neg_distrib]
      rw [e2, add_zero]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (key y) (hP0 s a y)) hγ0
    -- the loss is controlled by the distance of the average to the fixed point
    have hx2 : ∀ s a, Q s a - V s a ≤
        γ * ∑ y, P s a y * ∑ b, π (k + 1) y b * (Q y b - V y b) + γ * (2 * e) := by
      intro s a
      have key : ∀ y, τ * Real.logSumExp (fun b ↦ Q y b / τ) -
          ∑ b, π (k + 1) y b * (V y b - τ * Real.log (π (k + 1) y b)) ≤
          ∑ b, π (k + 1) y b * (Q y b - V y b) + 2 * e := by
        intro y
        rw [hlin y]
        linarith [hup y]
      calc Q s a - V s a = γ * ∑ y, P s a y *
            (τ * Real.logSumExp (fun b ↦ Q y b / τ) -
              ∑ b, π (k + 1) y b * (V y b - τ * Real.log (π (k + 1) y b))) := hsplit s a
        _ ≤ γ * ∑ y, P s a y * (∑ b, π (k + 1) y b * (Q y b - V y b) + 2 * e) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (key y) (hP0 s a y)) hγ0
        _ = γ * ∑ y, P s a y * ∑ b, π (k + 1) y b * (Q y b - V y b) + γ * (2 * e) := by
            rw [← mul_add]
            congr 1
            rw [Finset.sum_congr rfl fun y _ ↦ mul_add (P s a y) _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, hP1, one_mul]
    intro s a
    have hl := le_div_of_le_mul_avg hγ0 hγ1 hP0 hP1 (w := π (k + 1)) (fun y ↦ (hπ k y).1)
      (fun y ↦ (hπ k y).2.1) (x := fun s a ↦ V s a - Q s a) hx1 s a
    have hu := le_div_of_le_mul_avg hγ0 hγ1 hP0 hP1 (w := π (k + 1)) (fun y ↦ (hπ k y).1)
      (fun y ↦ (hπ k y).2.1) (x := fun s a ↦ Q s a - V s a) hx2 s a
    rw [zero_div] at hl
    refine ⟨by linarith, hu.trans_eq ?_⟩
    ring
  -- the limit
  have hfac : 0 ≤ 2 * γ / (1 - γ) := div_nonneg (by positivity) (by linarith)
  have hlim : ∀ Q, T Q = Q → ∀ V : ℕ → S → A → ℝ, (∀ k, Tπ k (V k) = V k) → ∀ e : ℝ,
      (∀ δ > 0, ∀ᶠ j in atTop, ‖E j‖ ≤ e + δ) →
      ∀ δ > 0, ∀ᶠ k in atTop, ∀ s a, Q s a - V k s a ≤ 2 * γ * e / (1 - γ) ^ 2 + δ := by
    intro Q hQ V hV e hEe δ hδ0
    have h1γ : 0 < 1 - γ := by linarith
    set η := δ * (1 - γ) / (2 * γ + 1) with hη
    have hη0 : 0 < η := div_pos (mul_pos hδ0 h1γ) (by linarith)
    have hq0 : 0 < (1 - γ) * η / 4 := by positivity
    have hu : ∀ᶠ k in atTop, ‖E k‖ + β ^ k * ‖h 0 - T hm‖ ≤ (1 - γ) * (e / (1 - γ) + η / 2) := by
      have h2 : ∀ᶠ k in atTop, β ^ k * ‖h 0 - T hm‖ < (1 - γ) * η / 4 := by
        have ht : Tendsto (fun k : ℕ ↦ β ^ k * ‖h 0 - T hm‖) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const ‖h 0 - T hm‖
        exact ht.eventually (gt_mem_nhds hq0)
      filter_upwards [hEe _ hq0, h2] with k hk1 hk2
      have e1 : (1 - γ) * (e / (1 - γ) + η / 2) = e + (1 - γ) * η / 2 := by
        field_simp
      rw [e1]
      linarith
    have hD := eventually_le_of_le_mul_add hγ0 hγ1 (half_pos hη0) (d := D Q)
      (u := fun k ↦ ‖E k‖ + β ^ k * ‖h 0 - T hm‖) (fun k ↦ (hDs Q k).le) hu
    filter_upwards [hD] with k hk s a
    calc Q s a - V k s a ≤ 2 * γ * ‖h k - Q‖ / (1 - γ) := (hloss Q hQ k (V k) (hV k) s a).2
      _ ≤ 2 * γ / (1 - γ) * D Q k := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left (hdist Q hQ k) hfac
      _ ≤ 2 * γ / (1 - γ) * (e / (1 - γ) + η / 2 + η / 2) := mul_le_mul_of_nonneg_left hk hfac
      _ = 2 * γ * e / (1 - γ) ^ 2 + 2 * γ * δ / (2 * γ + 1) := by
          rw [hη]
          field_simp
          ring
      _ ≤ 2 * γ * e / (1 - γ) ^ 2 + δ := by
          have : 2 * γ * δ / (2 * γ + 1) ≤ δ := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          linarith
  refine ⟨fun k s ↦ ?_, hrec, existsUnique_eq_of_norm_sub_le hγ0 hγ1 T hTlip,
    fun k ↦ existsUnique_eq_of_norm_sub_le hγ0 hγ1 (Tπ k) (hTπlip k),
    fun Q hQ k ↦ ⟨hdist Q hQ k, fun V hV s a ↦ ?_⟩, hlim⟩
  · rw [hsoft (k + 1) s, hgs]
  · obtain ⟨h1, h2⟩ := hloss Q hQ k V hV s a
    refine ⟨h1, h2.trans ?_⟩
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hdist Q hQ k) hfac

end Cslib.Algorithms.Lean.MarkovDecision
