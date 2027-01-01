/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Counterexamples for approximate dynamic programming

Two exact examples show what the positive results on approximate dynamic programming need.

* `fittedValueIteration_divergence`: least-squares value iteration on a chain of two states,
  where the first state moves to the second, which is absorbing, with no reward and the feature
  `φ = (1, 2)`. Each step fits `φ θ'` to the Bellman update of `φ θ` by weighted least squares,
  with weights `w₁, w₂`; the fit is `θ' = c θ` with `c = γ (2 w₁ + 4 w₂) / (w₁ + 4 w₂)`. So, with
  nonnegative weights of positive total and `γ ≥ 0`, the iterates converge to zero from every start
  if and only if `c < 1`; for `c > 1` their magnitude diverges from each nonzero start, although the
  true value `0` is representable. With equal weights `c = 6 γ / 5`; the iteration
  converges for every discount `0 ≤ γ < 1` exactly when `w₁ = 0`, that is, when the weights are
  proportional to the invariant law of the chain.
* `approxPolicyIteration_oscillation`: approximate policy iteration on a process of two states,
  where each policy is evaluated by the projected Bellman equation with the feature `φ = (1, 2)`
  and the invariant law of its chain. For `1/2 < γ < 1` and `b > 0` every greedy successor switches
  the action at the first state (both actions coincide at the second), so the iteration goes round
  between the optimal policy and a policy that loses `b / (1 - γ)`, for ever.

## Implementation notes

The fitted parameters are characterized by their defining properties: the least-squares fit by
`IsMinOn`, the projected evaluation by the projected Bellman equation together with an invariant
law. The theorems prove that these determine the parameters uniquely and compute them. The
values of the policies in the second example are given by their Bellman equations.

## References

* J. N. Tsitsiklis and B. Van Roy, *Feature-based methods for large scale dynamic programming*,
  Machine Learning 22(1–3), 59–94, 1996 (read: Section 4).
* D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, Journal of
  Control Theory and Applications 9(3), 310–335, 2011 (read: Section 3.5).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

-- The maximum over the actions of the one-action process is the value at its only action.
private theorem sup'_unit (f : Unit → ℝ) : Finset.univ.sup' Finset.univ_nonempty f = f () :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => le_of_eq (by cases a; rfl))
    (Finset.le_sup' f (Finset.mem_univ _))

-- The maximum over two actions.
private theorem sup'_bool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f false) (f true) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => by cases a <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ _)) (Finset.le_sup' f (Finset.mem_univ _)))

/-- **Divergence of least-squares value iteration.** Consider the Markov chain with two states
$1$ and $2$, in which both states move to state $2$, with no reward, and let $\gamma$ be a real
number. The Bellman update of a function $V$ on the states is
$(TV)(1) = (TV)(2) = \gamma V(2)$. Represent functions as multiples $\theta \varphi$ of the
feature $\varphi = (1, 2)$, and let $w_1, w_2 \ge 0$ be weights with $w_1 + w_2 > 0$. One step of
least-squares value iteration from $\theta$ chooses $\theta'$ minimizing
$$w_1 \big(\theta' \varphi(1) - (T \theta \varphi)(1)\big)^2 +
  w_2 \big(\theta' \varphi(2) - (T \theta \varphi)(2)\big)^2.$$
Let $c(\gamma) = \gamma (2 w_1 + 4 w_2) / (w_1 + 4 w_2)$. Then:

1. for all $\gamma$ and $\theta$, the minimizer is unique and equals $c(\gamma) \theta$;
2. every sequence $(\theta_n)$ in which each $\theta_{n+1}$ is the step from $\theta_n$
   satisfies $\theta_n = c(\gamma)^n \theta_0$; so $\theta_n \to 0$ if $|c(\gamma)| < 1$, and
   $|\theta_n| \to \infty$ if $|c(\gamma)| > 1$ and $\theta_0 \ne 0$;
3. for $\gamma \ge 0$, every such sequence tends to $0$ if and only if $c(\gamma) < 1$;
4. $c(\gamma) < 1$ for every $0 \le \gamma < 1$ if and only if $w_1 = 0$.

The value of the chain is $0$, which is represented exactly, by $\theta = 0$. With equal weights
$c(\gamma) = 6\gamma/5$, so for $5/6 < \gamma < 1$ the magnitude of the iterates diverges from each
nonzero start. The weights with $w_1 = 0$ are those proportional to the invariant law $(0, 1)$ of
the chain.

Source: the case $w_1 = w_2 = 1$ of items 1 and 2 is the counterexample of Section 4 of J. N.
Tsitsiklis and B. Van Roy, *Feature-based methods for large scale dynamic programming*,
Machine Learning 22(1–3), 59–94, 1996 (equation (6), p. 69; read); the weighted form and items 3
and 4 are derived here. -/
theorem fittedValueIteration_divergence {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : 0 < w₁ + w₂) :
    let M : MDP (Fin 2) Unit ℝ := ⟨fun _ _ => 0, fun _ _ y => if y = 1 then 1 else 0⟩
    let φ : Fin 2 → ℝ := ![1, 2]
    let w : Fin 2 → ℝ := ![w₁, w₂]
    let IsFit : ℝ → ℝ → ℝ → Prop := fun γ θ θ' => IsMinOn
      (fun ϑ => ∑ s, w s * (φ s * ϑ - bellman M γ (fun y => φ y * θ) s) ^ 2) Set.univ θ'
    let c : ℝ → ℝ := fun γ => γ * (2 * w₁ + 4 * w₂) / (w₁ + 4 * w₂)
    (∀ γ θ θ', IsFit γ θ θ' ↔ θ' = c γ * θ) ∧
    (∀ γ (θ : ℕ → ℝ), (∀ n, IsFit γ (θ n) (θ (n + 1))) →
      (∀ n, θ n = c γ ^ n * θ 0) ∧ (|c γ| < 1 → Tendsto θ atTop (𝓝 0)) ∧
      (1 < |c γ| → θ 0 ≠ 0 → Tendsto (fun n => |θ n|) atTop atTop)) ∧
    (∀ γ, 0 ≤ γ →
      ((∀ θ : ℕ → ℝ, (∀ n, IsFit γ (θ n) (θ (n + 1))) → Tendsto θ atTop (𝓝 0)) ↔ c γ < 1)) ∧
    ((∀ γ, 0 ≤ γ → γ < 1 → c γ < 1) ↔ w₁ = 0) := by
  intro M φ w IsFit c
  have hd : 0 < w₁ + 4 * w₂ := by linarith
  have hrel : ∀ γ, (w₁ + 4 * w₂) * c γ = γ * (2 * w₁ + 4 * w₂) := fun γ => by
    simp only [c]
    field_simp
  -- The Bellman update of `θ φ` is `2 γ θ` in both states.
  have hT : ∀ γ θ s, bellman M γ (fun y => φ y * θ) s = γ * (2 * θ) := fun γ θ s => by
    simp only [bellman, qValue, sup'_unit, M, φ, Fin.sum_univ_two]
    norm_num
  -- The error is a quadratic with minimum at `c γ θ`.
  have hquad : ∀ γ θ ϑ, ∑ s, w s * (φ s * ϑ - bellman M γ (fun y => φ y * θ) s) ^ 2 =
      ∑ s, w s * (φ s * (c γ * θ) - bellman M γ (fun y => φ y * θ) s) ^ 2 +
        (w₁ + 4 * w₂) * (ϑ - c γ * θ) ^ 2 := fun γ θ ϑ => by
    simp only [hT, Fin.sum_univ_two, w, φ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := hrel γ
    generalize c γ = k at h ⊢
    linear_combination (2 * θ * (ϑ - k * θ)) * h
  have hfit : ∀ γ θ θ', IsFit γ θ θ' ↔ θ' = c γ * θ := by
    intro γ θ θ'
    simp only [IsFit, isMinOn_iff, Set.mem_univ, true_implies]
    constructor
    · intro h
      have h1 := h (c γ * θ)
      rw [hquad γ θ θ', hquad γ θ (c γ * θ)] at h1
      have h2 : (w₁ + 4 * w₂) * (θ' - c γ * θ) ^ 2 ≤ 0 := by nlinarith
      have h3 : (θ' - c γ * θ) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hd) (sq_nonneg _)
      linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h3]
    · rintro rfl ϑ
      rw [hquad γ θ ϑ, hquad γ θ (c γ * θ)]
      nlinarith [sq_nonneg (ϑ - c γ * θ), sq_nonneg (c γ * θ - c γ * θ)]
  have hiter : ∀ γ (θ : ℕ → ℝ), (∀ n, IsFit γ (θ n) (θ (n + 1))) →
      ∀ n, θ n = c γ ^ n * θ 0 := fun γ θ h n => by
    induction n with
    | zero => simp
    | succ n ih => rw [(hfit γ _ _).1 (h n), ih, pow_succ]; ring
  have hc0 : ∀ γ, 0 ≤ γ → 0 ≤ c γ := fun γ hγ => by
    simp only [c]
    positivity
  refine ⟨hfit, fun γ θ h => ⟨hiter γ θ h, fun hc => ?_, fun hc hθ => ?_⟩, fun γ hγ => ?_, ?_⟩
  · have e : θ = fun n => c γ ^ n * θ 0 := funext (hiter γ θ h)
    rw [e]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).mul_const (θ 0)
  · have e : (fun n => |θ n|) = fun n => |c γ| ^ n * |θ 0| :=
      funext fun n => by rw [hiter γ θ h n, abs_mul, abs_pow]
    rw [e]
    exact (tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const (abs_pos.2 hθ)
  · constructor
    · intro h
      -- The sequence `c γ ^ n` is a sequence of steps.
      have hseq := h (fun n => c γ ^ n) fun n => (hfit γ _ _).2 (by rw [pow_succ]; ring)
      have := tendsto_pow_atTop_nhds_zero_iff.1 hseq
      rw [abs_of_nonneg (hc0 γ hγ)] at this
      exact this
    · intro hc θ hθ
      have e : θ = fun n => c γ ^ n * θ 0 := funext (hiter γ θ hθ)
      rw [e]
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (by rw [abs_of_nonneg (hc0 γ hγ)]; exact hc)).mul_const (θ 0)
  · constructor
    · intro h
      by_contra h1
      have hw1 : 0 < w₁ := lt_of_le_of_ne hw₁ (Ne.symm h1)
      -- Choose `γ` between `(w₁ + 4 w₂) / (2 w₁ + 4 w₂)` and `1`.
      set γ := ((w₁ + 4 * w₂) / (2 * w₁ + 4 * w₂) + 1) / 2
      have hK : (w₁ + 4 * w₂) / (2 * w₁ + 4 * w₂) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have hK0 : 0 ≤ (w₁ + 4 * w₂) / (2 * w₁ + 4 * w₂) := by positivity
      have h2 := h γ (by positivity) (by simp only [γ]; linarith)
      simp only [c] at h2
      rw [div_lt_one hd] at h2
      have h3 : (w₁ + 4 * w₂) / (2 * w₁ + 4 * w₂) * (2 * w₁ + 4 * w₂) = w₁ + 4 * w₂ := by
        field_simp
      have h4 : (w₁ + 4 * w₂) < γ * (2 * w₁ + 4 * w₂) := by
        have : (w₁ + 4 * w₂) / (2 * w₁ + 4 * w₂) < γ := by simp only [γ]; linarith
        nlinarith
      linarith
    · intro h1 γ _ hγ1
      have hw2 : 0 < w₂ := by linarith
      simp only [c, h1]
      rw [div_lt_one (by linarith)]
      nlinarith

/-- **Oscillation of approximate policy iteration.** Let $b > 0$ and $1/2 < \gamma < 1$.
Consider the Markov decision process with two states $1$ and $2$ and two actions, "stay" and
"move": at state $1$, staying earns $b$ and stays at state $1$, while moving earns $0$ and
moves to state $2$; at state $2$, both actions earn $0$ and move to state $1$. Write
$(T V)(s)$ for the largest over the actions $a$ of the reward plus $\gamma V$ at the next
state, and $(T_\mu V)(s)$ for the same quantity with the action $\mu(s)$ of a policy $\mu$.
Represent functions as multiples $r \varphi$ of the feature $\varphi = (1, 2)$, and evaluate a
policy $\mu$ by any $r$ that solves the projected Bellman equation
$$\sum_s \xi(s) \varphi(s) \big(r \varphi(s) - (T_\mu (r\varphi))(s)\big) = 0$$
for some invariant law $\xi$ of the chain of $\mu$ ($\xi \ge 0$, $\sum_s \xi(s) = 1$ and
$\sum_s \xi(s) P_\mu(s, y) = \xi(y)$ for every state $y$). Then:

1. the evaluation of $\mu$ is unique: it is $r = b / (1 - \gamma)$ if $\mu$ stays at state $1$,
   and $r = 0$ if $\mu$ moves;
2. every policy $\mu'$ with $T_{\mu'}(r\varphi) = T(r\varphi)$ stays at state $1$ if $r = 0$,
   and moves if $r = b / (1 - \gamma)$;
3. hence, in approximate policy iteration with this evaluation, each policy is followed by a
   policy that takes the other action at state $1$, for ever;
4. the function $V = (b / (1 - \gamma), \gamma b / (1 - \gamma))$ solves $T V = V$ and
   $T_\mu V = V$ for every policy $\mu$ that stays at state $1$, and $T_\mu 0 = 0$ for every
   policy $\mu$ that moves: staying is optimal, and moving loses $b / (1 - \gamma)$ at state
   $1$.

Source: items 1 to 3 are Example 1 of D. P. Bertsekas, *Approximate policy iteration: a survey
and some new methods*, Journal of Control Theory and Applications 9(3), 310–335, 2011
(Section 3.5, p. 324; read), with costs replaced by rewards $b = -c$ and the probability of
staying $p = 1$. Derived here: the uniqueness of the evaluation over all invariant laws, the
strict greedy choices, which cover every way of breaking ties, and item 4. -/
theorem approxPolicyIteration_oscillation {b γ : ℝ} (hb : 0 < b) (hγ : 1 / 2 < γ)
    (hγ1 : γ < 1) :
    let M : MDP (Fin 2) Bool ℝ := ⟨fun s a => if s = 0 ∧ a = true then b else 0,
      fun s a y => if s = 0 ∧ a = false then (if y = 1 then 1 else 0) else
        (if y = 0 then 1 else 0)⟩
    let φ : Fin 2 → ℝ := ![1, 2]
    let IsEval : (Fin 2 → Bool) → ℝ → Prop := fun μ r => ∃ ξ : Fin 2 → ℝ, (∀ s, 0 ≤ ξ s) ∧
      ∑ s, ξ s = 1 ∧ (∀ y, ∑ s, ξ s * M.prob s (μ s) y = ξ y) ∧
      ∑ s, ξ s * φ s * (φ s * r - policyBellman M γ μ (fun y => φ y * r) s) = 0
    (∀ μ r, IsEval μ r ↔ r = if μ 0 = true then b / (1 - γ) else 0) ∧
    (∀ μ r, policyBellman M γ μ (fun s => φ s * r) = bellman M γ (fun s => φ s * r) →
      (r = 0 → μ 0 = true) ∧ (r = b / (1 - γ) → μ 0 = false)) ∧
    (∀ (μ : ℕ → Fin 2 → Bool) (r : ℕ → ℝ), (∀ k, IsEval (μ k) (r k)) →
      (∀ k, policyBellman M γ (μ (k + 1)) (fun s => φ s * r k) =
        bellman M γ (fun s => φ s * r k)) →
      ∀ k, μ (k + 1) 0 = !μ k 0) ∧
    (bellman M γ ![b / (1 - γ), γ * b / (1 - γ)] = ![b / (1 - γ), γ * b / (1 - γ)] ∧
      (∀ μ : Fin 2 → Bool, μ 0 = true →
        policyBellman M γ μ ![b / (1 - γ), γ * b / (1 - γ)] = ![b / (1 - γ), γ * b / (1 - γ)]) ∧
      ∀ μ : Fin 2 → Bool, μ 0 = false → policyBellman M γ μ 0 = 0) := by
  intro M φ IsEval
  have h1γ : 0 < 1 - γ := by linarith
  -- The updates by the policy's Bellman operator.
  have hpol : ∀ (μ : Fin 2 → Bool) (V : Fin 2 → ℝ),
      policyBellman M γ μ V 0 = (if μ 0 = true then b + γ * V 0 else γ * V 1) ∧
      policyBellman M γ μ V 1 = γ * V 0 := fun μ V => by
    cases h : μ 0 <;> simp [policyBellman, qValue, M, h]
  have hbel : ∀ V : Fin 2 → ℝ,
      bellman M γ V 0 = max (b + γ * V 0) (γ * V 1) ∧ bellman M γ V 1 = γ * V 0 := fun V => by
    simp [bellman, qValue, M]
  -- The projected evaluation.
  have heval : ∀ μ r, IsEval μ r ↔ r = if μ 0 = true then b / (1 - γ) else 0 := by
    intro μ r
    have hp := hpol μ (fun y => φ y * r)
    cases h0 : μ 0
    · simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨ξ, -, hsum, hinv, heq⟩
        have hi := hinv 0
        simp only [Fin.sum_univ_two, M, h0] at hi
        norm_num at hi
        rw [Fin.sum_univ_two] at hsum heq
        rw [hp.1, hp.2, h0] at heq
        simp only [φ, Bool.false_eq_true, ite_false] at heq
        norm_num at heq
        have hξ : ξ 0 = 1 / 2 ∧ ξ 1 = 1 / 2 := ⟨by linarith, by linarith⟩
        rw [hξ.1, hξ.2] at heq
        have : r * (5 - 4 * γ) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · linarith
      · rintro rfl
        refine ⟨![1 / 2, 1 / 2], fun s => by fin_cases s <;> norm_num, by norm_num, fun y => ?_, ?_⟩
        · fin_cases y <;> simp [Fin.sum_univ_two, M, h0]
        · rw [Fin.sum_univ_two, hp.1, hp.2, h0]
          simp
    · simp only [ite_true]
      constructor
      · rintro ⟨ξ, -, hsum, hinv, heq⟩
        have hi := hinv 1
        simp only [Fin.sum_univ_two, M, h0] at hi
        norm_num at hi
        rw [Fin.sum_univ_two] at hsum heq
        rw [hp.1, hp.2, h0] at heq
        simp only [φ, ite_true] at heq
        norm_num at heq
        have hξ : ξ 0 = 1 := by linarith
        rw [hξ, ← hi] at heq
        field_simp
        linarith
      · rintro rfl
        refine ⟨![1, 0], fun s => by fin_cases s <;> norm_num, by norm_num, fun y => ?_, ?_⟩
        · fin_cases y <;> simp [Fin.sum_univ_two, M, h0]
        · rw [Fin.sum_univ_two, hp.1, hp.2, h0]
          simp only [φ, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp
          ring
  -- The greedy policies.
  have hgreedy : ∀ μ r, policyBellman M γ μ (fun s => φ s * r) = bellman M γ (fun s => φ s * r) →
      (r = 0 → μ 0 = true) ∧ (r = b / (1 - γ) → μ 0 = false) := by
    intro μ r h
    have h0 := congrFun h 0
    rw [(hpol μ _).1, (hbel _).1] at h0
    simp only [φ] at h0
    norm_num at h0
    constructor
    · rintro rfl
      by_contra hμ
      simp only [Bool.not_eq_true] at hμ
      simp only [hμ, Bool.false_eq_true, ite_false] at h0
      norm_num at h0
      linarith [le_max_left b (0 : ℝ)]
    · rintro rfl
      by_contra hμ
      simp only [Bool.not_eq_false] at hμ
      simp only [hμ, ite_true] at h0
      have hlt : b + γ * (b / (1 - γ)) < γ * (2 * (b / (1 - γ))) := by
        rw [show b + γ * (b / (1 - γ)) = b / (1 - γ) by field_simp; ring]
        rw [show γ * (2 * (b / (1 - γ))) = 2 * γ * (b / (1 - γ)) by ring]
        have hpos : 0 < b / (1 - γ) := div_pos hb h1γ
        nlinarith
      rw [max_eq_right hlt.le] at h0
      linarith
  refine ⟨heval, hgreedy, fun μ r hev hgr k => ?_, ?_, fun μ hμ => ?_, fun μ hμ => ?_⟩
  · have hr := (heval _ _).1 (hev k)
    cases h : μ k 0
    · simp only [h, Bool.false_eq_true, ite_false] at hr
      simpa using (hgreedy _ _ (hgr k)).1 hr
    · simp only [h, ite_true] at hr
      simpa using (hgreedy _ _ (hgr k)).2 hr
  · funext s
    fin_cases s
    · simp only [Fin.zero_eta]
      rw [(hbel _).1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e : b + γ * (b / (1 - γ)) = b / (1 - γ) := by field_simp; ring
      rw [e, max_eq_left]
      rw [show γ * (γ * b / (1 - γ)) = γ ^ 2 * (b / (1 - γ)) by ring]
      have hpos : 0 < b / (1 - γ) := div_pos hb h1γ
      nlinarith
    · simp only [Fin.mk_one]
      rw [(hbel _).2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · funext s
    fin_cases s
    · simp only [Fin.zero_eta]
      rw [(hpol μ _).1, hμ]
      simp only [ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    · simp only [Fin.mk_one]
      rw [(hpol μ _).2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · funext s
    fin_cases s
    · simp only [Fin.zero_eta]
      rw [(hpol μ _).1, hμ]
      simp
    · simp only [Fin.mk_one]
      rw [(hpol μ _).2]
      simp

end Cslib.Algorithms.Lean.MarkovDecision
