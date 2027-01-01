/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference

/-!
# A sharper occupancy shift and conservative policy iteration bound

For a finite stochastic Markov decision process, a discount `0 ≤ γ < 1`, stochastic policies `π`
and `π'` and their mixture `π_α = (1 - α) π + α π'` with `0 ≤ α ≤ 1` (`mix`), the discounted
occupancies of `π_α` and `π` from a state `s₀` differ, against a function `f` with `|f| ≤ C`, by
at most `2 α γ C / (1 - γ (1 - α))`. With the performance difference lemma this gives the
conservative policy iteration bound with the penalty `2 α² γ ε / ((1 - γ) (1 - γ (1 - α)))`.

Main's occupancy bound for mixtures (AJKS Lemma 14.1) and `cpi_improvement` (AJKS Theorem 14.2)
have `1 - γ` where these bounds have `1 - γ (1 - α)`, so main's bounds follow from these. The
ratio of the new penalty to main's is `(1 - γ) / (1 - γ (1 - α))`, which tends to `1` as `α`
goes to `0` and equals `1 - γ` at `α = 1`.

## Main statements

* `cpi_improvement_sharp`: the occupancy shift bound and the improvement bound.

## Implementation notes

Let `W` and `W_α` be the values of the reward `f` under `π` and `π_α`. Since
`P^{π_α} = (1 - α) P^π + α P^{π'}` (`policyKernel_mix`), the difference `W_α - W` solves the
Bellman equation of the transitions `P^π` at the smaller discount `γ (1 - α)`, with the reward
`γ α (P^{π'} W_α - P^π W)`, which is at most `2 γ α C / (1 - γ)` in absolute value. So
`|W_α - W| ≤ 2 γ α C / ((1 - γ) (1 - γ (1 - α)))` (`eq_mrpValue`, `abs_mrpValue_le`), and the
occupancy gap is `1 - γ` times `(W_α - W)(s₀)` (`sum_visitation_mul`).

## References

* S. Kakade, J. Langford, *Approximately Optimal Approximate Reinforcement Learning*, ICML 2002,
  Theorem 4.1 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : MDP S A ℝ} {γ : ℝ}

-- A row of a stochastic matrix averages a function bounded by `B` to a number bounded by `B`.
private theorem abs_sum_row_mul_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {W : S → ℝ} {B : ℝ} (hW : ∀ s, |W s| ≤ B) (s : S) : |∑ s', P s s' * W s'| ≤ B := by
  calc |∑ s', P s s' * W s'| ≤ ∑ s', |P s s' * W s'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', P s s' * B := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
        exact mul_le_mul_of_nonneg_left (hW s') (nonneg_of_mem_rowStochastic hP)
    _ = B := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP s, one_mul]

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
include hM hγ0 hγ1

-- The occupancy shift of the mixture, with the denominator `1 - γ (1 - α)`.
private theorem abs_sum_occupancy_mix_gap_le (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π π' : StochasticPolicy S A) {f : S → ℝ} {C : ℝ} (hf : ∀ s, |f s| ≤ C) (s₀ : S) :
    |∑ s, (occupancy hM hγ0 hγ1 (mix α hα0 hα1 π π') s₀ s - occupancy hM hγ0 hγ1 π s₀ s) * f s|
      ≤ 2 * α * γ * C / (1 - γ * (1 - α)) := by
  set πα := mix α hα0 hα1 π π'
  set P := policyKernel M π
  set Pα := policyKernel M πα
  set P' := policyKernel M π'
  have hP := policyKernel_mem hM π
  have hPα := policyKernel_mem hM πα
  have hP' := policyKernel_mem hM π'
  set W := mrpValue P hP hγ0 hγ1 f
  set Wα := mrpValue Pα hPα hγ0 hγ1 f
  have h1γ : 0 < 1 - γ := by linarith
  have hβ0 : 0 ≤ γ * (1 - α) := mul_nonneg hγ0 (by linarith)
  have hβ1 : γ * (1 - α) < 1 := by nlinarith
  have hW : ∀ s, |W s| ≤ C / (1 - γ) := abs_mrpValue_le hP hγ0 hγ1 hf
  have hWα : ∀ s, |Wα s| ≤ C / (1 - γ) := abs_mrpValue_le hPα hγ0 hγ1 hf
  -- the occupancy gap is `(1 - γ) (Wα - W)(s₀)`
  have hgap : ∑ s, (occupancy hM hγ0 hγ1 πα s₀ s - occupancy hM hγ0 hγ1 π s₀ s) * f s =
      (1 - γ) * (Wα s₀ - W s₀) := by
    simp only [sub_mul, Finset.sum_sub_distrib, occupancy]
    rw [sum_visitation_mul, sum_visitation_mul]
    ring
  -- `Wα - W` is the value under `P` at discount `γ (1 - α)` of `h = γ α (P' Wα - P W)`
  set h : S → ℝ := fun s => γ * α * (∑ s', P' s s' * Wα s' - ∑ s', P s s' * W s')
  have hD : Wα - W = mrpValue P hP hβ0 hβ1 h := by
    refine eq_mrpValue hP hβ0 hβ1 fun s => ?_
    have eα : Wα s = f s + γ * ∑ s', Pα s s' * Wα s' := mrpValue_eq hPα hγ0 hγ1 f s
    have e : W s = f s + γ * ∑ s', P s s' * W s' := mrpValue_eq hP hγ0 hγ1 f s
    have hk : ∀ s', Pα s s' = (1 - α) * P s s' + α * P' s s' :=
      policyKernel_mix α hα0 hα1 π π' s
    have s1 : ∑ x, P s x * (Wα x - W x) = ∑ x, P s x * Wα x - ∑ x, P s x * W x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have s2 : ∑ x, Pα s x * Wα x =
        (1 - α) * ∑ x, P s x * Wα x + α * ∑ x, P' s x * Wα x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hk x]; ring
    simp only [Pi.sub_apply, h]
    linear_combination eα - e - γ * (1 - α) * s1 + γ * s2
  have hh : ∀ s, |h s| ≤ γ * α * (2 * (C / (1 - γ))) := by
    intro s
    have hsum : |∑ s', P' s s' * Wα s' - ∑ s', P s s' * W s'| ≤ 2 * (C / (1 - γ)) := by
      calc |∑ s', P' s s' * Wα s' - ∑ s', P s s' * W s'|
          ≤ |∑ s', P' s s' * Wα s'| + |∑ s', P s s' * W s'| := abs_sub _ _
        _ ≤ C / (1 - γ) + C / (1 - γ) :=
            add_le_add (abs_sum_row_mul_le hP' hWα s) (abs_sum_row_mul_le hP hW s)
        _ = 2 * (C / (1 - γ)) := by ring
    simp only [h, abs_mul, abs_of_nonneg hγ0, abs_of_nonneg hα0]
    exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hγ0 hα0)
  have hDs := abs_mrpValue_le hP hβ0 hβ1 hh s₀
  rw [← hD, Pi.sub_apply] at hDs
  rw [hgap, abs_mul, abs_of_pos h1γ]
  have hβ : 0 < 1 - γ * (1 - α) := by linarith
  calc (1 - γ) * |Wα s₀ - W s₀|
      ≤ (1 - γ) * (γ * α * (2 * (C / (1 - γ))) / (1 - γ * (1 - α))) :=
        mul_le_mul_of_nonneg_left hDs h1γ.le
    _ = 2 * α * γ * C / (1 - γ * (1 - α)) := by
        field_simp

/-- **A sharper occupancy shift and conservative policy iteration bound.** Let $M$ be a Markov
decision process with finite sets of states $S$ and actions $A$, real rewards $r(s, a)$ and
transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and let
$0 \le \gamma < 1$. For a stochastic policy $\nu$, let $V^\nu(s)$ be the expected discounted sum
of rewards from the state $s$ under $\nu$,
$Q^\nu(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\nu(s')$ its action value,
$A^\nu(s, a) = Q^\nu(s, a) - V^\nu(s)$ its advantage, and
$d^\nu_{s_0}(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr^\nu(s_t = s \mid s_0)$ its discounted
occupancy from the state $s_0$. Let $\pi$ and $\pi'$ be stochastic policies, let
$0 \le \alpha \le 1$, and let $\pi_\alpha = (1 - \alpha)\pi + \alpha\pi'$ be their mixture, so
that $\pi_\alpha(a \mid s) = (1 - \alpha)\pi(a \mid s) + \alpha\pi'(a \mid s)$. Then, for every
state $s_0$:

1. for every function $f$ on $S$ and every real $C$ with $\lvert f(s) \rvert \le C$ for every
   state $s$,
   $\bigl\lvert \sum_s \bigl(d^{\pi_\alpha}_{s_0}(s) - d^\pi_{s_0}(s)\bigr) f(s) \bigr\rvert
   \le \frac{2\alpha\gamma C}{1 - \gamma(1 - \alpha)}$;
2. for every real $\varepsilon$ with
   $\bigl\lvert \sum_a \pi'(a \mid s)\, A^\pi(s, a) \bigr\rvert \le \varepsilon$ for every state
   $s$,
   $V^{\pi_\alpha}(s_0) - V^\pi(s_0) \ge \frac{\alpha}{1 - \gamma}\, \mathbb{A} -
   \frac{2\alpha^2\gamma\varepsilon}{(1 - \gamma)(1 - \gamma(1 - \alpha))}$, where
   $\mathbb{A} = \sum_s d^\pi_{s_0}(s) \sum_a \pi'(a \mid s)\, A^\pi(s, a)$.

Source: derived here, except for item 2, which is S. Kakade, J. Langford, *Approximately Optimal
Approximate Reinforcement Learning*, ICML 2002, Theorem 4.1 (not read; unverified). -/
theorem cpi_improvement_sharp (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π π' : StochasticPolicy S A) (s₀ : S) :
    (∀ (f : S → ℝ) (C : ℝ), (∀ s, |f s| ≤ C) →
      |∑ s, (occupancy hM hγ0 hγ1 (mix α hα0 hα1 π π') s₀ s - occupancy hM hγ0 hγ1 π s₀ s) *
        f s| ≤ 2 * α * γ * C / (1 - γ * (1 - α))) ∧
    ∀ ε : ℝ, (∀ s, |∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a| ≤ ε) →
      α / (1 - γ) * ∑ s, occupancy hM hγ0 hγ1 π s₀ s *
          ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a -
        2 * α ^ 2 * γ * ε / ((1 - γ) * (1 - γ * (1 - α))) ≤
      stochValue M γ hM hγ0 hγ1 (mix α hα0 hα1 π π') s₀ - stochValue M γ hM hγ0 hγ1 π s₀ := by
  refine ⟨fun f C hf => abs_sum_occupancy_mix_gap_le hM hγ0 hγ1 α hα0 hα1 π π' hf s₀,
    fun ε hε => ?_⟩
  set g : S → ℝ := fun s => ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a
  set d := occupancy hM hγ0 hγ1 π s₀
  set dα := occupancy hM hγ0 hγ1 (mix α hα0 hα1 π π') s₀
  have h1γ : 0 < 1 - γ := by linarith
  have hβ : 0 < 1 - γ * (1 - α) := by nlinarith
  rw [performance_difference hM hγ0 hγ1 π (mix α hα0 hα1 π π') s₀]
  simp_rw [sum_mix_prob_mul_advantage hM hγ0 hγ1 α hα0 hα1 π π']
  -- the new occupancy average is the old one plus the occupancy gap
  have hsplit : ∑ s, dα s * (α * g s) =
      α * ∑ s, d s * g s + α * ∑ s, (dα s - d s) * g s := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hgap := abs_sum_occupancy_mix_gap_le hM hγ0 hγ1 α hα0 hα1 π π' hε s₀
  have hY : -(2 * α * γ * ε / (1 - γ * (1 - α))) ≤ ∑ s, (dα s - d s) * g s :=
    neg_le_of_abs_le hgap
  have key : α / (1 - γ) * ∑ s, d s * g s -
      2 * α ^ 2 * γ * ε / ((1 - γ) * (1 - γ * (1 - α))) =
      (1 - γ)⁻¹ * (α * ∑ s, d s * g s + α * -(2 * α * γ * ε / (1 - γ * (1 - α)))) := by
    field_simp
    ring
  rw [hsplit, key]
  exact mul_le_mul_of_nonneg_left ((add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left hY hα0))
    (inv_nonneg.2 h1γ.le)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
