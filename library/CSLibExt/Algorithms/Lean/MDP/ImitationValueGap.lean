/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import MathlibExt.Probability.MarkovMixing
import MathlibExt.InformationTheory.Pinsker

/-!
# The value lost by imitating a policy

For a finite discounted Markov decision process, an expert `πe` and a learner `π`, both
stationary and stochastic, and weights `ρ` on the states, write `V(ρ) = ∑ s₀, ρ s₀ * V s₀` and
`d^π_ρ s = ∑ s₀, ρ s₀ * occupancy π s₀ s`. `stochValue_sub_imitation` writes
`V^{πe}(ρ) - V^π(ρ)` exactly with `d^{πe}_ρ` and `Q^π`, and with `d^π_ρ` and `Q^{πe}`, and bounds
it, for `ρ ≥ 0`, by `sp r * ε / (1 - γ)²` and by `u * ε' / (1 - γ)`, where `ε` and `ε'` average
the total variation distance `tvDist (πe s) (π s)` under `d^{πe}_ρ` and `d^π_ρ`, and `u` is the
largest span of `Q^{πe}(s, ·)`, at most `sp r / (1 - γ)`. For nonnegative `ρ` and a learner whose
support contains the expert's at every state of positive expert occupancy,
`tvDist_imitation_le_sqrt` bounds `ε` by `√(W K / 2)`, where `W` is the sum of `ρ` and `K` sums,
with the weights `d^{πe}_ρ`, the relative entropies of `πe` to `π` at the states: the log-loss of
behavior cloning summed with these weights, minus the entropy of `πe` summed in the same way.

The identities are the performance difference lemma of Agarwal, Jiang, Kakade and Sun (Lemma 1.16).
The first bound is the inequality in the proof of their Theorem 15.3, with a smaller constant; its
finite-horizon form is Theorem 2.1 of Ross and Bagnell (2010). The second bound is the discounted
form of Theorem 2.2 of Ross, Gordon and Bagnell (2011). In the bound with the relative entropy, the
step from `ε` to the average of the squared distances is in the same proof of Agarwal, Jiang,
Kakade and Sun; the step at each state of positive expert occupancy is Pinsker's inequality.

## Implementation notes

The identities are `performance_difference_initial` in both directions, with
`∑ a, π'(a | s) A^π(s, a) = ∑ a, (π'(a | s) - π(a | s)) Q^π(s, a)`. The bounds use
`|∑ a, (p a - q a) f a| ≤ tvDist p q * (max f - min f)` for weights with equal sums, and
`min r / (1 - γ) ≤ Q^π ≤ max r / (1 - γ)` (`mrpValue_mono`, `mrpValue_const`). The bound with the
relative entropy is Pinsker's inequality at each state (`csiszar_kullback_pinsker_of_support`)
followed by the Cauchy–Schwarz inequality with the weights `d^{πe}_ρ`.

## References

* A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 1.16, and Theorem 15.3 with its
  proof, p. 156 (not read; unverified).
* S. Ross and J. A. Bagnell, *Efficient Reductions for Imitation Learning*, Proceedings of the
  Thirteenth International Conference on Artificial Intelligence and Statistics, PMLR 9,
  661–668, 2010, Theorem 2.1, p. 662 (not read; unverified).
* S. Ross, G. Gordon and J. A. Bagnell, *A Reduction of Imitation Learning and Structured
  Prediction to No-Regret Online Learning*, Proceedings of the Fourteenth International Conference
  on Artificial Intelligence and Statistics, PMLR 15, 627–635, 2011, Theorem 2.2, p. 629 (not
  read; unverified).
* M. S. Pinsker, Information and Information Stability of Random Variables and Processes (1960;
  English translation 1964), with I. Csiszar, Information-type measures of difference of
  probability distributions and indirect observations, Studia Sci. Math. Hungar. 2 (1967),
  299-318 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset StochasticPolicy MathlibExt.Probability.MarkovMixing

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [DecidableEq S] in
/-- A weighted average with nonnegative weights summing to one lies between the bounds of the
averaged function. -/
private theorem sum_mul_mem {ι : Type*} [Fintype ι] {w f : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {lo hi : ℝ} (hf : ∀ i, lo ≤ f i ∧ f i ≤ hi) :
    lo ≤ ∑ i, w i * f i ∧ ∑ i, w i * f i ≤ hi := by
  constructor
  · calc lo = ∑ i, w i * lo := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * f i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hf i).1 (hw0 i)
  · calc ∑ i, w i * f i ≤ ∑ i, w i * hi := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hf i).2 (hw0 i)
      _ = hi := by rw [← Finset.sum_mul, hw1, one_mul]

omit [Fintype S] [DecidableEq S] in
/-- The gap between the averages of a function under two weight vectors with equal sums is at
most their total variation distance times the span of the function. -/
private theorem abs_sum_sub_mul_le {p q f : A → ℝ} (hpq : ∑ a, p a = ∑ a, q a) {lo hi : ℝ}
    (hf : ∀ a, lo ≤ f a ∧ f a ≤ hi) : |∑ a, (p a - q a) * f a| ≤ tvDist p q * (hi - lo) := by
  have hc : ∑ a, (p a - q a) * f a = ∑ a, (p a - q a) * (f a - (hi + lo) / 2) := by
    have h0 : ∑ a, (p a - q a) * ((hi + lo) / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hpq, sub_self, zero_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
  rw [hc, tvDist_eq_sum_abs_sub_div_two]
  calc |∑ a, (p a - q a) * (f a - (hi + lo) / 2)|
      ≤ ∑ a, |p a - q a| * ((hi - lo) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor <;> linarith [(hf a).1, (hf a).2]
    _ = (∑ a, |p a - q a|) / 2 * (hi - lo) := by rw [← Finset.sum_mul]; ring

include hM hγ0 hγ1 in
/-- The action values lie between the smallest and the largest reward divided by `1 - γ`. -/
private theorem stochQValue_mem (π : StochasticPolicy S A) (s : S) (a : A) :
    (⨅ s, ⨅ a, M.reward s a) / (1 - γ) ≤ stochQValue hM hγ0 hγ1 π s a ∧
      stochQValue hM hγ0 hγ1 π s a ≤ (⨆ s, ⨆ a, M.reward s a) / (1 - γ) := by
  set R := ⨆ s, ⨆ a, M.reward s a
  set m := ⨅ s, ⨅ a, M.reward s a
  have h1γ : (1 - γ) ≠ 0 := by linarith
  have hr : ∀ s a, m ≤ M.reward s a ∧ M.reward s a ≤ R := fun s a =>
    ⟨(ciInf_le (Finite.bddBelow_range fun s => ⨅ a, M.reward s a) s).trans
        (ciInf_le (Finite.bddBelow_range (M.reward s)) a),
      (le_ciSup (Finite.bddAbove_range (M.reward s)) a).trans
        (le_ciSup (Finite.bddAbove_range fun s => ⨆ a, M.reward s a) s)⟩
  have hP := policyKernel_mem hM π
  have hc : ∀ s, m ≤ policyReward M π s ∧ policyReward M π s ≤ R := fun s =>
    sum_mul_mem (ι := A) (w := π.prob s) (f := M.reward s) (π.prob_nonneg s) (π.sum_prob s) (hr s)
  have hV : ∀ s', m / (1 - γ) ≤ stochValue M γ hM hγ0 hγ1 π s' ∧
      stochValue M γ hM hγ0 hγ1 π s' ≤ R / (1 - γ) := fun s' => by
    have h1 := mrpValue_mono hP hγ0 hγ1 (c := fun _ => m) (d := policyReward M π)
      (fun s => (hc s).1) s'
    have h2 := mrpValue_mono hP hγ0 hγ1 (c := policyReward M π) (d := fun _ => R)
      (fun s => (hc s).2) s'
    rw [mrpValue_const] at h1 h2
    exact ⟨h1, h2⟩
  have hPV := sum_mul_mem (hM.1 s a) (hM.2 s a) hV
  have e : ∀ x : ℝ, x + γ * (x / (1 - γ)) = x / (1 - γ) := fun x => by field_simp; ring
  simp only [stochQValue, qValue]
  constructor
  · nlinarith [e m, (hr s a).1, mul_le_mul_of_nonneg_left hPV.1 hγ0]
  · nlinarith [e R, (hr s a).2, mul_le_mul_of_nonneg_left hPV.2 hγ0]

include hM hγ0 hγ1 in
/-- The value gap with the occupancy of one policy and the action values of the other. -/
private theorem stochValue_sub_eq (π₁ π₂ : StochasticPolicy S A) (ρ : S → ℝ) :
    ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π₂ s₀ - ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π₁ s₀ =
      (1 - γ)⁻¹ * ∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 π₂ s₀ s) *
        ∑ a, (π₂.prob s a - π₁.prob s a) * stochQValue hM hγ0 hγ1 π₁ s a := by
  rw [performance_difference_initial]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hV := stochValue_eq hM hγ0 hγ1 π₁ s
  simp only [advantage, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, π₂.sum_prob,
    one_mul]
  rw [hV]
  rfl

include hM hγ0 hγ1 in
/-- **The value lost by imitating a policy.** Let $M$ be a Markov decision process with finite
sets of states $S$ and actions $A$, real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. For a
stationary policy $\pi$, which may choose its actions at random with probabilities
$\pi(a \mid s)$, let $V^\pi$ be its value with discount $\gamma$ and
$Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action value. For a function
$\rho : S \to \mathbb{R}$ write $V^\pi(\rho) = \sum_{s_0} \rho(s_0) V^\pi(s_0)$ and
$d^\pi_\rho(s) = \sum_{s_0} \rho(s_0) d^\pi_{s_0}(s)$, where
$d^\pi_{s_0}(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr(S_t = s)$ is the discounted occupancy
of $s$ when $\pi$ is played from $s_0$. Write
$\mathrm{TV}(p, q) = \frac{1}{2} \sum_a |p(a) - q(a)|$. Let $\pi_e$ and $\pi$ be stationary
policies, the expert and the learner. Then:

1. $V^{\pi_e}(\rho) - V^\pi(\rho)$ equals both
   $\frac{1}{1 - \gamma} \sum_s d^{\pi_e}_\rho(s) \sum_a (\pi_e(a \mid s) - \pi(a \mid s))
   Q^\pi(s, a)$ and
   $\frac{1}{1 - \gamma} \sum_s d^{\pi}_\rho(s) \sum_a (\pi_e(a \mid s) - \pi(a \mid s))
   Q^{\pi_e}(s, a)$;
2. if $\rho \ge 0$, then $|V^{\pi_e}(\rho) - V^\pi(\rho)| \le
   (\overline r - \underline r) \, \varepsilon / (1 - \gamma)^2$, where $\overline r$ and
   $\underline r$ are the largest and smallest rewards and
   $\varepsilon = \sum_s d^{\pi_e}_\rho(s) \, \mathrm{TV}(\pi_e(\cdot \mid s), \pi(\cdot \mid s))$;
3. if $\rho \ge 0$, then $|V^{\pi_e}(\rho) - V^\pi(\rho)| \le u \, \varepsilon' / (1 - \gamma)$,
   where $\varepsilon' = \sum_s d^{\pi}_\rho(s) \,
   \mathrm{TV}(\pi_e(\cdot \mid s), \pi(\cdot \mid s))$ and $u$ is the largest, over the states
   $s$, of $\max_a Q^{\pi_e}(s, a) - \min_a Q^{\pi_e}(s, a)$; moreover
   $u \le (\overline r - \underline r) / (1 - \gamma)$.

Source: item 1 is the performance difference lemma, A. Agarwal, N. Jiang, S. M. Kakade, W. Sun,
*Reinforcement Learning: Theory and Algorithms*,
https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 1.16 (not read; unverified), written
with action values and applied in both directions. Item 2 is the inequality in the proof of Theorem
15.3 of the same book, p. 156 (not read; unverified), there with the constant $2$ for rewards in
$[0, 1]$; its finite-horizon form is Theorem 2.1, p. 662, of S. Ross and J. A. Bagnell, *Efficient
Reductions for Imitation Learning*, Proceedings of the Thirteenth International Conference on
Artificial Intelligence and Statistics, PMLR 9, 661–668, 2010 (not read; unverified). Item 3 is the
discounted form of Theorem 2.2, p. 629, of S. Ross, G. Gordon and J. A. Bagnell, *A Reduction of
Imitation Learning and Structured Prediction to No-Regret Online Learning*, Proceedings of the
Fourteenth International Conference on Artificial Intelligence and Statistics, PMLR 15, 627–635,
2011 (not read; unverified), which bounds the cost of the learner by that of the expert plus $u T
\varepsilon$ over a horizon $T$, with the same $u$. Derived here: the discounted form of item 3, the
forms of items 2 and 3 for stochastic policies and real rewards, the constant $\overline r -
\underline r$ in item 2, obtained by centring the action values, and the bound on $u$. -/
theorem stochValue_sub_imitation (πe π : StochasticPolicy S A) (ρ : S → ℝ) :
    (∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 πe s₀ -
        ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π s₀ =
      (1 - γ)⁻¹ * ∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 πe s₀ s) *
        ∑ a, (πe.prob s a - π.prob s a) * stochQValue hM hγ0 hγ1 π s a ∧
    ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 πe s₀ -
        ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π s₀ =
      (1 - γ)⁻¹ * ∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 π s₀ s) *
        ∑ a, (πe.prob s a - π.prob s a) * stochQValue hM hγ0 hγ1 πe s a) ∧
    ((∀ s, 0 ≤ ρ s) →
      |∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 πe s₀ -
          ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π s₀| ≤
        ((⨆ s, ⨆ a, M.reward s a) - ⨅ s, ⨅ a, M.reward s a) *
          (∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 πe s₀ s) * tvDist (πe.prob s) (π.prob s)) /
            (1 - γ) ^ 2 ∧
      |∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 πe s₀ -
          ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π s₀| ≤
        (⨆ s, ((⨆ a, stochQValue hM hγ0 hγ1 πe s a) - ⨅ a, stochQValue hM hγ0 hγ1 πe s a)) *
          (∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 π s₀ s) * tvDist (πe.prob s) (π.prob s)) /
            (1 - γ)) ∧
    (⨆ s, ((⨆ a, stochQValue hM hγ0 hγ1 πe s a) - ⨅ a, stochQValue hM hγ0 hγ1 πe s a)) ≤
      ((⨆ s, ⨆ a, M.reward s a) - ⨅ s, ⨅ a, M.reward s a) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have e1 := stochValue_sub_eq hM hγ0 hγ1 π πe ρ
  have e2 : ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 πe s₀ -
      ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π s₀ =
        (1 - γ)⁻¹ * ∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 π s₀ s) *
          ∑ a, (πe.prob s a - π.prob s a) * stochQValue hM hγ0 hγ1 πe s a := by
    have h := stochValue_sub_eq hM hγ0 hγ1 πe π ρ
    have hneg : ∀ s, ∑ a, (π.prob s a - πe.prob s a) * stochQValue hM hγ0 hγ1 πe s a =
        -∑ a, (πe.prob s a - π.prob s a) * stochQValue hM hγ0 hγ1 πe s a := fun s => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [hneg, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  refine ⟨⟨e1, e2⟩, fun hρ => ?_, ?_⟩
  swap
  · -- The action values of the expert span at most the rewards' span divided by `1 - γ`.
    rcases isEmpty_or_nonempty S with hS | hS
    · simp
    · refine ciSup_le fun s => ?_
      have : Nonempty A := by
        by_contra hA
        have := πe.sum_prob s
        simp [not_nonempty_iff.1 hA] at this
      have h1 : (⨆ a, stochQValue hM hγ0 hγ1 πe s a) ≤ (⨆ s, ⨆ a, M.reward s a) / (1 - γ) :=
        ciSup_le fun a => (stochQValue_mem hM hγ0 hγ1 πe s a).2
      have h2 : (⨅ s, ⨅ a, M.reward s a) / (1 - γ) ≤ ⨅ a, stochQValue hM hγ0 hγ1 πe s a :=
        le_ciInf fun a => (stochQValue_mem hM hγ0 hγ1 πe s a).1
      rw [sub_div]
      linarith
  -- A gap `(1 - γ)⁻¹ ∑ s, d s * g s` with `d ≥ 0` and `|g s| ≤ t s * c` is at most
  -- `c * ∑ s, d s * t s / (1 - γ)`.
  have key : ∀ (d g t : S → ℝ) (c : ℝ), (∀ s, 0 ≤ d s) → (∀ s, |g s| ≤ t s * c) →
      |(1 - γ)⁻¹ * ∑ s, d s * g s| ≤ c * (∑ s, d s * t s) / (1 - γ) := by
    intro d g t c hd hg
    have h1 : |∑ s, d s * g s| ≤ ∑ s, d s * (t s * c) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by
        rw [abs_mul, abs_of_nonneg (hd s)]
        exact mul_le_mul_of_nonneg_left (hg s) (hd s))
    have h2 : ∑ s, d s * (t s * c) = c * ∑ s, d s * t s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [abs_mul, abs_of_pos (inv_pos.2 h1γ), div_eq_inv_mul, ← h2]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h1γ.le)
  have hd : ∀ (π' : StochasticPolicy S A) s, 0 ≤ ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 π' s₀ s :=
    fun π' s => Finset.sum_nonneg fun s₀ _ =>
      mul_nonneg (hρ s₀) (occupancy_nonneg hM hγ0 hγ1 π' s₀ s)
  have hpq : ∀ s, ∑ a, πe.prob s a = ∑ a, π.prob s a := fun s => by
    rw [πe.sum_prob, π.sum_prob]
  constructor
  · rw [e1]
    refine (key _ _ _ (((⨆ s, ⨆ a, M.reward s a) - ⨅ s, ⨅ a, M.reward s a) / (1 - γ))
      (hd πe) (fun s => ?_)).trans (le_of_eq (by field_simp))
    refine (abs_sum_sub_mul_le (hpq s) (stochQValue_mem hM hγ0 hγ1 π s)).trans (le_of_eq ?_)
    field_simp
  · rw [e2]
    refine key _ _ _ _ (hd π) fun s => ?_
    refine (abs_sum_sub_mul_le (hpq s) (fun a =>
      ⟨ciInf_le (Finite.bddBelow_range _) a, le_ciSup (Finite.bddAbove_range _) a⟩)).trans ?_
    refine mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range
      fun s => (⨆ a, stochQValue hM hγ0 hγ1 πe s a) - ⨅ a, stochQValue hM hγ0 hγ1 πe s a) s) ?_
    rw [tvDist_eq_sum_abs_sub_div_two]
    exact div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) zero_le_two

include hM hγ0 hγ1 in
/-- **Behavior cloning: the imitation error and the relative entropy.** Let $M$ be a Markov
decision process with finite sets of states $S$ and actions $A$, real rewards $r(s, a)$ and
transition probabilities that are nonnegative and sum to $1$ over the next state, and let
$0 \le \gamma < 1$. Let $\pi_e$ and $\pi$ be stationary policies, which may choose their actions
at random with probabilities $\pi_e(a \mid s)$ and $\pi(a \mid s)$, with values $V^{\pi_e}$ and
$V^\pi$ with discount $\gamma$, and let $\rho : S \to [0, \infty)$ have the sum
$W = \sum_{s_0} \rho(s_0)$, so that $W = 1$ for a probability vector. Write
$V(\rho) = \sum_{s_0} \rho(s_0) V(s_0)$ and
$d^{\pi_e}_\rho(s) = \sum_{s_0} \rho(s_0) d^{\pi_e}_{s_0}(s)$, where
$d^{\pi_e}_{s_0}(s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr(S_t = s)$ is the discounted
occupancy of $s$ when $\pi_e$ is played from $s_0$. Suppose that for every state $s$ with
$d^{\pi_e}_\rho(s) > 0$ and every action $a$, $\pi(a \mid s) = 0$ implies $\pi_e(a \mid s) = 0$.
Let
$$\varepsilon = \sum_s d^{\pi_e}_\rho(s) \, \frac{1}{2} \sum_a |\pi_e(a \mid s) - \pi(a \mid s)|,
\qquad K = \sum_s d^{\pi_e}_\rho(s) \sum_a \pi_e(a \mid s)
\log \frac{\pi_e(a \mid s)}{\pi(a \mid s)},$$
with $0 \log(0 / q) = 0$. Then $\varepsilon \le \sqrt{W K / 2}$, and
$|V^{\pi_e}(\rho) - V^\pi(\rho)| \le (\overline r - \underline r) \sqrt{W K / 2} / (1 - \gamma)^2$,
where $\overline r$ and $\underline r$ are the largest and smallest rewards.

Source: the step $\varepsilon \le \sqrt{W \sum_s d^{\pi_e}_\rho(s) \, \mathrm{TV}_s^2}$, with
$\mathrm{TV}_s = \frac{1}{2} \sum_a |\pi_e(a \mid s) - \pi(a \mid s)|$, is in the proof of Theorem
15.3 of A. Agarwal, N. Jiang, S. M. Kakade, W. Sun, *Reinforcement Learning: Theory and Algorithms*,
https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, p. 156 (not read; unverified); the bound
$\mathrm{TV}_s^2 \le \frac12 \sum_a \pi_e(a \mid s) \log (\pi_e(a \mid s) / \pi(a \mid s))$ at each
state of positive expert occupancy is Pinsker's inequality, M. S. Pinsker, Information and
Information Stability of Random Variables and Processes (1960; English translation 1964), with I.
Csiszar, Information-type measures of difference of probability distributions and indirect
observations, Studia Sci. Math. Hungar. 2 (1967), 299-318 (not read; unverified). Derived here: the
use of Pinsker's inequality at each of these states, which gives $\varepsilon \le \sqrt{W K / 2}$
and the bound on the value gap in terms of $K$. -/
theorem tvDist_imitation_le_sqrt (πe π : StochasticPolicy S A) {ρ : S → ℝ}
    (hρ0 : ∀ s, 0 ≤ ρ s)
    (hac : ∀ s, 0 < ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 πe s₀ s →
      ∀ a, π.prob s a = 0 → πe.prob s a = 0) :
    ∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 πe s₀ s) * tvDist (πe.prob s) (π.prob s) ≤
        √((∑ s, ρ s) * (∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 πe s₀ s) *
          ∑ a, πe.prob s a * Real.log (πe.prob s a / π.prob s a)) / 2) ∧
      |∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 πe s₀ -
          ∑ s₀, ρ s₀ * stochValue M γ hM hγ0 hγ1 π s₀| ≤
        ((⨆ s, ⨆ a, M.reward s a) - ⨅ s, ⨅ a, M.reward s a) *
          √((∑ s, ρ s) * (∑ s, (∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 πe s₀ s) *
            ∑ a, πe.prob s a * Real.log (πe.prob s a / π.prob s a)) / 2) / (1 - γ) ^ 2 := by
  set d : S → ℝ := fun s => ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 πe s₀ s
  set t : S → ℝ := fun s => tvDist (πe.prob s) (π.prob s)
  set K : S → ℝ := fun s => ∑ a, πe.prob s a * Real.log (πe.prob s a / π.prob s a)
  have hd0 : ∀ s, 0 ≤ d s := fun s => Finset.sum_nonneg fun s₀ _ =>
    mul_nonneg (hρ0 s₀) (occupancy_nonneg hM hγ0 hγ1 πe s₀ s)
  have hd1 : ∑ s, d s = ∑ s, ρ s := by
    simp only [d]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, sum_occupancy]
  -- The Cauchy–Schwarz inequality with the weights `d`.
  have hJ : (∑ s, d s * t s) ^ 2 ≤ (∑ s, ρ s) * ∑ s, d s * t s ^ 2 := by
    rw [← hd1]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => hd0 s)
      (fun s _ => mul_nonneg (hd0 s) (sq_nonneg _)) fun s _ => le_of_eq (by ring)
  -- Pinsker's inequality at each visited state.
  have hP : ∀ s, d s * t s ^ 2 ≤ d s * (K s / 2) := fun s => by
    rcases (hd0 s).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (hd0 s)
      have := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support
        (πe.prob s) (π.prob s) (πe.prob_nonneg s) (π.prob_nonneg s) (πe.sum_prob s)
        (π.sum_prob s) (hac s h)
      simp only [t, K, tvDist_eq_sum_abs_sub_div_two]
      nlinarith
  have hε : ∑ s, d s * t s ≤ √((∑ s, ρ s) * (∑ s, d s * K s) / 2) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine hJ.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hP s)
      (Finset.sum_nonneg fun s _ => hρ0 s)).trans (le_of_eq ?_))
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  refine ⟨hε, ?_⟩
  -- The span of the rewards is nonnegative.
  have hsp : 0 ≤ (⨆ s, ⨆ a, M.reward s a) - ⨅ s, ⨅ a, M.reward s a := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
    · simp
    · have hA : Nonempty A := by
        by_contra hA
        have := πe.sum_prob s₀
        simp [not_nonempty_iff.1 hA] at this
      obtain ⟨a₀⟩ := hA
      have h1 := (ciInf_le (Finite.bddBelow_range fun s => ⨅ a, M.reward s a) s₀).trans
        (ciInf_le (Finite.bddBelow_range (M.reward s₀)) a₀)
      have h2 := (le_ciSup (Finite.bddAbove_range (M.reward s₀)) a₀).trans
        (le_ciSup (Finite.bddAbove_range fun s => ⨆ a, M.reward s a) s₀)
      linarith
  have h2 := ((stochValue_sub_imitation hM hγ0 hγ1 πe π ρ).2.1 hρ0).1
  refine h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε hsp) (by positivity))

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
