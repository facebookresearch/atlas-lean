/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.QLearning
public import MathlibExt.GameTheory.StochasticValueIteration

/-!
# Q-learning with a non-expansive summary of the next state, and minimax Q-learning

Tabular Q-learning summarizes the action values of the next state by their maximum. The same
convergence holds for every summary of the next state's action values that is non-expansive in
the maximum norm: the minimum, a weighted average under a fixed policy, the action value of a
fixed policy, or the value of a matrix game. The Q-form operator
`summaryQBellman M γ N Q (s, u) = r(s, u) + γ Σ_y P(y | s, u) N y (Q (y, ·))` is then a
`γ`-contraction in the maximum norm, and the asynchronous stochastic approximation theorem for
such contractions (`ae_tendsto_of_contraction`) applies under the hypotheses of
`ae_tendsto_optimalQ`. As there, the noise is a hypothesis; in Q-learning it is the difference
between the sampled target `r(s, u) + γ N y (Q (y, ·))`, at a sampled next state `y`, and its
conditional mean.

* `ae_tendsto_summaryQBellman`: for a non-expansive summary, the operator has exactly one fixed
  point `Q*`, and the iterates converge to it almost surely.
* `ae_tendsto_minimaxQ`: minimax Q-learning, in which the actions are the pairs of moves of a
  two-player zero-sum stochastic game and the summary is the value of the stage game
  (`pairValue`), converges almost surely to `Q*(s, (i, j)) = r(s, (i, j)) + γ Σ_y P v*(y)`, and
  the values of its stage games converge to Shapley's value `v*` of the game, the fixed point of
  `update`.

The non-expansion of the matrix-game value is `abs_matrixGameValue_sub_le`.

## References

* [M. L. Littman, *Markov games as a framework for multi-agent reinforcement
  learning*][littman1994markov]
* [M. L. Littman and Cs. Szepesvári, *A Generalized Reinforcement-Learning Model: Convergence and
  Applications*][littman1996generalized]
* [Cs. Szepesvári and M. L. Littman, *A Unified Analysis of Value-Function-Based
  Reinforcement-Learning Algorithms*][szepesvari1999unified]
* [J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and
  Q-Learning*][tsitsiklis1994asynchronous]
* L. S. Shapley, [*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953),
  1095–1100 (not read; unverified)
* C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8 (1992),
  279–292 (not read; unverified)
-/

@[expose] public section

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

open Cslib.MachineLearning.StochasticApproximation.Contraction

open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearning

section Summary

variable {S U : Type*} [Fintype S]

-- The Q-form operator in which the action values `u ↦ Q (y, u)` of the next state `y` are
-- summarized by the number `N y (fun u => Q (y, u))`.
@[nolint docBlame]
def summaryQBellman (M : MDP S U ℝ) (γ : ℝ) (N : S → (U → ℝ) → ℝ) (Q : S × U → ℝ) :
    S × U → ℝ :=
  fun p => M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * N y (fun u => Q (y, u))

variable {M : MDP S U ℝ} {γ : ℝ} {N : S → (U → ℝ) → ℝ}

-- Pointwise estimate: if `Q` and `Q'` differ by at most `d` everywhere, their images differ by at
-- most `γ d`.
private theorem abs_summaryQBellman_sub_le (hM : M.Stochastic) (hγ : 0 ≤ γ)
    (hN : ∀ y (q q' : U → ℝ) (d : ℝ), (∀ u, |q u - q' u| ≤ d) → |N y q - N y q'| ≤ d)
    {Q Q' : S × U → ℝ} {d : ℝ} (h : ∀ p, |Q p - Q' p| ≤ d) (p : S × U) :
    |summaryQBellman M γ N Q p - summaryQBellman M γ N Q' p| ≤ γ * d := by
  have e : summaryQBellman M γ N Q p - summaryQBellman M γ N Q' p =
      γ * ∑ y, M.prob p.1 p.2 y *
        (N y (fun u => Q (y, u)) - N y (fun u => Q' (y, u))) := by
    simp only [summaryQBellman, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg hγ]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  calc |∑ y, M.prob p.1 p.2 y * (N y (fun u => Q (y, u)) - N y (fun u => Q' (y, u)))|
      ≤ ∑ y, |M.prob p.1 p.2 y * (N y (fun u => Q (y, u)) - N y (fun u => Q' (y, u)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, M.prob p.1 p.2 y * d := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hM.1 _ _ y)]
        exact mul_le_mul_of_nonneg_left (hN y _ _ d fun u => h (y, u)) (hM.1 _ _ y)
    _ = d := by rw [← Finset.sum_mul, hM.2, one_mul]

-- The operator is continuous when every summary is non-expansive.
private theorem continuous_summaryQBellman [Finite U]
    (hN : ∀ y (q q' : U → ℝ) (d : ℝ), (∀ u, |q u - q' u| ≤ d) → |N y q - N y q'| ≤ d) :
    Continuous (summaryQBellman M γ N) := by
  have := Fintype.ofFinite U
  have hNc : ∀ y, Continuous (N y) := fun y => by
    refine (LipschitzWith.of_dist_le_mul fun q q' => ?_).continuous (K := 1)
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact hN y q q' _ fun u => by rw [← Real.dist_eq]; exact dist_le_pi_dist q q' u
  refine continuous_pi fun p => continuous_const.add (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun y _ => continuous_const.mul ((hNc y).comp ?_)
  exact continuous_pi fun u => continuous_apply (y, u)

end Summary

-- The value of the matrix game whose entry in row `i` and column `j` is `q (i, j)`.
@[nolint docBlame]
noncomputable def pairValue {m n : ℕ} (q : Fin m × Fin n → ℝ) : ℝ :=
  MathlibExt.GameTheory.ZeroSumLP.matrixGameValue (Matrix.of fun i j => q (i, j))

/-- **Q-learning with a non-expansive summary of the next state.** Let $S$ and $U$ be finite
sets of states and actions, $r(s, u)$ real rewards, $P(y \mid s, u) \ge 0$ transition
probabilities with $\sum_y P(y \mid s, u) = 1$, and $0 \le \gamma < 1$. For every state $y$ let
$N_y$ send a function $q$ on the actions to a real number, non-expansively: if
$|q(u) - q'(u)| \le d$ for every action $u$, then $|N_y(q) - N_y(q')| \le d$. Let
$$(FQ)(s, u) = r(s, u) + \gamma \sum_y P(y \mid s, u)\, N_y\bigl(Q(y, \cdot)\bigr).$$
Let $Q_0, Q_1, \dots$ be random functions on the pairs $p = (s, u)$, updated
asynchronously: $Q_{t+1}(p) = Q_t(p) + \alpha_p(t)\bigl((F\tilde Q_p(t))(p) - Q_t(p) +
w_p(t)\bigr)$, where $\tilde Q_p(t)$ reads each entry $p'$ at a time $\tau_{pp'}(t) \le t$ that
tends to infinity almost surely. For a filtration $(\mathcal F_t)$, assume that $Q_0$ is
$\mathcal F_0$-measurable, that the steps $\alpha_p(t)$ and the times $\tau_{pp'}(t)$ are
$\mathcal F_t$-measurable, and that the noise $w_p(t)$ is $\mathcal F_{t+1}$-measurable, has
conditional mean $0$ given $\mathcal F_t$ (its positive and negative parts have the same
conditional expectation) and conditional second moment at most $A + B M_t^2$, where $M_t$ is
the largest $|Q_{t'}(p')|$ with $t' \le t$. Assume also that, almost surely, every step lies in
$[0, 1]$, $\sum_t \alpha_p(t) = \infty$ for every pair $p$, and
$\sum_{t < n} \alpha_p(t)^2 \le C$ for every pair $p$ and every $n$, for constants $A$, $B$ and
$C$. Then $F$ has exactly one fixed point $Q^*$, and almost surely $Q_t$
converges to $Q^*$.

Source: [M. L. Littman and Cs. Szepesvári, *A Generalized Reinforcement-Learning Model:
Convergence and Applications* (Section 2.3 and Section 4.1)][littman1996generalized]
(read: Sections 2 to 4), generalized Q-learning for expected-value models, whose convergence
they derive from their Theorem 1; and [Cs. Szepesvári and M. L. Littman, *A Unified Analysis of
Value-Function-Based Reinforcement-Learning Algorithms* (Section 3.1, Theorem 6, and Section
3.2, the remark after the proof of Theorem 7)][szepesvari1999unified] (read: Sections 2 and 3 in
the author's copy), that the minimum in Q-learning may be replaced by any non-expansion. The
second minimizes costs. Both assume next states sampled from $P$, rewards or costs with finite
conditional variance, and $\sum_t \alpha_p(t)^2 < \infty$, and read current values. Here the
proof applies instead [J. N. Tsitsiklis, *Asynchronous Stochastic Approximation and Q-Learning*
(Section 2, Assumptions 1, 2, 3 and 5 and Theorem 3, pp. 188–189)][tsitsiklis1994asynchronous]
(read: Section 2), whose assumptions are the conditions above, with the noise as a hypothesis
and outdated reads.
For $N_y = \max$ this is the convergence of Q-learning, due to [J. N. Tsitsiklis, *Asynchronous
Stochastic Approximation and Q-Learning* (Section 7: Theorem 3 for the Q-learning map, which gives
the discounted case of Theorem 4(a) once the sampled noise satisfies Assumption 2(d)–(e), in
reward form)][tsitsiklis1994asynchronous], which adapts the Theorem of Section 2 of C. J. C. H.
Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8 (1992), 279–292 (not read;
unverified). -/
theorem ae_tendsto_summaryQBellman {Ω S U : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] [Finite U]
    {M : MDP S U ℝ} {γ : ℝ} {N : S → (U → ℝ) → ℝ} {α w : S × U → ℕ → Ω → ℝ}
    {τ : S × U → S × U → ℕ → Ω → ℕ} {x : ℕ → Ω → S × U → ℝ} {Ae Be Ce : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hN : ∀ y (q q' : U → ℝ) (d : ℝ), (∀ u, |q u - q' u| ≤ d) → |N y q - N y q'| ≤ d)
    (hx : IsAsyncIteration (summaryQBellman M γ N) α w τ x)
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce) :
    ∃ Qstar : S × U → ℝ, summaryQBellman M γ N Qstar = Qstar ∧
      (∀ Q, summaryQBellman M γ N Q = Q → Q = Qstar) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 Qstar) := by
  have := Fintype.ofFinite U
  -- the operator is a `γ`-contraction for the sup distance
  have hcon : ContractingWith γ.toNNReal (summaryQBellman M γ N) := by
    refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
    rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (by positivity)]
    intro p
    rw [Real.dist_eq]
    exact abs_summaryQBellman_sub_le hM hγ0 hN
      (fun q => by rw [← Real.dist_eq]; exact dist_le_pi_dist Q Q' q) p
  set Qstar := ContractingWith.fixedPoint _ hcon
  have hfix : summaryQBellman M γ N Qstar = Qstar := ContractingWith.fixedPoint_isFixedPt hcon
  refine ⟨Qstar, hfix, fun Q hQ => ContractingWith.fixedPoint_unique hcon hQ, ?_⟩
  -- contraction toward `Q*` in the unit-weight maximum norm
  have hF : ∀ Q, weightedMaxNorm (fun _ => 1) (summaryQBellman M γ N Q - Qstar) ≤
      γ * weightedMaxNorm (fun _ => 1) (Q - Qstar) := fun Q => by
    refine weightedMaxNorm_le (fun _ => zero_lt_one)
      (mul_nonneg hγ0 (weightedMaxNorm_nonneg (fun _ => zero_lt_one) _)) fun p => ?_
    have hpt : ∀ q, |Q q - Qstar q| ≤ weightedMaxNorm (fun _ => 1) (Q - Qstar) := fun q => by
      simpa only [Pi.sub_apply, one_mul] using
        abs_le_mul_weightedMaxNorm (fun _ => zero_lt_one) (Q - Qstar) q
    have hb := abs_summaryQBellman_sub_le hM hγ0 hN hpt p
    rw [hfix] at hb
    simpa only [Pi.sub_apply, one_mul] using hb
  exact ae_tendsto_of_contraction hx hτ_le hτ_lim hx0 hw_meas hα_adapted hτ_meas
    (continuous_summaryQBellman hN).measurable hw hα01 hα_div hα_sq (fun _ => one_pos) hγ0 hγ1
    hF

/-- **Minimax Q-learning converges to the value of a zero-sum stochastic game.** Let $S$ be a
finite set of states. At every state the row player chooses one of $m \ge 1$ moves $i$ and the
column player one of $n \ge 1$ moves $j$, the row player receives the real reward $r(s, i, j)$,
and the next state is $y$ with probability $P(y \mid s, i, j)$, where
$\sum_y P(y \mid s, i, j) = 1$; let $0 \le \gamma < 1$. For a function $q$ on the move pairs,
$\operatorname{val}(q)$ is the value of the matrix game with entries $q(i, j)$, in mixed
strategies. Shapley's operator sends a function $v$ on the states to
$(Tv)(s) = \operatorname{val}\bigl(r(s, \cdot) + \gamma \sum_y P(y \mid s, \cdot)\, v(y)\bigr)$.
Minimax Q-learning is Q-learning on the pairs of a state and a move pair, with the next state
summarized by $\operatorname{val}$:
$$(FQ)(s, i, j) = r(s, i, j) + \gamma \sum_y P(y \mid s, i, j)\,
\operatorname{val}\bigl(Q(y, \cdot)\bigr).$$
Let $Q_0, Q_1, \dots$ be random functions on the pairs $p = (s, (i, j))$, updated
asynchronously: $Q_{t+1}(p) = Q_t(p) + \alpha_p(t)\bigl((F\tilde Q_p(t))(p) - Q_t(p) +
w_p(t)\bigr)$, where $\tilde Q_p(t)$ reads each entry $p'$ at a time $\tau_{pp'}(t) \le t$ that
tends to infinity almost surely. For a filtration $(\mathcal F_t)$, assume that $Q_0$ is
$\mathcal F_0$-measurable, that the steps $\alpha_p(t)$ and the times $\tau_{pp'}(t)$ are
$\mathcal F_t$-measurable, and that the noise $w_p(t)$ is $\mathcal F_{t+1}$-measurable, has
conditional mean $0$ given $\mathcal F_t$ (its positive and negative parts have the same
conditional expectation) and conditional second moment at most $A + B M_t^2$, where $M_t$ is
the largest $|Q_{t'}(p')|$ with $t' \le t$. Assume also that, almost surely, every step lies in
$[0, 1]$, $\sum_t \alpha_p(t) = \infty$ for every pair $p$, and
$\sum_{t < n} \alpha_p(t)^2 \le C$ for every pair $p$ and every $n$, for constants $A$, $B$ and
$C$. Then $T$ has exactly one fixed point $v^*$, Shapley's value of the game. Let
$Q^*(s, i, j) = r(s, i, j) + \gamma \sum_y P(y \mid s, i, j)\, v^*(y)$.
Almost surely, $Q_t$ converges to $Q^*$ and $\operatorname{val}(Q_t(s, \cdot))$ converges to
$v^*(s)$ for every state $s$.

Source: the algorithm is [M. L. Littman, *Markov games as a framework for multi-agent
reinforcement learning* (Section 5 and Figure 1, the minimax-Q algorithm)][littman1994markov]
(read: Section 5 and Figure 1). Its convergence to $Q^*$ is [M. L. Littman and
Cs. Szepesvári, *A Generalized Reinforcement-Learning Model: Convergence and Applications*
(Section 4.2)][littman1996generalized] (read) and [Cs. Szepesvári and M. L. Littman,
*A Unified Analysis of Value-Function-Based Reinforcement-Learning Algorithms* (Section 3.4,
with Equation (18) for $v^*$)][szepesvari1999unified] (read: Section 3.4 in the author's copy),
there with the conditions of their Q-learning theorems and in the second with costs and the
roles of the players exchanged. The value $v^*$ and its equation are from L. S. Shapley,
[*Stochastic Games*](https://doi.org/10.1073/pnas.39.10.1095), PNAS 39 (1953), “Existence of a
Solution”, (2)–(3) and Theorem 1, pp. 1096–1097 (not read; unverified). Derived here: the
convergence of the stage-game values, and the proof from the convergence of Q-learning with a
non-expansive summary. -/
theorem ae_tendsto_minimaxQ {Ω S : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Fintype S] {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {M : MDP S (Fin m × Fin n) ℝ} {γ : ℝ} {α w : S × (Fin m × Fin n) → ℕ → Ω → ℝ}
    {τ : S × (Fin m × Fin n) → S × (Fin m × Fin n) → ℕ → Ω → ℕ}
    {x : ℕ → Ω → S × (Fin m × Fin n) → ℝ} {Ae Be Ce : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx : IsAsyncIteration (summaryQBellman M γ fun _ => pairValue) α w τ x)
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_lim : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hτ_meas : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => Ae + Be * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ Ce) :
    ∃ (vstar : S → ℝ) (Qstar : S × (Fin m × Fin n) → ℝ),
      MathlibExt.GameTheory.StochasticValue.update (m := fun _ => m) (n := fun _ => n)
        (fun s i j => M.reward s (i, j)) (fun s i j t => γ * M.prob s (i, j) t) vstar = vstar ∧
      (∀ v, MathlibExt.GameTheory.StochasticValue.update (m := fun _ => m) (n := fun _ => n)
        (fun s i j => M.reward s (i, j)) (fun s i j t => γ * M.prob s (i, j) t) v = v →
          v = vstar) ∧
      (∀ s i j, Qstar (s, (i, j)) = M.reward s (i, j) + γ * ∑ t, M.prob s (i, j) t * vstar t) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 Qstar) ∧
        ∀ s, Tendsto (fun t => pairValue fun u => x t ω (s, u)) atTop (𝓝 (vstar s)) := by
  -- the value of the stage game is non-expansive
  have hN : ∀ (_ : S) (q q' : Fin m × Fin n → ℝ) (d : ℝ), (∀ u, |q u - q' u| ≤ d) →
      |pairValue q - pairValue q'| ≤ d := fun _ q q' d h =>
    MathlibExt.GameTheory.StochasticValue.abs_matrixGameValue_sub_le hm hn _ _ d
      fun i j => h (i, j)
  obtain ⟨Qstar, hfix, -, hconv⟩ := ae_tendsto_summaryQBellman hM hγ0 hγ1 hN hx hτ_le hτ_lim
    hx0 hw_meas hα_adapted hτ_meas hw hα01 hα_div hα_sq
  let vstar : S → ℝ := fun s => pairValue fun u => Qstar (s, u)
  have hQ : ∀ s i j, Qstar (s, (i, j)) =
      M.reward s (i, j) + γ * ∑ t, M.prob s (i, j) t * vstar t := fun s i j => by
    have h := congrFun hfix (s, (i, j))
    rw [← h]
    rfl
  have hupd : MathlibExt.GameTheory.StochasticValue.update (m := fun _ => m) (n := fun _ => n)
      (fun s i j => M.reward s (i, j)) (fun s i j t => γ * M.prob s (i, j) t) vstar = vstar := by
    funext s
    change MathlibExt.GameTheory.ZeroSumLP.matrixGameValue (Matrix.of fun (i : Fin m) (j : Fin n) =>
      M.reward s (i, j) + ∑ t, γ * M.prob s (i, j) t * vstar t) =
        MathlibExt.GameTheory.ZeroSumLP.matrixGameValue (Matrix.of fun i j => Qstar (s, (i, j)))
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, hQ s i j, Finset.mul_sum]
    simp only [mul_assoc]
  -- Shapley's equation has exactly one solution
  have huniq : ∀ v, MathlibExt.GameTheory.StochasticValue.update (m := fun _ => m)
      (n := fun _ => n) (fun s i j => M.reward s (i, j)) (fun s i j t => γ * M.prob s (i, j) t)
        v = v → v = vstar := by
    obtain ⟨v0, ⟨-, hlim⟩, -⟩ := MathlibExt.GameTheory.StochasticValue.exists_unique_value
      (m := fun _ => m) (n := fun _ => n) (fun _ => hm) (fun _ => hn)
      (fun s i j => M.reward s (i, j)) (fun s i j t => γ * M.prob s (i, j) t)
      (q := ⟨γ, hγ0⟩) (by exact_mod_cast hγ1)
      (fun s i j t => mul_nonneg hγ0 (hM.1 s (i, j) t))
      (fun s i j => by rw [← Finset.mul_sum, hM.2, mul_one]; exact le_rfl)
    have key : ∀ v, MathlibExt.GameTheory.StochasticValue.update (m := fun _ => m)
        (n := fun _ => n) (fun s i j => M.reward s (i, j))
        (fun s i j t => γ * M.prob s (i, j) t) v = v → v = v0 := fun v hv => by
      have h := (hlim v).1
      simp only [Function.iterate_fixed hv] at h
      exact tendsto_const_nhds_iff.1 h
    exact fun v hv => (key v hv).trans (key vstar hupd).symm
  refine ⟨vstar, Qstar, hupd, huniq, hQ, ?_⟩
  -- the value of the stage game is continuous in the action values
  have hcont : ∀ s, Continuous fun Q : S × (Fin m × Fin n) → ℝ => pairValue fun u => Q (s, u) :=
    fun s => by
      refine (LipschitzWith.of_dist_le_mul fun Q Q' => ?_).continuous (K := 1)
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact hN s _ _ _ fun u => by rw [← Real.dist_eq]; exact dist_le_pi_dist Q Q' (s, u)
  filter_upwards [hconv] with ω hω
  exact ⟨hω, fun s => ((hcont s).tendsto Qstar).comp hω⟩

end Cslib.MachineLearning.StochasticApproximation.QLearning
