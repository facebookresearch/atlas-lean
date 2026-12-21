/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy

/-!
# The KL-regularized (soft) Bellman optimality operator

Let $M$ be a finite Markov decision process with discount $0 \le \gamma < 1$, let
$\pi_{\mathrm{ref}}$ be a reference policy and $\tau > 0$ a temperature. For a value estimate $V$,
the action values are
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$, and the soft Bellman operator is
$(T_\tau V)(s) = \tau \log \sum_a \pi_{\mathrm{ref}}(a \mid s)\, e^{Q_V(s, a)/\tau}$. This file
proves:

* at each state, $(T_\tau V)(s)$ is the largest value of
  $\mathbb{E}_{a \sim \pi}[Q_V(s, a)] -
  \tau\, \mathrm{KL}(\pi \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s))$ over distributions $\pi$ on
  actions, attained exactly at the tilt
  $\pi \propto \pi_{\mathrm{ref}}(\cdot \mid s)\, e^{Q_V(s, \cdot)/\tau}$: this is the identity for
  KL-regularized reward maximization, applied at each state to the reward $Q_V(s, \cdot)$;
* $T_\tau$ is monotone and a $\gamma$-contraction in the sup metric, since a log-sum-exp is
  monotone and shifts by a constant added to its arguments;
* $T_\tau$ has a unique fixed point $V^\star_\tau$, the limit of soft value iteration from any
  start;
* as $\tau \to 0^+$, $(T_\tau V)(s)$ tends to the largest action value over the actions that the
  reference policy charges at $s$.

## References

* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML
  2019, arXiv:1901.11275v2, Section 2.2, Definitions 1 and 3 and Proposition 2 (not read;
  unverified).
* R. Fox, A. Pakman and N. Tishby, *Taming the Noise in Reinforcement Learning via Soft Updates*,
  UAI 2016 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology MeasureTheory InformationTheory Cslib.MachineLearning.KLRegularizedReward

variable {S A : Type*} [Fintype S] [Fintype A]

-- The action values `Q_V(s, a)` as a reward on state-action pairs.
@[nolint docBlame]
noncomputable def qReward (M : MDP S A ℝ) (γ : ℝ) (V : S → ℝ) : S × A → ℝ :=
  fun z => qValue M γ V z.1 z.2

/-- **Soft Bellman optimality operator.** Let $M$ be a Markov decision process with finitely many
states $S$, finitely many actions $A$, real rewards $r(s, a)$ and real transition probabilities
$P(s, a, s')$, let $\gamma$ and $\tau$ be real numbers, and let $\pi_{\mathrm{ref}}$ be a reference
policy, a map assigning to each state $s$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid s)$ on $A$. For a function $V : S \to \mathbb{R}$, let
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')$. The soft Bellman operator sends $V$ to
the function

$$(T_\tau V)(s) = \tau \log \sum_{a \in A} \pi_{\mathrm{ref}}(a \mid s)\, e^{Q_V(s, a)/\tau},$$

with $\log$ the natural logarithm and the convention $t / 0 = 0$, so that $T_0 V = 0$.

Source: the operator is the regularized Bellman optimality operator of M. Geist, B. Scherrer and O.
Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML 2019 (arXiv:1901.11275v2),
Section 2.2 and Definition 1 (not read; unverified), for the Kullback–Leibler regularizer
$\tau\,\mathrm{KL}(\cdot \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s))$ with
$\pi_{\mathrm{ref}}(\cdot \mid s)$ of full support (not read; unverified); the case of a reference
policy without full support, and the values for $\tau \le 0$, are introduced here. Background: R.
Fox, A. Pakman and N. Tishby, *Taming the Noise in Reinforcement Learning via Soft Updates*, UAI
2016 (not read; unverified). -/
noncomputable def softBellman (M : MDP S A ℝ) (γ τ : ℝ) (πref : S → PMF A) (V : S → ℝ) :
    S → ℝ :=
  fun s => τ * Real.log (partitionFunction (qReward M γ V) πref τ s)

variable {M : MDP S A ℝ} {γ τ : ℝ} {πref : S → PMF A}

omit [Fintype S] in
-- If `r ≤ r' + c` at the state `s`, the partition function of `r` is at most `e^{c/τ}` times
-- that of `r'`.
private theorem partitionFunction_le_exp_mul {r r' : S × A → ℝ} (hτ : 0 < τ) (s : S) {c : ℝ}
    (h : ∀ a, r (s, a) ≤ r' (s, a) + c) :
    partitionFunction r πref τ s ≤ Real.exp (c / τ) * partitionFunction r' πref τ s := by
  unfold partitionFunction
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [h a]) hτ.le

-- If `Q_V ≤ Q_W + c` at the state `s`, then `T_τ V s ≤ T_τ W s + c`.
private theorem softBellman_le_add (hτ : 0 < τ) {V W : S → ℝ} (s : S) {c : ℝ}
    (h : ∀ a, qValue M γ V s a ≤ qValue M γ W s a + c) :
    softBellman M γ τ πref V s ≤ softBellman M γ τ πref W s + c := by
  have hZ := partitionFunction_pos (qReward M γ W) πref τ s
  have hle := partitionFunction_le_exp_mul (πref := πref) (r := qReward M γ V)
    (r' := qReward M γ W) hτ s h
  have hlog := Real.log_le_log (partitionFunction_pos _ πref τ s) hle
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
  rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at hmul
  unfold softBellman
  linarith

-- A pointwise `γ`-contraction in absolute value is `ContractingWith γ` in the sup metric.
private theorem contractingWith_of_abs_le' {T : (S → ℝ) → S → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hT : ∀ (V W : S → ℝ) (d : ℝ), (∀ s, |V s - W s| ≤ d) → ∀ s, |T V s - T W s| ≤ γ * d) :
    ContractingWith γ.toNNReal T := by
  refine ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  rw [Real.coe_toNNReal γ hγ0, dist_pi_le_iff (by positivity)]
  intro s
  rw [Real.dist_eq]
  exact hT V W _ (fun s' => by rw [← Real.dist_eq]; exact dist_le_pi_dist V W s') s

-- The soft Bellman operator contracts by `γ` in the sup metric.
theorem softBellman_contracting (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) :
    ContractingWith γ.toNNReal (softBellman M γ τ πref) := by
  refine contractingWith_of_abs_le' hγ0 hγ1 fun V W d h s => ?_
  have hq := abs_qValue_sub_le hM hγ0 h s
  rw [abs_sub_le_iff]
  constructor
  · have := softBellman_le_add (πref := πref) hτ (V := V) (W := W) s
      (c := γ * d) fun a => by linarith [(abs_sub_le_iff.1 (hq a)).1]
    linarith
  · have := softBellman_le_add (πref := πref) hτ (V := W) (W := V) s
      (c := γ * d) fun a => by linarith [(abs_sub_le_iff.1 (hq a)).2]
    linarith

/-- **The soft Bellman operator: variational form, monotonicity and contraction.** Let $M$ be a
Markov decision process with finitely many states $S$, finitely many actions $A$ with a σ-algebra
in which every singleton is measurable, real rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, $\tau > 0$, and
let $\pi_{\mathrm{ref}}$ be a reference policy, a map assigning to each state $s$ a probability mass
function $\pi_{\mathrm{ref}}(\cdot \mid s)$ on $A$. For $V : S \to \mathbb{R}$, let
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')$ and
$(T_\tau V)(s) = \tau \log \sum_{a} \pi_{\mathrm{ref}}(a \mid s)\, e^{Q_V(s, a)/\tau}$, with $\log$
the natural logarithm. Then:

1. for every $V$, every state $s$ and every probability mass function $\delta$ on $A$,
   $\sum_a \delta(a)\, Q_V(s, a) -
   \tau\, \mathrm{KL}(\delta \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s)) \le (T_\tau V)(s)$, where
   $\mathrm{KL} \in [0, \infty]$ is the Kullback–Leibler divergence of the laws on $A$ and the
   left side is computed in $[-\infty, \infty)$, with equality if and only if $\delta$ is the
   tilt $\delta(a) = \pi_{\mathrm{ref}}(a \mid s)\, e^{Q_V(s, a)/\tau} /
   \sum_{b} \pi_{\mathrm{ref}}(b \mid s)\, e^{Q_V(s, b)/\tau}$; so $(T_\tau V)(s)$ is the maximum
   over $\delta$ of the regularized value, attained exactly at the tilt;
2. $T_\tau$ is monotone: if $V(s) \le W(s)$ for every state $s$, then
   $(T_\tau V)(s) \le (T_\tau W)(s)$ for every state $s$;
3. $T_\tau$ is a contraction with constant $\gamma$ in the sup metric:
   $\|T_\tau V - T_\tau W\|_\infty \le \gamma\, \|V - W\|_\infty$ for all $V$ and $W$.

Source: statement 1 is, at each state, the result on the optimal policy of KL-regularized rewards
applied with the reward $Q_V$: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C.
Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS
2023, Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary material
(not read; unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko
and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*,
AISTATS 2024, Appendix A.1 (not read; unverified). Statements 2 and 3 are those of M. Geist, B.
Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML 2019
(arXiv:1901.11275v2), Proposition 2 (i) and (iii) (not read; unverified), for the Kullback–Leibler
regularizer $\tau\,\mathrm{KL}(\cdot \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s))$ with
$\pi_{\mathrm{ref}}(\cdot \mid s)$ of full support (not read; unverified); the case of a reference
policy without full support is derived here. -/
theorem softBellman_spec [MeasurableSpace A] [MeasurableSingletonClass A] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) :
    (∀ (V : S → ℝ) (s : S) (δ : PMF A),
      promptObjective (qReward M γ V) πref τ s δ ≤ (softBellman M γ τ πref V s : EReal) ∧
      (promptObjective (qReward M γ V) πref τ s δ = (softBellman M γ τ πref V s : EReal) ↔
        δ = optimalPolicy (qReward M γ V) πref τ s)) ∧
    Monotone (softBellman M γ τ πref) ∧
    ContractingWith γ.toNNReal (softBellman M γ τ πref) := by
  refine ⟨fun V s δ => ⟨promptObjective_le _ πref hτ s δ, promptObjective_eq_iff _ πref hτ s δ⟩,
    fun V W h s => ?_, softBellman_contracting hM hγ0 hγ1 hτ⟩
  have := softBellman_le_add (πref := πref) hτ (V := V) (W := W) s (c := 0)
    fun a => by rw [add_zero]; exact qValue_mono hM hγ0 h s a
  rwa [add_zero] at this

-- The soft optimal value `V⋆_τ`: the fixed point of the soft Bellman operator.
@[nolint docBlame]
noncomputable def softOptimalValue (M : MDP S A ℝ) (γ τ : ℝ) (πref : S → PMF A)
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) : S → ℝ :=
  ContractingWith.fixedPoint _ (softBellman_contracting (πref := πref) hM hγ0 hγ1 hτ)

/-- **The soft optimal value.** Let $M$ be a Markov decision process with finitely many states $S$,
finitely many actions $A$, real rewards $r(s, a)$ and transition probabilities $P(s, a, s')$ that
are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$, $\tau > 0$, and let
$\pi_{\mathrm{ref}}$ be a reference policy, a map assigning to each state $s$ a probability mass
function $\pi_{\mathrm{ref}}(\cdot \mid s)$ on $A$. Let $T_\tau$ be the soft Bellman operator,
$(T_\tau V)(s) = \tau \log \sum_{a} \pi_{\mathrm{ref}}(a \mid s)\, e^{Q_V(s, a)/\tau}$ with
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')$ and $\log$ the natural logarithm, and
let $V^\star_\tau : S \to \mathbb{R}$ be its fixed point given by the contraction principle. Then:

1. $T_\tau V^\star_\tau = V^\star_\tau$;
2. every $V : S \to \mathbb{R}$ with $T_\tau V = V$ equals $V^\star_\tau$;
3. for every $V : S \to \mathbb{R}$, the iterates $T_\tau^n V$ (soft value iteration) converge to
   $V^\star_\tau$ as $n \to \infty$, with
   $\|T_\tau^n V - V^\star_\tau\|_\infty \le \|V - T_\tau V\|_\infty\, \gamma^n / (1 - \gamma)$ for
   every $n$, where $\|\cdot\|_\infty$ is the sup norm.

Source: statements 1 and 2 are those of M. Geist, B. Scherrer and O. Pietquin, *A Theory of
Regularized Markov Decision Processes*, ICML 2019 (arXiv:1901.11275v2), Proposition 2 (iii) and
Definition 3 (not read; unverified), for the Kullback–Leibler regularizer
$\tau\,\mathrm{KL}(\cdot \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s))$ with
$\pi_{\mathrm{ref}}(\cdot \mid s)$ of full support (not read; unverified); the case of a reference
policy without full support, and statement 3, from the contraction principle, are derived here. -/
theorem softOptimalValue_spec (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) :
    softBellman M γ τ πref (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ) =
      softOptimalValue M γ τ πref hM hγ0 hγ1 hτ ∧
    (∀ V : S → ℝ, softBellman M γ τ πref V = V → V = softOptimalValue M γ τ πref hM hγ0 hγ1 hτ) ∧
    ∀ V : S → ℝ,
      Tendsto (fun n => (softBellman M γ τ πref)^[n] V) atTop
        (𝓝 (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ)) ∧
      ∀ n : ℕ, dist ((softBellman M γ τ πref)^[n] V) (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ) ≤
        dist V (softBellman M γ τ πref V) * γ ^ n / (1 - γ) := by
  have hc := softBellman_contracting (πref := πref) hM hγ0 hγ1 hτ
  refine ⟨ContractingWith.fixedPoint_isFixedPt hc,
    fun V h => ContractingWith.fixedPoint_unique hc h, fun V =>
    ⟨ContractingWith.tendsto_iterate_fixedPoint hc V, fun n => ?_⟩⟩
  have := ContractingWith.apriori_dist_iterate_fixedPoint_le hc V n
  rwa [Real.coe_toNNReal γ hγ0] at this

/-! ### The limit of vanishing temperature -/

-- `τ log ∑ a, p(a) e^{q(a)/τ}` tends to the largest `q(a)` over the support of `p` as `τ → 0⁺`.
private theorem tendsto_mul_log_sum_exp (p : PMF A) (q : A → ℝ)
    (hne : (Finset.univ.filter fun a => p a ≠ 0).Nonempty) :
    Tendsto (fun τ : ℝ => τ * Real.log (∑ a, (p a).toReal * Real.exp (q a / τ)))
      (𝓝[>] 0) (𝓝 ((Finset.univ.filter fun a => p a ≠ 0).sup' hne q)) := by
  set m := (Finset.univ.filter fun a => p a ≠ 0).sup' hne q
  obtain ⟨a₀, ha₀, hm⟩ := Finset.exists_mem_eq_sup' hne q
  have hp₀ : 0 < (p a₀).toReal :=
    ENNReal.toReal_pos (Finset.mem_filter.1 ha₀).2 (p.apply_ne_top a₀)
  have hsum : ∑ a, (p a).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun a _ => p.apply_ne_top a, h, ENNReal.toReal_one]
  -- the lower bound `τ log p(a₀) + m` and the upper bound `m`, for `τ > 0`
  have hlow : ∀ τ : ℝ, 0 < τ →
      τ * Real.log (p a₀).toReal + m ≤ τ * Real.log (∑ a, (p a).toReal * Real.exp (q a / τ)) := by
    intro τ hτ
    have hle : (p a₀).toReal * Real.exp (m / τ) ≤ ∑ a, (p a).toReal * Real.exp (q a / τ) := by
      rw [show m = q a₀ from hm]
      exact Finset.single_le_sum (f := fun a => (p a).toReal * Real.exp (q a / τ))
        (fun a _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ a₀)
    have hlog := Real.log_le_log (mul_pos hp₀ (Real.exp_pos _)) hle
    rw [Real.log_mul hp₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have := mul_le_mul_of_nonneg_left hlog hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at this
    exact this
  have hup : ∀ τ : ℝ, 0 < τ →
      τ * Real.log (∑ a, (p a).toReal * Real.exp (q a / τ)) ≤ m := by
    intro τ hτ
    have hle : ∑ a, (p a).toReal * Real.exp (q a / τ) ≤ Real.exp (m / τ) := by
      calc ∑ a, (p a).toReal * Real.exp (q a / τ) ≤ ∑ a, (p a).toReal * Real.exp (m / τ) :=
            Finset.sum_le_sum fun a _ => by
              by_cases ha : p a = 0
              · simp [ha]
              · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
                exact div_le_div_of_nonneg_right
                  (Finset.le_sup' q (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)) hτ.le
        _ = Real.exp (m / τ) := by rw [← Finset.sum_mul, hsum, one_mul]
    have hpos : 0 < ∑ a, (p a).toReal * Real.exp (q a / τ) :=
      lt_of_lt_of_le (mul_pos hp₀ (Real.exp_pos _)) (Finset.single_le_sum
        (f := fun a => (p a).toReal * Real.exp (q a / τ))
        (fun a _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ a₀))
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_exp] at hlog
    have := mul_le_mul_of_nonneg_left hlog hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at this
  have hlim : Tendsto (fun τ : ℝ => τ * Real.log (p a₀).toReal + m) (𝓝[>] 0) (𝓝 m) := by
    have : Tendsto (fun τ : ℝ => τ * Real.log (p a₀).toReal + m) (𝓝 0)
        (𝓝 (0 * Real.log (p a₀).toReal + m)) :=
      ((continuous_id.mul continuous_const).add continuous_const).tendsto 0
    rw [zero_mul, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using hlow τ hτ
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using hup τ hτ

/-- **The soft Bellman operator at vanishing temperature.** Let $M$ be a Markov decision process
with finitely many states $S$, finitely many actions $A$, real rewards $r(s, a)$ and real
transition probabilities $P(s, a, s')$, let $\gamma$ be a real number, and let
$\pi_{\mathrm{ref}}$ be a reference policy, a map assigning to each state $s$ a probability mass
function
$\pi_{\mathrm{ref}}(\cdot \mid s)$ on $A$. For $V : S \to \mathbb{R}$ and $\tau > 0$, let
$Q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s')\, V(s')$ and
$(T_\tau V)(s) = \tau \log \sum_{a} \pi_{\mathrm{ref}}(a \mid s)\, e^{Q_V(s, a)/\tau}$, with $\log$
the natural logarithm. Then for every state $s$,

$$(T_\tau V)(s) \to \max_{a \,:\, \pi_{\mathrm{ref}}(a \mid s) > 0} Q_V(s, a)
  \quad \text{as } \tau \to 0^+,$$

the largest action value over the actions that the reference policy charges at $s$.

Source: derived here. -/
theorem tendsto_softBellman_nhdsGT_zero (M : MDP S A ℝ) (γ : ℝ) (πref : S → PMF A) (V : S → ℝ)
    (s : S) :
    ∃ hne : (Finset.univ.filter fun a => πref s a ≠ 0).Nonempty,
      Tendsto (fun τ => softBellman M γ τ πref V s) (𝓝[>] 0)
        (𝓝 ((Finset.univ.filter fun a => πref s a ≠ 0).sup' hne (qValue M γ V s))) := by
  have hne : (Finset.univ.filter fun a => πref s a ≠ 0).Nonempty := by
    obtain ⟨a, ha⟩ := (πref s).support_nonempty
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, (PMF.mem_support_iff _ _).1 ha⟩⟩
  exact ⟨hne, tendsto_mul_log_sum_exp (πref s) (qValue M γ V s) hne⟩

end Cslib.Algorithms.Lean.MarkovDecision
