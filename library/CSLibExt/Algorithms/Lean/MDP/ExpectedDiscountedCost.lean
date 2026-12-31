/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovPropertyChain
public import CSLibExt.Algorithms.Lean.MDP.SimulationLemmaQ
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
import MathlibExt.Probability.CanonicalMarkovChain
import Mathlib.Tactic

/-!
# The value of a stationary policy is the expected discounted cost of its state-action chain

The value $V^\pi$ of a deterministic stationary policy $\pi$ is defined as the fixed point of its
Bellman operator. Is it the expected discounted sum of the costs along the trajectories that $\pi$
generates? It is: run the chain of state-action pairs that moves from $(x, a)$ to $(y, \pi(y))$ with
probability $P(y \mid x, a)$, started at $(s, \pi(s))$; the expected discounted cost is $V^\pi(s)$.

**Setting.** The state and action sets $S$ and $A$ are finite and nonempty, with the discrete
$\sigma$-algebras (measurable singletons), $P$ is stochastic, the costs $c(x, a)$ are the rewards of
the decision process (bounded, as $S \times A$ is finite), $0 \le \gamma < 1$ and $\pi : S \to A$.
Paths are $\omega : \mathbb{N} \to S \times A$, with the product $\sigma$-algebra.

* `chainKernel`: the Markov kernel of the state-action chain, from the state-action matrix
  `stateActionKernel` of the policy.
* The discounted cost of a path is the discounted value $\sum_t \gamma^t c(\omega_t)$
  (`MathlibExt.DiscountedSum.discountedValue`) of the stream $t \mapsto c(\omega_t)$.
* `summable_abs_discountedValue_path`, `abs_discountedValue_path_le`,
  `measurable_discountedValue_path`: the series converges absolutely on every path, is at most
  $\sum_q |c(q)|/(1 - \gamma)$ in absolute value, and is measurable in the path. At
  $\gamma = 0$ only the initial cost contributes (tests).
* `integral_comp_shiftPath_one_eq_sum`: one step of the chain,
  $\mathbb{E}_z[Y \circ \theta_1] = \sum_y P(y \mid z) \mathbb{E}_{(y, \pi(y))}[Y]$.
* `integral_discountedValue_eq_qValue`: from any pair $z = (x, a)$, the expected discounted cost is
  $c(x, a) + \gamma \sum_y P(y \mid x, a) V^\pi(y)$.
* `policyValue_eq_integral_discountedValue`: from $(s, \pi(s))$ it is $V^\pi(s)$.

**Reading.** With one state, one action and cost $1$, every path has discounted cost
$1/(1 - \gamma)$, the value of the only policy (tests).

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., MIT Press, 2018,
  §3.1, §3.3 and §3.5.
* D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*, Athena
  Scientific, 1996, §9.1 and §9.4, Propositions 9.9 and 9.11.
-/

@[expose] public section

namespace CSLibExt.Algorithms.Lean.MDP.ExpectedDiscountedCost

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.Simplex MathlibExt.Probability.MarkovChainPath
  MathlibExt.Probability.MarkovPropertyChain MathlibExt.Probability.MarkovChainConstruction
  MathlibExt.DiscountedSum

variable {S A : Type*} [Fintype S] [Fintype A]

section Kernel

/-- **The rows of the state-action matrix of a deterministic policy sum to 1.** For a stochastic
decision process, the masses $P(y \mid x, a) \mathbf{1}[b = \pi(y)]$ of the pairs $(y, b)$, as
extended nonnegative reals, sum to $1$.

Source: derived here, from the row stochasticity of the state-action matrix
(stateActionKernel_mem). -/
theorem sum_ofReal_stateActionKernel {M : MDP S A ℝ} (hM : M.Stochastic) (π : S → A)
    (z : S × A) :
    ∑ q, ENNReal.ofReal (stateActionKernel M (StochasticPolicy.ofDet π) z q) = 1 := by
  classical
  have h := stateActionKernel_mem hM (StochasticPolicy.ofDet π)
  rw [Matrix.mem_rowStochastic_iff_sum] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => h.1 z q), h.2 z, ENNReal.ofReal_one]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- **The kernel of the state-action chain of a deterministic policy.** For a stochastic decision
process and $\pi : S \to A$, the Markov kernel on $S \times A$ that sends $(x, a)$ to $(y, \pi(y))$
with probability $P(y \mid x, a)$: the law with masses given by the state-action matrix of $\pi$.

Source: introduced here, as notation. -/
noncomputable def chainKernel (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) :
    Kernel (S × A) (S × A) :=
  Kernel.ofFunOfCountable fun z => (PMF.ofFintype
    (fun q => ENNReal.ofReal (stateActionKernel M (StochasticPolicy.ofDet π) z q))
    (sum_ofReal_stateActionKernel hM π z)).toMeasure

/-- **The kernel of the state-action chain is a Markov kernel.** Each of its laws is a probability
measure.

Source: introduced here, as notation. -/
instance isMarkovKernel_chainKernel (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) :
    IsMarkovKernel (chainKernel M hM π) :=
  ⟨fun z => by
    change IsProbabilityMeasure (PMF.toMeasure _)
    infer_instance⟩

-- The kernel gives the pair `q` the mass of `q` in the state-action matrix.
private lemma chainKernel_real_singleton {M : MDP S A ℝ} (hM : M.Stochastic) (π : S → A)
    (z q : S × A) :
    (chainKernel M hM π z).real {q} = stateActionKernel M (StochasticPolicy.ofDet π) z q := by
  classical
  have h := stateActionKernel_mem hM (StochasticPolicy.ofDet π)
  rw [Matrix.mem_rowStochastic_iff_sum] at h
  change ((PMF.ofFintype _ (sum_ofReal_stateActionKernel hM π z)).toMeasure {q}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton q), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (h.1 z q)]

end Kernel

-- A bound on the costs.
private lemma abs_le_sum_abs {X : Type*} [Fintype X] (c : X → ℝ) (q : X) : |c q| ≤ ∑ q', |c q'| :=
  Finset.single_le_sum (f := fun q' => |c q'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)

/-- **For 0 ≤ γ < 1 the discounted cost converges absolutely on every path.** For a finite set $X$,
costs $c$ on $X$ and a path $\omega$, the terms $|\gamma^t c(\omega_t)|$ are summable: they are at
most $\gamma^t \sum_q |c(q)|$.

Source: in substance, R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*,
2nd ed., MIT Press, 2018, §3.1, §3.3 and §3.5; derived here, from the summability of a bounded
discounted stream (summable_discounted). -/
theorem summable_abs_discountedValue_path {X : Type*} [Finite X] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (c : X → ℝ) (ω : ℕ → X) : Summable fun t => |γ ^ t * c (ω t)| := by
  have := Fintype.ofFinite X
  have h := summable_discounted (r := fun t => |c (ω t)|) hγ0 hγ1 fun t => by
    rw [abs_abs]; exact abs_le_sum_abs c (ω t)
  refine h.congr fun t => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]

/-- **The discounted cost of a path is at most the total absolute cost divided by 1 − γ.** For a
finite set $X$, costs $c$ on $X$ and $0 \le \gamma < 1$, every path has
$|\sum_t \gamma^t c(\omega_t)| \le \sum_{q \in X} |c(q)| / (1 - \gamma)$: the truncation error bound
at truncation $0$.

Source: derived here, from the truncation error bound
(abs_discountedValue_sub_truncatedValue_le). -/
theorem abs_discountedValue_path_le {X : Type*} [Fintype X] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (c : X → ℝ) (ω : ℕ → X) :
    |discountedValue γ (fun t => c (ω t))| ≤ (∑ q, |c q|) / (1 - γ) := by
  have h := abs_discountedValue_sub_truncatedValue_le (r := fun t => c (ω t)) hγ0 hγ1
    (fun t => abs_le_sum_abs c (ω t)) 0
  simpa [truncatedValue] using h

-- For a finite set `X` and `0 ≤ γ < 1`, the discounted cost of a path is its first cost plus `γ`
-- times the discounted cost of the path from time `1`.
private theorem discountedValue_path_eq_add_shift {X : Type*} [Finite X] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (c : X → ℝ) (ω : ℕ → X) :
    discountedValue γ (fun t => c (ω t)) =
      c (ω 0) + γ * discountedValue γ (fun t => c (shiftPath 1 ω t)) := by
  have hs : Summable fun t => γ ^ t * c (ω t) :=
    (summable_abs_discountedValue_path hγ0 hγ1 c ω).of_abs
  rw [discountedValue, hs.tsum_eq_zero_add, discountedValue, ← tsum_mul_left]
  simp only [pow_zero, one_mul, shiftPath]
  congr 1
  refine tsum_congr fun t => ?_
  rw [pow_succ, add_comm 1 t]
  ring

/-- **The discounted cost is a measurable function of the path.** For a finite set $X$ with
measurable singletons, costs $c$ on $X$ and every real $\gamma$,
$\omega \mapsto \sum_t \gamma^t c(\omega_t)$ is measurable for the product $\sigma$-algebra on
paths, as a sum of measurable functions; it is $0$ on the paths where the series does not converge.

Source: derived here, from Mathlib's theorem that a sum of countably many measurable functions is
measurable (Measurable.tsum). -/
theorem measurable_discountedValue_path {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (γ : ℝ) (c : X → ℝ) :
    @Measurable _ _ MeasurableSpace.pi _ fun ω : ℕ → X => discountedValue γ (fun t => c (ω t)) := by
  unfold discountedValue
  exact Measurable.tsum fun t =>
    measurable_const.mul ((measurable_of_countable c).comp (measurable_pi_apply t))

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A]

section Value

variable [Nonempty S] [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1) (π : S → A)

/-- **One step of the state-action chain.** For a stochastic decision process, a deterministic
policy $\pi$, a pair $z$ and a bounded measurable function $Y$ of paths,
$\mathbb{E}_z[Y \circ \theta_1] = \sum_y P(y \mid z) \, \mathbb{E}_{(y, \pi(y))}[Y]$, where
$\theta_1$ drops the first pair of a path: the Markov property at time $1$, with the law of the
first step.

Source: derived here. -/
theorem integral_comp_shiftPath_one_eq_sum (z : S × A) {Y : (ℕ → S × A) → ℝ}
    (hY : @Measurable _ _ MeasurableSpace.pi _ Y) (hYb : ∃ C, ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y (shiftPath 1 ω)
        ∂(MarkovChainPathMeasure (S × A) (Measure.dirac z) (chainKernel M hM π)) =
      ∑ y, M.prob z.1 z.2 y * ∫ ω, Y ω
        ∂(MarkovChainPathMeasure (S × A) (Measure.dirac (y, π y)) (chainKernel M hM π)) := by
  classical
  set κ := chainKernel M hM π
  set P := MarkovChainPathMeasure (S × A) (Measure.dirac z) κ
  set f : S × A → ℝ := fun q => ∫ ω, Y ω ∂(MarkovChainPathMeasure (S × A) (Measure.dirac q) κ)
  have h0 : ∀ᵐ ω ∂P, ω 0 = z := ae_eval_zero_markovChainMeasure_dirac κ z
  have hms : ∀ q, MeasurableSet {ω : ℕ → S × A | ω 1 = q} := fun q =>
    (measurable_pi_apply (X := fun _ : ℕ => S × A) 1) (measurableSet_singleton q)
  -- the Markov property at time `1`
  have h2 : ∫ ω, Y (shiftPath 1 ω) ∂P = ∫ ω, f (ω 1) ∂P := by
    have hmp := markov_property_full (S × A) (Measure.dirac z) κ Y hY hYb 1
    have hle := pathFiltration_le_pi (S × A) 1
    rw [← integral_condExp hle]
    exact integral_congr_ae hmp
  -- the law of the first step
  have h3 : ∀ q, P.real {ω | ω 1 = q} = (κ z).real {q} := by
    intro q
    have hmc := (isMarkovChain_markovChainMeasure κ (Measure.dirac z)).markov_prop 0 {q}
      (measurableSet_singleton q)
    have hle : Filtration.piLE (X := fun _ : ℕ => S × A) 0 ≤ MeasurableSpace.pi :=
      Filtration.piLE.le 0
    have e1 := integral_condExp (μ := P) (f := ({q} : Set (S × A)).indicator (fun _ => (1 : ℝ)) ∘
      (fun ω : ℕ → S × A => ω (0 + 1))) hle
    have hae : (fun ω : ℕ → S × A => ((κ (ω 0)) {q}).toReal) =ᵐ[P]
        fun _ => ((κ z) {q}).toReal := h0.mono fun ω hω => by simp only [hω]
    rw [integral_congr_ae hmc, integral_congr_ae hae, integral_const] at e1
    simp only [probReal_univ, one_smul] at e1
    have e2 : ∫ ω, (({q} : Set (S × A)).indicator (fun _ => (1 : ℝ)) ∘
        (fun ω : ℕ → S × A => ω (0 + 1))) ω ∂P = P.real {ω | ω 1 = q} := by
      rw [← integral_indicator_one (hms q)]
      congr 1
    rw [← e2, ← e1]
    rfl
  have h4 : ∫ ω, f (ω 1) ∂P = ∑ q, (κ z).real {q} * f q := by
    have hsum : ∀ ω : ℕ → S × A, f (ω 1) =
        ∑ q, ({ω' : ℕ → S × A | ω' 1 = q}.indicator (fun _ => f q) ω) := by
      intro ω
      rw [Finset.sum_eq_single (ω 1) (fun q _ hq => by simp [Set.indicator, Ne.symm hq])
        (by simp)]
      simp [Set.indicator]
    simp_rw [hsum]
    rw [integral_finsetSum _ fun q _ => (integrable_const _).indicator (hms q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_indicator_const _ (hms q), smul_eq_mul, h3 q]
  -- the kernel at `z`
  have h5 : ∑ q, (κ z).real {q} * f q = ∑ y, M.prob z.1 z.2 y * f (y, π y) := by
    simp_rw [κ, chainKernel_real_singleton hM π z]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [stateActionKernel, StochasticPolicy.ofDet_prob, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (π y)]
    simp
  rw [h2, h4, h5]

-- The expected return from each pair.
private noncomputable def expectedReturn (z : S × A) : ℝ :=
  ∫ ω, discountedValue γ (fun t => M.reward (ω t).1 (ω t).2)
    ∂(MarkovChainPathMeasure (S × A) (Measure.dirac z) (chainKernel M hM π))

include hγ0 hγ1 in
-- First-step analysis: the expected return solves `f = c + γ K f`.
private lemma expectedReturn_eq (z : S × A) :
    expectedReturn hM (γ := γ) π z = M.reward z.1 z.2 +
      γ * ∑ y, M.prob z.1 z.2 y * expectedReturn hM (γ := γ) π (y, π y) := by
  set c : S × A → ℝ := fun q => M.reward q.1 q.2
  set κ := chainKernel M hM π
  set P := MarkovChainPathMeasure (S × A) (Measure.dirac z) κ
  set G := fun ω : ℕ → S × A => discountedValue γ (fun t => c (ω t))
  set C := (∑ q, |c q|) / (1 - γ)
  have hG : @Measurable _ _ MeasurableSpace.pi _ G := measurable_discountedValue_path γ c
  have hGb : ∀ ω, |G ω| ≤ C := abs_discountedValue_path_le hγ0 hγ1 c
  have hGθ : Integrable (fun ω => G (shiftPath 1 ω)) P :=
    Integrable.of_bound (hG.comp (measurable_shiftPath 1)).aestronglyMeasurable C
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hGb _)
  have h0 : ∀ᵐ ω ∂P, ω 0 = z := ae_eval_zero_markovChainMeasure_dirac κ z
  have hc : ∫ ω, c (ω 0) ∂P = c z := by
    have hae : (fun ω : ℕ → S × A => c (ω 0)) =ᵐ[P] fun _ => c z :=
      h0.mono fun ω hω => by simp only [hω]
    rw [integral_congr_ae hae]
    simp
  have hci : Integrable (fun ω : ℕ → S × A => c (ω 0)) P :=
    Integrable.of_bound (((measurable_of_countable c).comp
      (measurable_pi_apply 0)).aestronglyMeasurable) (∑ q, |c q|) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_le_sum_abs c _)
  change ∫ ω, G ω ∂P = _
  calc ∫ ω, G ω ∂P = ∫ ω, (c (ω 0) + γ * G (shiftPath 1 ω)) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => discountedValue_path_eq_add_shift hγ0 hγ1 c ω)
    _ = c z + γ * ∫ ω, G (shiftPath 1 ω) ∂P := by
        rw [integral_add hci (hGθ.const_mul γ), integral_const_mul, hc]
    _ = _ := by rw [integral_comp_shiftPath_one_eq_sum hM π z hG ⟨C, hGb⟩]; rfl

/-- **From any state-action pair, the expected discounted cost of the chain of a deterministic
policy is the action value of the policy.** For a stochastic decision process with finite nonempty
$S$ and $A$, $0 \le \gamma < 1$ and $\pi : S \to A$, the state-action chain started at $z = (x, a)$
has expected discounted cost $c(x, a) + \gamma \sum_y P(y \mid x, a) V^\pi(y)$.

Source: in substance, R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd
ed., MIT Press, 2018, §3.1, §3.3 and §3.5, (3.14), and D. P. Bertsekas and S. E. Shreve, *Stochastic
Optimal Control: The Discrete-Time Case*, Athena Scientific, 1996, §9.1 and §9.4, Propositions 9.9
and 9.11. -/
theorem integral_discountedValue_eq_qValue (z : S × A) :
    ∫ ω, discountedValue γ (fun t => M.reward (ω t).1 (ω t).2)
        ∂(MarkovChainPathMeasure (S × A) (Measure.dirac z) (chainKernel M hM π)) =
      qValue M γ (policyValue M γ hM hγ0 hγ1 π) z.1 z.2 := by
  have hW : policyBellman M γ π (fun s => expectedReturn hM (γ := γ) π (s, π s)) =
      fun s => expectedReturn hM (γ := γ) π (s, π s) := by
    funext s
    rw [expectedReturn_eq hM hγ0 hγ1 π (s, π s)]
    rfl
  have hV := eq_policyValue_of_policyBellman_eq hM hγ0 hγ1 π hW
  change expectedReturn hM (γ := γ) π z = _
  rw [expectedReturn_eq hM hγ0 hγ1 π z, ← hV]
  rfl

/-- **For a stochastic decision process with finite nonempty state and action sets, 0 ≤ γ < 1 and a
deterministic stationary policy π, V^π(s) is the expected discounted cost of the state-action chain
started at (s, π(s)).** For every state $s$,
$V^\pi(s) = \mathbb{E}_s^\pi[\sum_{t \ge 0} \gamma^t c(S_t, A_t)]$, where $(S_t, A_t)$ is the chain
on $S \times A$ that moves from $(x, a)$ to $(y, \pi(y))$ with probability $P(y \mid x, a)$.

Source: in substance, R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd
ed., MIT Press, 2018, §3.1, §3.3 and §3.5, and D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal
Control: The Discrete-Time Case*, Athena Scientific, 1996, §9.1 and §9.4, Propositions 9.9 and 9.11.
-/
theorem policyValue_eq_integral_discountedValue (s : S) :
    policyValue M γ hM hγ0 hγ1 π s =
      ∫ ω, discountedValue γ (fun t => M.reward (ω t).1 (ω t).2)
        ∂(MarkovChainPathMeasure (S × A) (Measure.dirac (s, π s)) (chainKernel M hM π)) := by
  rw [integral_discountedValue_eq_qValue hM hγ0 hγ1 π (s, π s)]
  exact (congrFun (policyBellman_policyValue hM hγ0 hγ1 π) s).symm

end Value

end CSLibExt.Algorithms.Lean.MDP.ExpectedDiscountedCost
