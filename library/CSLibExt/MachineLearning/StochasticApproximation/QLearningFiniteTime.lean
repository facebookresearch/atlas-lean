/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.SubGaussian

/-!
# A finite-time bound for synchronous Q-learning

A recursion `Q (k + 1) = (1 - α k) • Q k + α k • T k (Q k)` whose maps `T k` contract toward a
point `Qs` in the maximum norm stays within `∏ (1 - (1 - γ) α k) ‖Q 0 - Qs‖ + η / (1 - γ)` of
`Qs` as long as the averaged noise `P k`, the recursion driven by `T k Qs - Qs` from `0`, stays
within `η` (`norm_sub_le_of_norm_noise_le`). The sampled Bellman operator of synchronous
Q-learning with a generative model contracts toward `Q*` for every sample, so its averaged noise
is a weighted sum of independent, bounded and centred variables, and Hoeffding's inequality gives
a bound that holds with probability `1 - δ` at every step `k ≤ K`
(`norm_qLearning_sub_optimalQ_le`).

## Implementation notes

The decomposition of the error into the averaged noise and a remainder that contracts follows
M. J. Wainwright, *Stochastic approximation with cone-contractive operators: Sharp ℓ∞-bounds for
Q-learning*, arXiv:1905.06265, §2.2 (the effective noise (5), the recursion (6a) and Theorem 1)
and §3.1 (the empirical Bellman operator as the operator of the recursion). Only the
quasi-contraction toward `Qs` is used here, not monotonicity. Hoeffding's inequality for sums is
Mathlib's `ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset

open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.QLearningFiniteTime

/-! ### Along one path -/

/-- **Error of a contracting stochastic recursion.** Let $X$ be a finite set and
$\|\cdot\|$ the maximum norm on $\mathbb R^X$. Let $0 \le \gamma < 1$, let $Q^* \in \mathbb R^X$,
and let $T_0, T_1, \dots$ be maps on $\mathbb R^X$ with
$\|T_k Q - T_k Q^*\| \le \gamma \|Q - Q^*\|$ for every $k$ and every $Q$. Let
$\alpha_0, \alpha_1, \dots \in [0, 1]$ and
$$Q_{k+1} = (1 - \alpha_k) Q_k + \alpha_k T_k Q_k, \qquad
  P_0 = 0, \quad P_{k+1} = (1 - \alpha_k) P_k + \alpha_k (T_k Q^* - Q^*).$$
If $\|P_k\| \le \eta$ for every $k \le K$, then
$$\|Q_K - Q^*\| \le \prod_{k < K} \bigl(1 - (1 - \gamma) \alpha_k\bigr) \|Q_0 - Q^*\| +
  \frac{\eta}{1 - \gamma}.$$

Source: derived here, with the decomposition of [M. J. Wainwright, *Stochastic approximation
with cone-contractive operators: Sharp ℓ∞-bounds for Q-learning*, arXiv:1905.06265,
2019][wainwright2019cone], §2.2: the effective noise (5), the recursion (6a) for $P_k$ and the
sandwich relation of Theorem 1, which also assumes that the maps are monotone. -/
theorem norm_sub_le_of_norm_noise_le {X : Type*} [Fintype X] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {T : ℕ → (X → ℝ) → X → ℝ} {Qs : X → ℝ} (hT : ∀ k Q, ‖T k Q - T k Qs‖ ≤ γ * ‖Q - Qs‖)
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) {Q P : ℕ → X → ℝ}
    (hQ : ∀ k, Q (k + 1) = (1 - α k) • Q k + α k • T k (Q k))
    (hP0 : P 0 = 0) (hP : ∀ k, P (k + 1) = (1 - α k) • P k + α k • (T k Qs - Qs))
    {K : ℕ} {η : ℝ} (hη : ∀ k ≤ K, ‖P k‖ ≤ η) :
    ‖Q K - Qs‖ ≤ (∏ k ∈ range K, (1 - (1 - γ) * α k)) * ‖Q 0 - Qs‖ + η / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hη0 : 0 ≤ η := by simpa [hP0] using hη 0 (Nat.zero_le K)
  set d := ‖Q 0 - Qs‖
  set c := γ * η / (1 - γ)
  have hc0 : 0 ≤ c := by positivity
  have hρ : ∀ k, 0 ≤ 1 - (1 - γ) * α k ∧ 1 - (1 - γ) * α k ≤ 1 := fun k => by
    have := hα k
    constructor <;> nlinarith
  -- the remainder `D k = Q k - Qs - P k` contracts
  have hD : ∀ k ≤ K, ‖Q k - Qs - P k‖ ≤ (∏ j ∈ range k, (1 - (1 - γ) * α j)) * d +
      c * (1 - ∏ j ∈ range k, (1 - (1 - γ) * α j)) := by
    intro k
    induction k with
    | zero => intro _; simp [hP0, d]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hPk := hη k (by omega)
      obtain ⟨ha0, ha1⟩ := hα k
      have e : Q (k + 1) - Qs - P (k + 1) =
          (1 - α k) • (Q k - Qs - P k) + α k • (T k (Q k) - T k Qs) := by
        rw [hQ, hP]
        module
      have hstep : ‖Q (k + 1) - Qs - P (k + 1)‖ ≤
          (1 - (1 - γ) * α k) * ‖Q k - Qs - P k‖ + α k * γ * η := by
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0,
          abs_of_nonneg (by linarith)]
        have h1 := hT k (Q k)
        have h2 : ‖Q k - Qs‖ ≤ ‖Q k - Qs - P k‖ + ‖P k‖ := by
          have := norm_add_le (Q k - Qs - P k) (P k)
          simpa using this
        have h3 : α k * ‖T k (Q k) - T k Qs‖ ≤ α k * (γ * (‖Q k - Qs - P k‖ + η)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (h2.trans (add_le_add le_rfl hPk)) hγ0)) ha0
        nlinarith
      set pr := ∏ j ∈ range k, (1 - (1 - γ) * α j)
      rw [prod_range_succ]
      have hc : c * ((1 - γ) * α k) = α k * γ * η := by
        simp only [c]
        field_simp
      calc ‖Q (k + 1) - Qs - P (k + 1)‖
          ≤ (1 - (1 - γ) * α k) * ‖Q k - Qs - P k‖ + α k * γ * η := hstep
        _ ≤ (1 - (1 - γ) * α k) * (pr * d + c * (1 - pr)) + α k * γ * η :=
            add_le_add (mul_le_mul_of_nonneg_left ih' (hρ k).1) le_rfl
        _ = pr * (1 - (1 - γ) * α k) * d + c * (1 - pr * (1 - (1 - γ) * α k)) := by
            rw [← hc]
            ring
  have hpr : 0 ≤ ∏ j ∈ range K, (1 - (1 - γ) * α j) := prod_nonneg fun j _ => (hρ j).1
  have h1 := hD K le_rfl
  have h2 : ‖Q K - Qs‖ ≤ ‖Q K - Qs - P K‖ + ‖P K‖ := by
    have := norm_add_le (Q K - Qs - P K) (P K)
    simpa using this
  have h3 := hη K le_rfl
  have h4 : c + η = η / (1 - γ) := by
    simp only [c]
    field_simp
    ring
  nlinarith [mul_nonneg hc0 hpr]

/-! ### Hoeffding's inequality for weighted sums of samples -/

section Hoeffding

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- Hoeffding's inequality for a weighted sum of independent samples `g (Z j)`, where `g` has mean
-- `0` under the common law `q` of the samples and range at most `c`.
private theorem measureReal_le_sum_le {Z : ℕ → Ω → S} (hZ : ∀ j, Measurable (Z j))
    (hind : iIndepFun Z μ) {q : S → ℝ} (hq : ∀ j y, μ.real (Z j ⁻¹' {y}) = q y) {g : S → ℝ}
    (hg0 : ∑ y, q y * g y = 0) {c : ℝ} (hc : ∀ y y', g y - g y' ≤ c) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ j ∈ range k, w j * g (Z j ω)} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ j ∈ range k, (w j * c / 2) ^ 2)) := by
  -- the samples take a value, so `S` is nonempty
  have hΩ : (Set.univ : Set Ω).Nonempty :=
    nonempty_of_measure_ne_zero (μ := μ) (by rw [measure_univ]; exact one_ne_zero)
  obtain ⟨ω₀, -⟩ := hΩ
  have hS : (univ : Finset S).Nonempty := ⟨Z 0 ω₀, mem_univ _⟩
  obtain ⟨y₀, -, hy₀⟩ := exists_min_image univ g hS
  set X : ℕ → Ω → ℝ := fun j ω => w j * g (Z j ω) with hXdef
  have hindX : iIndepFun X μ :=
    hind.comp (fun j y => w j * g y) (fun j => measurable_of_finite _)
  have hXm : ∀ j, Measurable (X j) := fun j => (measurable_of_finite (fun y => w j * g y)).comp
    (hZ j)
  -- each weighted sample has mean `0`
  have hmean : ∀ j, μ[X j] = 0 := fun j => by
    have h1 : ∫ ω, g (Z j ω) ∂μ = ∑ y, q y * g y := by
      rw [← integral_map (hZ j).aemeasurable (measurable_of_finite g).aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      refine sum_congr rfl fun y _ => ?_
      rw [map_measureReal_apply (hZ j) (measurableSet_singleton y), smul_eq_mul, hq j y]
    simp only [X]
    rw [integral_const_mul, h1, hg0, mul_zero]
  -- each weighted sample is sub-Gaussian
  have hsub : ∀ j, HasSubgaussianMGF (X j)
      ((‖(w j * g y₀ + w j * c) - w j * g y₀‖₊ / 2) ^ 2) μ := fun j =>
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hXm j).aemeasurable
      (Filter.Eventually.of_forall fun ω => ⟨mul_le_mul_of_nonneg_left (hy₀ _ (mem_univ _))
        (hw j), by
          have := mul_le_mul_of_nonneg_left (show g (Z j ω) ≤ g y₀ + c by
            linarith [hc (Z j ω) y₀]) (hw j)
          simp only [X]
          linarith⟩) (hmean j)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindX (s := range k)
    (fun j _ => hsub j) hε
  refine h.trans (le_of_eq ?_)
  congr 3
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, show w j * g y₀ + w j * c - w j * g y₀ = w j * c by ring,
    div_pow, div_pow, sq_abs]

end Hoeffding

/-! ### Q-learning with a generative model -/

section QLearning

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

omit [Fintype S] [Fintype A] [Nonempty A] in
-- The squared weights `α (1 - α)^(k - 1 - j)` of the averaged noise sum to at most `α`.
private theorem sum_sq_weight_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) :
    ∑ j ∈ range k, (α * (1 - α) ^ (k - 1 - j)) ^ 2 ≤ α := by
  rw [sum_range_reflect (fun i => (α * (1 - α) ^ i) ^ 2) k]
  set r := (1 - α) ^ 2
  have e : ∑ i ∈ range k, (α * (1 - α) ^ i) ^ 2 = α ^ 2 * ∑ i ∈ range k, r ^ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      simp only [r]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
  rw [e]
  have hgeom := geom_sum_mul r k
  have hr0 : 0 ≤ r ^ k := pow_nonneg (sq_nonneg _) k
  have hsum0 : 0 ≤ ∑ i ∈ range k, r ^ i := sum_nonneg fun i _ => pow_nonneg (sq_nonneg _) i
  have h1 : (∑ i ∈ range k, r ^ i) * (1 - r) ≤ 1 := by linarith
  have h2 : α ≤ 1 - r := by simp only [r]; nlinarith
  have h3 : α * ∑ i ∈ range k, r ^ i ≤ 1 := by nlinarith
  nlinarith

/-- **Q-learning with a generative model: a finite-time bound.** Let $S$ and $A$ be finite sets
of $|S|$ states and $|A|$ actions ($A$ nonempty), with rewards $r(s, a)$, transition
probabilities $p(s, a, y)$ and a discount $0 \le \gamma < 1$. Let $Q^*$ be the optimal action
values and $V^*(y) = \max_b Q^*(y, b)$ the optimal values, and let $c$ be a number with
$\gamma (V^*(y) - V^*(y')) \le c$ for all states $y, y'$. On a probability space, let
$Y_k(s, a)$, for $k = 0, 1, \dots$ and every pair $(s, a)$, be random states with
$P(Y_k(s, a) = y) = p(s, a, y)$, independent over $k$ for each pair. Let $0 < \alpha \le 1$,
$K$ a natural number and $\delta > 0$. Then there is an event $G$ with $P(G) \ge 1 - \delta$
such that, on $G$, for every initial value $Q_0$ and the iterates
$$Q_{k+1}(s, a) = (1 - \alpha) Q_k(s, a) + \alpha \bigl(r(s, a) +
  \gamma \max_b Q_k(Y_k(s, a), b)\bigr),$$
for every $k \le K$,
$$\max_{s, a} |Q_k(s, a) - Q^*(s, a)| \le \bigl(1 - (1 - \gamma) \alpha\bigr)^k
  \max_{s, a} |Q_0(s, a) - Q^*(s, a)| +
  \frac{c}{1 - \gamma} \sqrt{\frac{\alpha \log (2 K |S| |A| / \delta)}{2}},$$
with $\log 0 = 0$ and $\sqrt{x} = 0$ for $x < 0$.

Source: derived here, with the decomposition of [M. J. Wainwright, *Stochastic approximation
with cone-contractive operators: Sharp ℓ∞-bounds for Q-learning*, arXiv:1905.06265,
2019][wainwright2019cone], §3.1: the empirical Bellman operator as the operator of the
recursion, whose effective noise at $Q^*$ is independent of the iterates. -/
theorem norm_qLearning_sub_optimalQ_le [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {c : ℝ}
    (hc : ∀ y y', γ * (qMax (optimalQ M γ hM hγ0 hγ1) y - qMax (optimalQ M γ hM hγ0 hγ1) y') ≤ c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → S × A → Ω → S) (hY : ∀ k p, Measurable (Y k p))
    (hind : ∀ p, iIndepFun (fun k => Y k p) μ)
    (hlaw : ∀ k p y, μ.real (Y k p ⁻¹' {y}) = M.prob p.1 p.2 y)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - δ ≤ μ.real G ∧
      ∀ ω ∈ G, ∀ Q : ℕ → S × A → ℝ, (∀ k p, Q (k + 1) p = (1 - α) * Q k p +
          α * (M.reward p.1 p.2 + γ * qMax (Q k) (Y k p ω))) →
        ∀ k ≤ K, ‖Q k - optimalQ M γ hM hγ0 hγ1‖ ≤
          (1 - (1 - γ) * α) ^ k * ‖Q 0 - optimalQ M γ hM hγ0 hγ1‖ +
            c / (1 - γ) * Real.sqrt (α * Real.log (2 * K * (Fintype.card S * Fintype.card A) / δ)
              / 2) := by
  classical
  set Qs := optimalQ M γ hM hγ0 hγ1
  set Vs := qMax Qs
  set N : ℝ := Fintype.card S * Fintype.card A
  set L := Real.log (2 * K * N / δ)
  set η := c * Real.sqrt (α * L / 2)
  have h1γ : 0 < 1 - γ := by linarith
  -- the noise: the weighted sum of the centred samples of `γ V*`
  set g : S × A → S → ℝ := fun p y => γ * (Vs y - ∑ y', M.prob p.1 p.2 y' * Vs y')
  set wt : ℕ → ℕ → ℝ := fun k j => α * (1 - α) ^ (k - 1 - j)
  set Pn : ℕ → Ω → S × A → ℝ := fun k ω p => ∑ j ∈ range k, wt k j * g p (Y j p ω)
  have hg0 : ∀ p, ∑ y, M.prob p.1 p.2 y * g p y = 0 := fun p => by
    simp only [g, mul_sub, mul_left_comm (M.prob p.1 p.2 _) γ, ← mul_sum, sum_sub_distrib,
      ← sum_mul, hM.2 p.1 p.2, one_mul, sub_self]
  have hgc : ∀ p y y', g p y - g p y' ≤ c := fun p y y' => by
    have := hc y y'
    simp only [g]
    linarith
  have hη0 : 0 ≤ η := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨y⟩⟩
    · have hN : N = 0 := by simp [N]
      simp [η, L, hN]
    · have hc0 : 0 ≤ c := by simpa using hc y y
      positivity
  have hPm : ∀ k p, Measurable fun ω => Pn k ω p := fun k p =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_of_finite (g p)).comp
      (hY j p))
  set bad : Set Ω := ⋃ k ∈ Icc 1 K, ⋃ p ∈ (univ : Finset (S × A)),
    ({ω | η < Pn k ω p} ∪ {ω | η < -Pn k ω p})
  have hbad : MeasurableSet bad :=
    Finset.measurableSet_biUnion _ fun k _ => Finset.measurableSet_biUnion _ fun p _ =>
      (measurableSet_lt measurable_const (hPm k p)).union
        (measurableSet_lt measurable_const (hPm k p).neg)
  refine ⟨badᶜ, hbad.compl, ?_, ?_⟩
  · -- the probability of the event
    rw [probReal_compl_eq_one_sub hbad]
    by_cases hδ1 : 1 ≤ δ
    · linarith [measureReal_le_one (μ := μ) (s := bad)]
    push Not at hδ1
    suffices hle : μ.real bad ≤ δ by linarith
    -- the bound for one step and one pair
    have hterm : ∀ k ∈ Icc 1 K, ∀ p : S × A,
        μ.real {ω | η < Pn k ω p} + μ.real {ω | η < -Pn k ω p} ≤ δ / (K * N) := by
      intro k hk p
      have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hk1.trans (mem_Icc.1 hk).2
      have hN1 : (1 : ℝ) ≤ N := by
        have h1 : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 ⟨p.1⟩
        have h2 : 1 ≤ Fintype.card A := Fintype.card_pos
        have : (1 : ℝ) ≤ (Fintype.card S : ℝ) * Fintype.card A := by
          have h1' : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast h1
          have h2' : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast h2
          nlinarith
        exact this
      have hKN : 0 < (K : ℝ) * N := by positivity
      have hc0 : 0 ≤ c := by simpa using hc p.1 p.1
      rcases hc0.eq_or_lt with hc0 | hcpos
      · -- without range the noise vanishes
        have hgz : ∀ y, g p y = 0 := by
          obtain ⟨y₀, -, hy₀⟩ := exists_min_image univ (g p) ⟨p.1, mem_univ _⟩
          have hconst : ∀ y, g p y = g p y₀ := fun y =>
            le_antisymm (by linarith [hgc p y y₀, hc0]) (hy₀ y (mem_univ y))
          have := hg0 p
          simp only [hconst, ← sum_mul, hM.2 p.1 p.2, one_mul] at this
          intro y
          rw [hconst y, this]
        have hP0 : ∀ ω, Pn k ω p = 0 := fun ω => by simp [Pn, hgz]
        have hη : η = 0 := by simp [η, ← hc0]
        simp only [hP0, hη, neg_zero, lt_self_iff_false, Set.ofPred_false, measureReal_empty,
          add_zero]
        positivity
      -- Hoeffding's inequality for the noise and its negative
      have hL : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ]; nlinarith)
      set s2 := ∑ j ∈ range k, wt k j ^ 2
      have hs2 : s2 ≤ α := sum_sq_weight_le hα0.le hα1 k
      have hs2pos : 0 < s2 := by
        have h := single_le_sum (f := fun j => wt k j ^ 2) (fun j _ => sq_nonneg _)
          (mem_range.2 (show k - 1 < k by omega))
        have e : wt k (k - 1) = α := by simp [wt]
        simp only [e] at h
        exact lt_of_lt_of_le (by positivity) h
      have hsum : ∑ j ∈ range k, (wt k j * c / 2) ^ 2 = c ^ 2 / 4 * s2 := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      have hexp : Real.exp (-η ^ 2 / (2 * ∑ j ∈ range k, (wt k j * c / 2) ^ 2)) ≤
          δ / (2 * K * N) := by
        rw [hsum]
        have hη2 : η ^ 2 = c ^ 2 * (α * L / 2) := by
          simp only [η, mul_pow]
          rw [Real.sq_sqrt (by positivity)]
        have hle : -η ^ 2 / (2 * (c ^ 2 / 4 * s2)) ≤ -L := by
          rw [hη2, div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_pos (pow_pos hcpos 2) hL).le]
        calc Real.exp (-η ^ 2 / (2 * (c ^ 2 / 4 * s2))) ≤ Real.exp (-L) := Real.exp_le_exp.2 hle
          _ = δ / (2 * K * N) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have hw : ∀ j, 0 ≤ wt k j := fun j => mul_nonneg hα0.le (pow_nonneg (by linarith) _)
      have h1 := measureReal_le_sum_le (fun j => hY j p) (hind p) (fun j y => hlaw j p y)
        (hg0 p) (hgc p) hw k hη0
      have h2 := measureReal_le_sum_le (fun j => hY j p) (hind p) (fun j y => hlaw j p y)
        (g := fun y => -g p y) (by simp only [mul_neg, sum_neg_distrib, hg0 p, neg_zero])
        (fun y y' => show -g p y - -g p y' ≤ c by linarith [hgc p y' y]) hw k hη0
      have e2 : ∀ ω, -Pn k ω p = ∑ j ∈ range k, wt k j * -g p (Y j p ω) := fun ω => by
        simp only [Pn, mul_neg, sum_neg_distrib]
      have hsub1 : μ.real {ω | η < Pn k ω p} ≤
          μ.real {ω | η ≤ ∑ j ∈ range k, wt k j * g p (Y j p ω)} :=
        measureReal_mono fun ω (hω : η < Pn k ω p) => show η ≤ _ from le_of_lt hω
      have hsub2 : μ.real {ω | η < -Pn k ω p} ≤
          μ.real {ω | η ≤ ∑ j ∈ range k, wt k j * -g p (Y j p ω)} :=
        measureReal_mono fun ω hω => by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [← e2]
          exact le_of_lt hω
      have : δ / (2 * K * N) + δ / (2 * K * N) = δ / (K * N) := by field_simp; ring
      linarith
    calc μ.real bad ≤ ∑ k ∈ Icc 1 K, ∑ p : S × A,
          (μ.real {ω | η < Pn k ω p} + μ.real {ω | η < -Pn k ω p}) :=
          (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k _ =>
            (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun p _ =>
              measureReal_union_le _ _))
      _ ≤ ∑ k ∈ Icc 1 K, ∑ p : S × A, δ / (K * N) :=
          sum_le_sum fun k hk => sum_le_sum fun p _ => hterm k hk p
      _ ≤ δ := by
          simp only [sum_const, Nat.card_Icc, card_univ, Fintype.card_prod, nsmul_eq_mul,
            Nat.add_sub_cancel]
          push_cast
          rcases eq_or_ne ((K : ℝ) * N) 0 with h0 | h0
          · have : (K : ℝ) * ((Fintype.card S : ℝ) * Fintype.card A) = 0 := h0
            rw [show (K : ℝ) * ((Fintype.card S : ℝ) * Fintype.card A * (δ / (K * N))) =
              (K * ((Fintype.card S : ℝ) * Fintype.card A)) * (δ / (K * N)) by ring, this,
              zero_mul]
            exact hδ.le
          · rw [show (K : ℝ) * ((Fintype.card S : ℝ) * Fintype.card A * (δ / (K * N))) =
              (K * N) * (δ / (K * N)) by simp only [N]; ring, mul_div_cancel₀ _ h0]
  · -- the bound along a path of the event
    intro ω hω Q hQ k hk
    simp only [bad, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq,
      not_exists, not_or, not_lt] at hω
    have hPn0 : Pn 0 ω = 0 := by funext p; simp [Pn]
    have hPn : ∀ j ≤ k, ‖Pn j ω‖ ≤ η := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [hPn0, norm_zero]
        exact hη0
      refine (pi_norm_le_iff_of_nonneg hη0).2 fun p => ?_
      obtain ⟨h1, h2⟩ := hω j (mem_Icc.2 ⟨hj1, hj.trans hk⟩) p (mem_univ p)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    -- the sampled Bellman operators
    set T : ℕ → (S × A → ℝ) → S × A → ℝ := fun j Q' p => M.reward p.1 p.2 + γ * qMax Q' (Y j p ω)
    have hT : ∀ j Q', ‖T j Q' - T j Qs‖ ≤ γ * ‖Q' - Qs‖ := fun j Q' =>
      (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).2 fun p => by
        have hb : ∀ q, |Q' q - Qs q| ≤ ‖Q' - Qs‖ := fun q => by
          rw [← Real.norm_eq_abs, ← Pi.sub_apply]
          exact norm_le_pi_norm _ q
        have h := abs_qMax_sub_le hb (Y j p ω)
        rw [Real.norm_eq_abs, Pi.sub_apply,
          show T j Q' p - T j Qs p = γ * (qMax Q' (Y j p ω) - qMax Qs (Y j p ω)) by
            simp only [T]; ring, abs_mul, abs_of_nonneg hγ0]
        exact mul_le_mul_of_nonneg_left h hγ0
    have hQs : ∀ p, Qs p = M.reward p.1 p.2 + γ * ∑ y, M.prob p.1 p.2 y * Vs y := fun p => by
      have h := congrFun (qBellman_optimalQ hM hγ0 hγ1) p
      exact h.symm
    have hTQs : ∀ j p, T j Qs p - Qs p = g p (Y j p ω) := fun j p => by
      rw [hQs p]
      simp only [T, g, Vs]
      ring
    have hmain := norm_sub_le_of_norm_noise_le hγ0 hγ1 hT (α := fun _ => α)
      (fun _ => ⟨hα0.le, hα1⟩) (Q := Q) (P := fun j => Pn j ω)
      (fun j => by funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T]; exact hQ j p)
      hPn0 (fun j => by
        funext p
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hTQs]
        simp only [Pn, wt]
        rw [sum_range_succ, show j + 1 - 1 - j = 0 by omega, pow_zero, mul_one, mul_sum]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [show j + 1 - 1 - i = (j - 1 - i) + 1 by have := mem_range.1 hi; omega, pow_succ]
        ring) hPn
    rw [prod_const, card_range] at hmain
    refine hmain.trans (le_of_eq ?_)
    simp only [η]
    ring

end QLearning

end Cslib.MachineLearning.StochasticApproximation.QLearningFiniteTime
