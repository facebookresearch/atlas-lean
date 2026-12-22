/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLUCB.LaiRobbins
public import CSLibExt.MachineLearning.KLUCB.OptimalTail
public import CSLibExt.MachineLearning.KLUCB.UpperCount
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Regret of KL-UCB for Bernoulli conversion rates

The horizon-free policy uses the exploration parameter three. All arms have interior conversion
probabilities; ties among arms of maximal mean are allowed.

## Main statements

* `exists_integral_pullCount_klucb_le_budget`: for every $v > 1 / d(p_i, p^*)$, the expected
  number of pulls of a suboptimal arm $i$ is at most $v (\log n + 3 \log \log n) + C$ for every
  $n \ge 3$.
* `klucb_asymptoticallyOptimal`: KL-UCB is consistent over the interior Bernoulli class, and its
  expected pull counts and regret, divided by $\log n$, converge to the Lai–Robbins constants.

## References

* A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
  Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
  <https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>: Algorithm 1, p. 363;
  Theorems 1 and 2, p. 363; Corollary 3, pp. 363–364.
-/

public section

open MathlibExt.InformationTheory (binaryRelativeEntropy)
open MeasureTheory Filter Finset Topology Set
open Cslib.MachineLearning.Bandit
namespace Cslib.MachineLearning.KLUCB

private theorem exists_strict_cuts {D : unitInterval × unitInterval → ℝ} {p q : unitInterval}
    (hpq : p < q) (hD : ContinuousAt D (p, q)) {u : ℝ} (hu : D (p, q) < u) :
    ∃ a b : unitInterval, p < a ∧ a < b ∧ b < q ∧ D (a, b) < u := by
  have he : {x | D x < u} ∈ 𝓝 (p, q) := hD (Iio_mem_nhds hu)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp he
  let z : ℝ := min (ε / 2) (((q : ℝ) - p) / 4)
  have hpq' : (p : ℝ) < q := hpq
  have hz : 0 < z := lt_min (by linarith) (by linarith)
  have hzε : z ≤ ε / 2 := min_le_left _ _
  have hzg : z ≤ ((q : ℝ) - p) / 4 := min_le_right _ _
  let a : unitInterval := ⟨(p : ℝ) + z, by constructor <;> linarith [p.2.1, q.2.2]⟩
  let b : unitInterval := ⟨(q : ℝ) - z, by constructor <;> linarith [p.2.1, q.2.2]⟩
  refine ⟨a, b, ?_, ?_, ?_, hεs ?_⟩
  · change (p : ℝ) < p + z
    linarith
  · change (p : ℝ) + z < q - z
    linarith
  · change (q : ℝ) - z < q
    linarith
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    change dist ((p : ℝ) + z) p < ε ∧ dist ((q : ℝ) - z) q < ε
    simp only [Real.dist_eq, add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos hz]
    constructor <;> linarith

private theorem eventually_count_div_log_le_of_budget {F : ℕ → ℝ} {D C u : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, F n ≤ budget n / D + C) (hu : 1 / D < u) :
    ∀ᶠ n : ℕ in atTop, F n / Real.log n ≤ u := by
  have hl : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ ↦ C / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have ht : Tendsto (fun n : ℕ ↦ (budget n / D + C) / Real.log n) atTop (𝓝 (1 / D)) := by
    have hh := (tendsto_budget_div_log.div_const D).add hc
    rw [add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [add_div, div_right_comm]
  filter_upwards [h, ht.eventually (Iio_mem_nhds hu), hl.eventually_ge_atTop 0] with n hn h' hp
  exact (div_le_div_of_nonneg_right hn hp).trans (le_of_lt h')

private theorem sharp_count_envelope {k : ℕ} [NeZero k] (p : Fin k → unitInterval) (π : Policy k)
    (i : Fin k) (D : unitInterval × unitInterval → ℝ) (hi : p i < maxProb p)
    (hD : ContinuousAt D (p i, maxProb p)) (hpos : 0 < D (p i, maxProb p))
    (env : ∀ η θ : unitInterval, p i < η → η < θ → θ < maxProb p →
      ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
        (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) ≤ budget n / D (η, θ) + C)
    {v : ℝ} (hv : 1 / D (p i, maxProb p) < v) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) ≤ v * budget n + C := by
  have hrec : ContinuousAt (fun z ↦ (1 : ℝ) / D z) (p i, maxProb p) :=
    continuousAt_const.div hD hpos.ne'
  obtain ⟨η, θ, h1, h2, h3, hcut⟩ := exists_strict_cuts hi hrec hv
  obtain ⟨C, hC⟩ := env η θ h1 h2 h3
  refine ⟨C, fun n hn ↦ (hC n hn).trans ?_⟩
  have hb : 0 ≤ budget n := (Real.log_natCast_nonneg n).trans (log_le_budget hn)
  have h := mul_le_mul_of_nonneg_right hcut.le hb
  rw [div_mul_eq_mul_div, one_mul] at h
  exact add_le_add h le_rfl

private theorem eventually_sharp_count {k : ℕ} [NeZero k] (p : Fin k → unitInterval) (π : Policy k)
    (i : Fin k) (D : unitInterval × unitInterval → ℝ) (hi : p i < maxProb p)
    (hD : ContinuousAt D (p i, maxProb p)) (hpos : 0 < D (p i, maxProb p))
    (env : ∀ η θ : unitInterval, p i < η → η < θ → θ < maxProb p →
      ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
        (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) ≤ budget n / D (η, θ) + C)
    {v : ℝ} (hv : 1 / D (p i, maxProb p) < v) :
    ∀ᶠ n : ℕ in atTop,
      (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) π n) / Real.log n ≤ v := by
  have hrec : ContinuousAt (fun z ↦ (1 : ℝ) / D z) (p i, maxProb p) :=
    continuousAt_const.div hD hpos.ne'
  obtain ⟨η, θ, h1, h2, h3, hcut⟩ := exists_strict_cuts hi hrec hv
  obtain ⟨C, hC⟩ := env η θ h1 h2 h3
  exact eventually_count_div_log_le_of_budget ((eventually_ge_atTop 3).mono hC) hcut

variable {k : ℕ} [NeZero k]

private theorem fixed_cut_count (p : Fin k → unitInterval) (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (i : Fin k) (η θ : unitInterval) (hη : p i < η) (hηθ : η < θ) (hθ : θ < maxProb p) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb n) ≤
        budget n / (binaryRelativeEntropy η θ).toReal + C := by
  obtain ⟨a, ha⟩ := exists_eq_maxProb p
  have hθp : θ < p a := by simpa only [ha] using hθ
  obtain ⟨C₁, h₁⟩ := exists_sum_measureReal_lt_stackRate_le p i hη
  obtain ⟨C₂, h₂⟩ := exists_sum_integral_exp_binaryRelativeEntropy_stackRate_le hθp (hp a).2.ne
  refine ⟨(max k 2 : ℕ) + C₁ + C₂, fun n hn ↦ ?_⟩
  have h := integral_pullCount_klucb_le (bernoulliBandit p) a i hηθ (hθp.trans (hp a).2) n
  have hb : 0 ≤ budget n := (Real.log_natCast_nonneg n).trans (log_le_budget hn)
  rw [max_eq_left hb] at h
  linarith [h₁ n, h₂ n]

private theorem optimal_prob_mem (p : Fin k → unitInterval) (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    maxProb p ∈ Set.Ioo 0 1 := by
  obtain ⟨a, ha⟩ := exists_eq_maxProb p
  exact ha ▸ hp a

/-- **Finite-horizon pull bound for a suboptimal Bernoulli arm.** Let $k\ge1$ and let arm $j$ pay
$1$ with probability $p_j\in(0,1)$ and $0$ otherwise. Write $p^*=\max_j p_j$, and for an arm $i$
with $p_i<p^*$ let $d_i=d(p_i,p^*)$ be the binary relative entropy from $p_i$ to $p^*$, in nats.
For every real $v>1/d_i$ there is a real number $C$, independent of the horizon, such that for
every $n\ge3$, KL-UCB with exploration parameter $3$ satisfies
$\mathbb{E}[N_i(n)]\le v(\log n+3\log(\log n))+C$. Here $N_i(n)$ counts the pulls of arm $i$ in
the first $n$ rounds, and the expectation is under the canonical bandit model. Ties among optimal
arms are allowed.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Theorem 2,
p. 363 (for rewards bounded in $[0,1]$, $c=3$ and every $\varepsilon>0$, a bound by
$(1+\varepsilon)\log(n)/d(\mu_a,\mu_{a^*})$ plus $C_1\log(\log(n))$ plus
$C_2(\varepsilon)/n^{\beta(\varepsilon)}$, with a constant $C_1$ and positive functions
$C_2,\beta$ of $\varepsilon$). The source does not state the bound above, whose constant $C$
depends on $v$ and on the success probabilities; it is proved here for interior Bernoulli
rewards. -/
theorem exists_integral_pullCount_klucb_le_budget (p : Fin k → unitInterval)
    (hp : ∀ j, p j ∈ Set.Ioo 0 1) {i : Fin k} (hi : p i < maxProb p) {v : ℝ}
    (hv : (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹ < v) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb n) ≤ v * budget n + C := by
  have hm := optimal_prob_mem p hp
  exact sharp_count_envelope p klucb i _ hi
    (MathlibExt.InformationTheory.continuousAt_toReal_binaryRelativeEntropy hm.1.ne' hm.2.ne)
    (MathlibExt.InformationTheory.toReal_binaryRelativeEntropy_pos hi.ne hm.1.ne' hm.2.ne)
    (fixed_cut_count p hp i) (by simpa only [one_div] using hv)

private theorem eventually_expected_count_klucb_le_log (p : Fin k → unitInterval)
    (hp : ∀ j, p j ∈ Set.Ioo 0 1) {i : Fin k} (hi : p i < maxProb p) {v : ℝ}
    (hv : (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹ < v) :
    ∀ᶠ n : ℕ in atTop, (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb n) ≤
      v * Real.log n := by
  have hm := optimal_prob_mem p hp
  have h := eventually_sharp_count p klucb i _ hi
    (MathlibExt.InformationTheory.continuousAt_toReal_binaryRelativeEntropy hm.1.ne' hm.2.ne)
    (MathlibExt.InformationTheory.toReal_binaryRelativeEntropy_pos hi.ne hm.1.ne' hm.2.ne)
    (fixed_cut_count p hp i) (v := v) (by simpa only [one_div] using hv)
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))).mp hn

/-- **Asymptotically optimal allocation for Bernoulli KL-UCB.** Let $k\ge1$ and let arm $j$ pay
$1$ with probability $p_j\in(0,1)$ and $0$ otherwise. Write $p^*=\max_j p_j$,
$\Delta_i=p^*-p_i$, and $d_i=d(p_i,p^*)$ for the binary relative entropy from $p_i$ to $p^*$, in
nats. KL-UCB with exploration parameter $3$ is consistent over the bandits whose arms all have
such laws: on each of them its regret is $o(n^a)$ for every $a>0$. Under the canonical bandit
model, for every arm $i$ with $p_i<p^*$ the expected number $\mathbb{E}[N_i(n)]$ of pulls of
arm $i$ in the first $n$ rounds satisfies $\mathbb{E}[N_i(n)]/\log n\to1/d_i$ as $n\to\infty$,
and the regret satisfies $R_n/\log n\to\sum_{i:\Delta_i>0}\Delta_i/d_i$. Ties among optimal
arms are allowed, and an empty sum is $0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376
([publisher PDF](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf)): Theorem 1,
p. 363 (the upper bound
$\limsup_{n\to\infty}\mathbb{E}[R_n]/\log(n)\le\sum_{a:\mu_a<\mu_{a^*}}\delta_a$ with
$\delta_a=(\mu_{a^*}-\mu_a)/d(\mu_a,\mu_{a^*})$) and Theorem 2, p. 363 (the upper bound
$\limsup_{n\to\infty}\mathbb{E}[N_n(a)]/\log(n)\le1/d(\mu_a,\mu_{a^*})$), both for rewards
bounded in $[0,1]$ and $c=3$, and Corollary 3, pp. 363–364 (for Bernoulli rewards the regret of
KL-UCB matches the lower bound of Lai and Robbins and of Burnetas and Katehakis). The source
does not state consistency over the interior Bernoulli class or these limits of expectations;
they are proved here for success probabilities in $(0,1)$. -/
theorem klucb_asymptoticallyOptimal {p : Fin k → unitInterval} (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    IsConsistent (fun _ ↦ bernoulliClass) (klucb (k := k)) ∧
    (∀ i, p i < maxProb p → Tendsto (fun n : ℕ ↦
      (∫ h, (pullCount i h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb n) / Real.log n) atTop
      (𝓝 (binaryRelativeEntropy (p i) (maxProb p)).toReal⁻¹)) ∧
    Tendsto (fun n : ℕ ↦ regret (bernoulliBandit p) klucb n / Real.log n) atTop
      (𝓝 (∑ i ∈ univ.filter (fun i ↦ p i < maxProb p),
        ((maxProb p : ℝ) - p i) / (binaryRelativeEntropy (p i) (maxProb p)).toReal)) :=
  tendsto_div_log_of_eventually_le (fun p h _ hi _ hc ↦
    eventually_expected_count_klucb_le_log p h hi hc) hp

end Cslib.MachineLearning.KLUCB
