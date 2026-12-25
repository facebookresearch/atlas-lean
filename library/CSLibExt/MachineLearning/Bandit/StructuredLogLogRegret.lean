/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Distributions.Gaussian.Real
import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Analysis
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPullCharges
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import MathlibExt.InformationTheory.BretagnolleHuber
import MathlibExt.InformationTheory.ScalarGaussianKL

/-!
# A structured bandit with `log log n` regret in a class of policies: the lower bound

Two arms have Gaussian rewards of variance `1`. Under the reference parameter `θ₀` the means are
`0` and `-1`; under the parameter `θᵢ`, `i ≥ 1`, they are `εᵢ = 1 / √nᵢ` and `bᵢ = √(2ⁱ / i)`,
where `nᵢ = 2 ^ 2 ^ i`. Arm `0` is the better arm under `θ₀`, arm `1` under every `θᵢ`. The
rewards of arm `0` barely tell `θ₀` from `θᵢ`, so a policy that plays arm `1` rarely under `θ₀`
cannot detect `θᵢ`; but `bᵢ` is large for large `i`, so a few plays of arm `1` rule out the `θᵢ`
with large `i`.

* `structuredLogLog_tradeoff`: for every policy and every horizon `n`, the regret `R₀(n)` under
  `θ₀` and the expected number `E[T₀(n)]` of plays of arm `0` under the parameter with means `ε`
  and `b` satisfy `R₀(n) + E[T₀(n)] ≥ (n / 2) exp (-n ε² / 2 - (1 + b)² R₀(n) / 2)`.
* `structuredLogLog_regret_ge`: if `Eᵢ[T₀(nᵢ)] ≤ C √nᵢ`, then `R₀(nᵢ)` is at least
  `min (√nᵢ, 2 log (√nᵢ / (2 √e (1 + C))) / (1 + bᵢ)²)`, and at least
  `log log nᵢ / 4 - 2 log (2 √e (1 + C))`.

So no policy with `Eᵢ[T₀(nᵢ)] ≤ C √nᵢ` for every `i` has bounded regret under `θ₀`. The class is
needed: with consistency under every `θᵢ` alone, a policy with bounded regret under `θ₀` exists.
Both facts, and a policy of the class with regret `O(log log n)` under `θ₀`, are in
`CSLibExt.MachineLearning.Bandit.StructuredLogLogPolicy`.

## Proof outline

In round `t + 1`, by the Bretagnolle–Huber inequality, the chance of arm `1` under `θ₀` plus the
chance of arm `0` under `θᵢ` is at least `exp (-D) / 2`, where `D` is the relative entropy of the
laws of the first `t` rounds: `D = E₀[T₀(t)] ε² / 2 + E₀[T₁(t)] (1 + b)² / 2`, at most
`n ε² / 2 + (1 + b)² R₀(n) / 2`. Summing over the rounds gives the first theorem. At `n = nᵢ`,
`n εᵢ² = 1`; either `R₀(nᵢ) ≥ √nᵢ`, or `R₀(nᵢ) + Eᵢ[T₀(nᵢ)] < (1 + C) √nᵢ` and the first theorem
gives the bound. Then `(1 + bᵢ)² ≤ 4 · 2ⁱ / i` and `log nᵢ = 2ⁱ log 2 ≥ 2ⁱ log log nᵢ / i`.

## References

* [T. Lattimore and R. Munos, *Bounded regret for finite-armed structured bandits*, Advances in
  Neural Information Processing Systems 27, 2014][lattimore2014bounded] (read: Sections 6 and 8
  and Appendix A).
* [S. Bubeck, V. Perchet and P. Rigollet, *Bounded regret in stochastic multi-armed bandits*,
  Proceedings of the 26th Annual Conference on Learning Theory, 2013][bubeck2013bounded] (read:
  Section 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

-- The expected number of pulls of an arm is the sum over the rounds of the expected chance that
-- the policy pulls it.
private theorem integral_pullCount_eq_sum_kernel {k : ℕ} (ν : StochasticBandit k) (π : Policy k)
    (n : ℕ) (i : Fin k) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n =
      (∑ t : Fin n, ∫⁻ h, π.kernel t h {i} ∂canonicalLaw ν π t).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun h => Nat.cast_nonneg _)
    ((measurable_of_countable _).comp (measurable_pullCount i)).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [lintegral_pullCount_eq_sum_policy_singleton]

-- The expected chance of an arm is at most `1`.
private theorem lintegral_kernel_le_one (π : Policy 2) {t : ℕ} (μ : Measure (History 2 t))
    [IsProbabilityMeasure μ] (i : Fin 2) : ∫⁻ h, π.kernel t h {i} ∂μ ≤ 1 :=
  (lintegral_mono fun _ => prob_le_one).trans (by simp)

-- Bretagnolle–Huber for round `t + 1`: arm `1` under the first bandit or arm `0` under the
-- second has total expected chance at least `exp (-D) / 2`, where `D` is the relative entropy of
-- the laws of the first `t` rounds; the arm itself is drawn from the same kernel.
private theorem lintegral_kernel_add_ge (ν ν' : StochasticBandit 2) (π : Policy 2) (t : ℕ) :
    2⁻¹ * EReal.exp (-(klDiv (canonicalLaw ν π t) (canonicalLaw ν' π t) : EReal)) ≤
      ∫⁻ h, π.kernel t h {1} ∂canonicalLaw ν π t +
        ∫⁻ h, π.kernel t h {0} ∂canonicalLaw ν' π t := by
  have hA : MeasurableSet {p : History 2 t × Fin 2 | p.2 = 1} :=
    measurable_snd (measurableSet_singleton 1)
  have e1 : ∫⁻ h, π.kernel t h {1} ∂canonicalLaw ν π t =
      (canonicalLaw ν π t ⊗ₘ π.kernel t) {p | p.2 = 1} := (Measure.compProd_apply hA).symm
  have e0 : ∫⁻ h, π.kernel t h {0} ∂canonicalLaw ν' π t =
      (canonicalLaw ν' π t ⊗ₘ π.kernel t) {p | p.2 = 0} :=
    (Measure.compProd_apply (measurable_snd (measurableSet_singleton 0))).symm
  have hc : {p : History 2 t × Fin 2 | p.2 = 0} = {p : History 2 t × Fin 2 | p.2 = 1}ᶜ := by
    ext ⟨h, a⟩
    fin_cases a <;> simp
  rw [e1, e0, hc, ← klDiv_compProd_left (canonicalLaw ν π t) (canonicalLaw ν' π t) (π.kernel t)]
  exact inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl _ _ hA

-- The relative entropy of two Gaussian laws of variance `1`.
private theorem klDiv_gaussian_one (m₁ m₂ : ℝ) :
    klDiv (gaussianReal m₁ 1) (gaussianReal m₂ 1) = ENNReal.ofReal ((m₁ - m₂) ^ 2 / 2) := by
  rw [MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance _ _ _ one_pos]
  congr 1
  push_cast
  ring

/-- **Under the reference parameter, few plays of the worse arm leave the shifted parameter
undetected.** Let $\varepsilon$ and $b$ be real numbers. Let $\nu_0$ be the two-armed bandit whose
arm $0$ has the Gaussian law $\mathcal N(0, 1)$ and whose arm $1$ has the law
$\mathcal N(-1, 1)$, and let $\nu$ be the two-armed bandit whose arms have the laws
$\mathcal N(\varepsilon, 1)$ and $\mathcal N(b, 1)$. For a policy, which chooses the arm of each
round from the arms and rewards of the earlier rounds, possibly at random, let $R_0(n)$ be its
regret after $n$ rounds on $\nu_0$, $n$ times the larger mean minus the expected sum of the
rewards, and let $E_\nu[T_0(n)]$ be the expected number of rounds among the first $n$ in which it
plays arm $0$ on $\nu$. Then for every policy and every $n$,
$$R_0(n) + E_\nu[T_0(n)] \ge \frac n2 \exp\Big(-\frac{n \varepsilon^2}{2} -
\frac{(1 + b)^2 R_0(n)}{2}\Big).$$

Source: the argument of the proof of Theorem 9 of [T. Lattimore and R. Munos, *Bounded regret
for finite-armed structured bandits*, Advances in Neural Information Processing Systems 27,
2014][lattimore2014bounded] (read: Theorem 9 and its proof, where arm $0$ has the same law in the
two bandits), which uses Lemma 4 of [S. Bubeck, V. Perchet and P. Rigollet, *Bounded regret in
stochastic multi-armed bandits*, Proceedings of the 26th Annual Conference on Learning Theory,
2013][bubeck2013bounded] (read: Lemma 4 and the proof of Theorem 6). Derived here: arm $0$ has
different laws in the two bandits, which adds $n \varepsilon^2 / 2$ to the exponent. -/
theorem structuredLogLog_tradeoff (ν₀ ν : StochasticBandit 2) (π : Policy 2) (ε b : ℝ)
    (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1)
    (hν : ν.law 0 = gaussianReal ε 1 ∧ ν.law 1 = gaussianReal b 1) (n : ℕ) :
    n / 2 * Real.exp (-(n * ε ^ 2 / 2) - (1 + b) ^ 2 * regret ν₀ π n / 2) ≤
      regret ν₀ π n + ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν π n := by
  -- The means of the reference bandit.
  have hg : ∀ c : ℝ, Integrable (fun x : ℝ => x) (gaussianReal c 1) := fun c =>
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hf₀ : ν₀.HasFiniteMeans := fun i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [h₀.1]; exact hg _
    · rw [h₀.2]; exact hg _
  have hm₀ : ν₀.mean 0 = 0 := by rw [StochasticBandit.mean, h₀.1]; exact integral_id_gaussianReal
  have hm₁ : ν₀.mean 1 = -1 := by
    rw [StochasticBandit.mean, h₀.2]; exact integral_id_gaussianReal
  set c₁ : ℕ → ℝ≥0∞ := fun t => ∫⁻ h, π.kernel t h {1} ∂canonicalLaw ν₀ π t
  set c₂ : ℕ → ℝ≥0∞ := fun t => ∫⁻ h, π.kernel t h {0} ∂canonicalLaw ν π t
  have hc₁ : ∀ t, c₁ t ≠ ∞ := fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_kernel_le_one π _ 1)
  have hc₂ : ∀ t, c₂ t ≠ ∞ := fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_kernel_le_one π _ 0)
  -- The regret under the reference bandit is the expected number of plays of arm `1`.
  have hR : regret ν₀ π n = (∑ t : Fin n, c₁ t).toReal := by
    rw [GaussianCommitComparison.regret_two_eq ν₀ π n 0 1 (by rw [hm₀, hm₁]; norm_num) hf₀,
      integral_pullCount_eq_sum_kernel, hm₀, hm₁]
    ring
  have hE : ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν π n = (∑ t : Fin n, c₂ t).toReal :=
    integral_pullCount_eq_sum_kernel ν π n 0
  set S : ℝ≥0∞ := ∑ t : Fin n, c₁ t
  have hS : S ≠ ∞ := ENNReal.sum_ne_top.2 fun (t : Fin n) _ => hc₁ t
  set A := S.toReal
  set X : ℝ≥0∞ := (n : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2 / 2) + S * ENNReal.ofReal ((1 + b) ^ 2 / 2)
  have hX : X ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top⟩
  have hXr : X.toReal = n * ε ^ 2 / 2 + (1 + b) ^ 2 * A / 2 := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  -- The relative entropy of the laws of `t ≤ n` rounds.
  have hKL : ∀ t : Fin n, klDiv (canonicalLaw ν₀ π t) (canonicalLaw ν π t) ≤ X := by
    intro t
    obtain ⟨hdec, hcount⟩ := klDiv_canonicalLaw_eq_sum ν₀ ν π t
    have h0 : ∑ s : Fin t, canonicalLaw ν₀ π t {h | (h s).1 = 0} ≤ (n : ℝ≥0∞) := by
      rw [hcount 0]
      calc ∫⁻ h, (pullCount 0 h : ℝ≥0∞) ∂canonicalLaw ν₀ π t ≤ ∫⁻ _h, (t : ℝ≥0∞)
            ∂canonicalLaw ν₀ π t := lintegral_mono fun h => by exact_mod_cast pullCount_le 0 h
        _ ≤ n := by rw [lintegral_const, measure_univ, mul_one]; exact_mod_cast t.isLt.le
    have h1 : ∑ s : Fin t, canonicalLaw ν₀ π t {h | (h s).1 = 1} ≤ S := by
      rw [hcount 1, lintegral_pullCount_eq_sum_policy_singleton]
      change ∑ s : Fin t, c₁ s ≤ ∑ s : Fin n, c₁ s
      rw [Fin.sum_univ_eq_sum_range (fun s => c₁ s) t, Fin.sum_univ_eq_sum_range (fun s => c₁ s) n]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 t.isLt.le)
    have e1 : ((0 : ℝ) - ε) ^ 2 / 2 = ε ^ 2 / 2 := by ring
    have e2 : ((-1 : ℝ) - b) ^ 2 / 2 = (1 + b) ^ 2 / 2 := by ring
    rw [hdec, Fin.sum_univ_two, h₀.1, h₀.2, hν.1, hν.2, klDiv_gaussian_one, klDiv_gaussian_one,
      e1, e2]
    exact add_le_add (mul_le_mul_left h0 _) (mul_le_mul_left h1 _)
  -- Each round contributes at least half the exponential of minus the relative entropy.
  have hpt : ∀ t : Fin n, 2⁻¹ * Real.exp (-(n * ε ^ 2 / 2) - (1 + b) ^ 2 * A / 2) ≤
      (c₁ t).toReal + (c₂ t).toReal := by
    intro t
    have h := lintegral_kernel_add_ge ν₀ ν π t
    have hD_ne : klDiv (canonicalLaw ν₀ π t) (canonicalLaw ν π t) ≠ ∞ :=
      ne_top_of_le_ne_top hX (hKL t)
    have hDr := ENNReal.toReal_mono hX (hKL t)
    rw [hXr] at hDr
    rw [← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_neg, EReal.exp_coe] at h
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc₁ t, hc₂ t⟩) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_add (hc₁ t) (hc₂ t)] at h2
    calc 2⁻¹ * Real.exp (-(n * ε ^ 2 / 2) - (1 + b) ^ 2 * A / 2)
        ≤ 2⁻¹ * Real.exp (-(klDiv (canonicalLaw ν₀ π t) (canonicalLaw ν π t)).toReal) := by
          gcongr
          linarith
      _ ≤ _ := h2
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun t _ => hpt t
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← ENNReal.toReal_sum fun (t : Fin n) _ => hc₁ (t : ℕ),
    ← ENNReal.toReal_sum fun (t : Fin n) _ => hc₂ (t : ℕ)] at hsum
  rw [hE, hR]
  linarith

/-- **No policy that plays the worse arm at most of order `√nᵢ` times under every shifted parameter
has bounded regret under the reference parameter.** Let $i \ge 1$, $n_i = 2^{2^i}$,
$\varepsilon_i = 1 / \sqrt{n_i}$ and $b_i = \sqrt{2^i / i}$. Let $\nu_0$ be the two-armed bandit
whose arm $0$ has the Gaussian law $\mathcal N(0, 1)$ and whose arm $1$ has the law
$\mathcal N(-1, 1)$, and let $\nu_i$ be the two-armed bandit whose arms have the laws
$\mathcal N(\varepsilon_i, 1)$ and $\mathcal N(b_i, 1)$. For a policy, which chooses the arm of each
round from the arms and rewards of the earlier rounds, possibly at random, let $R_0(n)$ be its
regret after $n$ rounds on $\nu_0$, $n$ times the larger mean minus the expected sum of the rewards,
and let $E_i[T_0(n)]$ be the expected number of rounds among the first $n$ in which it plays arm $0$
on $\nu_i$. Let $C$ be a real number. If $E_i[T_0(n_i)] \le C \sqrt{n_i}$, then

1. $R_0(n_i) \ge \min\Big(\sqrt{n_i}, \dfrac{2 \log\big(\sqrt{n_i} / (2 \sqrt e (1 + C))\big)}
   {(1 + b_i)^2}\Big)$;
2. $R_0(n_i) \ge \dfrac{\log \log n_i}{4} - 2 \log\big(2 \sqrt e (1 + C)\big)$.

So among the policies with $E_i[T_0(n_i)] \le C \sqrt{n_i}$ for every $i \ge 1$, which holds when
the regret on every $\nu_i$ at the horizon $n_i$ is at most $C (b_i - \varepsilon_i) \sqrt{n_i}$,
none has bounded regret on $\nu_0$. The class is needed: with consistency on every $\nu_i$ alone, a
policy with bounded regret on $\nu_0$ exists.

Source: derived here, for the class of policies above. Background: [T. Lattimore and R. Munos,
*Bounded regret for finite-armed structured bandits*, Advances in Neural Information Processing
Systems 27, 2014][lattimore2014bounded] (read: Section 8, p. 9, and Appendix A, pp. 10–12), which
asks, without naming a class of policies, whether the optimal regret of some problem grows more
slowly than the logarithm of the horizon without being bounded; its Theorem 12 (p. 11), stated
without proof, bounds from below the regret under the other parameters when the regret under a
reference parameter like this one is bounded. -/
theorem structuredLogLog_regret_ge (ν₀ ν : StochasticBandit 2) (π : Policy 2) {i : ℕ}
    (hi : 1 ≤ i) (C : ℝ) (h₀ : ν₀.law 0 = gaussianReal 0 1 ∧ ν₀.law 1 = gaussianReal (-1) 1) :
    let N : ℕ := 2 ^ 2 ^ i
    let b : ℝ := √(2 ^ i / i)
    ν.law 0 = gaussianReal (1 / √N) 1 ∧ ν.law 1 = gaussianReal b 1 →
    ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν π N ≤ C * √N →
    min (√N) (2 * Real.log (√N / (2 * Real.exp (1 / 2) * (1 + C))) / (1 + b) ^ 2) ≤
        regret ν₀ π N ∧
      Real.log (Real.log N) / 4 - 2 * Real.log (2 * Real.exp (1 / 2) * (1 + C)) ≤
        regret ν₀ π N := by
  intro N b hν hC
  set R := regret ν₀ π N
  set E := ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν π N
  have hN : (N : ℝ) = 2 ^ 2 ^ i := by simp [N]
  have hN4 : (4 : ℝ) ≤ N := by
    rw [hN]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ 2 ^ i := pow_le_pow_right₀ (by norm_num)
      (by have := Nat.one_lt_two_pow_iff.2 (show i ≠ 0 by omega); omega)
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hsq : √(N : ℝ) * √N = N := Real.mul_self_sqrt hNpos.le
  have hsqpos : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  have hE0 : 0 ≤ E := integral_nonneg fun h => Nat.cast_nonneg _
  have hC0 : 0 ≤ C := by
    by_contra h
    push Not at h
    have : C * √N < 0 := mul_neg_of_neg_of_pos h hsqpos
    linarith
  have hR0 : 0 ≤ R := by
    have hg : ∀ c : ℝ, Integrable (fun x : ℝ => x) (gaussianReal c 1) := fun c =>
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    refine regret_nonneg ν₀ π (fun j => ?_) N
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · rw [h₀.1]; exact hg _
    · rw [h₀.2]; exact hg _
  set K := 2 * Real.log (2 * Real.exp (1 / 2) * (1 + C))
  have hK : 0 ≤ K := by
    have : 1 ≤ 2 * Real.exp (1 / 2) * (1 + C) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      nlinarith
    have := Real.log_nonneg this
    positivity
  have hlogN : Real.log N = 2 ^ i * Real.log 2 := by
    rw [hN, Real.log_pow]; push_cast; ring
  have hlog2 : 2 * Real.log (√(N : ℝ)) = Real.log N := by
    rw [← Real.log_rpow hsqpos, Real.rpow_two, sq, hsq]
  -- The first bound.
  have h1 : min (√N) (2 * Real.log (√N / (2 * Real.exp (1 / 2) * (1 + C))) / (1 + b) ^ 2) ≤ R := by
    by_cases hR : √(N : ℝ) ≤ R
    · exact (min_le_left _ _).trans hR
    · push Not at hR
      refine (min_le_right _ _).trans ?_
      have ht := structuredLogLog_tradeoff ν₀ ν π (1 / √N) b h₀ hν N
      have hε : (N : ℝ) * (1 / √N) ^ 2 / 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]; field_simp
      rw [hε] at ht
      have hlt : (N : ℝ) / 2 * Real.exp (-(1 / 2) - (1 + b) ^ 2 * R / 2) < (1 + C) * √N := by
        nlinarith
      have hD : 0 < 2 * Real.exp (1 / 2) * (1 + C) := by positivity
      have hexp : Real.exp (-(1 / 2) - (1 + b) ^ 2 * R / 2) < 2 * (1 + C) / √N := by
        rw [lt_div_iff₀ hsqpos]
        have : (N : ℝ) / 2 * Real.exp (-(1 / 2) - (1 + b) ^ 2 * R / 2) =
            √N * (√N * Real.exp (-(1 / 2) - (1 + b) ^ 2 * R / 2)) / 2 := by
          rw [← mul_assoc, hsq]; ring
        nlinarith [Real.exp_pos (-(1 / 2) - (1 + b) ^ 2 * R / 2)]
      have hlog := (Real.lt_log_iff_exp_lt (by positivity)).2 hexp
      have e : Real.log (√N / (2 * Real.exp (1 / 2) * (1 + C))) =
          -(1 / 2) - Real.log (2 * (1 + C) / √N) := by
        rw [Real.log_div hsqpos.ne' hD.ne', Real.log_div (by positivity) hsqpos.ne',
          Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_exp]
        ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
  refine ⟨h1, ?_⟩
  -- The second bound, from the first.
  have hloglog : Real.log (Real.log N) ≤ i * Real.log 2 := by
    rw [hlogN]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (2 ^ i * Real.log 2) ≤ Real.log (2 ^ i) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) i]
      _ = i * Real.log 2 := by rw [Real.log_pow]
  have hi2 : (i : ℝ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hb2 : b ^ 2 = 2 ^ i / i := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hip : (0 : ℝ) < i := by exact_mod_cast hi
  refine le_trans ?_ h1
  refine le_min ?_ ?_
  · -- `log log N / 4 ≤ √N`.
    have hl1 : Real.log (Real.log N) ≤ Real.log N := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log N by
        rw [hlogN]; positivity)
      linarith
    have hl2 : Real.log (√(N : ℝ)) ≤ √N := by
      have := Real.log_le_sub_one_of_pos hsqpos; linarith
    linarith
  · have e : 2 * Real.log (√N / (2 * Real.exp (1 / 2) * (1 + C))) = Real.log N - K := by
      rw [Real.log_div hsqpos.ne' (by positivity), mul_sub, hlog2]
    rw [e]
    have hb1 : 1 ≤ (1 + b) ^ 2 := by nlinarith
    have hup : (1 + b) ^ 2 ≤ 4 * 2 ^ i / i := by
      have : (1 + b) ^ 2 ≤ 2 * (1 + b ^ 2) := by nlinarith [sq_nonneg (1 - b)]
      rw [hb2] at this
      rw [le_div_iff₀ hip]
      have h' : 2 * (1 + 2 ^ i / i) * (i : ℝ) = 2 * i + 2 * 2 ^ i := by field_simp
      nlinarith
    have hlead : (i : ℝ) * Real.log 2 / 4 ≤ Real.log N / (1 + b) ^ 2 := by
      rw [le_div_iff₀ (by positivity), hlogN]
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have := mul_le_mul_of_nonneg_left hup (show 0 ≤ (i : ℝ) * Real.log 2 / 4 by positivity)
      calc (i : ℝ) * Real.log 2 / 4 * (1 + b) ^ 2 ≤ (i : ℝ) * Real.log 2 / 4 * (4 * 2 ^ i / i) :=
            this
        _ = 2 ^ i * Real.log 2 := by field_simp
    have hKb : K / (1 + b) ^ 2 ≤ K := div_le_self hK hb1
    rw [sub_div]
    linarith

end Cslib.MachineLearning.Bandit
