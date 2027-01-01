/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Distributions.Gaussian.Real
import CSLibExt.MachineLearning.Bandit.ArmChances
import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Analysis
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import CSLibExt.MachineLearning.Bandit.ThompsonSamplingPullCharges
import MathlibExt.InformationTheory.ScalarGaussianKL

/-!
# A trade-off between two bandits that share an arm

Two two-armed bandits have the same law for arm `0`, with mean `m`; arm `1` has the law
`N(m - a, 1)` in the first and `N(m + b, 1)` in the second, with `a, b > 0`. Each pull of arm `1`
adds `(a + b)² / 2` to the relative entropy between the two bandits, and a pull of arm `0` adds
nothing. So, if `E₁` is the expected number of pulls of arm `1` in `n` rounds of the first bandit,
where it is worse, then the expected number of pulls of arm `0` in `n` rounds of the second, where
arm `0` is worse, is at least `(n/2) exp (-(a + b)² E₁ / 2) - E₁`.

* `regret_tradeoff_of_shared_arm`: for every policy and every horizon `n`, the regrets satisfy
  `R₁/a + R₂/b ≥ (n/2) exp (-(a + b)² R₁ / (2a))`; so a regret `R₁` of smaller order than
  `log n` forces a regret `R₂` of order almost `n`.
* `max_regret_ge_of_shared_arm`: for equal gaps `a = b = Δ`, `max (R₁, R₂) ≥ log (n Δ² / 2) / (4Δ)`.

## Proof outline

The regrets are `R₁ = a E₁[T₁(n)]` and `R₂ = b E₂[T₀(n)]`, sums over the rounds of the
expected chances of the worse arm. In round `t + 1` these two chances add up to at least
`exp (-D_t) / 2` by the Bretagnolle–Huber inequality, where `D_t` is the relative entropy of the
laws of the first `t` rounds. Since arm `0` has the same law in both bandits, only the pulls of
arm `1` count: `D_t = E₁[T₁(t)] (a + b)² / 2 ≤ (a + b)² R₁ / (2a)`.

## References

* T. Lattimore and R. Munos, *Bounded regret for finite-armed structured bandits*, Advances in
  Neural Information Processing Systems 27 (2014), Section 6.
* S. Bubeck, V. Perchet and P. Rigollet, *Bounded regret in stochastic multi-armed bandits*,
  Proceedings of the 26th Annual Conference on Learning Theory (COLT 2013), Section 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.Bandit

-- The means of the two bandits, which have finite means.
private theorem shared_means (ν₁ ν₂ : StochasticBandit 2) {a b : ℝ}
    (hint : Integrable (fun x : ℝ => x) (ν₁.law 0)) (h0 : ν₂.law 0 = ν₁.law 0)
    (h₁ : ν₁.law 1 = gaussianReal (ν₁.mean 0 - a) 1)
    (h₂ : ν₂.law 1 = gaussianReal (ν₁.mean 0 + b) 1) :
    ν₁.HasFiniteMeans ∧ ν₂.HasFiniteMeans ∧ ν₁.mean 1 = ν₁.mean 0 - a ∧
      ν₂.mean 0 = ν₁.mean 0 ∧ ν₂.mean 1 = ν₁.mean 0 + b := by
  have hg : ∀ c : ℝ, Integrable (fun x : ℝ => x) (gaussianReal c 1) := fun c =>
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact hint
    · rw [h₁]; exact hg _
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [h0]; exact hint
    · rw [h₂]; exact hg _
  · rw [StochasticBandit.mean, h₁]; exact integral_id_gaussianReal
  · rw [StochasticBandit.mean, h0]; rfl
  · rw [StochasticBandit.mean, h₂]; exact integral_id_gaussianReal

-- Only the pulls of arm `1` separate the two bandits: the relative entropy of the laws of `t`
-- rounds is the expected number of pulls of arm `1` in the first bandit times `(a + b)² / 2`.
private theorem klDiv_shared (ν₁ ν₂ : StochasticBandit 2) (π : Policy 2) {a b : ℝ}
    (h0 : ν₂.law 0 = ν₁.law 0) (h₁ : ν₁.law 1 = gaussianReal (ν₁.mean 0 - a) 1)
    (h₂ : ν₂.law 1 = gaussianReal (ν₁.mean 0 + b) 1) (t : ℕ) :
    klDiv (canonicalLaw ν₁ π t) (canonicalLaw ν₂ π t) =
      (∑ s : Fin t, ∫⁻ h, π.kernel s h {1} ∂canonicalLaw ν₁ π s) *
        ENNReal.ofReal ((a + b) ^ 2 / 2) := by
  obtain ⟨hdec, hcount⟩ := klDiv_canonicalLaw_eq_sum ν₁ ν₂ π t
  rw [hdec, Fin.sum_univ_two, h0, klDiv_self, mul_zero, zero_add, hcount 1,
    lintegral_pullCount_eq_sum_policy_singleton, h₁, h₂,
    MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance _ _ _ one_pos]
  congr 2
  push_cast
  ring

/-- **Two bandits that share an arm: a small regret in one forces a large regret in the other.** Let
$\nu_1$ and $\nu_2$ be two-armed bandits in which arm $0$ has the same reward law, with a finite
mean $m$, and arm $1$ has the Gaussian law $\mathcal N(m - a, 1)$ in $\nu_1$ and
$\mathcal N(m + b, 1)$ in $\nu_2$, where $a, b > 0$. For a policy, which chooses the arm of each
round from the arms and rewards of the earlier rounds, possibly at random, let $R_1$ and $R_2$ be
its regrets after $n$ rounds on $\nu_1$ and on $\nu_2$: $n$ times the larger mean minus the expected
sum of the rewards. Then for every policy and every $n$:

1. $\dfrac{R_1}{a} + \dfrac{R_2}{b} \ge \dfrac n2 \exp\Big(-\dfrac{(a + b)^2 R_1}{2a}\Big)$;
2. $R_2 \ge b \Big(\dfrac n2 \exp\Big(-\dfrac{(a + b)^2 R_1}{2a}\Big) - \dfrac{R_1}{a}\Big)$.

Source: T. Lattimore and R. Munos, *Bounded regret for finite-armed structured bandits*, Advances in
Neural Information Processing Systems 27 (2014), Theorem 9 and its proof, p. 8, with Gaussian laws
on both arms and gaps at least $\Delta$: there the relative entropy of $n$ rounds is taken to be
$4\Delta^2$ times the expected number of pulls of arm $1$; it is $(a + b)^2/2$ times that number,
which is larger when $a + b > 2\sqrt2\,\Delta$, and the statement can then fail; and S. Bubeck,
V. Perchet and P. Rigollet, *Bounded regret in stochastic multi-armed bandits*, Proceedings of the
26th Annual Conference on Learning Theory (COLT 2013), Lemma 4 and the proof of Theorem 6, for a
point mass at $0$ on arm $0$ and $a = b$. Derived here: the bound with the two gaps $a$ and $b$, for
any law with a finite mean on arm $0$. -/
theorem regret_tradeoff_of_shared_arm (ν₁ ν₂ : StochasticBandit 2) (π : Policy 2) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hint : Integrable (fun x : ℝ => x) (ν₁.law 0))
    (h0 : ν₂.law 0 = ν₁.law 0) (h₁ : ν₁.law 1 = gaussianReal (ν₁.mean 0 - a) 1)
    (h₂ : ν₂.law 1 = gaussianReal (ν₁.mean 0 + b) 1) (n : ℕ) :
    n / 2 * Real.exp (-((a + b) ^ 2 * regret ν₁ π n / (2 * a))) ≤
        regret ν₁ π n / a + regret ν₂ π n / b ∧
      b * (n / 2 * Real.exp (-((a + b) ^ 2 * regret ν₁ π n / (2 * a))) - regret ν₁ π n / a) ≤
        regret ν₂ π n := by
  obtain ⟨hf₁, hf₂, hm₁, hm₂0, hm₂⟩ := shared_means ν₁ ν₂ hint h0 h₁ h₂
  set c₁ : ℕ → ℝ≥0∞ := fun t => ∫⁻ h, π.kernel t h {1} ∂canonicalLaw ν₁ π t
  set c₂ : ℕ → ℝ≥0∞ := fun t => ∫⁻ h, π.kernel t h {0} ∂canonicalLaw ν₂ π t
  -- The regrets as expected numbers of pulls of the worse arms.
  have hR₁ : regret ν₁ π n = a * (∑ t : Fin n, c₁ t).toReal := by
    rw [GaussianCommitComparison.regret_two_eq ν₁ π n 0 1 (by rw [hm₁]; linarith) hf₁,
      integral_pullCount_eq_sum_chances, hm₁]
    ring
  have hR₂ : regret ν₂ π n = b * (∑ t : Fin n, c₂ t).toReal := by
    rw [GaussianCommitComparison.regret_two_eq ν₂ π n 1 0 (by rw [hm₂, hm₂0]; linarith) hf₂,
      integral_pullCount_eq_sum_chances, hm₂, hm₂0]
    ring
  set A := (∑ t : Fin n, c₁ t).toReal
  set B := (∑ t : Fin n, c₂ t).toReal
  have hc₁ : ∀ t, c₁ t ≠ ∞ := fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun _ => prob_le_one).trans (by simp))
  have hc₂ : ∀ t, c₂ t ≠ ∞ := fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun _ => prob_le_one).trans (by simp))
  -- Each round contributes at least `exp (-(a + b)² A / 2) / 2`.
  have hpt : ∀ t : Fin n, 2⁻¹ * Real.exp (-((a + b) ^ 2 / 2 * A)) ≤
      (c₁ t).toReal + (c₂ t).toReal := by
    intro t
    have h := chance_add_chance_compl_ge ν₁ ν₂ π t {1}
    rw [show ({1}ᶜ : Set (Fin 2)) = {0} by ext a; fin_cases a <;> simp] at h
    have hD := klDiv_shared ν₁ ν₂ π h0 h₁ h₂ t
    have hS : ∑ s : Fin t, c₁ s ≠ ∞ := ENNReal.sum_ne_top.2 fun s _ => hc₁ s
    have hD_ne : klDiv (canonicalLaw ν₁ π t) (canonicalLaw ν₂ π t) ≠ ∞ := by
      rw [hD]; exact ENNReal.mul_ne_top hS ENNReal.ofReal_ne_top
    rw [← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_neg, EReal.exp_coe] at h
    -- The partial sum of the first `t` rounds is at most the sum of all `n` rounds.
    have hpart : (∑ s : Fin t, c₁ s).toReal ≤ A := by
      refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun s _ => hc₁ s) ?_
      rw [Fin.sum_univ_eq_sum_range (fun s => c₁ s) t, Fin.sum_univ_eq_sum_range (fun s => c₁ s) n]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 t.isLt.le)
    have hKL : (klDiv (canonicalLaw ν₁ π t) (canonicalLaw ν₂ π t)).toReal ≤
        (a + b) ^ 2 / 2 * A := by
      rw [hD, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
      gcongr
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc₁ t, hc₂ t⟩) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_add (hc₁ t) (hc₂ t)] at h2
    calc 2⁻¹ * Real.exp (-((a + b) ^ 2 / 2 * A))
        ≤ 2⁻¹ * Real.exp (-(klDiv (canonicalLaw ν₁ π t) (canonicalLaw ν₂ π t)).toReal) := by
          gcongr
      _ ≤ _ := h2
  have hsum : n / 2 * Real.exp (-((a + b) ^ 2 / 2 * A)) ≤ A + B := by
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin n))) fun t _ => hpt t
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← ENNReal.toReal_sum fun (t : Fin n) _ => hc₁ (t : ℕ),
      ← ENNReal.toReal_sum fun (t : Fin n) _ => hc₂ (t : ℕ)] at h
    linarith
  have e1 : (a + b) ^ 2 * regret ν₁ π n / (2 * a) = (a + b) ^ 2 / 2 * A := by
    rw [hR₁]; field_simp
  have e2 : regret ν₁ π n / a = A := by rw [hR₁]; field_simp
  have e3 : regret ν₂ π n / b = B := by rw [hR₂]; field_simp
  have h1 : n / 2 * Real.exp (-((a + b) ^ 2 * regret ν₁ π n / (2 * a))) ≤
      regret ν₁ π n / a + regret ν₂ π n / b := by
    rw [e1, e2, e3]; exact hsum
  refine ⟨h1, ?_⟩
  calc b * (n / 2 * Real.exp (-((a + b) ^ 2 * regret ν₁ π n / (2 * a))) - regret ν₁ π n / a)
      ≤ b * (regret ν₂ π n / b) := by gcongr; linarith
    _ = regret ν₂ π n := by field_simp

/-- **Two bandits that share an arm, with equal gaps: one of the two regrets is at least
logarithmic.** Let $\Delta > 0$ and let $\nu_1$ and $\nu_2$ be two-armed bandits in which arm $0$
has the same reward law, with a finite mean $m$, and arm $1$ has the Gaussian law
$\mathcal N(m - \Delta, 1)$ in $\nu_1$ and $\mathcal N(m + \Delta, 1)$ in $\nu_2$. For a policy,
which chooses the arm of each round from the arms and rewards of the earlier rounds, possibly at
random, let $R_1$ and $R_2$ be its regrets after $n$ rounds on $\nu_1$ and on $\nu_2$: $n$ times the
larger mean minus the expected sum of the rewards. Then for every policy and every $n \ge 1$,
$$\max(R_1, R_2) \ge \frac{\log(n\Delta^2/2)}{4\Delta}.$$

Source: S. Bubeck, V. Perchet and P. Rigollet, *Bounded regret in stochastic multi-armed bandits*,
Proceedings of the 26th Annual Conference on Learning Theory (COLT 2013), Theorem 6 and its proof,
for a point mass at $0$ on arm $0$; the last step here is a direct estimate instead of their
minimization. Derived here: any law with a finite mean on arm $0$. -/
theorem max_regret_ge_of_shared_arm (ν₁ ν₂ : StochasticBandit 2) (π : Policy 2) {Δ : ℝ}
    (hΔ : 0 < Δ) (hint : Integrable (fun x : ℝ => x) (ν₁.law 0)) (h0 : ν₂.law 0 = ν₁.law 0)
    (h₁ : ν₁.law 1 = gaussianReal (ν₁.mean 0 - Δ) 1)
    (h₂ : ν₂.law 1 = gaussianReal (ν₁.mean 0 + Δ) 1) (n : ℕ) :
    Real.log (n * Δ ^ 2 / 2) / (4 * Δ) ≤ max (regret ν₁ π n) (regret ν₂ π n) := by
  obtain ⟨hf₁, hf₂, -⟩ := shared_means ν₁ ν₂ hint h0 h₁ h₂
  have h := (regret_tradeoff_of_shared_arm ν₁ ν₂ π hΔ hΔ hint h0 h₁ h₂ n).1
  set R₁ := regret ν₁ π n
  set R₂ := regret ν₂ π n
  have hR₁ : 0 ≤ R₁ := regret_nonneg ν₁ π hf₁ n
  have hR₂ : 0 ≤ R₂ := regret_nonneg ν₂ π hf₂ n
  set M := max R₁ R₂
  have hM : 0 ≤ M := hR₁.trans (le_max_left _ _)
  set x := Δ * M
  have hx : 0 ≤ x := mul_nonneg hΔ.le hM
  -- From the trade-off: `n Δ² ≤ 4 x e^{2x}`.
  have hkey : n * Δ ^ 2 ≤ 4 * x * Real.exp (2 * x) := by
    have e : (Δ + Δ) ^ 2 * R₁ / (2 * Δ) = 2 * Δ * R₁ := by field_simp; ring
    rw [e] at h
    have hexp : Real.exp (-(2 * x)) ≤ Real.exp (-(2 * Δ * R₁)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (le_max_left R₁ R₂) hΔ.le
      simp only [x, M]
      linarith
    have hsum : R₁ / Δ + R₂ / Δ ≤ 2 * M / Δ := by
      rw [← add_div]
      gcongr
      linarith [le_max_left R₁ R₂, le_max_right R₁ R₂]
    have h3 : n / 2 * Real.exp (-(2 * x)) ≤ 2 * M / Δ :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (h.trans hsum)
    have hpos := Real.exp_pos (2 * x)
    have hinv : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]; simp
    rw [le_div_iff₀ hΔ] at h3
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * Δ * Real.exp (2 * x))
    have e5 : 2 * Δ * Real.exp (2 * x) * (n / 2 * Real.exp (-(2 * x)) * Δ) = n * Δ ^ 2 := by
      rw [show 2 * Δ * Real.exp (2 * x) * (n / 2 * Real.exp (-(2 * x)) * Δ) =
        n * Δ ^ 2 * (Real.exp (-(2 * x)) * Real.exp (2 * x)) by ring, hinv, mul_one]
    have e6 : 2 * Δ * Real.exp (2 * x) * (2 * M) = 4 * x * Real.exp (2 * x) := by
      simp only [x]; ring
    linarith
  -- `4 x e^{2x} ≤ 2 e^{4x}`, since `2x ≤ e^{2x}`.
  have hlin : 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h4 : n * Δ ^ 2 / 2 ≤ Real.exp (4 * x) := by
    have : Real.exp (4 * x) = Real.exp (2 * x) * Real.exp (2 * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    nlinarith [Real.exp_pos (2 * x)]
  rw [div_le_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.log_zero]
    positivity
  · have hpos : 0 < (n : ℝ) * Δ ^ 2 / 2 := by positivity
    have := (Real.log_le_iff_le_exp hpos).2 h4
    linarith

end Cslib.MachineLearning.Bandit
