/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.TwoGroupsTesting

/-!
# Conjunction test for shared genetic association
-/

public section

namespace Domains.Biology.StatisticalGenetics.AssociationTests

open MeasureTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Probability.Statistics.TwoGroupsTesting

/-- Under a probability law $\mu$, the conjunction p-value $\max(p_1,p_2)$ for two traits is
valid if at least one of $p_1,p_2$ is valid under $\mu$. Separately, for $m$ measurable p-values
$p_j$ under $\mu$, let $H_0$ index the true nulls and suppose each $p_j$ with $j \in H_0$ is
valid (in particular, uniform null p-values suffice). For $0 \le t < 1$, the expected value of
$1 - \#\{j : p_j > t\}/((1-t)m)$ is at most $1 - |H_0|/m$, the non-null fraction for
$m > 0$. For $m = 0$, both sides are one by Lean's convention for division by zero. Neither
claim requires independence.

Source: B. Franke, J. L. Stein, S. Ripke, V. Anttila, D. P. Hibar, K. J. E. van Hulzen,
A. Arias-Vasquez, J. W. Smoller, T. E. Nichols, M. C. Neale et al., “Genetic influences on
schizophrenia and subcortical brain volumes: large-scale proof of concept”, *Nature Neuroscience*
19 (2016), Online Methods (“Conjunction analysis”) (not read; unverified).

Source: J. D. Storey, “A direct approach to false discovery rates”, *Journal of the Royal
Statistical Society Series B* 64 (2002), 479–498, §3, (6) (not read; unverified), for the null
proportion estimator. -/
theorem conjunctionTest {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∀ {p₁ p₂ : Ω → ℝ}, IsValidPValue μ p₁ ∨ IsValidPValue μ p₂ →
      IsValidPValue μ (fun ω => max (p₁ ω) (p₂ ω))) ∧
    (∀ {m : ℕ} {p : Fin m → Ω → ℝ} {H₀ : Finset (Fin m)} {t : ℝ},
      (∀ j, Measurable (p j)) → (∀ j ∈ H₀, IsValidPValue μ (p j)) → 0 ≤ t → t < 1 →
      (∫ ω, (1 - storeyPi0 t (fun j => p j ω)) ∂μ) ≤ 1 - (H₀.card : ℝ) / m) := by
  constructor
  · intro p₁ p₂ h
    rcases h with hp | hp
    · exact hp.mono_ae (.of_forall fun ω => le_max_left (p₁ ω) (p₂ ω))
    · exact hp.mono_ae (.of_forall fun ω => le_max_right (p₁ ω) (p₂ ω))
  · intro m p H₀ t hp hnull ht₀ ht₁
    classical
    have hsum : Integrable (fun ω => ∑ j : Fin m,
        Set.indicator {x | t < p j x} (fun _ => (1 : ℝ)) ω) μ :=
      integrable_finsetSum _ fun j _ =>
        (integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const (hp j))
    have hstorey : Integrable (fun ω => storeyPi0 t (fun j => p j ω)) μ := by
      convert hsum.div_const ((m : ℝ) * (1 - t)) using 1
      ext ω
      simp [storeyPi0, Set.indicator_apply, Finset.sum_boole]
    rw [integral_sub (integrable_const (1 : ℝ)) hstorey, integral_const, probReal_univ, one_smul]
    exact sub_le_sub_left (le_integral_storeyPi0 hp hnull ht₀ ht₁) 1

end Domains.Biology.StatisticalGenetics.AssociationTests
