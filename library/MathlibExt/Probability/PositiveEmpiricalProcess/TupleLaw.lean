/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic

/-!
# Laws of independent tuples with finite values

For independent random variables $X_1, \dots, X_N$ with a common law $\mu$ on a finite type, the
expectation of a function of $(X_1, \dots, X_N)$ is a finite sum over tuples.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.PositiveEmpiricalProcess

/-- **Expectations over independent finite-valued tuples.** If $X_1, \dots, X_N$ are independent
random variables on a measure space (their independence makes it a probability space) with values
in a finite type $\alpha$, each with law $\mu$, then
$\mathbb{E}[F(X_1, \dots, X_N)] = \sum_{y \in \alpha^N} F(y) \prod_i \mu(\{y_i\})$ for every
$F : \alpha^N \to [0, \infty]$. -/
public theorem lintegral_tuple_eq_sum {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} {X : Fin N → Ω₀ → α}
    (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P) {μ : Measure α}
    (hlaw : ∀ i, P.map (X i) = μ) (F : (Fin N → α) → ℝ≥0∞) :
    ∫⁻ ω, F (fun i ↦ X i ω) ∂P = ∑ y, F y * ∏ i, μ {y i} := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Subsingleton.elim _ (default : Fin 0 → α)]
  have : IsProbabilityMeasure μ := hlaw ⟨0, hN⟩ ▸ inferInstance
  have hmap : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ ↦ μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hX).1 hind]
    simp_rw [hlaw]
  rw [← lintegral_map' Measurable.of_discrete.aemeasurable
    (AEMeasurable.of_eval hX), hmap, lintegral_fintype]
  simp

end MathlibExt.PositiveEmpiricalProcess
