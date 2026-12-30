/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ComparisonDesign
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for comparison designs

Three answers. The noises are fair signs: on the uniform law on four outcomes, the columns of the
`4 × 4` Hadamard matrix other than the constant one, which have mean `0`, variance `1` and are
uncorrelated.

* All pairs once (`3` comparisons): the estimate of `r(0) - r(1)` has variance `2/3`, the value
  `4/(2 + 2 + 2)` of the lower bound for the pair `0, 1`.
* One reference answer `0`, compared once with each of `1` and `2` (`2` comparisons): every
  unbiased linear estimate of `r(1) - r(2)` has variance at least `2`, attained.
-/

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.ComparisonDesign

namespace CSLibExtTest.MachineLearning.ComparisonDesign

-- The uniform law on four outcomes.
private noncomputable def p₄ : PMF (Fin 4) :=
  PMF.ofFintype (fun _ ↦ (4 : ENNReal)⁻¹) (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private noncomputable abbrev μ₄ : Measure (Fin 4) := p₄.toMeasure

-- Integrals under the uniform law are averages.
private theorem integral_μ₄ (f : Fin 4 → ℝ) : ∫ ω, f ω ∂μ₄ = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [PMF.integral_eq_sum]
  simp only [p₄, PMF.ofFintype_apply, Fin.sum_univ_four, smul_eq_mul, ENNReal.toReal_inv]
  norm_num
  ring

-- The three non-constant columns of the Hadamard matrix.
private def ξ : Fin 3 → Fin 4 → ℝ := fun e ω ↦
  (![![1, 1, 1], ![-1, 1, -1], ![1, -1, -1], ![-1, -1, 1]] : Fin 4 → Fin 3 → ℝ) ω e

private theorem hξ : ∀ e, MemLp (ξ e) 2 μ₄ := fun _ ↦ MemLp.of_discrete

private theorem hξ0 : ∀ e, ∫ ω, ξ e ω ∂μ₄ = 0 := fun e ↦ by
  rw [integral_μ₄]; fin_cases e <;> simp [ξ]

private theorem hξξ : ∀ e f, ∫ ω, ξ e ω * ξ f ω ∂μ₄ = if e = f then 1 else 0 := fun e f ↦ by
  rw [integral_μ₄]; fin_cases e <;> fin_cases f <;> simp [ξ] <;> norm_num

/-! ### All pairs once -/

-- The comparisons `0–1`, `0–2` and `1–2`.
private def a₃ : Fin 3 → Fin 3 := ![0, 0, 1]
private def b₃ : Fin 3 → Fin 3 := ![1, 2, 2]

private theorem hab₃ : ∀ e, a₃ e ≠ b₃ e := by decide

private theorem hm₃ : ∀ i j : Fin 3, i ≠ j → pairCount a₃ b₃ i j = 1 := by decide

-- The estimate of `r 0 - r 1` has variance `2/3`, and `2/3 = σ²(K - 1)/N`.
example (r : Fin 3 → ℝ) :
    variance (fun ω ↦ ∑ e, (sign a₃ b₃ e 0 - sign a₃ b₃ e 1) / ((1 : ℕ) * Fintype.card (Fin 3)) *
      (r (a₃ e) - r (b₃ e) + ξ e ω)) μ₄ = 2 / 3 ∧
    (2 : ℝ) / 3 = 1 * (Fintype.card (Fin 3) - 1) / Fintype.card (Fin 3) := by
  obtain ⟨-, -, hvar, heq⟩ := variance_allPairs hab₃ one_pos hm₃ hξ hξ0 hξξ r
    (i := 0) (j := 1) (by decide)
  rw [hvar]
  rw [← hvar] at heq
  refine ⟨by norm_num, ?_⟩
  simp only [Fintype.card_fin]
  norm_num

-- The lower bound for the pair `0, 1` is `4/(2 + 2 + 2) = 2/3`, attained.
example (r : Fin 3 → ℝ) (c : Fin 3 → ℝ) (hc : IsUnbiased a₃ b₃ c 0 1) :
    2 / 3 ≤ variance (fun ω ↦ ∑ e, c e * (r (a₃ e) - r (b₃ e) + ξ e ω)) μ₄ := by
  have h := (variance_ge hξ hξ0 hξξ r).1 c 0 1 (by decide) hc
  have hd0 : degree a₃ b₃ 0 = 2 := by decide
  have hd1 : degree a₃ b₃ 1 = 2 := by decide
  have hn : pairCount a₃ b₃ 0 1 = 1 := by decide
  rw [hd0, hd1, hn] at h
  norm_num at h
  exact h

/-! ### One reference answer -/

-- The comparisons `1–0` and `2–0`.
private def a₂ : Fin 2 → Fin 3 := ![1, 2]
private def b₂ : Fin 2 → Fin 3 := ![0, 0]

-- Two of the noises.
private def ξ₂ : Fin 2 → Fin 4 → ℝ := fun e ↦ ξ (Fin.castSucc e)

private theorem hξ₂0 : ∀ e, ∫ ω, ξ₂ e ω ∂μ₄ = 0 := fun _ ↦ hξ0 _

private theorem hξ₂ξ₂ : ∀ e f, ∫ ω, ξ₂ e ω * ξ₂ f ω ∂μ₄ = if e = f then 1 else 0 :=
  fun e f ↦ by
    rw [show (∫ ω, ξ₂ e ω * ξ₂ f ω ∂μ₄) = ∫ ω, ξ (Fin.castSucc e) ω * ξ (Fin.castSucc f) ω ∂μ₄
      from rfl, hξξ]
    simp [Fin.castSucc_inj]

-- Every unbiased linear estimate of `r 1 - r 2` has variance at least `2`, which the difference of
-- the margins attains.
example (r : Fin 3 → ℝ) :
    (∀ c : Fin 2 → ℝ, IsUnbiased a₂ b₂ c 1 2 →
      2 ≤ variance (fun ω ↦ ∑ e, c e * (r (a₂ e) - r (b₂ e) + ξ₂ e ω)) μ₄) ∧
    variance (fun ω ↦ ∑ e, (sign a₂ b₂ e 1 - sign a₂ b₂ e 2) / (1 : ℕ) *
      (r (a₂ e) - r (b₂ e) + ξ₂ e ω)) μ₄ = 2 := by
  obtain ⟨-, hlow, -, hvar, -⟩ := variance_reference (a := a₂) (b := b₂) (by decide) one_pos
    (ρ := 0) (by decide) (by decide) (fun _ ↦ MemLp.of_discrete) hξ₂0 hξ₂ξ₂ r
    (i := 1) (j := 2) (by decide) (by decide) (by decide)
  refine ⟨fun c hc ↦ ?_, by rw [hvar]; norm_num⟩
  have := hlow c hc
  rwa [show (2 : ℝ) * 1 / ((1 : ℕ) : ℝ) = 2 by norm_num] at this

end CSLibExtTest.MachineLearning.ComparisonDesign
