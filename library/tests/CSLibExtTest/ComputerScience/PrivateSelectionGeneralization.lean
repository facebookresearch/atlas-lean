/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.PrivateSelectionGeneralization
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generalization in expectation: tests

Concrete instances of generalization in expectation for differentially private selection
(`Cslib.Crypto.Privacy.differentiallyPrivate_selection_generalizes_in_expectation`), with
binary data, the uniform distribution and indicator queries over two samples: a constant
selection mechanism (hence differentially private) in the pure-`ε` case, whose bound
evaluates to `1 / 2`; a data-dependent randomized-response mechanism reporting `S 0`
with probability `3 / 5`, which is `(log (3 / 2), 0)`-differentially private and whose
bound evaluates to `1 / 2`; and a positive-`δ` case exercising the additive term, whose
bound evaluates to `1 / 4`.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.PrivateSelectionGeneralization

open MeasureTheory ProbabilityTheory Cslib.Crypto.Privacy
open scoped ENNReal

/-- Uniform distribution on `Fin 2`. -/
noncomputable def testP : Measure (Fin 2) := Measure.uniformOfFinset Finset.univ

/-- The uniform distribution on `Fin 2` is a probability measure. -/
instance : IsProbabilityMeasure testP := ⟨by
  change Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) Set.univ = 1
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat]
  exact ENNReal.div_self (a := (2 : ℝ≥0∞)) (by simp) (by simp)⟩

/-- Indicator queries: `testφ q z = 1` iff `z = q`. -/
def testφ : Fin 2 → Fin 2 → ℝ := fun q z ↦ if z = q then 1 else 0

/-- The indicator queries are jointly measurable. -/
theorem testφ_meas : Measurable (Function.uncurry testφ) := Measurable.of_discrete

/-- The indicator queries take values in `[0, 1]`. -/
theorem testφ01 : ∀ q z, testφ q z ∈ Set.Icc (0 : ℝ) 1 := by
  intro q z
  by_cases h : z = q <;> simp [testφ, h]

/-- Constant selection mechanism outputting a uniform query. -/
noncomputable def testA : Kernel (Fin 2 → Fin 2) (Fin 2) := Kernel.const _ testP

/-- The constant mechanism is a Markov kernel. -/
instance : IsMarkovKernel testA := Kernel.const.instIsMarkovKernel (μβ := testP)

/-- A constant mechanism is `(ε, δ)`-differentially private for every `ε ≥ 0`. -/
theorem testA_dp {ε : ℝ} {δ : ℝ≥0∞} (hε : 0 ≤ ε) :
    DifferentiallyPrivate hammingAdj (fun S : Fin 2 → Fin 2 ↦ testA S) ε δ := by
  intro x y hxy S hS
  have hx : testA x = testP := Kernel.const_apply testP x
  have hy : testA y = testP := Kernel.const_apply testP y
  dsimp only
  rw [hx, hy]
  calc testP S = 1 * testP S := (one_mul _).symm
    _ ≤ ENNReal.ofReal (Real.exp ε) * testP S + δ := by
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε)
      calc (1 : ℝ≥0∞) * testP S ≤ ENNReal.ofReal (Real.exp ε) * testP S := by gcongr
        _ ≤ ENNReal.ofReal (Real.exp ε) * testP S + δ := le_self_add

/-- Pure-`ε` case: with `ε = log (3 / 2)` and `δ = 0` the bound is `1 / 2`. -/
theorem test_eps_half :
    |∫ p, ((1 / 2 : ℝ) * ∑ i, testφ p.2 (p.1 i))
        ∂((Measure.pi fun _ : Fin 2 ↦ testP) ⊗ₘ testA)
      - ∫ p, (∫ z, testφ p.2 z ∂testP) ∂((Measure.pi fun _ : Fin 2 ↦ testP) ⊗ₘ testA)|
      ≤ 1 / 2 := by
  have hn2 : 0 < 2 := by decide
  have h32 : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have hpos : (0 : ℝ) < 3 / 2 := by norm_num
  have hε : 0 ≤ Real.log (3 / 2) := Real.log_nonneg h32
  have h := differentiallyPrivate_selection_generalizes_in_expectation (P := testP) (n := 2)
    hn2 testA testφ testφ_meas testφ01 (ε := Real.log (3 / 2)) (δ := 0)
    hε ENNReal.zero_ne_top (testA_dp hε)
  have hval : Real.exp (Real.log (3 / 2)) - 1 + (0 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [Real.exp_log hpos, ENNReal.toReal_zero]
    norm_num
  rwa [hval] at h

/-- Randomized response: report `S 0` with probability `3 / 5`, else `1 - S 0`. -/
noncomputable def testRR : Kernel (Fin 2 → Fin 2) (Fin 2) :=
  Kernel.mk (fun S ↦ ENNReal.ofReal (3/5) • Measure.dirac (S 0)
    + ENNReal.ofReal (2/5) • Measure.dirac (1 - S 0)) Measurable.of_discrete

/-- Randomized response is a Markov kernel. -/
instance : IsMarkovKernel testRR := ⟨fun S ↦ ⟨by
  have h1 : Measure.dirac (S 0) Set.univ = 1 := Measure.dirac_apply_of_mem (Set.mem_univ _)
  have h2 : Measure.dirac (1 - S 0) Set.univ = 1 := Measure.dirac_apply_of_mem (Set.mem_univ _)
  show testRR S Set.univ = 1
  simp only [testRR, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul, h1, h2, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩⟩

/-- Randomized response is `(log (3 / 2), 0)`-differentially private. -/
theorem testRR_dp : DifferentiallyPrivate hammingAdj (fun S : Fin 2 → Fin 2 ↦ testRR S)
    (Real.log (3 / 2)) 0 := by
  have hexp : ENNReal.ofReal (Real.exp (Real.log (3 / 2))) = ENNReal.ofReal (3 / 2) := by
    rw [Real.exp_log (by norm_num)]
  intro x y hxy S hS
  dsimp only
  rw [hexp, add_zero]
  by_cases heq : x 0 = y 0
  · have hArr : testRR x = testRR y := by
      simp only [testRR, Kernel.coe_mk]
      rw [heq]
    rw [hArr]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    calc testRR y S = 1 * testRR y S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (3 / 2) * testRR y S := by gcongr
  · have hy0 : y 0 = 1 - x 0 := by
      have h : ∀ a a' : Fin 2, a ≠ a' → a' = 1 - a := by decide
      exact h _ _ heq
    have hy1 : (1 : Fin 2) - y 0 = x 0 := by
      have h : ∀ a a' : Fin 2, a ≠ a' → (1 : Fin 2) - a' = a := by decide
      exact h _ _ heq
    have hx : testRR x S = ENNReal.ofReal (3/5) * Measure.dirac (x 0) S
        + ENNReal.ofReal (2/5) * Measure.dirac (1 - x 0) S := by
      simp [testRR, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul]
    have hy : testRR y S = ENNReal.ofReal (3/5) * Measure.dirac (1 - x 0) S
        + ENNReal.ofReal (2/5) * Measure.dirac (x 0) S := by
      have e : testRR y S = ENNReal.ofReal (3/5) * Measure.dirac (y 0) S
          + ENNReal.ofReal (2/5) * Measure.dirac (1 - y 0) S := by
        simp [testRR, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul]
      rw [e, hy1, hy0]
    rw [hx, hy]
    by_cases ha : x 0 ∈ S <;> by_cases hb : (1 : Fin 2) - x 0 ∈ S
    · have d1 : Measure.dirac (x 0) S = 1 := Measure.dirac_apply_of_mem ha
      have d2 : Measure.dirac (1 - x 0) S = 1 := Measure.dirac_apply_of_mem hb
      simp only [d1, d2, mul_one]
      have h1 : ENNReal.ofReal (3/5 : ℝ) + ENNReal.ofReal (2/5 : ℝ) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [h1, mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · have d1 : Measure.dirac (x 0) S = 1 := Measure.dirac_apply_of_mem ha
      have d2 : Measure.dirac (1 - x 0) S = 0 := by
        rw [Measure.dirac_apply, Set.indicator_of_notMem hb]
      simp only [d1, d2, mul_one, mul_zero, add_zero, zero_add]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · have d1 : Measure.dirac (x 0) S = 0 := by
        rw [Measure.dirac_apply, Set.indicator_of_notMem ha]
      have d2 : Measure.dirac (1 - x 0) S = 1 := Measure.dirac_apply_of_mem hb
      simp only [d1, d2, mul_zero, mul_one, zero_add, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · have d1 : Measure.dirac (x 0) S = 0 := by
        rw [Measure.dirac_apply, Set.indicator_of_notMem ha]
      have d2 : Measure.dirac (1 - x 0) S = 0 := by
        rw [Measure.dirac_apply, Set.indicator_of_notMem hb]
      simp only [d1, d2, mul_zero, add_zero]
      exact le_rfl

/-- Data-dependent case: randomized response generalizes with bound `1 / 2`. -/
theorem test_rr_bound :
    |∫ p, ((1 / 2 : ℝ) * ∑ i, testφ p.2 (p.1 i))
        ∂((Measure.pi fun _ : Fin 2 ↦ testP) ⊗ₘ testRR)
      - ∫ p, (∫ z, testφ p.2 z ∂testP) ∂((Measure.pi fun _ : Fin 2 ↦ testP) ⊗ₘ testRR)|
      ≤ 1 / 2 := by
  have hn2 : 0 < 2 := by decide
  have hε : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have h := differentiallyPrivate_selection_generalizes_in_expectation (P := testP) (n := 2)
    hn2 testRR testφ testφ_meas testφ01 (ε := Real.log (3 / 2)) (δ := 0)
    hε ENNReal.zero_ne_top testRR_dp
  have hval : Real.exp (Real.log (3 / 2)) - 1 + (0 : ℝ≥0∞).toReal = 1 / 2 := by
    rw [Real.exp_log (by norm_num), ENNReal.toReal_zero]
    norm_num
  rwa [hval] at h

/-- Positive-`δ` case: with `ε = 0` and `δ = ENNReal.ofReal (1 / 4)` the bound is `1 / 4`. -/
theorem test_delta_quarter :
    |∫ p, ((1 / 2 : ℝ) * ∑ i, testφ p.2 (p.1 i))
        ∂((Measure.pi fun _ : Fin 2 ↦ testP) ⊗ₘ testA)
      - ∫ p, (∫ z, testφ p.2 z ∂testP) ∂((Measure.pi fun _ : Fin 2 ↦ testP) ⊗ₘ testA)|
      ≤ 1 / 4 := by
  have hn2 : 0 < 2 := by decide
  have h := differentiallyPrivate_selection_generalizes_in_expectation (P := testP) (n := 2)
    hn2 testA testφ testφ_meas testφ01 (ε := 0) (δ := ENNReal.ofReal (1 / 4))
    le_rfl ENNReal.ofReal_ne_top (testA_dp le_rfl)
  have hval : Real.exp (0 : ℝ) - 1 + (ENNReal.ofReal (1 / 4)).toReal = 1 / 4 := by
    rw [Real.exp_zero, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rwa [hval] at h

end CSLibExtTest.ComputerScience.PrivateSelectionGeneralization
