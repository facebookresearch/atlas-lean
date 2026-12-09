/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SpectralRadiusMGFConvex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for convexity of the spectral radius of moment-generating matrices

`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.convexOn_deterministic`
specializes the theorem to deterministic random variables with values one on the diagonal and
minus one off the diagonal. The examples use a positive nonsymmetric matrix and a diagonal
matrix with zero coefficients, test interior and endpoint interpolation, and check empty indices.
The convexity instances are
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.positive_convex` and
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.diagonal_convex`.

The function is
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.radius`.
The symmetric two-point distribution is tested by
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.twoPointRadius` and
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.twoPoint_convex`.
The first conjunct is tested on the two-point instance by
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.twoPoint_zero_mem`.
A geometric distribution on `ℕ` gives an instance whose integrability domain is a proper
subset of `ℝ`: its weights, measure and radius function are
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geomWeight`,
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geomMeasure` and
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geomRadius`; the probability instance,
weight facts and membership facts are
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geom_isProbability`,
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geomWeight_ne_top`,
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geomWeight_toReal`,
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geom_mem_zero`,
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geom_mem_neg_one` and
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geom_one_not_mem`; convexity on the
proper domain is
`MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex.geom_convex`.

## References

B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models
driven by Markov multiplicative processes", Econometrica 90(4):1811–1833, 2022,
Section 4, p. 1816, (9), and Appendix A, p. 1823, proof of Proposition 1
(DOI: 10.3982/ECTA17984). Their proof invokes J. F. C. Kingman, "A convexity property of
positive matrices", The Quarterly Journal of Mathematics 12(1):283–284, 1961
(DOI: 10.1093/qmath/12.1.283), cited here through Beare and Toda.
-/

namespace MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex

open MeasureTheory ProbabilityTheory
open MathlibExt.LinearAlgebra.SpectralRadiusMGFConvex
open scoped BigOperators ENNReal

private noncomputable def radius (c : Matrix (Fin 2) (Fin 2) ℝ) (z : ℝ) : ℝ :=
  ENNReal.toReal (spectralRadius ℂ (Matrix.map
    (fun i j => c i j * Real.exp (z * (if i = j then 1 else -1)) :
      Matrix (Fin 2) (Fin 2) ℝ) (algebraMap ℝ ℂ)))
local notation "P" => (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "D" => (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)

private theorem convexOn_deterministic (c : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : ∀ i j, 0 ≤ c i j) : ConvexOn ℝ Set.univ (radius c) := by
  have h := convexOn_spectralRadius_mgf (Measure.dirac ())
    (fun i j (_ : Unit) => if i = j then 1 else -1)
    (fun _ _ => measurable_const) c hc
  have hI : {z : ℝ | ∀ i j : Fin 2,
      z ∈ integrableExpSet (fun (_ : Unit) => if i = j then 1 else -1)
        (Measure.dirac ())} = Set.univ := by
    ext z
    simp [integrableExpSet]
  change ConvexOn ℝ Set.univ (fun z => (spectralRadius ℂ (Matrix.map
    (fun i j => c i j * Real.exp (z * (if i = j then 1 else -1)) :
      Matrix (Fin 2) (Fin 2) ℝ) (algebraMap ℝ ℂ))).toReal)
  simpa only [hI, mgf_const] using h.2

private theorem positive_convex : ConvexOn ℝ Set.univ (radius P) := by
  apply convexOn_deterministic
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem diagonal_convex : ConvexOn ℝ Set.univ (radius D) := by
  apply convexOn_deterministic
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

private noncomputable def twoPointRadius (z : ℝ) : ℝ :=
  (spectralRadius ℂ (Matrix.map (fun i j => P i j * mgf
    (fun ω : Bool => if ω then (1 : ℝ) else -1)
    (Measure.uniformOfFinset (Finset.univ : Finset Bool)) z :
      Matrix (Fin 2) (Fin 2) ℝ) (algebraMap ℝ ℂ))).toReal

private theorem twoPoint_convex : ConvexOn ℝ Set.univ twoPointRadius := by
  let μ := (Measure.uniformOfFinset (Finset.univ : Finset Bool))
  have : IsProbabilityMeasure μ := ⟨by
    norm_num [μ, Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by norm_num) (by simp)⟩
  let X : Bool → ℝ := fun ω => if ω then 1 else -1
  have hX : Measurable X := measurable_of_finite X
  have hz (z : ℝ) : z ∈ integrableExpSet X μ := by
    refine (integrable_const (Real.exp |z|)).mono'
      (hX.const_mul z).exp.aestronglyMeasurable ?_
    apply ae_of_all
    intro ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    cases ω
    · simpa [X] using neg_le_abs z
    · simpa [X] using le_abs_self z
  have hI : {z : ℝ | ∀ _i _j : Fin 2, z ∈ integrableExpSet X μ} = Set.univ :=
    Set.eq_univ_of_forall fun z _ _ => hz z
  have h := convexOn_spectralRadius_mgf μ (fun (_ _ : Fin 2) => X)
    (fun _ _ => hX) P (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  change ConvexOn ℝ Set.univ (fun z => (spectralRadius ℂ
    (Matrix.map (fun i j => P i j * mgf X μ z : Matrix (Fin 2) (Fin 2) ℝ)
      (algebraMap ℝ ℂ))).toReal)
  simpa only [hI] using h.2

private theorem twoPoint_zero_mem :
    (0 : ℝ) ∈ {z : ℝ | ∀ _i _j : Fin 2, z ∈ integrableExpSet
      (fun ω : Bool => if ω then (1 : ℝ) else -1)
      (Measure.uniformOfFinset (Finset.univ : Finset Bool))} := by
  let μ := (Measure.uniformOfFinset (Finset.univ : Finset Bool))
  have : IsProbabilityMeasure μ := ⟨by
    norm_num [μ, Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by norm_num) (by simp)⟩
  let X : Bool → ℝ := fun ω => if ω then 1 else -1
  have hX : Measurable X := measurable_of_finite X
  have h := convexOn_spectralRadius_mgf μ (fun (_ _ : Fin 2) => X)
    (fun _ _ => hX) P (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
  exact h.1

example : (0 : ℝ) ∈ integrableExpSet (fun ω : Bool => if ω then (1 : ℝ) else -1)
    (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
  twoPoint_zero_mem 0 1

example : twoPointRadius (1 / 2) ≤
    (1 / 2) * twoPointRadius (-1) + (1 / 2) * twoPointRadius 2 := by
  have hconv := twoPoint_convex.2
  have h := hconv (Set.mem_univ (-1)) (Set.mem_univ 2)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [smul_eq_mul] at h
  exact h

example : radius P (1 / 2) ≤ (1 / 2) * radius P (-1) + (1 / 2) * radius P 2 := by
  have hconv := positive_convex.2
  have h := hconv (Set.mem_univ (-1)) (Set.mem_univ 2)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [smul_eq_mul] at h
  exact h

example : radius D (1 / 2) ≤ (1 / 2) * radius D (-1) + (1 / 2) * radius D 2 := by
  have hconv := diagonal_convex.2
  have h := hconv (Set.mem_univ (-1)) (Set.mem_univ 2)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [smul_eq_mul] at h
  exact h

example : radius P (0 * (-1) + 1 * 2) ≤ 0 * radius P (-1) + 1 * radius P 2 := by
  have hconv := positive_convex.2
  exact hconv (Set.mem_univ (-1)) (Set.mem_univ 2)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)

example : radius P (1 * (-1) + 0 * 2) ≤ 1 * radius P (-1) + 0 * radius P 2 := by
  have hconv := positive_convex.2
  exact hconv (Set.mem_univ (-1)) (Set.mem_univ 2)
    (a := (1 : ℝ)) (b := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num)

example :
    let I : Set ℝ := {z | ∀ _i _j : Fin 0,
      z ∈ integrableExpSet (fun (_ : Unit) => (1 : ℝ)) (Measure.dirac ())}
    0 ∈ I ∧ ConvexOn ℝ I (fun (_ : ℝ) => (0 : ℝ)) := by
  have h := convexOn_spectralRadius_mgf (Measure.dirac ())
    (fun (_ _ : Fin 0) (_ : Unit) => (1 : ℝ)) (fun _ _ => measurable_const)
    (0 : Matrix (Fin 0) (Fin 0) ℝ) (fun _ _ => le_rfl)
  simpa using h

private noncomputable def geomWeight (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 1)

private noncomputable def geomMeasure : Measure ℕ :=
  Measure.sum fun n => geomWeight n • Measure.dirac n

private theorem geomWeight_ne_top (n : ℕ) : geomWeight n ≠ ⊤ := by
  unfold geomWeight
  rw [ENNReal.pow_ne_top_iff]
  exact Or.inl (ENNReal.inv_ne_top.mpr two_ne_zero)

private theorem geomWeight_toReal (n : ℕ) :
    (geomWeight n).toReal = (2⁻¹ : ℝ) ^ (n + 1) := by
  unfold geomWeight
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private theorem geom_isProbability : IsProbabilityMeasure geomMeasure := ⟨by
  have hterm : ∀ n : ℕ, (geomWeight n • Measure.dirac n) Set.univ = geomWeight n := by
    intro n
    rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ n), smul_eq_mul, mul_one]
  have hsum : geomMeasure Set.univ = ∑' n, geomWeight n := by
    unfold geomMeasure
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [hterm]
  rw [hsum]
  have h1 : ∑' n : ℕ, geomWeight n = ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ := by
    have h : ∀ n : ℕ, geomWeight n = (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ := by
      intro n
      unfold geomWeight
      exact pow_succ _ _
    simp only [h]
  rw [h1, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

private theorem geom_mem_zero :
    (0:ℝ) ∈ integrableExpSet (fun n : ℕ => (n:ℝ)) geomMeasure := by
  have := geom_isProbability
  change Integrable (fun n : ℕ => Real.exp (0 * (n:ℝ))) geomMeasure
  simp

private theorem geom_mem_neg_one :
    (-1:ℝ) ∈ integrableExpSet (fun n : ℕ => (n:ℝ)) geomMeasure := by
  have := geom_isProbability
  change Integrable (fun n : ℕ => Real.exp (-1 * (n:ℝ))) geomMeasure
  unfold geomMeasure
  rw [integrable_sum_dirac_iff (fun n => geomWeight_ne_top n)]
  change Summable fun n : ℕ => (geomWeight n).toReal * ‖Real.exp (-1 * (n:ℝ))‖
  have hdom : Summable fun n : ℕ => (2⁻¹:ℝ) ^ (n + 1) := by
    have h2 := summable_geometric_two
    simp only [one_div] at h2
    have h3 := h2.mul_right (2⁻¹:ℝ)
    simpa [pow_succ] using h3
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) ?_ hdom
  intro n
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, geomWeight_toReal]
  have hexp : Real.exp (-1 * (n:ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  calc (2⁻¹:ℝ)^(n+1) * Real.exp (-1 * (n:ℝ)) ≤ (2⁻¹:ℝ)^(n+1) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2⁻¹:ℝ)^(n+1) := mul_one _

private theorem geom_one_not_mem : (1:ℝ) ∉ {z : ℝ | ∀ _i _j : Fin 1,
    z ∈ integrableExpSet (fun n : ℕ => (n:ℝ)) geomMeasure} := by
  have hexpn : ∀ n : ℕ, Real.exp (n:ℝ) = (Real.exp 1) ^ n := by
    intro n
    simp
  have hexp1 : (2:ℝ) ≤ Real.exp 1 := by
    have h12 : (1:ℝ) + 1 = 2 := by norm_num
    have h := Real.add_one_le_exp (1:ℝ)
    rwa [h12] at h
  have hbase : (1:ℝ) ≤ (2⁻¹:ℝ) * Real.exp 1 := by
    have h12 : (1:ℝ) = (2⁻¹:ℝ) * 2 := by norm_num
    calc (1:ℝ) = (2⁻¹:ℝ) * 2 := h12
      _ ≤ (2⁻¹:ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hge : ∀ n : ℕ, (1/2:ℝ) ≤ (geomWeight n).toReal * ‖Real.exp (1 * (n:ℝ))‖ := by
    intro n
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, geomWeight_toReal]
    have hpow : (1:ℝ) ≤ ((2⁻¹:ℝ) * Real.exp 1) ^ n := one_le_pow₀ hbase
    have hterm : (2⁻¹:ℝ)^(n+1) * Real.exp (n:ℝ)
        = (2⁻¹:ℝ) * (((2⁻¹:ℝ) * Real.exp 1) ^ n) := by
      rw [hexpn n, pow_succ, mul_pow]
      ring
    have h12 : (1/2:ℝ) = (2⁻¹:ℝ) * 1 := by norm_num
    rw [h12, hterm]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  intro hall
  have h1mem : Integrable (fun n : ℕ => Real.exp (1 * (n:ℝ))) geomMeasure :=
    hall (0 : Fin 1) (0 : Fin 1)
  unfold geomMeasure at h1mem
  rw [integrable_sum_dirac_iff (fun n => geomWeight_ne_top n)] at h1mem
  have h01 : (1/2:ℝ) ≤ 0 := ge_of_tendsto' h1mem.tendsto_atTop_zero hge
  norm_num at h01

private noncomputable def geomRadius (z : ℝ) : ℝ :=
  (spectralRadius ℂ (Matrix.map (fun _ _ : Fin 1 => (1:ℝ) * mgf (fun n : ℕ => (n:ℝ))
    geomMeasure z : Matrix (Fin 1) (Fin 1) ℝ) (algebraMap ℝ ℂ))).toReal

private theorem geom_convex : ConvexOn ℝ {z : ℝ | ∀ _i _j : Fin 1,
    z ∈ integrableExpSet (fun n : ℕ => (n:ℝ)) geomMeasure} geomRadius := by
  have := geom_isProbability
  have hX : Measurable (fun n : ℕ => (n:ℝ)) := Measurable.of_discrete
  have h := convexOn_spectralRadius_mgf geomMeasure
    (fun (_ _ : Fin 1) => (fun n : ℕ => (n:ℝ))) (fun _ _ => hX)
    (fun _ _ => (1:ℝ)) (fun _ _ => zero_le_one)
  exact h.2

example : geomRadius (-1/2) ≤ (1/2) * geomRadius (-1) + (1/2) * geomRadius 0 := by
  have hconv := geom_convex.2
  have h := hconv (fun _ _ => geom_mem_neg_one) (fun _ _ => geom_mem_zero)
    (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : (1/2:ℝ) * -1 + 1/2 * 0 = -1/2 := by norm_num
  simpa only [smul_eq_mul, heq] using h

example : {z : ℝ | ∀ _i _j : Fin 1, z ∈ integrableExpSet (fun n : ℕ => (n:ℝ))
    geomMeasure} ≠ Set.univ := by
  intro huniv
  apply geom_one_not_mem
  rw [huniv]
  exact Set.mem_univ 1

end MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvex
