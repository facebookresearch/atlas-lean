/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VolzEquations

/-!
# Tests for the Volz equations

Tests use a degree-three law, Poisson degrees, and an equal mixture of degrees two and four.
-/

open Filter MeasureTheory ProbabilityTheory Set WantedExt.Biology.VolzEquationsWanted
open scoped ENNReal Topology

private noncomputable def degreeThree : Measure ℕ := Measure.dirac 3

private instance : IsProbabilityMeasure degreeThree :=
  inferInstanceAs (IsProbabilityMeasure (Measure.dirac 3))

private lemma integrable_dirac_nat (f : ℕ → ℝ) (k : ℕ) :
    Integrable f (Measure.dirac k) :=
  integrable_dirac (by simp)

private lemma degreeThree_pgf (x : ℝ) :
    MathlibExt.Probability.pgf id degreeThree x = x ^ 3 := by
  simp [degreeThree, MathlibExt.Probability.pgf]

private lemma degreeThree_first (x : ℝ) : factorialPgf degreeThree 1 x = 3 * x ^ 2 := by
  simp [degreeThree, factorialPgf]

private lemma degreeThree_second (x : ℝ) : factorialPgf degreeThree 2 x = 6 * x := by
  norm_num [degreeThree, factorialPgf, Nat.descFactorial_succ]

private lemma degreeThree_mean_pos : 0 < factorialPgf degreeThree 1 1 := by
  norm_num [degreeThree_first]

-- The polynomial has one-sided derivatives at both ends of the PGF interval.
example :
    (∑' k : ℕ, degreeThree.real {k} * (1 / 2 : ℝ) ^ k) = 1 / 8 ∧
    HasDerivWithinAt (MathlibExt.Probability.pgf id degreeThree) 3 (Icc 0 1) 1 ∧
    HasDerivWithinAt (factorialPgf degreeThree 1) 0 (Icc 0 1) 0 ∧
    0 < factorialPgf degreeThree 1 (1 / 2) := by
  obtain ⟨hseries, _, _, hpos, _⟩ :=
    volz_equations degreeThree (integrable_dirac_nat _ 3) (integrable_dirac_nat _ 3)
      degreeThree_mean_pos 2 1 (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, hpos _ (by norm_num [mem_Ioc])⟩
  · rw [← (hseries (1 / 2) (by norm_num [mem_Icc])).1, degreeThree_pgf]
    norm_num
  · simpa [degreeThree_first] using (hseries 1 (by norm_num [mem_Icc])).2.1
  · simpa [degreeThree_second] using (hseries 0 (by norm_num [mem_Icc])).2.2

-- With transmission rate two and recovery rate one, the growth rate is one.
example :
    (∑' k : ℕ, (k : ℝ) * degreeThree.real {k}) = 3 ∧
    (∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * degreeThree.real {k}) = 6 ∧
    (2 / 3 : ℝ) * ((∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * degreeThree.real {k}) /
      (∑' k : ℕ, (k : ℝ) * degreeThree.real {k})) = 4 / 3 ∧
    2 * factorialPgf degreeThree 2 1 / factorialPgf degreeThree 1 1 - 2 - 1 = 1 ∧
    HasDerivAt (infectiousRhs degreeThree 2 1 1 1) 1 0 ∧
    0 < (2 + 1 : ℝ) * ((2 / (2 + 1)) *
      (factorialPgf degreeThree 2 1 / factorialPgf degreeThree 1 1) - 1) := by
  obtain ⟨_, hmean, hsecond, _, hR, hgrowth, hderiv, hthreshold, _⟩ :=
    volz_equations degreeThree (integrable_dirac_nat _ 3) (integrable_dirac_nat _ 3)
      degreeThree_mean_pos 2 1 (by norm_num) (by norm_num)
  have hg : (2 + 1 : ℝ) * ((2 / (2 + 1)) *
      (factorialPgf degreeThree 2 1 / factorialPgf degreeThree 1 1) - 1) = 1 := by
    norm_num [degreeThree_first, degreeThree_second]
  refine ⟨?_, ?_, ?_, hgrowth.trans hg, ?_, hthreshold.mpr ?_⟩
  · simpa [degreeThree_first] using hmean.symm
  · simpa [degreeThree_second] using hsecond.symm
  · norm_num [degreeThree_first, degreeThree_second] at hR
    exact hR.symm
  · simpa only [hg] using hderiv
  · norm_num [degreeThree_first, degreeThree_second]

-- With transmission rate one and recovery rate two, the growth rate cannot be positive.
example :
    ¬ 0 < (1 + 2 : ℝ) * ((1 / (1 + 2)) *
      (factorialPgf degreeThree 2 1 / factorialPgf degreeThree 1 1) - 1) := by
  obtain ⟨_, _, _, _, _, _, _, hthreshold, _⟩ :=
    volz_equations degreeThree (integrable_dirac_nat _ 3) (integrable_dirac_nat _ 3)
      degreeThree_mean_pos 1 2 (by norm_num) (by norm_num)
  intro h
  have hR := hthreshold.mp h
  norm_num [degreeThree_first, degreeThree_second] at hR

-- A degree-three trajectory with limiting edge probability one half has final size seven eighths.
example {θ pI pS S I : ℝ → ℝ} (h : IsSolution degreeThree 2 1 θ pI pS S I)
    (hlim : Tendsto θ atTop (𝓝 (1 / 2))) :
    AntitoneOn θ (Ici 0) ∧ AntitoneOn S (Ici 0) ∧
    HasDerivWithinAt S (-6 * pI 0 * (θ 0) ^ 3) (Ici 0) 0 ∧
    Tendsto (fun t => 1 - S t) atTop (𝓝 (7 / 8)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hsolution, _, _⟩ :=
    volz_equations degreeThree (integrable_dirac_nat _ 3) (integrable_dirac_nat _ 3)
      degreeThree_mean_pos 2 1 (by norm_num) (by norm_num)
  obtain ⟨hθ, hS, hderiv, hfinal⟩ := hsolution θ pI pS S I h
  refine ⟨hθ, hS, ?_, ?_⟩
  · convert hderiv 0 le_rfl using 1
    rw [degreeThree_first]
    ring
  · have hsize : (1 : ℝ) - MathlibExt.Probability.pgf id degreeThree (1 / 2) = 7 / 8 := by
      norm_num [degreeThree_pgf]
    rw [← hsize]
    exact hfinal (1 / 2) (by norm_num [mem_Icc]) hlim

-- The Poisson formulas also hold for negative arguments of the generating function.
example :
    MathlibExt.Probability.pgf id (poissonMeasure 3) (-1 / 2) = Real.exp (-9 / 2) ∧
    (-1 / 2) * factorialPgf (poissonMeasure 3) 2 (-1 / 2) /
      factorialPgf (poissonMeasure 3) 1 (-1 / 2) = -3 / 2 ∧
    (2 / (2 + 1)) * (factorialPgf (poissonMeasure 3) 2 1 /
      factorialPgf (poissonMeasure 3) 1 1) = 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpoisson, _⟩ :=
    volz_equations degreeThree (integrable_dirac_nat _ 3) (integrable_dirac_nat _ 3)
      degreeThree_mean_pos 2 1 (by norm_num) (by norm_num)
  obtain ⟨hall, hR⟩ := hpoisson 3 (by norm_num)
  obtain ⟨hpgf, hratio⟩ := hall (-1 / 2)
  refine ⟨?_, ?_, ?_⟩
  · convert hpgf using 2
    norm_num
  · convert hratio using 1
    norm_num
  · convert hR using 1
    norm_num

private noncomputable def mixedDegree : Measure ℕ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 2 + Measure.dirac 4)

private lemma mixedDegree_probability : IsProbabilityMeasure mixedDegree := by
  constructor
  rw [mixedDegree, smul_apply, add_apply]
  simp only [measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma integrable_mixedDegree (f : ℕ → ℝ) : Integrable f mixedDegree :=
  ((integrable_dirac_nat f 2).add_measure (integrable_dirac_nat f 4)).smul_measure
    (by simp)

private lemma mixedDegree_moment (j : ℕ) :
    factorialPgf mixedDegree j 1 =
      (((2 : ℕ).descFactorial j : ℝ) + ((4 : ℕ).descFactorial j : ℝ)) / 2 := by
  simp only [factorialPgf, one_pow, mul_one, mixedDegree, integral_smul_measure,
    integral_add_measure (integrable_dirac_nat _ 2) (integrable_dirac_nat _ 4),
    integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- The equal-mean mixture has second factorial moment seven instead of six.
example :
    (4 / 3 : ℝ) < (2 / (2 + 1)) *
      (factorialPgf mixedDegree 2 1 / factorialPgf mixedDegree 1 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcompare⟩ :=
    volz_equations degreeThree (integrable_dirac_nat _ 3) (integrable_dirac_nat _ 3)
      degreeThree_mean_pos 2 1 (by norm_num) (by norm_num)
  have h := hcompare mixedDegree mixedDegree_probability (integrable_mixedDegree _)
    (integrable_mixedDegree _)
    (by norm_num [mixedDegree_moment, degreeThree_first, Nat.descFactorial_succ])
    (by norm_num [mixedDegree_moment, degreeThree_second, Nat.descFactorial_succ])
  convert h using 1
  norm_num [degreeThree_first, degreeThree_second]
