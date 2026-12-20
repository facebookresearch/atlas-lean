/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for genus-filtered topological RNA structures

Concrete positive and negative checks of every definition in
`Domains.Biology.ComputationalBiology.TopologicalRNAStructures`: the arc-length and stack-length
conditions and shapes on diagrams with `3`, `4` and `8` nucleotides (the crossing diagram
`(0, 2), (1, 3)`, the nested stack `(0, 3), (1, 2)`, a diagram with a stack of two arcs enclosing
two crossing arcs), the counts `d_g(n, l)` and `s_g(m)`, the polynomials `𝐀`, `𝐁` and the
discriminant for several `(λ, r)`, the substitution arguments, the shape polynomial, the coefficient
and value maps, the singularity `ρ` for `(λ, r) = (1, 1)` and `(2, 1)`, the constants `μ = 1/3` and
`σ² = 1/18` for `λ = r = 1`, and the distribution function of the normalized number of arcs.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructures

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt

open Filter Topology

/-- The crossing diagram with arcs `(0, 2)` and `(1, 3)`. -/
def crossing : PartialChordDiagram (2 * 2) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩

/-- The nested diagram with arcs `(0, 3)` and `(1, 2)`, a stack of length two. -/
def nested : PartialChordDiagram (2 * 2) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩

/-- The diagram on `3` nucleotides with no arc. -/
def empty3 : PartialChordDiagram 3 :=
  ⟨1, by decide⟩

/-- The diagram on `4` nucleotides with the single arc `(0, 2)`. -/
def pair02 : PartialChordDiagram (2 * 2) :=
  ⟨Equiv.swap 0 2, by decide⟩

example : crossing.genus = 1 := by decide
example : nested.genus = 0 := by decide

/-! ### Arc-length and stack-length conditions -/

example : IsArcAt crossing 0 2 := by decide
example : ¬ IsArcAt crossing 0 3 := by decide
example : ¬ IsArcAt crossing 2 0 := by decide
example : ¬ IsArcAt crossing 1 7 := by decide

example : HasMinArcLength 2 crossing := by decide
example : ¬ HasMinArcLength 3 crossing := by decide
example : ¬ HasMinArcLength 2 nested := by decide

example : HasMinStackLength 2 nested := by decide
example : ¬ HasMinStackLength 3 nested := by decide
example : ¬ HasMinStackLength 2 crossing := by decide
example : HasMinStackLength 1 crossing := by decide
example : HasMinStackLength 5 empty3 := by decide

example : IsStructure 1 2 nested := by decide
example : ¬ IsStructure 2 2 nested := by decide
example : ¬ IsStructure 1 2 crossing := by decide

/-! ### Linear chord diagrams and shapes -/

example : MetaMathlibExt.IsLinearChordDiagram 2 crossing.1 := by decide
example : ¬ MetaMathlibExt.IsLinearChordDiagram 2 pair02.1 := by decide

example : IsShape crossing := by decide
example : ¬ IsShape nested := by decide
example : ¬ IsShape pair02 := by decide

/-! ### Counts and generating functions -/

example : structureCount 1 1 1 4 2 = 1 := by decide +kernel
example : structureCount 0 1 1 4 2 = 2 := by decide +kernel
example : structureCount 0 1 2 4 2 = 1 := by decide +kernel
example : structureCount 0 2 1 4 2 = 0 := by decide +kernel
example : structureCount 1 1 1 4 1 = 0 := by decide +kernel
example : structureCount 0 1 1 3 1 = 3 := by decide +kernel
example : structureCount 0 2 1 3 1 = 1 := by decide +kernel

example : structureCount 1 1 1 1 2 = 0 := structureCount_eq_zero_of_lt (by norm_num)

example : MvPowerSeries.coeff (Finsupp.single 0 4 + Finsupp.single 1 2) (genFun 1 1 1) = 1 := by
  rw [coeff_genFun]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  norm_num [show structureCount 1 1 1 4 2 = 1 by decide +kernel]

example : MvPowerSeries.coeff (Finsupp.single 0 4 + Finsupp.single 1 1) (genFun 1 1 1) = 0 := by
  rw [coeff_genFun]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  norm_num [show structureCount 1 1 1 4 1 = 0 by decide +kernel]

example : MvPowerSeries.constantCoeff (genFun 0 2 3) = 1 := by
  simp [constantCoeff_genFun]

example : MvPowerSeries.constantCoeff (genFun 2 1 1) = 0 := by
  simp [constantCoeff_genFun]

example : structureCount 0 4 2 0 0 = 1 := by simp [structureCount_zero_zero]
example : structureCount 1 4 2 0 0 = 0 := by simp [structureCount_zero_zero]

example : shapeCount 1 2 = 1 := by decide +kernel
example : shapeCount 0 2 = 0 := by decide +kernel
example : shapeCount 0 1 = 0 := by decide +kernel

example : PowerSeries.coeff 2 (shapeSeries 1) = 1 := by
  rw [shapeSeries, PowerSeries.coeff_mk]
  norm_num [show shapeCount 1 2 = 1 by decide +kernel]

example : PowerSeries.coeff 2 (shapeSeries 0) = 0 := by
  rw [shapeSeries, PowerSeries.coeff_mk]
  norm_num [show shapeCount 0 2 = 0 by decide +kernel]

/-! ### The polynomials `𝐀`, `𝐁` and the discriminant -/

example : MvPolynomial.aeval ![(2 : ℚ), 3] arcMonomial = 12 := by
  simp [arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(2 : ℚ), 1] (polyA 2) = 13 := by
  simp [polyA, arcMonomial]
  norm_num

example : polyA 1 = 1 := by
  simp [polyA]

example : polyA 2 ≠ 1 := by
  intro h
  have := congrArg (MvPolynomial.aeval ![(2 : ℚ), 1]) h
  simp [polyA, arcMonomial] at this
  norm_num at this

example : MvPolynomial.aeval ![(1 / 2 : ℚ), 1] (polyB 2 1) = 3 / 4 := by
  simp [polyB, polyA, arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(1 / 2 : ℚ), 1] (polyB 1 1) = 1 / 2 := by
  simp [polyB, polyA, arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(1 / 3 : ℝ), 1] (discriminant 1 1) = 0 := by
  simp [discriminant, polyB, polyA, arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(1 / 2 : ℝ), 1] (discriminant 1 1) = -3 / 4 := by
  simp [discriminant, polyB, polyA, arcMonomial]
  norm_num

/-! ### The substitution arguments -/

private theorem constantCoeff_coe (p : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries.constantCoeff (p : MvPowerSeries (Fin 2) ℚ) = MvPolynomial.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  rfl

private theorem constantCoeff_arcMonomial : MvPolynomial.constantCoeff arcMonomial = 0 := by
  simp [arcMonomial]

example : MvPowerSeries.constantCoeff (shapeArgument 3 2) = 0 :=
  constantCoeff_shapeArgument 3 (by norm_num)

example : PowerSeries.HasSubst (shapeArgument 3 2) :=
  hasSubst_shapeArgument 3 (by norm_num)

example :
    shapeArgument 1 1 *
        (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
          ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
            (genFun 0 1 1 ^ 2 - 1)) =
      ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
        genFun 0 1 1 ^ 2 := by
  have h : MvPowerSeries.constantCoeff
      (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
        ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
          (genFun 0 1 1 ^ 2 - 1)) ≠ 0 := by
    simp [constantCoeff_coe, constantCoeff_arcMonomial, constantCoeff_genFun]
  rw [shapeArgument, mul_assoc, MvPowerSeries.inv_mul_cancel _ h, mul_one]

example : MvPowerSeries.constantCoeff (shapeArgument 1 0) = 1 := by
  simp [shapeArgument, constantCoeff_coe, constantCoeff_arcMonomial, constantCoeff_genFun]

example : MvPowerSeries.constantCoeff (chordArgument 2 1) = 0 :=
  constantCoeff_chordArgument 2 (by norm_num)

example : PowerSeries.HasSubst (chordArgument 2 1) :=
  hasSubst_chordArgument 2 (by norm_num)

example :
    chordArgument 1 1 * ((polyB 1 1 ^ 2 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) =
      ((arcMonomial ^ 1 * polyA 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) := by
  have h : MvPowerSeries.constantCoeff
      ((polyB 1 1 ^ 2 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
    simp [constantCoeff_coe, polyB, polyA]
  rw [chordArgument, mul_assoc, MvPowerSeries.inv_mul_cancel _ h, mul_one]

example : MvPowerSeries.constantCoeff (chordArgument 1 0) = 1 / 2 := by
  simp [chordArgument, constantCoeff_coe, polyA, polyB, constantCoeff_arcMonomial]
  norm_num

/-! ### The shape polynomial -/

example : shapeFormula 1 = Polynomial.X ^ 2 * (1 + Polynomial.X) ^ 3 := by
  simp [shapeFormula, show HarerZagier.kappa 1 2 = 1 by decide +kernel]

example : (shapeFormula 1).eval 1 = 8 := by
  simp [shapeFormula, show HarerZagier.kappa 1 2 = 1 by decide +kernel]
  norm_num

example : shapeFormula 0 = 0 := by
  simp [shapeFormula]

/-! ### Coefficient and value maps -/

example : coeffAt 0 1 1 2 2 = 3 := by
  simp only [coeffAt, Finset.sum_range_succ, Finset.sum_range_zero,
    show structureCount 0 1 1 2 0 = 1 by decide +kernel,
    show structureCount 0 1 1 2 1 = 1 by decide +kernel,
    show structureCount 0 1 1 2 2 = 0 by decide +kernel]
  norm_num

example : coeffAt 0 2 1 2 2 = 1 := by
  simp only [coeffAt, Finset.sum_range_succ, Finset.sum_range_zero,
    show structureCount 0 2 1 2 0 = 1 by decide +kernel,
    show structureCount 0 2 1 2 1 = 0 by decide +kernel,
    show structureCount 0 2 1 2 2 = 0 by decide +kernel]
  norm_num

example : genFunValue 0 1 1 0 5 = 1 := by
  rw [genFunValue, tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
  simp [coeffAt, structureCount_zero_zero]

example : genFunValue 1 1 1 0 5 = 0 := by
  rw [genFunValue, tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
  simp [coeffAt, structureCount_zero_zero]

/-! ### The singularity `ρ` and the constants `μ`, `σ²` for `λ = r = 1` -/

private theorem aeval_discriminant_one_one (x y : ℝ) :
    MvPolynomial.aeval ![x, y] (discriminant 1 1) = (1 - x) ^ 2 - 4 * x ^ 2 * y := by
  simp [discriminant, polyB, polyA, arcMonomial]
  ring

/-- For `λ = r = 1` and `y > 0`, `ρ(y) = 1 / (1 + 2√y)`. -/
private theorem rho_one_one {y : ℝ} (hy : 0 < y) : rho 1 1 y = 1 / (1 + 2 * Real.sqrt y) := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hss : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy.le).symm
  have hx1 : 0 < 1 + 2 * Real.sqrt y := by positivity
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [aeval_discriminant_one_one]
    nth_rewrite 3 [hss]
    field_simp
    ring
  · rintro x ⟨hx, h⟩
    rw [aeval_discriminant_one_one] at h
    nth_rewrite 1 [hss] at h
    have hfac : (1 - x * (1 + 2 * Real.sqrt y)) * (1 - x * (1 - 2 * Real.sqrt y)) = 0 := by
      linear_combination h
    have hge : 1 ≤ x * (1 + 2 * Real.sqrt y) := by
      rcases mul_eq_zero.mp hfac with h1 | h1
      · linarith
      · nlinarith
    rw [div_le_iff₀ (by positivity)]
    linarith

example : rho 1 1 1 = 1 / 3 := by
  rw [rho_one_one one_pos, Real.sqrt_one]
  norm_num

example : rho 1 1 (1 / 4) = 1 / 2 := by
  rw [rho_one_one (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

example : rho 1 1 1 ≠ 1 / 2 := by
  rw [rho_one_one one_pos, Real.sqrt_one]
  norm_num

private theorem theta_one_one : theta 1 1 = fun s => (1 + 2 * Real.exp (s / 2))⁻¹ := by
  funext s
  rw [theta, rho_one_one (Real.exp_pos s), one_div]
  congr 3
  rw [show Real.exp s = Real.exp (s / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring,
    Real.sqrt_sq (Real.exp_pos _).le]

private theorem hasDerivAt_theta (s : ℝ) :
    HasDerivAt (fun s => (1 + 2 * Real.exp (s / 2))⁻¹)
      (-Real.exp (s / 2) / (1 + 2 * Real.exp (s / 2)) ^ 2) s := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (s / 2) * (1 / 2)) s :=
    ((hasDerivAt_id' s).div_const 2).exp
  have := ((he.const_mul 2).const_add 1).inv (by positivity)
  convert this using 1
  ring

private theorem deriv_theta : deriv (theta 1 1) =
    fun s => -Real.exp (s / 2) / (1 + 2 * Real.exp (s / 2)) ^ 2 := by
  rw [theta_one_one]
  funext s
  exact (hasDerivAt_theta s).deriv

private theorem deriv_deriv_theta_zero : deriv (deriv (theta 1 1)) 0 = 1 / 54 := by
  rw [deriv_theta]
  have he : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (0 / 2) * (1 / 2)) 0 :=
    ((hasDerivAt_id' 0).div_const 2).exp
  have hd : HasDerivAt (fun s : ℝ => (1 + 2 * Real.exp (s / 2)) ^ 2)
      (2 * (1 + 2 * Real.exp (0 / 2)) ^ 1 * (2 * (Real.exp (0 / 2) * (1 / 2)))) 0 :=
    ((he.const_mul 2).const_add 1).pow 2
  have hn : HasDerivAt (fun s : ℝ => -Real.exp (s / 2)) (-(Real.exp (0 / 2) * (1 / 2))) 0 :=
    he.neg
  have := hn.div hd (by positivity)
  rw [show (fun s : ℝ => -Real.exp (s / 2) / (1 + 2 * Real.exp (s / 2)) ^ 2) =
    (fun s : ℝ => -Real.exp (s / 2)) / (fun s : ℝ => (1 + 2 * Real.exp (s / 2)) ^ 2) from rfl,
    this.deriv]
  simp
  norm_num

example : theta 1 1 0 = 1 / 3 := by
  rw [theta, Real.exp_zero, rho_one_one one_pos, Real.sqrt_one]
  norm_num

example : arcMean 1 1 = 1 / 3 := by
  rw [arcMean, deriv_theta, theta_one_one]
  simp
  norm_num

example : arcVariance 1 1 = 1 / 18 := by
  rw [arcVariance, deriv_deriv_theta_zero, deriv_theta, theta_one_one]
  simp
  norm_num

example : arcVariance 1 1 ≠ 0 := by
  rw [arcVariance, deriv_deriv_theta_zero, deriv_theta, theta_one_one]
  simp
  norm_num

/-! ### The distribution function of the normalized number of arcs -/

private theorem sqrt_two_mul_half : Real.sqrt ((2 : ℕ) * (1 / 2 : ℝ)) = 1 := by
  norm_num

private theorem normalizedArcCDF_example (t : ℝ) :
    normalizedArcCDF 0 1 1 2 0 (1 / 2) t =
      ((if (0 : ℝ) < t then 1 else 0) + (if (1 : ℝ) < t then 1 else 0)) / 2 := by
  rw [normalizedArcCDF, Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sqrt_two_mul_half,
    show structureCount 0 1 1 2 0 = 1 by decide +kernel,
    show structureCount 0 1 1 2 1 = 1 by decide +kernel,
    show structureCount 0 1 1 2 2 = 0 by decide +kernel]
  norm_num

example : normalizedArcCDF 0 1 1 2 0 (1 / 2) (1 / 2) = 1 / 2 := by
  rw [normalizedArcCDF_example]
  norm_num

example : normalizedArcCDF 0 1 1 2 0 (1 / 2) 2 = 1 := by
  rw [normalizedArcCDF_example]
  norm_num

example : normalizedArcCDF 0 1 1 2 0 (1 / 2) 0 = 0 := by
  rw [normalizedArcCDF_example]
  norm_num

/-! ### Asymmetric parameters -/

example : MvPolynomial.aeval ![(1 / 2 : ℚ), 1] (discriminant 1 2) = -39 / 1024 := by
  simp [discriminant, polyB, polyA, arcMonomial]
  norm_num

example : MvPolynomial.aeval ![(1 / 2 : ℚ), 1] (polyB 2 2) = 15 / 32 := by
  simp [polyB, polyA, arcMonomial]
  norm_num

private theorem aeval_discriminant_two_one (x : ℝ) :
    MvPolynomial.aeval ![x, 1] (discriminant 2 1) = (x ^ 2 - 3 * x + 1) * (x ^ 2 + x + 1) := by
  simp [discriminant, polyB, polyA, arcMonomial]
  ring

private theorem rho_two_one : rho 2 1 1 = (3 - Real.sqrt 5) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs : Real.sqrt 5 < 3 := by nlinarith
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by linarith, ?_⟩
    rw [aeval_discriminant_two_one]
    have : ((3 - Real.sqrt 5) / 2) ^ 2 - 3 * ((3 - Real.sqrt 5) / 2) + 1 = 0 := by
      linear_combination (1 / 4) * h5
    rw [this, zero_mul]
  · rintro x ⟨hx, h⟩
    rw [aeval_discriminant_two_one] at h
    have hq : x ^ 2 + x + 1 ≠ 0 := (by nlinarith [sq_nonneg x] : (0 : ℝ) < x ^ 2 + x + 1).ne'
    have h1 : x ^ 2 - 3 * x + 1 = 0 := (mul_eq_zero.mp h).resolve_right hq
    have hfac : (x - (3 - Real.sqrt 5) / 2) * (x - (3 + Real.sqrt 5) / 2) = 0 := by
      linear_combination h1 - (1 / 4) * h5
    rcases mul_eq_zero.mp hfac with h2 | h2 <;> linarith

example : rho 2 1 1 = (3 - Real.sqrt 5) / 2 := rho_two_one

example : theta 2 1 0 = (3 - Real.sqrt 5) / 2 := by
  rw [theta, Real.exp_zero, rho_two_one]

/-- Arcs `(0, 7), (1, 6), (2, 4), (3, 5)`: no `1`-arc, but `(0, 7), (1, 6)` is a stack. -/
def stackedPair : PartialChordDiagram (2 * 4) :=
  ⟨Equiv.swap 0 7 * Equiv.swap 1 6 * Equiv.swap 2 4 * Equiv.swap 3 5, by decide⟩

example : IsLinearChordDiagram 4 stackedPair.1 := by decide
example : HasMinArcLength 2 stackedPair := by decide
example : ¬ IsShape stackedPair := by decide

private theorem sqrt_three_mul_third : Real.sqrt ((3 : ℕ) * (1 / 3 : ℝ)) = 1 := by
  norm_num

private theorem normalizedArcCDF_example2 (t : ℝ) :
    normalizedArcCDF 0 2 1 3 (1 / 3) (1 / 3) t =
      ((if (-1 : ℝ) < t then 1 else 0) + (if (0 : ℝ) < t then 1 else 0)) / 2 := by
  rw [normalizedArcCDF, Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sqrt_three_mul_third,
    show structureCount 0 2 1 3 0 = 1 by decide +kernel,
    show structureCount 0 2 1 3 1 = 1 by decide +kernel,
    show structureCount 0 2 1 3 2 = 0 by decide +kernel,
    show structureCount 0 2 1 3 3 = 0 by decide +kernel]
  norm_num

example : normalizedArcCDF 0 2 1 3 (1 / 3) (1 / 3) (1 / 2) = 1 := by
  rw [normalizedArcCDF_example2]; norm_num

example : normalizedArcCDF 0 2 1 3 (1 / 3) (1 / 3) (-1 / 2) = 1 / 2 := by
  rw [normalizedArcCDF_example2]; norm_num

private theorem structureCount_zero_arcs (lam r n : ℕ) : structureCount 0 lam r n 0 = 1 := by
  unfold structureCount
  rw [Finset.card_eq_one]
  refine ⟨⟨1, by simp⟩, ?_⟩
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, h⟩
    have h0 : ∀ j, ¬ j < σ.1 j := by
      intro j hj
      have hm : j ∈ (Finset.univ.filter fun i => i < σ.1 i) := by simp [hj]
      rw [PartialChordDiagram.arcCount, Finset.card_eq_zero] at h
      simp [h] at hm
    apply Subtype.ext
    ext i
    have a := h0 i
    have b := h0 (σ.1 i)
    have hσ : σ.1 (σ.1 i) = i := by
      simpa using congrArg (fun τ : Equiv.Perm (Fin n) => τ i) σ.2
    rw [hσ] at b
    simpa using congrArg Fin.val (le_antisymm (not_lt.mp a) (not_lt.mp b))
  · rintro rfl
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · simp [PartialChordDiagram.genus, PartialChordDiagram.arcCount]
    · intro i hi; simp at hi
    · intro i hi; simp at hi
    · simp [PartialChordDiagram.arcCount]

example : genFunValue 0 1 1 (1 / 2) 0 = 2 := by
  have hc : ∀ n, coeffAt 0 1 1 n 0 = 1 := fun n => by
    simp [coeffAt, Finset.sum_range_succ', structureCount_zero_arcs]
  simp only [genFunValue, hc, one_mul]
  rw [tsum_geometric_of_norm_lt_one (by norm_num)]
  norm_num

example :
    shapeArgument 2 1 *
        (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
          ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
            (genFun 0 2 1 ^ 2 - 1)) =
      ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
        genFun 0 2 1 ^ 2 := by
  have h : MvPowerSeries.constantCoeff
      (1 - (arcMonomial : MvPowerSeries (Fin 2) ℚ) -
        ((arcMonomial ^ 1 : MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) *
          (genFun 0 2 1 ^ 2 - 1)) ≠ 0 := by
    simp [constantCoeff_coe, constantCoeff_arcMonomial, constantCoeff_genFun]
  rw [shapeArgument, mul_assoc, MvPowerSeries.inv_mul_cancel _ h, mul_one]

/-! ### The constant `μ` for `(λ, r) = (2, 1)` -/

private theorem aeval_discriminant_two_one_gen (x y : ℝ) :
    MvPolynomial.aeval ![x, y] (discriminant 2 1) = (1 - x + x ^ 2 * y) ^ 2 - 4 * (x ^ 2 * y) := by
  simp [discriminant, polyB, polyA, arcMonomial]

/-- For `(λ, r) = (2, 1)` and `y > 1/16`, `ρ(y) = ((1 + 2√y) - √(1 + 4√y)) / (2y)`. -/
private theorem rho_two_one_of_lt {y : ℝ} (hy : 1 / 16 < y) :
    rho 2 1 y = (1 + 2 * Real.sqrt y - Real.sqrt (1 + 4 * Real.sqrt y)) / (2 * y) := by
  have hy0 : 0 < y := by linarith
  have hs : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
  have hs4 : 1 / 4 < Real.sqrt y := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) hy
  set s := Real.sqrt y
  have hq : Real.sqrt (1 + 4 * s) ^ 2 = 1 + 4 * s := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ Real.sqrt (1 + 4 * s) := Real.sqrt_nonneg _
  set q := Real.sqrt (1 + 4 * s)
  have hs0 : 0 < s := by linarith
  have hqlt : q < 1 + 2 * s := by nlinarith
  have hfac : ∀ x : ℝ, MvPolynomial.aeval ![x, s ^ 2] (discriminant 2 1) =
      (s ^ 2 * x ^ 2 - (1 + 2 * s) * x + 1) * (s ^ 2 * x ^ 2 - (1 - 2 * s) * x + 1) := by
    intro x
    rw [aeval_discriminant_two_one_gen]
    ring
  have hroot : ∀ x : ℝ, s ^ 2 * x ^ 2 - (1 + 2 * s) * x + 1 =
      s ^ 2 * (x - (1 + 2 * s - q) / (2 * s ^ 2)) * (x - (1 + 2 * s + q) / (2 * s ^ 2)) := by
    intro x
    have e : s ^ 2 * (x - (1 + 2 * s - q) / (2 * s ^ 2)) * (x - (1 + 2 * s + q) / (2 * s ^ 2)) -
        (s ^ 2 * x ^ 2 - (1 + 2 * s) * x + 1) = (1 + 4 * s - q ^ 2) / (4 * s ^ 2) := by
      field_simp
      ring
    rw [hq, sub_self, zero_div] at e
    linarith
  rw [← hs]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨div_pos (by linarith) (by positivity), ?_⟩
    rw [hfac, hroot]
    simp
  · rintro x ⟨hx, h⟩
    rw [hfac] at h
    have h2 : 0 < s ^ 2 * x ^ 2 - (1 - 2 * s) * x + 1 := by
      have e : 4 * s ^ 2 * (s ^ 2 * x ^ 2 - (1 - 2 * s) * x + 1) =
          (2 * s ^ 2 * x - (1 - 2 * s)) ^ 2 + (4 * s - 1) := by ring
      have : 0 < 4 * s ^ 2 * (s ^ 2 * x ^ 2 - (1 - 2 * s) * x + 1) := by
        rw [e]; nlinarith [sq_nonneg (2 * s ^ 2 * x - (1 - 2 * s))]
      exact pos_of_mul_pos_right this (by positivity)
    have h1 := (mul_eq_zero.mp h).resolve_right h2.ne'
    rw [hroot] at h1
    have hle : (1 + 2 * s - q) / (2 * s ^ 2) ≤ (1 + 2 * s + q) / (2 * s ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rcases mul_eq_zero.mp h1 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 (by positivity)
      · linarith
    · linarith

private theorem theta_two_one_eventuallyEq :
    theta 2 1 =ᶠ[𝓝 0] fun t =>
      (1 + 2 * Real.sqrt (Real.exp t) - Real.sqrt (1 + 4 * Real.sqrt (Real.exp t))) /
        (2 * Real.exp t) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 16 < Real.exp t :=
    (Real.continuous_exp.tendsto 0).eventually (lt_mem_nhds (by rw [Real.exp_zero]; norm_num))
  filter_upwards [h] with t ht
  exact rho_two_one_of_lt ht

private theorem hasDerivAt_theta_two_one :
    HasDerivAt (fun t =>
      (1 + 2 * Real.sqrt (Real.exp t) - Real.sqrt (1 + 4 * Real.sqrt (Real.exp t))) /
        (2 * Real.exp t)) (-1 + 2 / Real.sqrt 5) 0 := by
  have he := Real.hasDerivAt_exp 0
  rw [Real.exp_zero] at he
  have hs : HasDerivAt (fun t => Real.sqrt (Real.exp t)) (1 / (2 * Real.sqrt 1)) 0 := by
    have := he.sqrt (by simp)
    simpa using this
  have hq : HasDerivAt (fun t => Real.sqrt (1 + 4 * Real.sqrt (Real.exp t)))
      (4 * (1 / (2 * Real.sqrt 1)) / (2 * Real.sqrt (1 + 4 * Real.sqrt (Real.exp 0)))) 0 :=
    ((hs.const_mul 4).const_add 1).sqrt (by positivity)
  have hN := ((hs.const_mul 2).const_add 1).sub hq
  have hD := he.const_mul 2
  have hG := hN.div hD (by simp)
  convert hG using 1
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := by positivity
  simp only [Real.exp_zero, Real.sqrt_one]
  norm_num
  field_simp
  ring_nf
  nlinarith [h5]

example : arcMean 2 1 = (5 - Real.sqrt 5) / 10 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := by positivity
  have h53 : Real.sqrt 5 < 3 := by nlinarith
  have hd : deriv (theta 2 1) 0 = -1 + 2 / Real.sqrt 5 := by
    rw [theta_two_one_eventuallyEq.deriv_eq]
    exact hasDerivAt_theta_two_one.deriv
  have ht : theta 2 1 0 = (3 - Real.sqrt 5) / 2 := by
    rw [theta, Real.exp_zero, rho_two_one]
  rw [arcMean, hd, ht]
  have h3 : (3 - Real.sqrt 5) ≠ 0 := by linarith
  field_simp
  ring_nf
  nlinarith [h5]

end DomainsTest.Biology.ComputationalBiology.TopologicalRNAStructures
