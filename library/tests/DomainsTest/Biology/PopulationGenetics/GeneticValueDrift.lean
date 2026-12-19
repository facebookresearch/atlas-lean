/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.GeneticValueDrift
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the neutral drift model of population genetic values

The examples evaluate the genetic values, the ancestral mean and the ancestral additive
variance for two loci with effects `3` and `5`, the centering matrix and the centered drift
matrix for three populations, and the standardized values for one lower triangular factor.
They check the drift model on two degenerate one-locus models with ancestral frequencies `0`
and `1`, on a one-locus model with ancestral frequency `1/3` whose frequency vector has the
nondegenerate drift law, and on six non-models, each failing exactly one condition of the
model. The remaining examples apply `isNeutralDrift_pi`, `IsNeutralDrift.map_geneticValue`,
`IsNeutralDrift.integral_geneticValue`, `IsNeutralDrift.covariance_geneticValue`,
`IsNeutralDrift.map_centering` and `IsNeutralDrift.map_standardize` to the two-locus product
model with effects `3` and `5`, ancestral frequencies `1/3` and `2/5` and drift matrix
`diag(2, 3)`, and `posDef_centeredDrift` and `exists_cholesky_centeredDrift` to that drift
matrix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open Domains.Biology.PopulationGenetics.GeneticValueDrift

namespace DomainsTest.Biology.PopulationGenetics.GeneticValueDrift

private lemma mvn_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι) :
    multivariateGaussian μ (0 : Matrix ι ι ℝ) = Measure.dirac μ := by
  simp [multivariateGaussian, CFC.sqrt_zero]

private lemma map_dirac_const {β : Type*} [MeasurableSpace β] (c : β) :
    (Measure.dirac ()).map (fun _ : Unit => c) = Measure.dirac c := by
  simp

/-! ### Genetic values, ancestral mean and additive variance -/

/-- Two loci with effects `3` and `5` in two populations give `Ẑ = (24/7, 7/2)`. -/
example : geneticValue ![3, 5] ![toLp 2 ![1 / 3, 1 / 4], toLp 2 ![1 / 7, 1 / 5]] =
    (toLp 2 ![24 / 7, 7 / 2] : EuclideanSpace ℝ (Fin 2)) := by
  ext m
  fin_cases m <;> norm_num [geneticValue, Fin.sum_univ_two]

/-- Ancestral frequencies `1/3` and `2/5` give `μ = 2 (3/3 + 10/5) = 6`. -/
example : ancestralMean ![3, 5] ![1 / 3, 2 / 5] = 6 := by
  norm_num [ancestralMean, Fin.sum_univ_two]

/-- The same loci give `V_A = 2 (9 · 2/9 + 25 · 6/25) = 16`. -/
example : additiveVariance ![3, 5] ![1 / 3, 2 / 5] = 16 := by
  norm_num [additiveVariance, Fin.sum_univ_two]

/-! ### The drift model -/

/-- A monomorphic ancestral allele, `ε = 0`, with `F = diag(2, 3)`: the frequencies stay `0`. -/
example : IsNeutralDrift (Measure.dirac ()) (fun _ : Unit => (0 : ℝ))
    (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ _ => toLp 2 fun _ => 0) where
  posDef := PosDef.diagonal fun i => by fin_cases i <;> norm_num
  mem_Icc _ := by norm_num
  measurable _ := measurable_const
  indep := iIndepFun.of_subsingleton
  map_eq _ := by simp [mvn_zero]

/-- A fixed ancestral allele, `ε = 1`, with `F = diag(2, 3)`: the frequencies stay `1`. -/
example : IsNeutralDrift (Measure.dirac ()) (fun _ : Unit => (1 : ℝ))
    (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ) (fun _ _ => toLp 2 fun _ => 1) where
  posDef := PosDef.diagonal fun i => by fin_cases i <;> norm_num
  mem_Icc _ := by norm_num
  measurable _ := measurable_const
  indep := iIndepFun.of_subsingleton
  map_eq _ := by simp [mvn_zero]

/-- One locus with `ε = 1/3` and `F = diag(2, 3)`, realized by the identity map on the drift
law itself. -/
example : IsNeutralDrift
    (multivariateGaussian (toLp 2 fun _ => 1 / 3)
      ((1 / 3 * (1 - 1 / 3) : ℝ) • (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ)))
    (fun _ : Unit => (1 / 3 : ℝ)) (diagonal ![2, 3]) (fun _ => id) where
  posDef := PosDef.diagonal fun i => by fin_cases i <;> norm_num
  mem_Icc _ := by norm_num
  measurable _ := measurable_id
  indep := iIndepFun.of_subsingleton
  map_eq _ := Measure.map_id

/-- Not a model: `F = 0` is positive semidefinite but not positive definite. -/
example : ¬ IsNeutralDrift (Measure.dirac ()) (fun _ : Unit => (1 / 3 : ℝ))
    (0 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ _ => toLp 2 fun _ => 1 / 3) := fun h => by
  have := h.posDef.diag_pos (i := 0)
  simp at this

/-- Not a model: the ancestral frequency `2` exceeds `1`. -/
example : ¬ IsNeutralDrift (Measure.dirac ()) (fun _ : Unit => (2 : ℝ))
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ _ => toLp 2 fun _ => 2) := fun h => by
  have := (h.mem_Icc ()).2
  norm_num at this

/-- Not a model: the ancestral frequency `-1` is negative. -/
example : ¬ IsNeutralDrift (Measure.dirac ()) (fun _ : Unit => (-1 : ℝ))
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ _ => toLp 2 fun _ => -1) := fun h => by
  have := (h.mem_Icc ()).1
  norm_num at this

/-- Two coin coordinates of which only the first is observable. -/
def Coarse : Type := Bool × Bool

instance : MeasurableSpace Coarse := MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) ⊤

instance : DecidableEq Coarse := inferInstanceAs (DecidableEq (Bool × Bool))

/-- The outcome `(true, true)`, at which the first coordinate is `true`. -/
def pt : Coarse := (true, true)

/-- A frequency vector equal to `0` except at the unobservable outcome `(false, true)`. -/
noncomputable def hidden (ω : Bool × Bool) : EuclideanSpace ℝ (Fin 1) :=
  if ω = (false, true) then toLp 2 ![1] else 0

/-- Not a model: the frequency vector `hidden` is not measurable. -/
example : ¬ IsNeutralDrift (Measure.dirac pt) (fun _ : Unit => (0 : ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (hidden : Coarse → EuclideanSpace ℝ (Fin 1))) :=
    fun h => by
  have hm := h.measurable () (measurableSet_singleton (toLp 2 ![1]))
  obtain ⟨s, -, hs⟩ := MeasurableSpace.measurableSet_comap.1 hm
  have h1 : false ∈ s := by
    have h := Set.ext_iff.1 hs (false, true)
    change false ∈ s ↔ hidden (false, true) = toLp 2 ![1] at h
    exact h.2 (by simp [hidden])
  have h2 : false ∉ s := by
    have h := Set.ext_iff.1 hs (false, false)
    change false ∈ s ↔ hidden (false, false) = toLp 2 ![1] at h
    intro hf
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (h.1 hf)
    simp [hidden] at h0
  exact h2 h1

/-- Not a model: two loci carrying the same nondegenerate frequency vector are dependent. -/
example : ¬ IsNeutralDrift
    (multivariateGaussian (toLp 2 fun _ => 1 / 3)
      ((1 / 3 * (1 - 1 / 3) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    (fun _ : Fin 2 => (1 / 3 : ℝ)) 1 (fun _ => id) := fun h => by
  have hS : ((1 / 3 * (1 - 1 / 3) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    PosSemidef.one.smul (by norm_num)
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0 := by fun_prop
  have hind := (h.indep.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp hmeas hmeas
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin 1) => x 0) 2
      (multivariateGaussian (toLp 2 fun _ => 1 / 3)
        ((1 / 3 * (1 - 1 / 3) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
    simpa using MemLp.continuousLinearMap_comp
      (IsGaussian.memLp_two_id (μ := multivariateGaussian (toLp 2 fun _ => 1 / 3)
        ((1 / 3 * (1 - 1 / 3) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
  have h0 := hind.covariance_eq_zero hmem hmem
  rw [Function.comp_id, covariance_self hmeas.aemeasurable,
    variance_eval_multivariateGaussian hS] at h0
  norm_num at h0

/-- Not a model: a constant frequency vector does not have the nondegenerate drift law. -/
example : ¬ IsNeutralDrift (Measure.dirac ()) (fun _ : Unit => (1 / 3 : ℝ))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ => toLp 2 fun _ => 1 / 3) := fun h => by
  have hS : ((1 / 3 * (1 - 1 / 3) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    PosSemidef.one.smul (by norm_num)
  have hv := variance_eval_multivariateGaussian (μ := toLp 2 fun _ : Fin 1 => (1 / 3 : ℝ)) hS 0
  rw [← h.map_eq (), map_dirac_const, variance_dirac] at hv
  norm_num at hv

/-! ### Centering and standardization -/

/-- For three populations the centering matrix has `2/3` at `(i, i)` and `-1/3` elsewhere. -/
example : centering 2 0 0 = 2 / 3 ∧ centering 2 0 1 = -1 / 3 ∧ centering 2 0 2 = -1 / 3 ∧
    centering 2 1 0 = -1 / 3 ∧ centering 2 1 1 = 2 / 3 ∧ centering 2 1 2 = -1 / 3 := by
  simp [centering]
  norm_num

/-- Centering `(1, 4, 10)` subtracts its mean `5` from the second entry. -/
example : (centering 2 *ᵥ ![1, 4, 10]) 1 = -1 := by
  simp [centering, mulVec, dotProduct, Fin.sum_univ_succ]
  norm_num

/-- The centered drift matrix of a non-symmetric `3 × 3` matrix. -/
example : centeredDrift (!![1, 2, 0; 0, 3, 1; 4, 0, 5] : Matrix (Fin 3) (Fin 3) ℝ) =
    !![1 / 9, 10 / 9; -11 / 9, 16 / 9] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centeredDrift, centering, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- With `C = [[2, 0], [1, 3]]` and `V_A = 8`, the vector `(6, 5)` standardizes to
`(3/4, 1/6)`. -/
example : standardize !![2, 0; 1, 3] 8 (toLp 2 ![6, 5]) = toLp 2 ![3 / 4, 1 / 6] := by
  have hinv : (!![2, 0; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 2, 0; -1 / 6, 1 / 3] :=
    inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply])
  have hsq : √(2 * 8 : ℝ) = 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  ext i
  fin_cases i <;> simp [standardize, hinv, hsq] <;> norm_num

/-! ### The main theorems on a two-locus product model -/

private lemma hF : (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
  PosDef.diagonal fun i => by fin_cases i <;> norm_num

private lemma hε : ∀ ℓ, (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ ∈ Set.Icc (0 : ℝ) 1 := by
  intro ℓ
  fin_cases ℓ <;> norm_num

/-- The two-locus product model: `Ẑ ~ MVN(6 · 1, 32 · diag(2, 3))`. -/
example : (Measure.pi fun ℓ : Fin 2 => multivariateGaussian
      (toLp 2 fun _ => (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)
      (((![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ * (1 - (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)) •
        (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun ω => geneticValue ![3, 5] fun ℓ => ω ℓ) =
    multivariateGaussian (toLp 2 fun _ => 6) ((32 : ℝ) • diagonal ![2, 3]) := by
  rw [(isNeutralDrift_pi hF hε).map_geneticValue]
  norm_num [ancestralMean, additiveVariance, Fin.sum_univ_two]

/-- In that model every estimated genetic value has mean `6`, the first has variance `64`, and
the two are uncorrelated. -/
example :
    let P := Measure.pi fun ℓ : Fin 2 => multivariateGaussian
      (toLp 2 fun _ => (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)
      (((![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ * (1 - (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)) •
        (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ))
    let Z := fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) => geneticValue ![3, 5] fun ℓ => ω ℓ
    (∫ ω, Z ω 1 ∂P) = 6 ∧ cov[fun ω => Z ω 0, fun ω => Z ω 0; P] = 64 ∧
      cov[fun ω => Z ω 0, fun ω => Z ω 1; P] = 0 := by
  intro P Z
  have h := isNeutralDrift_pi hF hε
  refine ⟨?_, ?_, ?_⟩
  · rw [h.integral_geneticValue]
    norm_num [ancestralMean, Fin.sum_univ_two]
  · rw [h.covariance_geneticValue]
    norm_num [additiveVariance, Fin.sum_univ_two]
  · rw [h.covariance_geneticValue]
    simp

/-- In that model the centered genetic value has law `MVN(0, 40)`, since `T F Tᵀ = 5/4`. -/
example : (Measure.pi fun ℓ : Fin 2 => multivariateGaussian
      (toLp 2 fun _ => (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)
      (((![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ * (1 - (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)) •
        (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun ω => toEuclideanLin (centering 1) (geneticValue ![3, 5] fun ℓ => ω ℓ)) =
    multivariateGaussian 0 !![40] := by
  rw [(isNeutralDrift_pi hF hε).map_centering]
  congr 1
  ext i j
  fin_cases i
  fin_cases j
  simp [centeredDrift, centering, Matrix.mul_apply, Fin.sum_univ_two, additiveVariance]
  norm_num

/-- The centered drift matrix of `diag(2, 3)` is positive definite. -/
example : (centeredDrift (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  posDef_centeredDrift hF

/-- The centered drift matrix of `diag(2, 3)` is `5/4`, with the Cholesky factor `√5 / 2`. -/
example : ∃ C : Matrix (Fin 1) (Fin 1) ℝ, C.IsLowerTriangular ∧ (∀ i, 0 < C i i) ∧
    C * Cᵀ = centeredDrift (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ) ∧ C 0 0 = √5 / 2 := by
  obtain ⟨C, hC, hpos, hCC⟩ := exists_cholesky_centeredDrift (n := 1) hF
  refine ⟨C, hC, hpos, hCC, ?_⟩
  have hT : centeredDrift (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ) = !![5 / 4] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [centeredDrift, centering, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hsq : C 0 0 ^ 2 = 5 / 4 := by
    have h := congrFun (congrFun hCC 0) 0
    rw [hT] at h
    simpa [Matrix.mul_apply, sq] using h
  rw [← Real.sqrt_sq (hpos 0).le, hsq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- In that model, every matrix `C` with `C Cᵀ = T F Tᵀ`, such as the Cholesky factor of the
centered drift matrix, standardizes the centered genetic values to `MVN(0, I)`. -/
example (C : Matrix (Fin 1) (Fin 1) ℝ)
    (hC : C * Cᵀ = centeredDrift (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ)) :
    (Measure.pi fun ℓ : Fin 2 => multivariateGaussian
      (toLp 2 fun _ => (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)
      (((![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ * (1 - (![1 / 3, 2 / 5] : Fin 2 → ℝ) ℓ)) •
        (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun ω => standardize C (additiveVariance ![3, 5] ![1 / 3, 2 / 5])
        (toEuclideanLin (centering 1) (geneticValue ![3, 5] fun ℓ => ω ℓ))) =
      multivariateGaussian 0 1 :=
  (isNeutralDrift_pi hF hε).map_standardize (by norm_num [additiveVariance, Fin.sum_univ_two]) hC

end DomainsTest.Biology.PopulationGenetics.GeneticValueDrift
