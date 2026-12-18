/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SpikeTriggeredAverageNotParallel
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for the necessity of elliptical symmetry for the spike-triggered average

Non-vacuity of `exists_spikeTriggeredAverage_not_parallel` and of its generalization
`exists_spikeTriggeredAverage_not_parallel_of_integrable`: their hypotheses hold for laws that are
not elliptically symmetric. The law `nu` on `ℝ²` has atoms of mass
`2/5` at `±(1, 0)` and of mass `1/10` at `±(0, 1)`. It is centered, has finite second moments (it
has finite support) and the covariance `diag(4/5, 1/5)`, which is positive definite. It is not
elliptically symmetric: if `nu` were the image under an invertible matrix `A` of a spherically
symmetric law `ρ`, the atom of mass `2/5` of `ρ` at `y = A⁻¹ (1, 0)` would have, for each of
the three orthogonal matrices `1`, `-1` and the quarter turn `J`, the atom `O y` of the same mass
(`ρ` is invariant under `O`), and `y`, `-y`, `J y` are three distinct points for `y ≠ 0`, so that
`ρ` would have mass at least `6/5 > 1`.

The theorem then gives a filter and a nonlinearity for which the population spike-triggered
average is not a multiple of `Σ k`.

The law `mu` on `ℝ²` has an atom of mass `1/2` at `(1, 0)` and atoms of mass `1/4` at `(1, 1)`
and `(1, -1)`. Its mean is `(1, 0) ≠ 0`, so it is not centered, and its second-moment matrix
`∫ x xᵀ dmu = diag(1, 1/2)` is positive definite. It has an atom of mass above `1/3` at a
nonzero point, which no elliptically symmetric law on `ℝ²` has (the argument for `nu` above, as
`not_isElliptical_of_atom`). The general theorem applies to `mu`, which the version with the
source's standing assumptions cannot reach.

Sources: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1.
-/

namespace DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageNotParallel

open MeasureTheory Matrix
open WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted
open scoped ENNReal

private lemma measurable_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable fun x : Fin 2 → ℝ => M *ᵥ x :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- Four atoms at `±e₀` (mass `2/5` each) and `±e₁` (mass `1/10` each). -/
private noncomputable def nu : Measure (Fin 2 → ℝ) :=
  (10 : ℝ≥0∞)⁻¹ • ((4 : ℝ≥0∞) • Measure.dirac ![1, 0] + (4 : ℝ≥0∞) • Measure.dirac ![-1, 0] +
    Measure.dirac ![0, 1] + Measure.dirac ![0, -1])

private lemma integrable_nu (f : (Fin 2 → ℝ) → ℝ) : Integrable f nu := by
  have h : ∀ a : Fin 2 → ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (eNorm_lt_top)
  simp only [nu]
  rw [integrable_smul_measure (by norm_num) (by norm_num)]
  have h4 : ∀ a : Fin 2 → ℝ, Integrable f ((4 : ℝ≥0∞) • Measure.dirac a) := fun a =>
    (h a).smul_measure (by norm_num)
  exact (((h4 _).add_measure (h4 _)).add_measure (h _)).add_measure (h _)

private lemma integral_nu (f : (Fin 2 → ℝ) → ℝ) :
    ∫ x, f x ∂nu = (4 * f ![1, 0] + 4 * f ![-1, 0] + f ![0, 1] + f ![0, -1]) / 10 := by
  have h : ∀ a : Fin 2 → ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (eNorm_lt_top)
  have h4 : ∀ a : Fin 2 → ℝ, Integrable f ((4 : ℝ≥0∞) • Measure.dirac a) := fun a =>
    (h a).smul_measure (by norm_num)
  have i2 := (h4 ![1, 0]).add_measure (h4 ![-1, 0])
  have i3 := i2.add_measure (h ![0, 1])
  simp only [nu]
  rw [integral_smul_measure, integral_add_measure i3 (h _), integral_add_measure i2 (h _),
    integral_add_measure (h4 _) (h4 _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp
  ring

private instance : IsProbabilityMeasure nu := ⟨by
  simp only [nu, smul_apply, add_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  have : (4 + 4 + 1 + 1 : ℝ≥0∞) = 10 := by norm_num
  rw [this]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma covMatrix_nu : covMatrix nu = diagonal ![4 / 5, 1 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covMatrix, integral_nu] <;> norm_num

private lemma nu_atom : nu {![1, 0]} = 10⁻¹ * 4 := by
  simp [nu, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    funext_iff, Fin.forall_fin_two]
  norm_num

/-- A probability law on `ℝ²` with an atom of mass above `1/3` at a nonzero point is not
elliptically symmetric. -/
private lemma not_isElliptical_of_atom {ν : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure ν]
    {p : Fin 2 → ℝ} (hp : p ≠ 0) (hm : 1 < 3 * ν {p}) : ¬ IsElliptical ν := by
  rintro ⟨A, hA, ρ, hρ, hν⟩
  have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hAinv : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  set y : Fin 2 → ℝ := A⁻¹ *ᵥ p with hy
  have hAy : A *ᵥ y = p := by rw [hy, mulVec_mulVec, hAinv, one_mulVec]
  have hy0 : y ≠ 0 := fun h => by
    rw [h, mulVec_zero] at hAy
    exact hp hAy.symm
  have hρy : ρ {y} = ν {p} := by
    have : ν {p} = ρ {y} := by
      rw [hν, Measure.map_apply (measurable_mulVec A) (measurableSet_singleton _)]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        rw [hy, ← hx, mulVec_mulVec, hinv, one_mulVec]
      · intro hx
        rw [hx, hAy]
    exact this.symm
  have hinvρ : ∀ O : Matrix (Fin 2) (Fin 2) ℝ, O ∈ orthogonalGroup (Fin 2) ℝ →
      ρ {O *ᵥ y} = ν {p} := by
    intro O hO
    have hO' : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hO
    have hOu : IsUnit O.det := isUnit_det_of_right_inverse hO'
    have hOinj : Function.Injective fun x : Fin 2 → ℝ => O *ᵥ x :=
      mulVec_injective_iff_isUnit.2 (isUnit_iff_isUnit_det _ |>.2 hOu)
    have h1 : (ρ.map fun x => O *ᵥ x) {O *ᵥ y} = ρ {y} := by
      rw [Measure.map_apply (measurable_mulVec O) (measurableSet_singleton _)]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact hOinj.eq_iff
    rw [← hρy, ← h1, hρ O hO]
  have hρuniv : ρ Set.univ = 1 := by
    have h := congrArg (fun m : Measure (Fin 2 → ℝ) => m Set.univ) hν
    simp only [measure_univ] at h
    rw [Measure.map_apply (measurable_mulVec A) MeasurableSet.univ] at h
    simpa using h.symm
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0] with hJ
  have hJo : J ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hno : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp
  have h1 := hinvρ 1 (one_mem _)
  have h2 := hinvρ (-1) hno
  have h3 := hinvρ J hJo
  have hJy : J *ᵥ y = ![-y 1, y 0] := by
    ext i
    fin_cases i <;> simp [hJ, mulVec, dotProduct, Fin.sum_univ_two]
  rw [one_mulVec] at h1
  rw [neg_mulVec, one_mulVec] at h2
  rw [hJy] at h3
  have hy0' : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (by ext i; fin_cases i <;> simp [h.1, h.2])
  have d1 : y ≠ -y := fun h => by
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rcases hy0' with h' | h'
    · apply h'; linarith
    · apply h'; linarith
  have d2 : y ≠ ![-y 1, y 0] := fun h => by
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rcases hy0' with h' | h'
    · apply h'; linarith
    · apply h'; linarith
  have d3 : -y ≠ ![-y 1, y 0] := fun h => by
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
    rcases hy0' with h' | h'
    · apply h'; linarith
    · apply h'; linarith
  have hsum : ρ ({y} ∪ {-y} ∪ {![-y 1, y 0]}) = ν {p} + ν {p} + ν {p} := by
    rw [measure_union _ (measurableSet_singleton _), measure_union _ (measurableSet_singleton _),
      h1, h2, h3]
    · rw [Set.disjoint_singleton]; exact d1
    · rw [Set.disjoint_union_left, Set.disjoint_singleton, Set.disjoint_singleton]
      exact ⟨d2, d3⟩
  have hle : ρ ({y} ∪ {-y} ∪ {![-y 1, y 0]}) ≤ 1 := hρuniv ▸ measure_mono (Set.subset_univ _)
  rw [hsum] at hle
  have h3 : ν {p} + ν {p} + ν {p} = 3 * ν {p} := by ring
  rw [h3] at hle
  exact absurd hle (not_le.2 hm)

private lemma not_isElliptical_nu : ¬ IsElliptical nu := by
  refine not_isElliptical_of_atom (p := ![1, 0]) ?_ ?_
  · simp [funext_iff, Fin.forall_fin_two]
  · rw [nu_atom, show (3 : ℝ≥0∞) * (10⁻¹ * 4) = 12 / 10 by rw [ENNReal.div_eq_inv_mul]; ring,
      ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
    norm_num

/-- Atoms at `(1, 0)` (mass `1/2`) and at `(1, 1)` and `(1, -1)` (mass `1/4` each). -/
private noncomputable def mu : Measure (Fin 2 → ℝ) :=
  (4 : ℝ≥0∞)⁻¹ • ((2 : ℝ≥0∞) • Measure.dirac ![1, 0] + Measure.dirac ![1, 1] +
    Measure.dirac ![1, -1])

private lemma integrable_mu (f : (Fin 2 → ℝ) → ℝ) : Integrable f mu := by
  have h : ∀ a : Fin 2 → ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (eNorm_lt_top)
  simp only [mu]
  rw [integrable_smul_measure (by norm_num) (by norm_num)]
  have h2 : Integrable f ((2 : ℝ≥0∞) • Measure.dirac ![1, 0]) := (h _).smul_measure (by norm_num)
  exact (h2.add_measure (h _)).add_measure (h _)

private lemma integral_mu (f : (Fin 2 → ℝ) → ℝ) :
    ∫ x, f x ∂mu = (2 * f ![1, 0] + f ![1, 1] + f ![1, -1]) / 4 := by
  have h : ∀ a : Fin 2 → ℝ, Integrable f (Measure.dirac a) := fun a =>
    integrable_dirac (eNorm_lt_top)
  have h2 : Integrable f ((2 : ℝ≥0∞) • Measure.dirac ![1, 0]) := (h _).smul_measure (by norm_num)
  have i2 := h2.add_measure (h ![1, 1])
  simp only [mu]
  rw [integral_smul_measure, integral_add_measure i2 (h _), integral_add_measure h2 (h _),
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp
  ring

private instance : IsProbabilityMeasure mu := ⟨by
  simp only [mu, smul_apply, add_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one]
  have : (2 + 1 + 1 : ℝ≥0∞) = 4 := by norm_num
  rw [this]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The law `mu` has the nonzero mean `(1, 0)`. -/
private lemma mean_mu_ne_zero : ∫ x, x 0 ∂mu ≠ 0 := by
  rw [integral_mu]
  norm_num

private lemma covMatrix_mu : covMatrix mu = diagonal ![1, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covMatrix, integral_mu] <;> norm_num

private lemma mu_atom : mu {![1, 0]} = 4⁻¹ * 2 := by
  simp [mu, Measure.dirac_apply' _ (measurableSet_singleton _), funext_iff, Fin.forall_fin_two]

private lemma not_isElliptical_mu : ¬ IsElliptical mu := by
  refine not_isElliptical_of_atom (p := ![1, 0]) ?_ ?_
  · simp [funext_iff, Fin.forall_fin_two]
  · rw [mu_atom, show (3 : ℝ≥0∞) * (4⁻¹ * 2) = 6 / 4 by rw [ENNReal.div_eq_inv_mul]; ring,
      ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num)]
    norm_num

/-- The hypotheses of `exists_spikeTriggeredAverage_not_parallel` hold for `nu`, so the theorem
gives a filter and a nonlinearity whose population spike-triggered average is not parallel to
`Σ k`. -/
example : ∃ k : Fin 2 → ℝ, 0 < k ⬝ᵥ covMatrix nu *ᵥ k ∧ ∃ g : ℝ → ℝ, Measurable g ∧
    (∀ s, 0 ≤ g s) ∧ Integrable (fun x => g (k ⬝ᵥ x)) nu ∧
    Integrable (fun x => g (k ⬝ᵥ x) • x) nu ∧ 0 < ∫ x, g (k ⬝ᵥ x) ∂nu ∧
    ∀ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂nu)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂nu ≠ c • (covMatrix nu *ᵥ k) :=
  exists_spikeTriggeredAverage_not_parallel (n := 2) le_rfl nu
    (fun i => ⟨integrable_nu _, by fin_cases i <;> simp [integral_nu]⟩)
    (fun i j => integrable_nu _)
    (by
      rw [covMatrix_nu, posDef_diagonal_iff]
      intro i
      fin_cases i <;> simp)
    not_isElliptical_nu

/-- The general theorem applies to the law `mu`, which has the nonzero mean `(1, 0)`: the version
with the source's standing assumptions needs a centered law, and `mu` is not centered
(`mean_mu_ne_zero`). The nonlinearity takes values in `[0, 1]`. -/
example : ∃ k : Fin 2 → ℝ, 0 < k ⬝ᵥ covMatrix mu *ᵥ k ∧ ∃ g : ℝ → ℝ, Measurable g ∧
    (∀ s, 0 ≤ g s) ∧ (∀ s, g s ≤ 1) ∧ Integrable (fun x => g (k ⬝ᵥ x)) mu ∧
    Integrable (fun x => g (k ⬝ᵥ x) • x) mu ∧ 0 < ∫ x, g (k ⬝ᵥ x) ∂mu ∧
    ∀ c : ℝ, (∫ x, g (k ⬝ᵥ x) ∂mu)⁻¹ • ∫ x, g (k ⬝ᵥ x) • x ∂mu ≠ c • (covMatrix mu *ᵥ k) :=
  exists_spikeTriggeredAverage_not_parallel_of_integrable (n := 2) le_rfl mu
    (fun i => integrable_mu _)
    (by
      rw [covMatrix_mu, posDef_diagonal_iff]
      intro i
      fin_cases i <;> simp)
    not_isElliptical_mu

end DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageNotParallel
