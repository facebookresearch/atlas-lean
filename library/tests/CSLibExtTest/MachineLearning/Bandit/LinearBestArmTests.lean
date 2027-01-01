/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.LinearBestArm

/-!
# Best-arm identification in linear bandits: tests

* Gaussian noise of variance `1` is `1`-sub-Gaussian, so the fixed-design bound applies to it.
* Fixed design with the two unit vectors of the plane as arms, `θ = (1, 0)`, equal weights
  `1/2` (so `g = 2 = d`) and `δ = 1/2`: the least-squares estimate ranks the first arm first
  with probability at least `3/4`, with at most `16 log 4 + 2` samples.
* Lower bound with the same arms, `θ = (1, 0)` and `δ = 1/10`: every arm is sampled at least
  `(8/5) log 9` times in expectation.
* Distinct arm vectors are needed: with the arms `e₁, e₂, e₂` of the plane, the method that
  takes no sample and recommends the first arm is correct on every parameter with a unique best
  arm, and the second item of the lower bound fails for it.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.LinearBestArmTests

open MeasureTheory ProbabilityTheory Matrix Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.LinearBestArm
open scoped ENNReal

-- Gaussian noise of variance `1` is `1`-sub-Gaussian.
theorem hasSubgaussianMGF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    HasSubgaussianMGF X 1 P := by
  refine HasSubgaussianMGF.mk (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [← mgf_pos_iff, mgf_gaussianReal hX]
    exact Real.exp_pos _
  · rw [mgf_gaussianReal hX]
    simp

/-- The two unit vectors of the plane. -/
noncomputable def e : Fin 2 → Fin 2 → ℝ := fun b ↦ Pi.single b 1

-- The information matrix of equal weights `1/2` is `1/2` times the identity.
theorem informationMatrix_e : OptimalDesign.informationMatrix e (fun _ ↦ 1 / 2) =
    !![1 / 2, 0; 0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OptimalDesign.informationMatrix, e, vecMulVec, Pi.single_apply]

theorem inv_informationMatrix_e :
    (OptimalDesign.informationMatrix e (fun _ ↦ 1 / 2))⁻¹ = !![2, 0; 0, 2] := by
  rw [informationMatrix_e]
  refine inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

-- Fixed design: the first arm is ranked first with probability at least `3/4`, with at most
-- `16 log 4 + 2` samples.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (η : Fin 2 → ℕ → Ω → ℝ)
    (hind : iIndepFun (fun p : Fin 2 × ℕ ↦ η p.1 p.2) P)
    (hlaw : ∀ a i, HasLaw (η a i) (gaussianReal 0 1) P) :
    3 / 4 ≤ P.real {ω | ∀ a ≠ 0,
      e a ⬝ᵥ ((∑ b, (⌈16 * Real.log 4 * (1 / 2 : ℝ)⌉₊ : ℝ) • vecMulVec (e b) (e b))⁻¹ *ᵥ
        ∑ b, ∑ i ∈ Finset.range ⌈16 * Real.log 4 * (1 / 2 : ℝ)⌉₊,
          (e b ⬝ᵥ ![1, 0] + η b i ω) • e b) <
      e 0 ⬝ᵥ ((∑ b, (⌈16 * Real.log 4 * (1 / 2 : ℝ)⌉₊ : ℝ) • vecMulVec (e b) (e b))⁻¹ *ᵥ
        ∑ b, ∑ i ∈ Finset.range ⌈16 * Real.log 4 * (1 / 2 : ℝ)⌉₊,
          (e b ⬝ᵥ ![1, 0] + η b i ω) • e b)} ∧
    ((∑ _b : Fin 2, ⌈16 * Real.log 4 * (1 / 2 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 16 * Real.log 4 + 2 := by
  have hgap : ∀ a ≠ (0 : Fin 2), (1 : ℝ) ≤ (e 0 - e a) ⬝ᵥ ![1, 0] := by
    intro a ha
    fin_cases a
    · exact absurd rfl ha
    · simp [e, Fin.sum_univ_two, dotProduct]
  have hM : IsUnit (OptimalDesign.informationMatrix e (fun _ ↦ 1 / 2)) := by
    rw [informationMatrix_e, isUnit_iff_isUnit_det]
    norm_num [det_fin_two]
  have hg : ∀ a, OptimalDesign.sensitivity e (fun _ ↦ 1 / 2) a ≤ 2 := by
    intro a
    rw [OptimalDesign.sensitivity, inv_informationMatrix_e]
    fin_cases a <;> simp [e, mulVec, dotProduct, Fin.sum_univ_two]
  have := hind.isProbabilityMeasure
  have h := one_sub_le_measureReal_of_design (x := e) (θ := ![1, 0]) (a₀ := 0) one_pos hgap
    (fun _ ↦ by norm_num) hM hg (δ := 1 / 2) (by norm_num) (by norm_num) η hind
    (fun a i ↦ hasSubgaussianMGF_of_hasLaw (hlaw a i))
  have hN : 8 * 2 * Real.log ((2 : ℕ) / (1 / 2)) / 1 ^ 2 = 16 * Real.log 4 := by
    norm_num
  simp only [hN] at h
  refine ⟨by convert h.1 using 1; norm_num, ?_⟩
  have h2 := h.2
  have hcard : (Finset.univ.filter fun b : Fin 2 ↦ (0 : ℝ) < 1 / 2).card = 2 := by
    simp
  rw [hcard] at h2
  convert h2 using 1
  norm_num

-- Lower bound: with `θ = (1, 0)` and `δ = 1/10`, both arms are sampled at least `(8/5) log 9`
-- times in expectation.
example (ν : (Fin 2 → ℝ) → StochasticBandit 2)
    (hν : ∀ θ b, (ν θ).law b = gaussianReal (e b ⬝ᵥ θ) 1) (π : Policy 2)
    {τ : Trajectory 2 → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration 2) τ)
    {rec : Trajectory 2 → Fin 2} (hrec : Measurable[hτ.measurableSpace] rec)
    (hcorrect : ∀ θ a, (∀ b ≠ a, e b ⬝ᵥ θ < e a ⬝ᵥ θ) →
      (∀ᵐ ω ∂trajectoryLaw (ν θ) π, τ ω ≠ ⊤) ∧
        (trajectoryLaw (ν θ) π).real {ω | rec ω ≠ a} ≤ 1 / 10)
    (hfin : ∀ b, ∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν ![1, 0]) π ≠ ∞) (b : Fin 2) :
    8 / 5 * Real.log 9 ≤ (∫⁻ ω, stoppedPullCount τ b ω ∂trajectoryLaw (ν ![1, 0]) π).toReal := by
  have ha₀ : ∀ b ≠ (0 : Fin 2), e b ⬝ᵥ ![1, 0] < e 0 ⬝ᵥ ![1, 0] := by
    intro b hb
    fin_cases b
    · exact absurd rfl hb
    · simp [e, dotProduct, Fin.sum_univ_two]
  have hinj : Function.Injective e := by
    intro a b h
    have := congrFun h a
    fin_cases a <;> fin_cases b <;> simp_all [e]
  have h := (ofReal_le_lintegral_of_correct ν hν π hτ hrec (δ := 1 / 10) (by norm_num)
    (by norm_num) hcorrect ha₀).2.1 hinj hfin 1 (by decide) (e b)
  have hk : (1 - 2 * (1 / 10 : ℝ)) * Real.log ((1 - 1 / 10) / (1 / 10)) = 4 / 5 * Real.log 9 := by
    norm_num
  rw [hk] at h
  have e8 : 2 * (4 / 5 * Real.log 9) = 8 / 5 * Real.log 9 := by ring
  fin_cases b <;> simpa [e, dotProduct, Fin.sum_univ_two, Pi.single_apply, e8] using h

/-- The arms `e₁, e₂, e₂` of the plane. -/
noncomputable def e' : Fin 3 → Fin 2 → ℝ := ![Pi.single 0 1, Pi.single 1 1, Pi.single 1 1]

/-- The bandit whose arm `b` is Gaussian with mean `e' b ⬝ᵥ θ` and variance `1`. -/
noncomputable def ν' (θ : Fin 2 → ℝ) : StochasticBandit 3 :=
  ⟨fun b ↦ gaussianReal (e' b ⬝ᵥ θ) 1, fun _ ↦ inferInstance⟩

/-- The policy that always pulls the first arm. -/
noncomputable def π' : Policy 3 :=
  ⟨fun _ ↦ ProbabilityTheory.Kernel.const _ (Measure.dirac 0), fun _ ↦ inferInstance⟩

-- Distinct arm vectors are needed. With the arms `e₁, e₂, e₂`, the method that takes no sample
-- and recommends the first arm is correct on every parameter with a unique best arm (only the
-- first arm can be the unique best arm), and the second item fails for it at `θ = (1, 0)`, for
-- the second arm and `v = e₁`.
example : (∀ θ a, (∀ b ≠ a, e' b ⬝ᵥ θ < e' a ⬝ᵥ θ) →
      (∀ᵐ ω ∂trajectoryLaw (ν' θ) π', (fun _ ↦ (0 : WithTop ℕ)) ω ≠ ⊤) ∧
        (trajectoryLaw (ν' θ) π').real {ω | (fun _ ↦ (0 : Fin 3)) ω ≠ a} ≤ 1 / 10) ∧
    (∀ b, ∫⁻ ω, stoppedPullCount (fun _ ↦ 0) b ω ∂trajectoryLaw (ν' ![1, 0]) π' ≠ ∞) ∧
    ¬ (2 * ((1 - 2 * (1 / 10 : ℝ)) * Real.log ((1 - 1 / 10) / (1 / 10))) *
        ((e' 0 - e' 1) ⬝ᵥ Pi.single 0 1) ^ 2 ≤ ((e' 0 - e' 1) ⬝ᵥ ![1, 0]) ^ 2 * ∑ b,
          (∫⁻ ω, stoppedPullCount (fun _ ↦ 0) b ω ∂trajectoryLaw (ν' ![1, 0]) π').toReal *
            (e' b ⬝ᵥ Pi.single 0 1) ^ 2) := by
  have hzero : ∀ (b : Fin 3) (ω : Trajectory 3),
      stoppedPullCount (fun _ ↦ (0 : WithTop ℕ)) b ω = 0 := fun b ω ↦ by
    simp [stoppedPullCount]
  refine ⟨fun θ a ha ↦ ⟨Filter.Eventually.of_forall fun _ ↦ by simp, ?_⟩,
    fun b ↦ by simp [hzero], ?_⟩
  · have ha0 : a = 0 := by
      fin_cases a
      · rfl
      · have := ha 2 (by decide)
        simp [e'] at this
      · have := ha 1 (by decide)
        simp [e'] at this
    subst ha0
    simp
  · simp only [hzero, lintegral_zero, ENNReal.toReal_zero, zero_mul, Finset.sum_const_zero,
      mul_zero, not_le]
    have : (0 : ℝ) < Real.log 9 := Real.log_pos (by norm_num)
    norm_num [e', dotProduct, Fin.sum_univ_two]
    positivity

end CSLibExtTest.MachineLearning.Bandit.LinearBestArmTests
