/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SparseOptimalInstruments
import Mathlib.Tactic.FinCases

/-!
# Tests for sparse models for optimal instruments

* Non-vacuity: an observation with no structural error follows the IV model.
* Use: the IV estimator of one observation with unit instrument and regressor is its response.
* Use: when the regressors are an integrable function of the instruments, the optimal instrument
  is that function and the first-stage error vanishes almost surely.
* Non-vacuity: the zero array is approximately sparse with sparsity `0`, and the constant regressor
  `1` is approximately sparse with sparsity `1`, the coefficient `1` of the constant technical
  instrument `1` approximating its optimal instrument without error.
* Non-vacuity of Condition RE: the single constant technical instrument satisfies it with `s n = 1`.
* Non-vacuity of Condition SE for a bounded sparsity: the single constant technical instrument
  satisfies it with `s n = 1`, since for `C < 1` no unit vector has at most `C` nonzero
  coordinates.
-/

@[expose] public section

open MeasureTheory Filter Topology Matrix Finset MathlibExt.Probability.Statistics.HighDimensional

namespace DomainsTest.Economics.SparseOptimalInstruments

open Domains.Economics.SparseOptimalInstruments

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]

/-- Non-vacuity: an observation whose response is exactly `d ⬝ᵥ α₀` follows the IV model. -/
example (μ : Measure Ω) {x : Ω → X} (hx : Measurable x) {k : ℕ} (d : Ω → Fin k → ℝ)
    (α₀ : Fin k → ℝ) : IsIVModel μ x d (fun ω => d ω ⬝ᵥ α₀) α₀ where
  measurable_instrument := hx
  integrable_error := by simp
  condExp_error := by
    simp only [sub_self]
    rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero]

/-- Use: for one observation with instrument `A(x) = 1` and regressor `1`, the IV estimator is
the response. -/
example (y : ℝ) :
    ivEstimator (fun _ : Unit => fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => ()) (fun _ _ => 1)
      (fun _ => y) = fun _ => y := by
  have h : vecMulVec (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [vecMulVec]
  funext l
  fin_cases l
  simp [ivEstimator, h]

/-- Use: when the regressors are an integrable function `g(x)` of the instruments, the optimal
instrument is `g(x)` and the first-stage error vanishes almost everywhere. -/
example (μ : Measure Ω) [IsFiniteMeasure μ] {x : Ω → X} (hx : Measurable x) {k : ℕ}
    {g : X → Fin k → ℝ} (hg : Measurable g) (hint : ∀ l, Integrable (fun ω => g (x ω) l) μ) :
    optimalInstrument μ x (g ∘ x) = g ∘ x ∧ firstStageError μ x (g ∘ x) = 0 := by
  have hD : optimalInstrument μ x (g ∘ x) = g ∘ x := by
    funext ω l
    have hm : (MeasurableSpace.comap x inferInstance) ≤ mΩ := hx.comap_le
    have hsm : StronglyMeasurable[MeasurableSpace.comap x inferInstance] (fun ω => g (x ω) l) :=
      ((measurable_pi_apply l).comp hg).stronglyMeasurable.comp_measurable
        (comap_measurable x)
    exact congrFun (condExp_of_stronglyMeasurable hm hsm (hint l)) ω
  refine ⟨hD, ?_⟩
  funext ω
  simp [firstStageError, hD]

/-- Non-vacuity: the zero array, with zero coefficients and sparsity `0`, satisfies
Condition AS for every array of instruments and technical instruments. -/
example (μ : Measure Ω) (x : (n : ℕ) → Fin n → Ω → X) {k : ℕ} {p : ℕ → ℕ}
    (f : (n : ℕ) → X → Fin (p n) → ℝ) :
    IsApproximatelySparse μ x (fun _ _ _ _ => (0 : ℝ)) (k := k) f (fun _ => 0)
      (fun _ _ _ => 0) where
  hammingNorm_le n l := by
    show hammingNorm (0 : Fin (p n) → ℝ) ≤ 0
    simp
  isLittleO := by simp
  exists_bound := by
    refine ⟨fun _ _ => 0, fun n ω l => ?_, fun ε _ => ⟨0, Eventually.of_forall fun n => ?_⟩⟩
    · have h0 : ∀ i, optimalInstrument μ (x n i) (fun _ _ => (0 : ℝ)) ω l = 0 := by
        intro i
        simp only [optimalInstrument]
        rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero]
        rfl
      simp [h0]
    · simp

/-- Non-vacuity of Condition AS with sparsity `1`: when every regressor is the constant `1` and
the single technical instrument is the constant `1`, the coefficient `1` approximates the optimal
instrument without error, for every finite measure and every array of measurable instruments. -/
example (μ : Measure Ω) [IsFiniteMeasure μ] (x : (n : ℕ) → Fin n → Ω → X)
    (hx : ∀ n i, Measurable (x n i)) :
    IsApproximatelySparse μ x (fun _ _ _ _ => (1 : ℝ)) (k := 1) (p := fun _ => 1)
      (fun _ _ _ => 1) (fun _ => 1) (fun _ _ _ => 1) where
  hammingNorm_le n l := by
    show hammingNorm (fun _ : Fin 1 => (1 : ℝ)) ≤ 1
    exact hammingNorm_le_card_fintype.trans (by simp)
  isLittleO := by
    have h := (Asymptotics.isLittleO_one_left_iff ℝ (f := fun n : ℕ => (n : ℝ)) (l := atTop)).2
      (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h
  exists_bound := by
    refine ⟨fun _ _ => 0, fun n ω l => ?_, fun ε _ => ⟨0, Eventually.of_forall fun n => ?_⟩⟩
    · have h1 : ∀ i, optimalInstrument μ (x n i) (fun _ _ => (1 : ℝ)) ω l = 1 := by
        intro i
        simp only [optimalInstrument]
        rw [condExp_const (hx n i).comap_le]
      simp [h1, dotProduct]
    · simp

/-- The restricted eigenvalue of the `1 × 1` identity matrix with `s = 1` is `1`, for every
`C ≥ 0`. -/
private theorem restrictedEigenvalueSq_one {C : ℝ} (hC : 0 ≤ C) :
    restrictedEigenvalueSq 1 C (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  obtain ⟨T, -, δ, hδ, hκ, -⟩ :=
    exists_isMinOn_restrictedEigenvalueSq le_rfl one_pos hC (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rw [hκ]
  have hδ0 : δ 0 ≠ 0 := fun h => hδ.2 (funext fun j => by fin_cases j; exact h)
  have hT : T = {0} := by
    rcases Finset.eq_empty_or_nonempty T with hTe | ⟨j, hj⟩
    · exfalso
      have h := hδ.1
      simp only [MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue.cone, hTe,
        Set.mem_ofPred_eq, compl_empty, sum_empty, mul_zero, univ_unique, Fin.default_eq_zero,
        sum_singleton] at h
      exact hδ0 (abs_nonpos_iff.1 h)
    · ext i
      fin_cases i
      fin_cases j
      simpa using hj
  subst hT
  simp only [one_mulVec, dotProduct, univ_unique, Fin.default_eq_zero, sum_singleton, sq_abs,
    Nat.cast_one, one_mul]
  field_simp

/-- Non-vacuity of Condition RE: the single constant technical instrument `f(x) = 1` satisfies it
with `s n = 1`, for every measure and every array of instruments. -/
example (μ : Measure Ω) (x : (n : ℕ) → Fin n → Ω → X) :
    RestrictedEigenvalueCondition μ x (p := fun _ => 1) (fun _ _ _ => (1 : ℝ)) (fun _ => 1) := by
  intro C hC
  refine ⟨1 / 2, by norm_num, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  symm
  have hG : empiricalGram (fun _ : Fin n => fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    ext i j
    fin_cases i
    fin_cases j
    simp [empiricalGram, vecMulVec, hn']
  refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := μ))
  dsimp only [Set.mem_ofPred_eq] at hω
  rw [hG, restrictedEigenvalueSq_one hC.le] at hω
  norm_num at hω

/-- The sparse eigenvalues of the `1 × 1` identity matrix at `m ≥ 1` are `1`. -/
private theorem sparseEigenvalue_one {m : ℕ} (hm : 1 ≤ m) :
    sparseEigenvalueMin m (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      sparseEigenvalueMax m (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  obtain ⟨δ₁, h₁, δ₂, h₂, -, -, hmin, hmax⟩ :=
    exists_isMinOn_sparseEigenvalueMin_isMaxOn_sparseEigenvalueMax hm one_pos
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have key : ∀ δ ∈ sparseUnitSphere 1 m, δ ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ δ = 1 := by
    intro δ hδ
    rw [one_mulVec, dotProduct, ← hδ.2]
    exact sum_congr rfl fun j _ => (sq (δ j)).symm
  exact ⟨hmin.trans (key δ₁ h₁), hmax.trans (key δ₂ h₂)⟩

/-- Non-vacuity of Condition SE for a bounded sparsity: the single constant technical instrument
`f(x) = 1` satisfies it with `s n = 1`, for every measure and every array of instruments. -/
example (μ : Measure Ω) (x : (n : ℕ) → Fin n → Ω → X) :
    SparseEigenvalueCondition μ x (p := fun _ => 1) (fun _ _ _ => (1 : ℝ)) (fun _ => 1) := by
  intro C hC
  refine ⟨1 / 2, 2, by norm_num, by norm_num, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  symm
  have hG : empiricalGram (fun _ : Fin n => fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
    ext i j
    fin_cases i
    fin_cases j
    simp [empiricalGram, vecMulVec, hn']
  refine measure_mono_null (fun ω hω => ?_) (measure_empty (μ := μ))
  dsimp only [Set.mem_ofPred_eq] at hω
  obtain ⟨⟨δ, hδ, hδ1⟩, hfail⟩ := hω
  have hm : 1 ≤ ⌊C * ((1 : ℕ) : ℝ)⌋₊ := by
    by_contra h0
    have h0 : ⌊C * ((1 : ℕ) : ℝ)⌋₊ = 0 := by omega
    rw [h0, nonpos_iff_eq_zero, hammingNorm_eq_zero] at hδ
    subst hδ
    simp at hδ1
  obtain ⟨h1, h2⟩ := sparseEigenvalue_one hm
  rw [hG, h1, h2] at hfail
  norm_num at hfail

end DomainsTest.Economics.SparseOptimalInstruments
