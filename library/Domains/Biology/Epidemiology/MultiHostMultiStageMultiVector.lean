/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Basic reproduction number of the multi-host, multi-stage, multi-vector model

`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.Params` and
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.Params.IsAdmissible` describe
Bichara's limiting model and its biological rate conditions.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.hostPopulation`,
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.vectorPopulation`,
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.stageExit`, and
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.stageWeight` give its limiting
populations, exit rates, and stage residence times.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.Infected` indexes latent hosts,
infectious host stages, and infectious vectors.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.newInfectionMatrix` and
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.transitionMatrix` are the
new-infection and transition Jacobians in the subtraction convention.
`WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.vectorCycleMatrix` describes
transmission from vectors through hosts back to vectors.

## Main results

* `WantedExt.Biology.MultiHostMultiStageMultiVectorWanted.R0_sq_eq_spectralRadius`
  proves that the square of the next-generation basic reproduction number is the
  spectral radius of the vector cycle matrix for admissible parameters, finitely many
  nonempty host and vector species, and at least one infectious host stage.

The proof computes the transition inverse on newly infected compartments, reduces the
next-generation matrix to an off-diagonal host-vector matrix, and uses spectral mapping
and the characteristic polynomials of rectangular matrix products.

## References

Derdei Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*,
arXiv:1807.02918 (2018), Section 1 (model), Section 2, Lemma 2.1,
https://doi.org/10.48550/arXiv.1807.02918; published in Journal of Mathematical Analysis and
Applications 475 (2019), 1532–1553, https://doi.org/10.1016/j.jmaa.2019.03.030.
-/

@[expose] public section

namespace WantedExt.Biology.MultiHostMultiStageMultiVectorWanted

open Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-- Parameters of the host `SEIⁿR` and vector `SI` model; `B l` is host-to-vector
infectiousness at stage `l`, whereas `Bdiamond` is vector-to-host infectiousness. -/
structure Params (H J : Type*) (n : ℕ) where
  Λh : H → ℝ
  μ : H → ℝ
  ν : H → ℝ
  η : Fin n → H → ℝ
  γ : Fin n → H → ℝ
  Λv : J → ℝ
  μv : J → ℝ
  δv : J → ℝ
  A : Matrix H J ℝ
  Bdiamond : Matrix H J ℝ
  B : Fin n → Matrix H J ℝ

/-- Biological rate conditions and positive population denominators. Zero transmission,
incubation, recovery, progression, and control rates are permitted. -/
structure Params.IsAdmissible {H J : Type*} {n : ℕ} (p : Params H J n) : Prop where
  hostRecruitment_pos : ∀ i, 0 < p.Λh i
  hostMortality_pos : ∀ i, 0 < p.μ i
  incubation_nonneg : ∀ i, 0 ≤ p.ν i
  recovery_nonneg : ∀ l i, 0 ≤ p.η l i
  progression_nonneg : ∀ l i, 0 ≤ p.γ l i
  terminalProgression_zero : ∀ l i, l.val + 1 = n → p.γ l i = 0
  vectorRecruitment_pos : ∀ j, 0 < p.Λv j
  vectorMortality_nonneg : ∀ j, 0 ≤ p.μv j
  control_nonneg : ∀ j, 0 ≤ p.δv j
  vectorExit_pos : ∀ j, 0 < p.μv j + p.δv j
  biting_nonneg : ∀ i j, 0 ≤ p.A i j
  vectorToHost_nonneg : ∀ i j, 0 ≤ p.Bdiamond i j
  hostToVector_nonneg : ∀ l i j, 0 ≤ p.B l i j

/-- Limiting host populations `N_h = Λ_h / μ`. -/
noncomputable def hostPopulation {H J : Type*} {n : ℕ} (p : Params H J n) : H → ℝ :=
  fun i => p.Λh i / p.μ i

/-- Limiting vector populations `N_v = Λ_v / (μ_v + δ_v)`. -/
noncomputable def vectorPopulation {H J : Type*} {n : ℕ} (p : Params H J n) : J → ℝ :=
  fun j => p.Λv j / (p.μv j + p.δv j)

/-- Total exit rate `α_l = μ + η_l + γ_l` from an infectious host stage. -/
noncomputable def stageExit {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (i : H) : ℝ :=
  p.μ i + p.η l i + p.γ l i

/-- Probability of reaching stage `l`, multiplied by its mean duration. The product over
earlier stages is empty, and hence equals one, at the first stage. -/
noncomputable def stageWeight {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (i : H) : ℝ :=
  (p.ν i / (p.μ i + p.ν i)) *
    (∏ k ∈ Finset.univ.filter (fun k : Fin n => k < l), p.γ k i / stageExit p k i) /
    stageExit p l i

/-- Infected coordinates `(E, I₁, …, Iₙ, I_v)`. -/
abbrev Infected (H J : Type*) (n : ℕ) := (H ⊕ (Fin n × H)) ⊕ J

/-- New-infection Jacobian at `S = N_h`, `S_v = N_v`: vectors infect latent hosts,
and infectious host stages infect vectors. -/
noncomputable def newInfectionMatrix {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix (Infected H J n) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inr j => (p.A ⊙ p.Bdiamond) i j
    | .inr j, .inl (.inr (l, i)) =>
        vectorPopulation p j * (p.A ⊙ p.B l) i j / hostPopulation p i
    | _, _ => 0

/-- Transition Jacobian in the subtraction convention `F - V`: exits have positive
diagonal entries and progression has negative entries. This is the negative of the
transition matrix displayed in Bichara's proof of Lemma 2.1. -/
noncomputable def transitionMatrix {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : Matrix (Infected H J n) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inl (.inl k) => if i = k then p.μ i + p.ν i else 0
    | .inl (.inr (l, i)), .inl (.inl k) =>
        if l.val = 0 ∧ i = k then -p.ν i else 0
    | .inl (.inr (l, i)), .inl (.inr (s, k)) =>
        if i = k then
          if l = s then stageExit p l i
          else if l.val = s.val + 1 then -p.γ s i else 0
        else 0
    | .inr j, .inr k => if j = k then p.μv j + p.δv j else 0
    | _, _ => 0

/-- The `p × p` vector-to-vector cycle matrix in Lemma 2.1, where `p` is the number
of vector species. Its stage weights combine progression probabilities and stage durations. -/
noncomputable def vectorCycleMatrix {H J : Type*} [Fintype H] [DecidableEq H]
    [Fintype J] [DecidableEq J] {n : ℕ} (p : Params H J n) : Matrix J J ℝ :=
  diagonal (vectorPopulation p) *
    (∑ l : Fin n, (p.A ⊙ p.B l)ᵀ * diagonal (stageWeight p l)) *
    diagonal (fun i => (hostPopulation p i)⁻¹) * (p.A ⊙ p.Bdiamond) *
    diagonal (fun j => (p.μv j + p.δv j)⁻¹)

private theorem radius_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : spectralRadius ℂ (M ^ 2) = (spectralRadius ℂ M) ^ 2 := by
  rw [spectralRadius_eq_of_unital, spectrum.map_pow_of_pos (𝕜 := ℂ) M (by decide),
    iSup_image, spectralRadius_eq_of_unital,
    ENNReal.iSup₂_pow_of_ne_zero _ (by decide)]
  simp only [nnNorm_pow, ENNReal.coe_pow]
private theorem mem_spectrum_mul_swap {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (A * B) ↔ z ∈ spectrum ℂ (B * A) := by
  have h := congrArg (Polynomial.eval z) (Matrix.charpoly_mul_comm' A B)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
  constructor
  · intro ha
    have hb : z ^ Fintype.card ι * Polynomial.eval z (B * A).charpoly = 0 := by
      rw [← h, ha, mul_zero]
    exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hz)
  · intro hb
    have ha : z ^ Fintype.card κ * Polynomial.eval z (A * B).charpoly = 0 := by
      rw [h, hb, mul_zero]
    exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hz)
private theorem radius_mul_swap {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    spectralRadius ℂ (A * B) = spectralRadius ℂ (B * A) := by
  classical
  simp only [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    by_cases h : z = 0
    · subst z; simp
    · exact le_iSup₂_of_le z ((mem_spectrum_mul_swap A B h).mp hz) le_rfl
  · refine iSup₂_le fun z hz => ?_
    by_cases h : z = 0
    · subst z; simp
    · exact le_iSup₂_of_le z ((mem_spectrum_mul_swap A B h).mpr hz) le_rfl
private theorem radius_off_diagonal {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (R : Matrix ι κ ℝ) (L : Matrix κ ι ℝ) :
    (spectralRadius ℂ ((fromBlocks 0 R L 0).map (algebraMap ℝ ℂ))) ^ 2 =
      spectralRadius ℂ ((L * R).map (algebraMap ℝ ℂ)) := by
  classical
  rw [← radius_pow_two]
  have hs : ((fromBlocks 0 R L 0).map (algebraMap ℝ ℂ)) ^ 2 =
      ((fromBlocks (R * L) 0 0 (L * R)).map (algebraMap ℝ ℂ)) := by
    rw [pow_two, ← Matrix.map_mul]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero]
  rw [hs]
  have hr : spectralRadius ℂ ((R * L).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ ((L * R).map (algebraMap ℝ ℂ)) := by
    rw [Matrix.map_mul, Matrix.map_mul, radius_mul_swap]
  calc
    _ = spectralRadius ℂ ((R * L).map (algebraMap ℝ ℂ)) ⊔
        spectralRadius ℂ ((L * R).map (algebraMap ℝ ℂ)) := by
      simp only [spectralRadius_eq_of_unital,
        MathlibExt.Biology.Epidemiology.NextGenerationMatrix.mem_spectrum_fromBlocks_zero₁₂,
        iSup_or, iSup_sup_eq]
    _ = _ := by rw [hr, sup_idem]

private def coordinateStage {H J : Type*} {n : ℕ} : Infected H J n → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (l, _)) => l.val + 1
  | .inr _ => n + 1
private theorem transition_same_stage {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (row col : Infected H J n)
    (hs : coordinateStage row = coordinateStage col) (hne : row ≠ col) :
    transitionMatrix p row col = 0 := by
  rcases row with (i | ⟨l, i⟩) | j <;> rcases col with (k | ⟨s, k⟩) | k
  all_goals simp only [coordinateStage, transitionMatrix] at *
  all_goals split_ifs <;> simp_all [Fin.ext_iff]
private theorem transition_diagonal_pos {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) (row : Infected H J n) :
    0 < transitionMatrix p row row := by
  rcases row with (i | ⟨l, i⟩) | j
  · simpa [transitionMatrix] using
      add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.incubation_nonneg i)
  · simpa [transitionMatrix, stageExit] using
      add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.recovery_nonneg l i))
        (hp.progression_nonneg l i)
  · simpa [transitionMatrix] using hp.vectorExit_pos j
private theorem transition_isUnit {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) : IsUnit (transitionMatrix p) := by
  let b : Infected H J n → OrderDual ℕ := coordinateStage
  have ht : (transitionMatrix p).BlockTriangular b := by
    intro row col h
    change coordinateStage row < coordinateStage col at h
    rcases row with (i | ⟨l, i⟩) | j <;> rcases col with (k | ⟨s, k⟩) | k
    all_goals simp only [coordinateStage, transitionMatrix] at *
    all_goals split_ifs <;> simp_all [Fin.ext_iff]
  have hd (a : OrderDual ℕ) :
      (transitionMatrix p).toSquareBlock b a =
        diagonal (fun i => transitionMatrix p i.val i.val) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.diagonal]
    · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      have hs : coordinateStage i.val = coordinateStage j.val :=
        i.property.trans j.property.symm
      simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, Matrix.diagonal,
        hij, transition_same_stage p _ _ hs hne]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ht.det]
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  rw [hd, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact ne_of_gt (transition_diagonal_pos p hp i.val)
private theorem stageExit_pos {H J : Type*} {n : ℕ} (p : Params H J n)
    (hp : p.IsAdmissible) (l : Fin n) (i : H) : 0 < stageExit p l i :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.recovery_nonneg l i))
    (hp.progression_nonneg l i)
private theorem stageWeight_first {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (hl : l.val = 0) (i : H) :
    stageWeight p l i = (p.ν i / (p.μ i + p.ν i)) / stageExit p l i := by
  simp [stageWeight, Fin.lt_def, hl]
private theorem stageWeight_step {H J : Type*} {n : ℕ} (p : Params H J n)
    (hp : p.IsAdmissible) (l s : Fin n) (hs : l.val = s.val + 1) (i : H) :
    stageExit p l i * stageWeight p l i = p.γ s i * stageWeight p s i := by
  have hset : Finset.univ.filter (fun k : Fin n => k < l) =
      insert s (Finset.univ.filter (fun k : Fin n => k < s)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
    rw [Fin.ext_iff]
    omega
  have hn : s ∉ Finset.univ.filter (fun k : Fin n => k < s) := by simp
  simp only [stageWeight]
  rw [hset, Finset.prod_insert hn]
  have hl' := ne_of_gt (stageExit_pos p hp l i)
  simp only [div_eq_mul_inv]
  calc
    _ = (p.ν i * (p.μ i + p.ν i)⁻¹) *
        (p.γ s i * (stageExit p s i)⁻¹ *
          ∏ k ∈ Finset.univ.filter (fun k : Fin n => k < s),
            p.γ k i * (stageExit p k i)⁻¹) := by
      rw [mul_comm (stageExit p l i), mul_assoc, inv_mul_cancel₀ hl', mul_one]
    _ = _ := by ring
private noncomputable def injection {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} : Matrix (Infected H J n) (H ⊕ J) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inl k => if i = k then 1 else 0
    | .inr j, .inr k => if j = k then 1 else 0
    | _, _ => 0
private noncomputable def residence {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : Matrix (Infected H J n) (H ⊕ J) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inl k => if i = k then (p.μ i + p.ν i)⁻¹ else 0
    | .inl (.inr (l, i)), .inl k => if i = k then stageWeight p l i else 0
    | .inr j, .inr k => if j = k then (p.μv j + p.δv j)⁻¹ else 0
    | _, _ => 0
private theorem stage_balance {H J : Type*} {n : ℕ} (p : Params H J n)
    (hp : p.IsAdmissible) (l : Fin n) (i : H) :
    (if l.val = 0 then -(p.ν i * (p.μ i + p.ν i)⁻¹) else 0) +
      (∑ x : Fin n, if l = x then stageExit p l i * stageWeight p x i
        else if l.val = x.val + 1 then -(p.γ x i * stageWeight p x i) else 0) = 0 := by
  by_cases hl : l.val = 0
  · have he : stageExit p l i * stageWeight p l i = p.ν i * (p.μ i + p.ν i)⁻¹ := by
      rw [stageWeight_first p l hl]
      simp only [div_eq_mul_inv]
      rw [mul_comm (stageExit p l i), mul_assoc,
        inv_mul_cancel₀ (ne_of_gt (stageExit_pos p hp l i)), mul_one]
    simp [hl, he]
  · let s : Fin n := ⟨l.val - 1, by omega⟩
    have hs : l.val = s.val + 1 := by dsimp [s]; omega
    have hls : l ≠ s := by intro h; have := congrArg Fin.val h; omega
    have hx (x : Fin n) : l.val = x.val + 1 ↔ x = s := by
      rw [Fin.ext_iff]; omega
    have heq (x : Fin n) :
        (if l = x then stageExit p l i * stageWeight p x i
          else if l.val = x.val + 1 then -(p.γ x i * stageWeight p x i) else 0) =
        (if x = l then stageExit p l i * stageWeight p l i else 0) +
          (if x = s then -(p.γ s i * stageWeight p s i) else 0) := by
      by_cases hxl : x = l
      · subst x; simp [hls]
      · simp [hxl, Ne.symm hxl, hx]
        split_ifs with hxs
        · subst x; rfl
        · rfl
    simp_rw [heq]
    simp [hl, Finset.sum_add_distrib, stageWeight_step p hp l s hs i]
private theorem transition_mul_residence {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) :
    transitionMatrix p * residence p = injection := by
  ext row col
  rcases row with (i | ⟨l, i⟩) | j <;> rcases col with k | k
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    transitionMatrix, residence, injection, ite_mul, mul_ite]
  · by_cases hik : i = k
    · subst k
      simp [mul_inv_cancel₀ (ne_of_gt
        (add_pos_of_pos_of_nonneg (hp.hostMortality_pos i) (hp.incubation_nonneg i)))]
    · simp [hik]
  · by_cases hik : i = k
    · subst k; simpa using stage_balance p hp l i
    · simp [hik]
  · by_cases hjk : j = k
    · subst k; simp [mul_inv_cancel₀ (ne_of_gt (hp.vectorExit_pos j))]
    · simp [hjk]
private theorem inv_mul_injection {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) (hp : p.IsAdmissible) :
    (transitionMatrix p)⁻¹ * injection = residence p := by
  rw [← transition_mul_residence p hp, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (transition_isUnit p hp)),
    Matrix.one_mul]
private noncomputable def infectionRows {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix (H ⊕ J) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl i, .inr j => (p.A ⊙ p.Bdiamond) i j
    | .inr j, .inl (.inr (l, i)) =>
        vectorPopulation p j * (p.A ⊙ p.B l) i j / hostPopulation p i
    | _, _ => 0
private theorem injection_mul_infectionRows {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : injection * infectionRows p = newInfectionMatrix p := by
  ext row col
  rcases row with (i | ⟨l, i⟩) | j <;> rcases col with (k | ⟨s, k⟩) | k
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, injection, infectionRows,
    newInfectionMatrix, ite_mul]
private noncomputable def cycleLeft {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix J H ℝ :=
  fun j i => ∑ l : Fin n,
    vectorPopulation p j * (p.A ⊙ p.B l) i j / hostPopulation p i * stageWeight p l i
private noncomputable def cycleRight {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix H J ℝ :=
  fun i j => (p.A ⊙ p.Bdiamond) i j * (p.μv j + p.δv j)⁻¹
private theorem infectionRows_mul_residence {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) :
    infectionRows p * residence p = fromBlocks 0 (cycleRight p) (cycleLeft p) 0 := by
  ext row col
  rcases row with i | j <;> rcases col with k | k
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    infectionRows, residence, cycleLeft, cycleRight, Matrix.fromBlocks, mul_ite]
private theorem cycleLeft_mul_cycleRight {H J : Type*}
    [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : cycleLeft p * cycleRight p = vectorCycleMatrix p := by
  have hL : cycleLeft p = diagonal (vectorPopulation p) *
      (∑ l : Fin n, (p.A ⊙ p.B l)ᵀ * diagonal (stageWeight p l)) *
      diagonal (fun i => (hostPopulation p i)⁻¹) := by
    ext j i
    simp only [cycleLeft, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sum_apply,
      Matrix.transpose_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [div_eq_mul_inv]
    ring
  have hR : cycleRight p = (p.A ⊙ p.Bdiamond) *
      diagonal (fun j => (p.μv j + p.δv j)⁻¹) := by
    ext i j
    simp [cycleRight, Matrix.mul_diagonal]
  rw [hL, hR, vectorCycleMatrix]
  simp only [Matrix.mul_assoc]

/-- **Bichara's Lemma 2.1.** For finitely many nonempty host and vector species and
at least one infectious host stage, the square of the next-generation basic reproduction
number equals the spectral radius of `vectorCycleMatrix p`.

The limiting totals are `Λ_h / μ` and `Λ_v / (μ_v + δ_v)`. The stage-`l` weight is
`ν / (μ + ν) * (∏ k < l, γ_k / α_k) / α_l`, equivalently the source's ratio of the
products `ν * ∏ k < l, γ_k` and `(μ + ν) * ∏ k ≤ l, α_k`. Here `α_k = μ + η_k + γ_k`,
and progression out of the terminal stage vanishes. `IsAdmissible` makes explicit the
nonnegative biological rates and strictly positive population and exit denominators implicit
in the limiting model; no irreducibility is required. The right-hand matrix is complexified
and its spectral radius converted to `ℝ`, matching the existing definition of `R0`.

Sources: Derdei Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*,
arXiv:1807.02918 (2018), Section 1 (model), Section 2, Lemma 2.1,
https://doi.org/10.48550/arXiv.1807.02918; published in Journal of Mathematical Analysis and
Applications 475 (2019), 1532–1553, https://doi.org/10.1016/j.jmaa.2019.03.030. -/
public theorem R0_sq_eq_spectralRadius
    {H J : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype J] [DecidableEq J] [Nonempty J]
    {n : ℕ} (hn : 0 < n) (p : Params H J n) (hp : p.IsAdmissible) :
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (newInfectionMatrix p) (transitionMatrix p)) ^ 2 =
      (spectralRadius ℂ ((vectorCycleMatrix p).map (algebraMap ℝ ℂ))).toReal
    := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hρ : spectralRadius ℂ
      ((newInfectionMatrix p * (transitionMatrix p)⁻¹).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ
        ((fromBlocks 0 (cycleRight p) (cycleLeft p) 0).map (algebraMap ℝ ℂ)) := by
    rw [← injection_mul_infectionRows p, Matrix.mul_assoc, Matrix.map_mul,
      radius_mul_swap, ← Matrix.map_mul, Matrix.mul_assoc, inv_mul_injection p hp,
      infectionRows_mul_residence p]
  unfold MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
  rw [← ENNReal.toReal_pow, hρ]
  apply congrArg ENNReal.toReal
  rw [radius_off_diagonal, cycleLeft_mul_cycleRight p]

end WantedExt.Biology.MultiHostMultiStageMultiVectorWanted
