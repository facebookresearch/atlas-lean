/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.WeightedBonferroni

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.WeightedBonferroni

/-- Weights `2, 1, 0` for three hypotheses. -/
noncomputable def w3 : Fin 3 → ℝ := ![2, 1, 0]

/-- Three observed p-values `0.15, 0.15, 0`. -/
noncomputable def x3 : Fin 3 → ℝ := ![3 / 20, 3 / 20, 0]

/-- The weights `2, 1, 0` are nonnegative with mean one. -/
example : (∀ j, 0 ≤ w3 j) ∧ (∑ j, w3 j) / 3 = 1 := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [w3]
  · norm_num [w3, Fin.sum_univ_three]

/-- At `α = 0.3` the thresholds `α * w j / 3` are `0.2, 0.1, 0`: the first hypothesis, of
weight `2`, is rejected, and so is the third, of weight `0`, whose p-value is `0`. -/
example : weightedBonferroniRejections (3 / 10) w3 x3 = {0, 2} := by
  ext j
  fin_cases j <;> norm_num [weightedBonferroniRejections, w3, x3]

/-- The unweighted Bonferroni procedure at the same level has threshold `0.1` and rejects only
the third hypothesis. -/
example : bonferroniRejections (3 / 10) x3 = {2} := by
  ext j
  fin_cases j <;> norm_num [bonferroniRejections, x3]

/-- The weighted p-value of the first hypothesis is `0.15 / 2 = 0.075 ≤ 0.3 / 3`. -/
example : (0 : Fin 3) ∈ weightedBonferroniRejections (3 / 10) w3 x3 := by
  rw [mem_weightedBonferroniRejections_iff_div_le (by norm_num [w3])]
  norm_num [w3, x3]

/-- At `α = 0.3`, the hypothesis of weight `0` is not rejected at the positive p-value `0.001`:
its threshold is `0`. -/
example : (2 : Fin 3) ∉ weightedBonferroniRejections (3 / 10) w3 ![1, 1, 1 / 1000] := by
  norm_num [weightedBonferroniRejections, w3]

/-- With unit weights at `α = 0.3`, the weighted procedure rejects what the Bonferroni procedure
rejects, `{2}` (`weightedBonferroniRejections_one`). -/
example : weightedBonferroniRejections (3 / 10) 1 x3 = {2} := by
  rw [weightedBonferroniRejections_one]
  ext j
  fin_cases j <;> norm_num [bonferroniRejections, x3]

/-- `1 - ω` is a valid p-value under the uniform law on `[0, 1]`. -/
theorem isValidPValue_one_sub :
    IsValidPValue (volume.restrict (Set.Icc (0 : ℝ) 1)) fun ω => 1 - ω := by
  intro t _
  have hset : {ω : ℝ | 1 - ω ≤ t} = Set.Ici (1 - t) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hset, Measure.restrict_apply measurableSet_Ici]
  calc volume (Set.Ici (1 - t) ∩ Set.Icc 0 1) ≤ volume (Set.Icc (1 - t) 1) :=
        measure_mono fun ω hω => ⟨hω.1, hω.2.2⟩
    _ = ENNReal.ofReal t := by rw [Real.volume_Icc]; ring_nf

/-- Non-vacuity and no independence: all three p-values equal the same uniform variable
(perfectly dependent, all nulls true). For `0 < α < 1` and the weights `2, 1, 0`, the weighted
procedure still rejects some hypothesis with probability at most `α`. -/
example {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    volume.restrict (Set.Icc (0 : ℝ) 1)
      {ω | (weightedBonferroniRejections α w3 (fun _ => ω) ∩ Finset.univ).Nonempty} ≤
      ENNReal.ofReal α := by
  have hw : ∀ j, 0 ≤ w3 j := fun j => by fin_cases j <;> norm_num [w3]
  have hmean : (∑ j, w3 j) / (3 : ℕ) = 1 := by norm_num [w3, Fin.sum_univ_three]
  obtain ⟨-, -, ⟨hset, hbound, hle⟩, -⟩ :=
    weightedBonferroniRejections_spec (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun _ ω => ω) Finset.univ (fun _ _ => isValidPValue_of_hasLaw_uniform HasLaw.id) w3 hw
      hmean hα₀ hα₁
  rw [hset]
  exact hbound.trans (ENNReal.ofReal_le_ofReal hle)

/-- Non-vacuity of the zero-weight clause: the third hypothesis, of weight `0`, is a true null
whose p-value is uniform, and the event that it is rejected has probability `0`. -/
example {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    volume.restrict (Set.Icc (0 : ℝ) 1) {ω | 2 ∈ weightedBonferroniRejections α w3 fun _ => ω} =
      0 := by
  have hw : ∀ j, 0 ≤ w3 j := fun j => by fin_cases j <;> norm_num [w3]
  have hmean : (∑ j, w3 j) / (3 : ℕ) = 1 := by norm_num [w3, Fin.sum_univ_three]
  exact (weightedBonferroniRejections_spec (volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun _ ω => ω) Finset.univ (fun _ _ => isValidPValue_of_hasLaw_uniform HasLaw.id) w3 hw
    hmean hα₀ hα₁).2.1.2 2 (Finset.mem_univ 2) (by norm_num [w3])

/-- Weights `3/2, 1/2` for two hypotheses. -/
noncomputable def w2 : Fin 2 → ℝ := ![3 / 2, 1 / 2]

/-- Two p-values on `[0, 1]`: `ω` and `1 - ω`. -/
noncomputable def p2 : Fin 2 → ℝ → ℝ := ![fun ω => ω, fun ω => 1 - ω]

/-- Both p-values are valid under the uniform law on `[0, 1]`. -/
theorem isValidPValue_p2 (j : Fin 2) :
    IsValidPValue (volume.restrict (Set.Icc (0 : ℝ) 1)) (p2 j) := by
  fin_cases j
  · exact isValidPValue_of_hasLaw_uniform HasLaw.id
  · exact isValidPValue_one_sub

/-- With `α = 1/2`, the weights `3/2, 1/2` (mean one) and the p-values `ω`, `1 - ω`, the bound
of `weightedBonferroniRejections_spec` is `(α / 2) * (3/2 + 1/2) = 1/2`. -/
example :
    volume.restrict (Set.Icc (0 : ℝ) 1) (⋃ j ∈ Finset.univ, {ω | p2 j ω ≤ 1 / 2 * w2 j / (2 : ℕ)}) ≤
      ENNReal.ofReal (1 / 2 / (2 : ℕ) * ∑ j ∈ Finset.univ, w2 j) := by
  have hw : ∀ j, 0 ≤ w2 j := fun j => by fin_cases j <;> norm_num [w2]
  have hmean : (∑ j, w2 j) / (2 : ℕ) = 1 := by norm_num [w2, Fin.sum_univ_two]
  exact (weightedBonferroniRejections_spec (volume.restrict (Set.Icc (0 : ℝ) 1)) p2
    Finset.univ (fun j _ => isValidPValue_p2 j) w2 hw hmean (α := 1 / 2) (by norm_num)
    (by norm_num)).2.2.1.2.1

/-- The bound is attained: the rejection events `{ω ≤ 3/8}` and `{1 - ω ≤ 1/8}` of the previous
example are disjoint, and the probability that some hypothesis is rejected is exactly
`(α / 2) * (3/2 + 1/2) = 1/2`. -/
example :
    volume.restrict (Set.Icc (0 : ℝ) 1) (⋃ j ∈ Finset.univ, {ω | p2 j ω ≤ 1 / 2 * w2 j / (2 : ℕ)}) =
      ENNReal.ofReal (1 / 2 / (2 : ℕ) * ∑ j ∈ Finset.univ, w2 j) := by
  have hset : (⋃ j ∈ Finset.univ, {ω | p2 j ω ≤ 1 / 2 * w2 j / (2 : ℕ)}) =
      Set.Iic (3 / 8) ∪ Set.Ici (7 / 8) := by
    ext ω
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq,
      Fin.exists_fin_two, Set.mem_union, Set.mem_Iic, Set.mem_Ici, p2, w2, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor <;> rintro (h | h)
    · left; norm_num at h; linarith
    · right; norm_num at h; linarith
    · left; norm_num; linarith
    · right; norm_num; linarith
  have h1 : Set.Iic (3 / 8 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (3 / 8) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · intro h
      exact ⟨h.2.1, h.1⟩
    · intro h
      exact ⟨h.2, h.1, by linarith [h.2]⟩
  have h2 : Set.Ici (7 / 8 : ℝ) ∩ Set.Icc 0 1 = Set.Icc (7 / 8) 1 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · intro h
      exact ⟨h.1, h.2.2⟩
    · intro h
      exact ⟨h.1, by linarith [h.1], h.2⟩
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (3 / 8)) (Set.Icc (7 / 8) 1) := by
    rw [Set.disjoint_left]
    rintro ω h h'
    linarith [h.2, h'.1]
  rw [hset, Measure.restrict_apply (measurableSet_Iic.union measurableSet_Ici),
    Set.union_inter_distrib_right, h1, h2, measure_union hdisj measurableSet_Icc, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num [w2, Fin.sum_univ_two]

end MathlibExtTest.Probability.Statistics.MultipleTesting.WeightedBonferroni
