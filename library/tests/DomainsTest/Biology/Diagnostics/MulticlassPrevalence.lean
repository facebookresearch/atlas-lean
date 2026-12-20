/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Diagnostics.MulticlassPrevalence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-! Continuous and atomic diagnostic models. The Lebesgue examples integrate genuine densities
on three unit intervals. The finite counting example separates positive-mass maximal ties from
ties that matter to the reference measure but to none of the class laws. -/

noncomputable section

open MeasureTheory Set Filter Domains.Biology.Diagnostics.MulticlassPrevalence
open scoped Topology Matrix ENNReal

namespace DomainsTest.Biology.Diagnostics.MulticlassPrevalence

private abbrev ref : Measure ℝ := volume.restrict (Ico (0 : ℝ) 3)

private def bin (x : ℝ) : Fin 3 := if x < 1 then 0 else if x < 2 then 1 else 2

private lemma mbin : Measurable bin := by
  unfold bin
  exact measurable_const.ite measurableSet_Iio
    (measurable_const.ite measurableSet_Iio measurable_const)

private lemma bin_inter (j : Fin 3) :
    {x | bin x = j} ∩ Ico 0 3 = Ico (j.val : ℝ) ((j.val : ℝ) + 1) := by
  ext x
  fin_cases j <;> simp [bin, Set.mem_Ico] <;> split_ifs <;> norm_num at * <;> grind

private lemma mass (j : Fin 3) : ref.real {x | bin x = j} = 1 := by
  rw [measureReal_def, Measure.restrict_apply (measurableSet_eq_fun mbin measurable_const),
    bin_inter, Real.volume_Ico]
  simp

private lemma refMass : ref.real univ = 3 := by
  norm_num [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ico]

private instance : IsFiniteMeasure ref := by
  constructor
  simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Ico]

private def dens (k : Fin 3) (x : ℝ) : ℝ :=
  1 / 8 + {y | bin y = k}.indicator (fun _ ↦ (5 / 8 : ℝ)) x

private lemma density_value (k : Fin 3) (x : ℝ) :
    dens k x = if bin x = k then 3 / 4 else 1 / 8 := by
  by_cases h : bin x = k <;> norm_num [dens, h]

private def three : ClassDensities ref 2 where
  density := dens
  measurable k := measurable_const.add
    (measurable_const.indicator (measurableSet_eq_fun mbin measurable_const))
  nonneg k x := by rw [density_value]; split <;> norm_num
  integrable k := (integrable_const _).add
    ((integrable_const _).indicator (measurableSet_eq_fun mbin measurable_const))
  integral_eq_one k := by
    unfold dens
    rw [integral_add (integrable_const _) ((integrable_const _).indicator
      (measurableSet_eq_fun mbin measurable_const)), integral_const, refMass,
      integral_indicator_const _ (measurableSet_eq_fun mbin measurable_const), mass]
    norm_num

private def prior : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1/2, 1/3, 1/6]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_succ]

private lemma entries (j k : Fin 3) :
    binMatrix three bin j k = if j = k then 3 / 4 else 1 / 8 := by
  unfold binMatrix
  calc
    _ = ∫ _ in {x | bin x = j}, (if j = k then 3 / 4 else 1 / 8 : ℝ) ∂ref := by
      apply setIntegral_congr_fun (measurableSet_eq_fun mbin measurable_const)
      intro x hx
      change dens k x = _
      rw [density_value, show bin x = j from hx]
    _ = _ := by rw [setIntegral_const, mass, one_smul]

private lemma design : contrast three bin = Matrix.diagonal (fun _ ↦ (5 / 8 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [contrast, offset, entries, Matrix.diagonal]

private lemma nonsingular : (contrast three bin).det ≠ 0 := by
  rw [design, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

/-- The marginal probabilities of the three intervals are computed by integrating the mixture. -/
private lemma bin_law (j : Fin 3) :
    (observationLaw three prior).real {x | bin x = j} = ![7/16, 1/3, 11/48] j := by
  rw [observationLaw_real three prior (measurableSet_eq_fun mbin measurable_const),
    integral_mixture]
  change (∑ k, prior.weights k * binMatrix three bin j k) = _
  fin_cases j <;> norm_num [entries, prior, Fin.sum_univ_succ]

example : recover three bin ![7/16, 1/3] = ![(1/2 : ℝ), 1/3, 1/6] := by
  have h := recover_binProbabilities three prior bin mbin nonsingular
  simp_rw [bin_law] at h
  exact h

/-- A sample consisting of one measurement in the last interval can give negative first and
second estimates and a last estimate larger than one. -/
example : estimate three bin (fun _ : Fin 1 ↦ (5/2 : ℝ)) = ![-1/5, -1/5, 7/5] := by
  have hinv : (contrast three bin)⁻¹ = Matrix.diagonal (fun _ ↦ (8/5 : ℝ)) := by
    apply Matrix.inv_eq_left_inv
    rw [design, Matrix.diagonal_mul_diagonal]
    norm_num [← Matrix.diagonal_one]
    rfl
  funext k
  fin_cases k <;> norm_num [estimate, recover, frequencies, hinv, offset, entries, bin,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.snoc]

/-- Even the sample exhibiting undershoot lies in a bin with positive probability. -/
example : 0 < (observationLaw three prior).real {x | bin x = 2} := by
  rw [bin_law]; norm_num

/-- IID convergence and unbiasedness specialize to the omitted last class in the interval model. -/
example : (∀ S : ℕ, S ≠ 0 → (∫ x : Fin S → ℝ, estimate three bin x (Fin.last 2)
      ∂Measure.pi (fun _ ↦ observationLaw three prior)) = 1/6) ∧
    Tendsto (fun S : ℕ ↦ ∫ x : Fin S → ℝ, (estimate three bin x (Fin.last 2) - 1/6) ^ 2
      ∂Measure.pi (fun _ ↦ observationLaw three prior)) atTop (𝓝 0) :=
  ⟨fun _ h ↦ estimate_unbiased three prior bin mbin nonsingular h _,
    estimate_tendsto_meanSquare three prior bin mbin nonsingular _⟩

private lemma label_is_bin (x : ℝ) : classify three prior x = bin x := by
  apply (classify_eq_iff ..).mpr
  change (∀ i, prior.weights i * dens i x ≤ prior.weights (bin x) * dens (bin x) x) ∧ _
  have hf (i : Fin 3) : three.density i x = if bin x = i then 3/4 else 1/8 := density_value i x
  generalize he : bin x = j at *
  constructor
  · intro i
    simp_rw [density_value, he]
    fin_cases i <;> fin_cases j <;> norm_num [prior]
  · intro i hij hi
    have hle := hi j
    simp_rw [hf] at hle
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [prior] at hle

example : loss three prior (fun j ↦ {x | classify three prior x = j}) = 1/4 := by
  simp_rw [label_is_bin]
  unfold loss
  simp_rw [setIntegral_compl (measurableSet_eq_fun mbin measurable_const) (three.integrable _),
    three.integral_eq_one]
  change ∑ j, prior.weights j * (1 - binMatrix three bin j j) = _
  norm_num [entries, prior, Fin.sum_univ_succ]

private def twins : ClassDensities ref 1 where
  density _ _ := 1 / 3
  nonneg _ _ := by norm_num
  measurable _ := measurable_const
  integrable _ := integrable_const _
  integral_eq_one _ := by rw [integral_const, refMass]; norm_num

private def halves : Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1/2)
  nonneg _ := by norm_num
  total := by norm_num [Finsupp.sum_fintype]

/-- Identical columns give a singular contrast for every choice of bins. -/
example (g : ℝ → Fin 2) : (contrast twins g).det = 0 := by
  have h : contrast twins g = 0 := by ext i j; simp [contrast, offset, binMatrix, twins]
  rw [h, Matrix.det_zero]

private lemma all_tie (x : ℝ) : classify twins halves x = 0 := by
  apply (classify_eq_iff ..).mpr
  simp [halves, twins]

/-- Strict winners miss the entire positive-probability region in both classes. -/
example : (observationLaw twins halves).real
    {x | ¬ ∃ j, ∀ i ≠ j, halves.weights i * twins.density i x <
      halves.weights j * twins.density j x} = 1 := by
  have h (x : ℝ) (j : Fin 2) : ¬ ∀ i ≠ j, halves.weights i * twins.density i x <
      halves.weights j * twins.density j x := by
    obtain ⟨i, hi⟩ := exists_ne j
    exact fun hs ↦ lt_irrefl _ (hs i hi)
  simp [h, measureReal_def]

/-- On this tie, sending every measurement to the first or to the last class gives the same loss. -/
example : loss twins halves (fun j ↦ {x | classify twins halves x = j}) = 1/2 ∧
    loss twins halves (fun j ↦ {x : ℝ | (fun _ : ℝ ↦ (1 : Fin 2)) x = j}) = 1/2 := by
  simp_rw [all_tie]
  norm_num [loss, halves, twins, Fin.sum_univ_succ, integral_const, refMass]

private def atomDensity (k : Fin 2) : Fin 3 → ℝ :=
  if k = 0 then ![3/4, 1/4, 0] else ![1/4, 3/4, 0]

/-- The first two atoms carry both classes, and the third is invisible to either class law. -/
private def atomic : ClassDensities (Measure.count : Measure (Fin 3)) 1 where
  density := atomDensity
  measurable _ := Measurable.of_discrete
  nonneg k x := by fin_cases k <;> fin_cases x <;> norm_num [atomDensity]
  integrable _ := integrable_count_iff.mpr (hasSum_fintype _).summable
  integral_eq_one k := by fin_cases k <;> norm_num [integral_count, Fin.sum_univ_succ, atomDensity]

/-- This model is not covered by a hypothesis of zero singleton mass for every class. -/
private lemma positive_atom : 0 < (Measure.count.withDensity (fun x ↦ ENNReal.ofReal
    (atomic.density 0 x))) ({0} : Set (Fin 3)) := by
  rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, Measure.count_singleton]
  norm_num [atomic, atomDensity]

private def quarters : Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1/4, 3/4]
  nonneg j := by fin_cases j <;> norm_num
  total := by norm_num [Finsupp.sum_fintype, Fin.sum_univ_succ]

/-- At the first atom both labels maximize; the second label is a maximizer everywhere.
The headline gives both directions of the risk comparison even though the labels disagree. -/
example : 0 < (Measure.count.withDensity (fun x ↦ ENNReal.ofReal (atomic.density 0 x)))
      {y | classify atomic quarters y ≠ 1} ∧
    (∑ j, quarters.weights j * ∫ x in {y | classify atomic quarters y ≠ j},
      atomic.density j x ∂Measure.count) =
    ∑ j, quarters.weights j * ∫ x in {(_ : Fin 3) | (1 : Fin 2) ≠ j},
      atomic.density j x ∂Measure.count := by
  have h := multiclassPrevalenceEstimation_and_optimalDiagnosticClassification atomic quarters
  have cells (a : Fin 3 → Fin 2) (l : Fin 2) : ∀ᵐ x ∂Measure.count.withDensity
      (fun y ↦ ENNReal.ofReal (atomic.density l y)), ∃! j, x ∈ {y | a y = j} :=
    ae_of_all _ fun x ↦ ⟨a x, rfl, fun _ hj ↦ hj.symm⟩
  have hm (x : Fin 3) (j : Fin 2) : quarters.weights j * atomic.density j x ≤
      quarters.weights 1 * atomic.density 1 x := by
    fin_cases x <;> fin_cases j <;> norm_num [quarters, atomic, atomDensity]
  constructor
  · have hzero : classify atomic quarters 0 = 0 := by
      apply (classify_eq_iff ..).mpr
      constructor
      · intro j; fin_cases j <;> norm_num [quarters, atomic, atomDensity]
      · simp
    apply positive_atom.trans_le (measure_mono _)
    exact singleton_subset_iff.mpr (by simp [hzero])
  · apply le_antisymm
    · exact (h.2.2.1 _ (fun _ ↦ MeasurableSet.of_discrete) (cells (fun _ ↦ 1))).1
    · exact (h.2.2.1 _ (fun _ ↦ MeasurableSet.of_discrete) (cells (classify atomic quarters))).2
        (fun _ ↦ 1) measurable_const hm

private lemma unique_on_class (l : Fin 2) :
    ∀ᵐ x ∂Measure.count.withDensity (fun y ↦ ENNReal.ofReal (atomic.density l y)),
      ∃! j, ∀ i, halves.weights i * atomic.density i x ≤ halves.weights j * atomic.density j x := by
  apply (ae_withDensity_iff (atomic.measurable l).ennreal_ofReal).mpr
  apply ae_of_all
  intro x hx
  fin_cases x
  · refine ⟨0, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [halves, atomic, atomDensity]
    · intro j hj; fin_cases j <;> norm_num [halves, atomic, atomDensity, Fin.forall_fin_two] at *
  · refine ⟨1, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [halves, atomic, atomDensity]
    · intro j hj; fin_cases j <;> norm_num [halves, atomic, atomDensity, Fin.forall_fin_two] at *
  · fin_cases l <;> norm_num [atomic, atomDensity] at hx

/-- Both weighted densities vanish at the third atom, which has counting mass one. Thus the tie
is not reference-null; strict cells still minimize the integrated loss under equal priors. -/
example (D : Fin 2 → Set (Fin 3))
    (hc : ∀ l, ∀ᵐ x ∂Measure.count.withDensity (fun y ↦ ENNReal.ofReal (atomic.density l y)),
      ∃! j, x ∈ D j) :
    ∑ j, halves.weights j * (∫ x in {y | ∀ i ≠ j, halves.weights i * atomic.density i y <
      halves.weights j * atomic.density j y}ᶜ, atomic.density j x ∂Measure.count) ≤
      ∑ j, halves.weights j * ∫ x in (D j)ᶜ, atomic.density j x ∂Measure.count := by
  obtain ⟨_, _, hmin, hstrict⟩ :=
    multiclassPrevalenceEstimation_and_optimalDiagnosticClassification atomic halves
  exact (hstrict unique_on_class).le.trans (hmin D (fun _ ↦ MeasurableSet.of_discrete) hc).1

end DomainsTest.Biology.Diagnostics.MulticlassPrevalence
