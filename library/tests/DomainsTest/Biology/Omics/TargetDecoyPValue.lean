/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.TargetDecoyPValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for target–decoy p-values for peptide–spectrum matches

* `bestScore` is evaluated on a three-peptide database: it is the maximum, not the last or the
  smallest score, and it depends on the database.
* `inDatabase` is `true` exactly for peptides of the database.
* `IsScoreOrderingError` holds for a target generator beaten by another target peptide, and fails
  for the best-scoring generator, for a tie, and for a generator outside the target database even
  when another peptide scores higher. A generator can be in the target database (`H_g = 1`) while
  the best match is wrong.
* The target–decoy theorems are applied to a model of two spectra whose triples are i.i.d. with
  independent uniform target and decoy scores and a fair indicator `H`, so that the null event
  `H 0 = false` has probability `1 / 2` and hypothesis (ii) holds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.Omics.TargetDecoyPValue

namespace DomainsTest.Biology.Omics.TargetDecoyPValue

/-! ### Database scores and membership -/

/-- Scores of one spectrum against three peptides. -/
def scores : Fin 3 → ℝ := ![1, 5, 3]

theorem univ_nonempty3 : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty

/-- The best score over all three peptides is `5`, the score of peptide `1`. -/
example : bestScore Finset.univ univ_nonempty3 scores = 5 := by
  rw [bestScore, Finset.sup'_eq_csSup_image, Finset.coe_univ, Set.image_univ]
  have hr : Set.range scores = {1, 5, 3} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, scores]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hr]
  apply le_antisymm
  · apply csSup_le (by simp)
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> norm_num
  · exact le_csSup (by simp) (by simp)

/-- The best score is not the score of the last peptide (`3`) nor the smallest (`1`). -/
example : bestScore Finset.univ univ_nonempty3 scores ≠ 3 ∧
    bestScore Finset.univ univ_nonempty3 scores ≠ 1 := by
  have h : (5 : ℝ) ≤ bestScore Finset.univ univ_nonempty3 scores :=
    Finset.le_sup' (f := scores) (Finset.mem_univ 1)
  constructor <;> intro h' <;> rw [h'] at h <;> norm_num at h

/-- Over the database `{0, 2}` the best score is `3`. -/
example : bestScore {0, 2} (by simp) scores = 3 := by
  simp [bestScore, scores]

/-- Peptide `1` belongs to the database `{0, 1}`, peptide `2` does not. -/
example : inDatabase ({0, 1} : Finset (Fin 3)) 1 = true ∧
    inDatabase ({0, 1} : Finset (Fin 3)) 2 = false := by
  decide

/-! ### Score-ordering errors -/

/-- Generator `2` is in the target database `{0, 1, 2}`, but peptide `1` scores higher. -/
example : IsScoreOrderingError Finset.univ scores 2 :=
  ⟨Finset.mem_univ _, 1, Finset.mem_univ _, by simp [scores]; norm_num⟩

/-- The best-scoring generator `1` gives no score-ordering error. -/
example : ¬ IsScoreOrderingError Finset.univ scores 1 := by
  rintro ⟨-, p', -, hlt⟩
  fin_cases p' <;> norm_num [scores] at hlt

/-- A tie with another target peptide is not a score-ordering error: the inequality is strict. -/
example : ¬ IsScoreOrderingError Finset.univ ![(5 : ℝ), 5, 3] 0 := by
  rintro ⟨-, p', -, hlt⟩
  fin_cases p' <;> norm_num at hlt

/-- A generator outside the target database `{0, 1}` gives no score-ordering error, although
peptide `1` scores higher. -/
example : ¬ IsScoreOrderingError ({0, 1} : Finset (Fin 3)) scores 2 := by
  rintro ⟨h2, -⟩
  simp at h2

/-- Database membership is not correctness of the best match: generator `2` is in the target
database, so `H_g = 1`, and still a score-ordering error occurs. -/
example : inDatabase Finset.univ (2 : Fin 3) = true ∧ IsScoreOrderingError Finset.univ scores 2 :=
  ⟨by decide, Finset.mem_univ _, 1, Finset.mem_univ _, by simp [scores]; norm_num⟩

/-- The characterization by the best target score: generator `2` scores `3 < 5`. -/
example : IsScoreOrderingError Finset.univ scores 2 :=
  (isScoreOrderingError_iff_lt_bestScore Finset.univ univ_nonempty3 scores 2).2
    ⟨Finset.mem_univ _, (by simp [scores]; norm_num : scores 2 < scores 1).trans_le
      (Finset.le_sup' (f := scores) (Finset.mem_univ 1))⟩

/-! ### A model satisfying the target–decoy hypotheses -/

/-- The uniform law on `[0, 1]`, a probability measure with no atoms. -/
noncomputable abbrev unifIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unifIcc := ⟨by simp [unifIcc]⟩

/-- A fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply, measure_univ,
    smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

theorem coin_false : coin {false} = 2⁻¹ := by
  simp [coin]

/-- The law of one spectrum's triple: independent uniform target and decoy scores and a fair
indicator. -/
noncomputable def tripleLaw : Measure (ℝ × ℝ × Bool) := unifIcc.prod (unifIcc.prod coin)

instance : IsProbabilityMeasure tripleLaw := by
  unfold tripleLaw
  infer_instance

/-- Two spectra with i.i.d. triples of law `tripleLaw`. -/
noncomputable def model : Measure (Fin 2 → ℝ × ℝ × Bool) := Measure.pi fun _ => tripleLaw

instance : IsProbabilityMeasure model := by
  unfold model
  infer_instance

/-- Target scores of the model. -/
def zT : Fin 2 → (Fin 2 → ℝ × ℝ × Bool) → ℝ := fun h ω => (ω h).1

/-- Decoy scores of the model. -/
def zD : Fin 2 → (Fin 2 → ℝ × ℝ × Bool) → ℝ := fun h ω => (ω h).2.1

/-- Target-membership indicators of the model. -/
def ind : Fin 2 → (Fin 2 → ℝ × ℝ × Bool) → Bool := fun h ω => (ω h).2.2

theorem measurable_zT (h : Fin 2) : Measurable (zT h) :=
  measurable_fst.comp (measurable_pi_apply h)

theorem measurable_zD (h : Fin 2) : Measurable (zD h) :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply h))

theorem measurable_ind (h : Fin 2) : Measurable (ind h) :=
  measurable_snd.comp (measurable_snd.comp (measurable_pi_apply h))

theorem model_preimage (h : Fin 2) (S : Set (ℝ × ℝ × Bool)) (hS : MeasurableSet S) :
    model ((fun ω => ω h) ⁻¹' S) = tripleLaw S := by
  rw [model, ← Measure.map_apply (measurable_pi_apply h) hS,
    (measurePreserving_eval (fun _ : Fin 2 => tripleLaw) h).map_eq]

theorem iIndepFun_triples : iIndepFun (fun h ω => (zT h ω, zD h ω, ind h ω)) model :=
  iIndepFun_pi (X := fun _ (y : ℝ × ℝ × Bool) => (y.1, y.2.1, y.2.2)) fun _ => aemeasurable_id

theorem map_triple (h : Fin 2) :
    model.map (fun ω => (zT h ω, zD h ω, ind h ω)) = tripleLaw := by
  have : (fun ω : Fin 2 → ℝ × ℝ × Bool => (zT h ω, zD h ω, ind h ω)) = fun ω => ω h := by
    funext ω
    rfl
  rw [this, model, (measurePreserving_eval (fun _ : Fin 2 => tripleLaw) h).map_eq]

theorem identDistrib_triples (h h' : Fin 2) :
    IdentDistrib (fun ω => (zT h ω, zD h ω, ind h ω)) (fun ω => (zT h' ω, zD h' ω, ind h' ω))
      model model where
  aemeasurable_fst := (measurable_pi_apply h).aemeasurable
  aemeasurable_snd := (measurable_pi_apply h').aemeasurable
  map_eq := by rw [map_triple, map_triple]

theorem map_zD (h : Fin 2) : model.map (zD h) = unifIcc := by
  ext A hA
  rw [Measure.map_apply (measurable_zD h) hA]
  have : zD h ⁻¹' A = (fun ω => ω h) ⁻¹' (Set.univ ×ˢ (A ×ˢ Set.univ)) := by
    ext ω
    simp [zD]
  rw [this, model_preimage h _ (MeasurableSet.univ.prod (hA.prod MeasurableSet.univ)), tripleLaw,
    Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, one_mul, mul_one]

theorem null_eq (h : Fin 2) :
    ind h ⁻¹' {false} = (fun ω => ω h) ⁻¹' (Set.univ ×ˢ (Set.univ ×ˢ {false})) := by
  ext ω
  simp [ind]

/-- The null event `H 0 = false` has probability `1 / 2`, so the conditioning is not trivial. -/
example : model (ind 0 ⁻¹' {false}) = 2⁻¹ := by
  rw [null_eq, model_preimage 0 _ (MeasurableSet.univ.prod
    (MeasurableSet.univ.prod (measurableSet_singleton false))), tripleLaw, Measure.prod_prod,
    Measure.prod_prod, coin_false]
  simp

/-- Hypothesis (ii): conditioned on `H 0 = false`, the target score has the decoy law. -/
theorem map_cond_zT : (model[|ind 0 ⁻¹' {false}]).map (zT 0) = model.map (zD 0) := by
  rw [map_zD]
  ext A hA
  have hE : MeasurableSet (ind 0 ⁻¹' {false}) := measurable_ind 0 (measurableSet_singleton false)
  rw [Measure.map_apply (measurable_zT 0) hA, cond_apply hE]
  have hinter : ind 0 ⁻¹' {false} ∩ zT 0 ⁻¹' A =
      (fun ω => ω 0) ⁻¹' (A ×ˢ (Set.univ ×ˢ {false})) := by
    ext ω
    simp [ind, zT, and_comm]
  rw [hinter, null_eq, model_preimage 0 _ (MeasurableSet.univ.prod
      (MeasurableSet.univ.prod (measurableSet_singleton false))),
    model_preimage 0 _ (hA.prod (MeasurableSet.univ.prod (measurableSet_singleton false))),
    tripleLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    coin_false]
  simp only [measure_univ, one_mul]
  rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

theorem continuous_cdf_zD : Continuous (cdf (model.map (zD 0))) := by
  rw [map_zD]
  exact continuous_iff_continuousAt.2 fun x =>
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      unifIcc x).2 (by simp [unifIcc])

/-- The target–decoy bound holds in the model, at level `u = 1 / 2`: the conditional
probability that `p_0 ≤ 1 / 2` given `H_0 = 0` is within `2 / 2 = 1` of `1 / 2`. -/
example :
    |(model[|ind 0 ⁻¹' {false}]).real
        {ω | empiricalPValue (zT 0 ω) (fun h => zD h ω) ≤ 1 / 2} - 1 / 2| ≤ 2 / 2 := by
  have h := abs_cond_measureReal_empiricalPValue_le_sub_le
    (zT := zT) (zD := zD) (H := ind) measurable_zT measurable_zD measurable_ind
    iIndepFun_triples identDistrib_triples 0 map_cond_zT continuous_cdf_zD
    (u := 1 / 2) (by norm_num) (by norm_num)
  simpa using h

/-- The bound for the count of decoy scores at most the target score, in the same model. -/
example :
    |(model[|ind 0 ⁻¹' {false}]).real
        {ω | empiricalPValue (-zT 0 ω) (fun h => -zD h ω) ≤ 1 / 4} - 1 / 4| ≤ 2 / 2 := by
  have h := abs_cond_measureReal_empiricalPValue_neg_le_sub_le
    (zT := zT) (zD := zD) (H := ind) measurable_zT measurable_zD measurable_ind
    iIndepFun_triples identDistrib_triples 0 map_cond_zT continuous_cdf_zD
    (u := 1 / 4) (by norm_num) (by norm_num)
  simpa using h

/-- Generator `2` is in the target database `{0, 2}` and peptide `1` scores higher, but peptide `1`
lies outside the target database, so there is no score-ordering error. -/
example : ¬ IsScoreOrderingError ({0, 2} : Finset (Fin 3)) scores 2 := by
  rintro ⟨-, p', hp', hlt⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with rfl | rfl <;> norm_num [scores] at hlt

/-- With the negative scores `(-1, -5, -3)` the best score is `-1`. -/
example : bestScore Finset.univ univ_nonempty3 (fun i => -scores i) = -1 := by
  rw [bestScore]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
  · fin_cases i <;> norm_num [scores]
  · have h := Finset.le_sup' (fun i => -scores i) (Finset.mem_univ (0 : Fin 3))
    norm_num [scores] at h
    exact h

end DomainsTest.Biology.Omics.TargetDecoyPValue
