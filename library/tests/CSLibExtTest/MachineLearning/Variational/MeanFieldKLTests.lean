/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Variational.MeanFieldKL

/-!
# Finite ELBO/KL transport tests

Closed checks on `Fin 2` with a `Fin 1` singleton fixture: joint weights `(1, 3)`
have evidence `4` with posterior masses `(1/4, 3/4)`; the forward KL of the fair
law against `(1/4, 3/4)` is `1/2 * log (4/3) > 0` in nats, while the reverse value
`3/4 * log 3 - log 2` differs; the transport gives the canonical measure KL and
the consumer gives `log 4` minus that KL; doubling the joint to `(2, 6)` preserves
the constructed posterior masses and shifts the ELBO by `log 2` through the new
interface; identical laws have zero gap and the `Fin 1` joint `(5)` has ELBO
`log 5` with zero log-evidence gap via the new interface; the zero-support boundary
has finite negative native KL but infinite canonical KL.
-/

namespace Cslib.MachineLearning.Variational

open Real
open scoped BigOperators

/-- Fair variational law on two points, masses `(1/2, 1/2)`. -/
private noncomputable def Qfair : PMF (Fin 2) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![(1 / 2 : ℝ), 1 / 2] i)) (by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        0 ≤ ![(1 / 2 : ℝ), 1 / 2] i := by
      intro i _
      fin_cases i <;> norm_num
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    have hsum : (∑ i, ![(1 / 2 : ℝ), 1 / 2] i) = 1 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hsum, ENNReal.ofReal_one])

/-- Skewed law on two points, masses `(1/4, 3/4)`. -/
private noncomputable def Rskew : PMF (Fin 2) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![(1 / 4 : ℝ), 3 / 4] i)) (by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        0 ≤ ![(1 / 4 : ℝ), 3 / 4] i := by
      intro i _
      fin_cases i <;> norm_num
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    have hsum : (∑ i, ![(1 / 4 : ℝ), 3 / 4] i) = 1 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hsum, ENNReal.ofReal_one])

/-- Degenerate law on two points, masses `(1, 0)`. -/
private noncomputable def Sdegen : PMF (Fin 2) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![(1 : ℝ), 0] i)) (by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
        0 ≤ ![(1 : ℝ), 0] i := by
      intro i _
      fin_cases i <;> norm_num
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    have hsum : (∑ i, ![(1 : ℝ), 0] i) = 1 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hsum, ENNReal.ofReal_one])

/-- Singleton law on one point, mass `(1)`. -/
private noncomputable def Qone : PMF (Fin 1) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (![(1 : ℝ)] i)) (by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 1)),
        0 ≤ ![(1 : ℝ)] i := by
      intro i _
      fin_cases i
      norm_num
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    have hsum : (∑ i, ![(1 : ℝ)] i) = 1 := by
      rw [Fin.sum_univ_one]
      norm_num
    rw [hsum, ENNReal.ofReal_one])

/-- Joint weights `(1, 3)` are strictly positive. -/
private theorem h13 : ∀ z, 0 < ![(1 : ℝ), 3] z := by
  intro z
  fin_cases z <;> norm_num

/-- Joint weights `(2, 6)` are strictly positive. -/
private theorem h26 : ∀ z, 0 < ![(2 : ℝ), 6] z := by
  intro z
  fin_cases z <;> norm_num

/-- Joint weight `(5)` on one point is strictly positive. -/
private theorem h5 : ∀ z : Fin 1, 0 < ![(5 : ℝ)] z := by
  intro z
  fin_cases z
  norm_num

/-- Evidence of `(1, 3)` is `4`. -/
private theorem evidence_13 : evidence ![(1 : ℝ), 3] = 4 := by
  simp [evidence, Fin.sum_univ_two]
  norm_num

/-- Evidence of `(2, 6)` is `8`. -/
private theorem evidence_26 : evidence ![(2 : ℝ), 6] = 8 := by
  simp [evidence, Fin.sum_univ_two]
  norm_num

/-- Evidence of `(5)` on one point is `5`. -/
private theorem evidence_5 : evidence ![(5 : ℝ)] = 5 := by
  simp [evidence]

/-- Real masses of the fair law. -/
private theorem Qfair_fun : (fun z => (Qfair z).toReal) = ![(1 / 2 : ℝ), 1 / 2] := by
  funext i
  fin_cases i
  · simp only [Qfair, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  · simp only [Qfair, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (by norm_num)]

/-- Real masses of the skewed law. -/
private theorem Rskew_fun : (fun z => (Rskew z).toReal) = ![(1 / 4 : ℝ), 3 / 4] := by
  funext i
  fin_cases i
  · simp only [Rskew, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  · simp only [Rskew, PMF.ofFintype_apply]
    rw [ENNReal.toReal_ofReal (by norm_num)]

/-- The fair law has full support. -/
private theorem hQfair : ∀ z, Qfair z ≠ 0 := by
  intro z
  fin_cases z
  · simp only [Qfair, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff]
    norm_num
  · simp only [Qfair, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff]
    norm_num

/-- The skewed law has full support. -/
private theorem hRskew : ∀ z, Rskew z ≠ 0 := by
  intro z
  fin_cases z
  · simp only [Rskew, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff]
    norm_num
  · simp only [Rskew, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff]
    norm_num

/-- Real masses of the singleton law. -/
private theorem Qone_fun : (fun z => (Qone z).toReal) = ![(1 : ℝ)] := by
  funext i
  fin_cases i
  simp only [Qone, PMF.ofFintype_apply]
  rw [ENNReal.toReal_ofReal (by norm_num)]

/-- The singleton law has full support. -/
private theorem hQone : ∀ z, Qone z ≠ 0 := by
  intro z
  fin_cases z
  simp only [Qone, PMF.ofFintype_apply]
  rw [ENNReal.ofReal_ne_zero_iff]
  norm_num

/-- Forward KL of fair against `(1/4, 3/4)`, in nats. -/
private theorem kl_forward_val :
    kl ![(1 / 2 : ℝ), 1 / 2] ![(1 / 4 : ℝ), 3 / 4] = 1 / 2 * log (4 / 3) := by
  simp only [kl, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← log_div (by norm_num) (by norm_num), ← log_div (by norm_num) (by norm_num)]
  norm_num
  rw [← mul_add, ← log_mul (by norm_num) (by norm_num)]
  norm_num

/-- Reverse KL value, a different closed form. -/
private theorem kl_reverse_val :
    kl ![(1 / 4 : ℝ), 3 / 4] ![(1 / 2 : ℝ), 1 / 2] = 3 / 4 * log 3 - log 2 := by
  simp only [kl, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← log_div (by norm_num) (by norm_num), ← log_div (by norm_num) (by norm_num)]
  norm_num
  rw [log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), log_one]
  ring

/-- The forward value is positive. -/
private theorem kl_forward_pos : 0 < (1 / 2 : ℝ) * log (4 / 3) := by
  apply mul_pos (by norm_num)
  apply log_pos
  norm_num

/-- The two orientations differ. -/
private theorem kl_values_ne :
    (1 / 2 : ℝ) * log (4 / 3) ≠ 3 / 4 * log 3 - log 2 := by
  intro h
  have h43 : log (4 / 3 : ℝ) = 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  rw [h43] at h
  have h85 : 8 * log 2 = 5 * log 3 := by linarith
  have h2 : log ((2 : ℝ) ^ 8) = log ((3 : ℝ) ^ 5) := by
    rw [log_pow, log_pow]
    norm_num [h85]
  have hexp := congrArg exp h2
  rw [exp_log (by norm_num), exp_log (by norm_num)] at hexp
  norm_num at hexp

/-- Identical laws have zero native KL. -/
private theorem kl_self_zero :
    kl ![(1 / 2 : ℝ), 1 / 2] ![(1 / 2 : ℝ), 1 / 2] = 0 := by
  simp only [kl, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Singleton identical laws have zero native KL. -/
private theorem kl_one_zero : kl ![(1 : ℝ)] ![(1 : ℝ)] = 0 := by
  simp only [kl, Fin.sum_univ_one, Matrix.cons_val_zero]
  norm_num

/-- Upstream zero-reference value, re-proved identically. -/
private theorem kl_zero_ref_val :
    kl ![(1 / 2 : ℝ), 1 / 2] ![(1 : ℝ), 0] = log (1 / 2) := by
  simp [kl, Fin.sum_univ_two]
  ring

example : evidence ![(1 : ℝ), 3] = 4 := evidence_13

example : posterior ![(1 : ℝ), 3] 0 = 1 / 4 ∧ posterior ![(1 : ℝ), 3] 1 = 3 / 4 := by
  simp only [posterior, evidence_13, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> norm_num

/-- Without normalization the first mass would be `1`, not `1/4`. -/
example : posterior ![(1 : ℝ), 3] 0 ≠ 1 := by
  simp only [posterior, evidence_13, Matrix.cons_val_zero]
  norm_num

example : kl ![(1 / 2 : ℝ), 1 / 2] ![(1 / 4 : ℝ), 3 / 4] = 1 / 2 * log (4 / 3) :=
  kl_forward_val

example : 0 < kl ![(1 / 2 : ℝ), 1 / 2] ![(1 / 4 : ℝ), 3 / 4] := by
  rw [kl_forward_val]
  exact kl_forward_pos

example : kl ![(1 / 4 : ℝ), 3 / 4] ![(1 / 2 : ℝ), 1 / 2] = 3 / 4 * log 3 - log 2 :=
  kl_reverse_val

/-- Swapping the arguments changes the value, so the forward-value checks pin orientation. -/
example : kl ![(1 / 2 : ℝ), 1 / 2] ![(1 / 4 : ℝ), 3 / 4]
    ≠ kl ![(1 / 4 : ℝ), 3 / 4] ![(1 / 2 : ℝ), 1 / 2] := by
  rw [kl_forward_val, kl_reverse_val]
  exact kl_values_ne

example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    InformationTheory.klDiv Qfair.toMeasure Rskew.toMeasure
      = ENNReal.ofReal (1 / 2 * log (4 / 3)) := by
  rw [klDiv_toMeasure_eq_ofReal_kl Qfair Rskew hQfair hRskew, Qfair_fun, Rskew_fun,
    kl_forward_val]

example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] (i : Fin 2) :
    ((posteriorPMF ![(1 : ℝ), 3] h13) i).toReal = ![(1 / 4 : ℝ), 3 / 4] i := by
  have h1 := (elbo_eq_log_evidence_sub_klDiv ![(1 : ℝ), 3] h13 Qfair hQfair).1 i
  rw [h1, evidence_13]
  fin_cases i <;> norm_num

example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    elbo ![(1 : ℝ), 3] (fun z => (Qfair z).toReal) = log 4 -
      (InformationTheory.klDiv Qfair.toMeasure
        (posteriorPMF ![(1 : ℝ), 3] h13).toMeasure).toReal := by
  have h2 := (elbo_eq_log_evidence_sub_klDiv ![(1 : ℝ), 3] h13 Qfair hQfair).2
  rwa [evidence_13] at h2

example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    elbo ![(1 : ℝ), 3] (fun z => (Qfair z).toReal) = log 4 - 1 / 2 * log (4 / 3) := by
  have h2 := (elbo_eq_log_evidence_sub_klDiv ![(1 : ℝ), 3] h13 Qfair hQfair).2
  rw [evidence_13] at h2
  have hPfun : (fun z => ((posteriorPMF ![(1 : ℝ), 3] h13) z).toReal)
      = ![(1 / 4 : ℝ), 3 / 4] := by
    funext i
    have h1 := (elbo_eq_log_evidence_sub_klDiv ![(1 : ℝ), 3] h13 Qfair hQfair).1 i
    rw [h1, evidence_13]
    fin_cases i <;> norm_num
  have hsupp : ∀ z, posteriorPMF ![(1 : ℝ), 3] h13 z ≠ 0 := by
    intro z
    simp only [posteriorPMF, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff, evidence_13]
    fin_cases z <;> norm_num
  have hT :=
    klDiv_toMeasure_eq_ofReal_kl Qfair (posteriorPMF ![(1 : ℝ), 3] h13) hQfair hsupp
  rw [Qfair_fun, hPfun, kl_forward_val] at hT
  have hnn : 0 ≤ (1 / 2 : ℝ) * log (4 / 3) := kl_forward_pos.le
  rw [hT, ENNReal.toReal_ofReal hnn] at h2
  exact h2

/-- Doubling `(1, 3)` to `(2, 6)` preserves both constructed posterior masses,
through the new ELBO interface. -/
example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] (i : Fin 2) :
    ((posteriorPMF ![(2 : ℝ), 6] h26) i).toReal = ![(1 / 4 : ℝ), 3 / 4] i ∧
    ((posteriorPMF ![(2 : ℝ), 6] h26) i).toReal =
      ((posteriorPMF ![(1 : ℝ), 3] h13) i).toReal := by
  have hA := (elbo_eq_log_evidence_sub_klDiv ![(1 : ℝ), 3] h13 Qfair hQfair).1 i
  have hB := (elbo_eq_log_evidence_sub_klDiv ![(2 : ℝ), 6] h26 Qfair hQfair).1 i
  constructor
  · rw [hB, evidence_26]
    fin_cases i <;> norm_num
  · rw [hA, hB, evidence_13, evidence_26]
    fin_cases i <;> norm_num

/-- Doubling the joint shifts the ELBO by `log 2`, through the new canonical theorem. -/
example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    elbo ![(2 : ℝ), 6] ![(1 / 2 : ℝ), 1 / 2]
      = elbo ![(1 : ℝ), 3] ![(1 / 2 : ℝ), 1 / 2] + log 2 := by
  have h2_13 := (elbo_eq_log_evidence_sub_klDiv ![(1 : ℝ), 3] h13 Qfair hQfair).2
  have h2_26 := (elbo_eq_log_evidence_sub_klDiv ![(2 : ℝ), 6] h26 Qfair hQfair).2
  rw [Qfair_fun, evidence_13] at h2_13
  rw [Qfair_fun, evidence_26] at h2_26
  have hP1fun : (fun z => ((posteriorPMF ![(1 : ℝ), 3] h13) z).toReal)
      = ![(1 / 4 : ℝ), 3 / 4] := by
    funext i
    have h1 := (elbo_eq_log_evidence_sub_klDiv ![(1 : ℝ), 3] h13 Qfair hQfair).1 i
    rw [h1, evidence_13]
    fin_cases i <;> norm_num
  have hP2fun : (fun z => ((posteriorPMF ![(2 : ℝ), 6] h26) z).toReal)
      = ![(1 / 4 : ℝ), 3 / 4] := by
    funext i
    have h1 := (elbo_eq_log_evidence_sub_klDiv ![(2 : ℝ), 6] h26 Qfair hQfair).1 i
    rw [h1, evidence_26]
    fin_cases i <;> norm_num
  have hsupp1 : ∀ z, posteriorPMF ![(1 : ℝ), 3] h13 z ≠ 0 := by
    intro z
    simp only [posteriorPMF, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff, evidence_13]
    fin_cases z <;> norm_num
  have hsupp2 : ∀ z, posteriorPMF ![(2 : ℝ), 6] h26 z ≠ 0 := by
    intro z
    simp only [posteriorPMF, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff, evidence_26]
    fin_cases z <;> norm_num
  have hT1 :=
    klDiv_toMeasure_eq_ofReal_kl Qfair (posteriorPMF ![(1 : ℝ), 3] h13) hQfair hsupp1
  have hT2 :=
    klDiv_toMeasure_eq_ofReal_kl Qfair (posteriorPMF ![(2 : ℝ), 6] h26) hQfair hsupp2
  rw [Qfair_fun, hP1fun, kl_forward_val] at hT1
  rw [Qfair_fun, hP2fun, kl_forward_val] at hT2
  have hnn : 0 ≤ (1 / 2 : ℝ) * log (4 / 3) := kl_forward_pos.le
  rw [hT1, ENNReal.toReal_ofReal hnn] at h2_13
  rw [hT2, ENNReal.toReal_ofReal hnn] at h2_26
  have hlog : log (8 : ℝ) = log 4 + log 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  rw [h2_13, h2_26, hlog]
  ring

example : kl ![(1 / 2 : ℝ), 1 / 2] ![(1 / 2 : ℝ), 1 / 2] = 0 := kl_self_zero

example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    InformationTheory.klDiv Qfair.toMeasure Qfair.toMeasure = 0 := by
  rw [klDiv_toMeasure_eq_ofReal_kl Qfair Qfair hQfair hQfair, Qfair_fun, kl_self_zero,
    ENNReal.ofReal_zero]

/-- Singleton ELBO is `log 5` with zero log-evidence gap, via the new interface. -/
example [MeasurableSpace (Fin 1)] [MeasurableSingletonClass (Fin 1)] :
    elbo ![(5 : ℝ)] ![(1 : ℝ)] = log 5 := by
  have h2 := (elbo_eq_log_evidence_sub_klDiv ![(5 : ℝ)] h5 Qone hQone).2
  rw [Qone_fun, evidence_5] at h2
  have hPfun : (fun z => ((posteriorPMF ![(5 : ℝ)] h5) z).toReal) = ![(1 : ℝ)] := by
    funext i
    have h1 := (elbo_eq_log_evidence_sub_klDiv ![(5 : ℝ)] h5 Qone hQone).1 i
    rw [h1, evidence_5]
    fin_cases i
    norm_num
  have hsupp : ∀ z, posteriorPMF ![(5 : ℝ)] h5 z ≠ 0 := by
    intro z
    simp only [posteriorPMF, PMF.ofFintype_apply]
    rw [ENNReal.ofReal_ne_zero_iff, evidence_5]
    fin_cases z
    norm_num
  have hT :=
    klDiv_toMeasure_eq_ofReal_kl Qone (posteriorPMF ![(5 : ℝ)] h5) hQone hsupp
  rw [Qone_fun, hPfun, kl_one_zero, ENNReal.ofReal_zero] at hT
  rw [hT, ENNReal.toReal_zero] at h2
  simpa using h2

/-- Zero-support regression: the native formula is finite (indeed negative) while the
canonical divergence below is infinite; the transport does not apply here. -/
example : kl ![(1 / 2 : ℝ), 1 / 2] ![(1 : ℝ), 0] = log (1 / 2) := kl_zero_ref_val

example : kl ![(1 / 2 : ℝ), 1 / 2] ![(1 : ℝ), 0] < 0 := by
  rw [kl_zero_ref_val]
  exact log_neg (by norm_num) (by norm_num)

example [MeasurableSpace (Fin 2)] [MeasurableSingletonClass (Fin 2)] :
    InformationTheory.klDiv Qfair.toMeasure Sdegen.toMeasure = ⊤ := by
  apply InformationTheory.klDiv_of_not_ac
  intro h
  have hS : Sdegen.toMeasure ({1} : Set (Fin 2)) = 0 := by
    rw [Sdegen.toMeasure_apply_singleton 1 (measurableSet_singleton 1)]
    simp only [Sdegen, PMF.ofFintype_apply]
    norm_num
  have hP := h hS
  rw [Qfair.toMeasure_apply_singleton 1 (measurableSet_singleton 1)] at hP
  simp only [Qfair, PMF.ofFintype_apply] at hP
  have hne : ENNReal.ofReal (![(1 / 2 : ℝ), 1 / 2] 1) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  exact hne hP

end Cslib.MachineLearning.Variational
