/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ZeroConcentratedDifferentialPrivacy

/-!
# Tests for zero-concentrated differential privacy

Gaussian releases of one Boolean row have finite privacy-loss moments at positive budget.
The characterization also rejects negative budgets and deterministic releases of that row.

The tests use `Cslib.Crypto.Privacy.zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment`
and `Cslib.Crypto.Privacy.ZeroConcentratedDifferentiallyPrivate`.

## Main results

* `CSLibExtTest.ComputerScience.ZeroConcentratedDifferentialPrivacy.gaussianRelease_moment_lt_top`:
  finiteness of the privacy-loss moments of the Gaussian release.
-/

public section

open MeasureTheory ProbabilityTheory Cslib.Crypto.Privacy
open MathlibExt.InformationTheory.RenyiDivergence
open scoped ENNReal

namespace CSLibExtTest.ComputerScience.ZeroConcentratedDifferentialPrivacy

private noncomputable def gaussianRelease (S : Fin 1 → Bool) : Measure ℝ :=
  gaussianReal (if S 0 then 1 else 0) 1

private instance (S : Fin 1 → Bool) : IsProbabilityMeasure (gaussianRelease S) := by
  unfold gaussianRelease
  infer_instance

private theorem gaussianRelease_private :
    ZeroConcentratedDifferentiallyPrivate
      (fun S S' ↦ hammingAdj S S' ∧ S ≠ S') gaussianRelease (1 / 2) := by
  refine ⟨by norm_num, fun α hα ↦ ⟨by positivity, hα, ?_⟩⟩
  intro S S' _
  rw [gaussianRelease, gaussianRelease, renyiDiv_gaussianReal _ _ (by norm_num) hα,
    EReal.coe_le_coe_iff]
  cases S 0 <;> cases S' 0 <;> simp <;> linarith

/-- `CSLibExtTest.ComputerScience.ZeroConcentratedDifferentialPrivacy.gaussianRelease_moment_lt_top`
checks finite privacy-loss moments for distinct neighbouring Boolean rows
at every order above one. -/
theorem gaussianRelease_moment_lt_top (α : ℝ) (hα : 1 < α) (S S' : Fin 1 → Bool)
    (hSS' : hammingAdj S S') (hne : S ≠ S') :
    (∫⁻ y, ENNReal.ofReal (Real.exp ((α - 1) *
      llr (gaussianReal (if S 0 then 1 else 0) 1)
        (gaussianReal (if S' 0 then 1 else 0) 1) y))
      ∂gaussianReal (if S 0 then 1 else 0) 1) < ∞ := by
  have h := (zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment
    gaussianRelease (1 / 2)).mp gaussianRelease_private
  exact lt_of_le_of_lt ((h.2 hSS' hne).2 α hα) ENNReal.ofReal_lt_top

example : ZeroConcentratedDifferentiallyPrivate
    (fun S S' ↦ hammingAdj S S' ∧ S ≠ S') gaussianRelease 1 := by
  apply (zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment gaussianRelease 1).mpr
  have h := (zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment
    gaussianRelease (1 / 2)).mp gaussianRelease_private
  refine ⟨by norm_num, fun S S' hSS' hne ↦ ?_⟩
  obtain ⟨hac, hb⟩ := h.2 hSS' hne
  refine ⟨hac, fun α hα ↦ (hb α hα).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [mul_pos (sub_pos.mpr hα) (lt_trans zero_lt_one hα)]

example : ¬ ZeroConcentratedDifferentiallyPrivate
    (fun S S' ↦ hammingAdj S S' ∧ S ≠ S') gaussianRelease 0 := by
  intro h
  have hAdj : hammingAdj (fun _ : Fin 1 ↦ true) (fun _ ↦ false) :=
    Or.inr ⟨0, fun j hj ↦ (hj (Subsingleton.elim _ _)).elim⟩
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ ↦ false) := by
    intro heq
    have := congrFun heq 0
    cases this
  have hb := (h.2 2 (by norm_num)).2.2 ⟨hAdj, hne⟩
  norm_num [gaussianRelease] at hb
  rw [renyiDiv_gaussianReal 1 0 (by norm_num) (by norm_num),
    ← EReal.coe_zero, EReal.coe_le_coe_iff] at hb
  norm_num at hb

example : ¬ ZeroConcentratedDifferentiallyPrivate
    (fun S S' ↦ hammingAdj S S' ∧ S ≠ S') gaussianRelease (-1) := by
  intro h
  have hρ := ((zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment
    gaussianRelease (-1)).mp h).1
  norm_num at hρ

private noncomputable def deterministicRelease (S : Fin 1 → Bool) : Measure ℝ :=
  Measure.dirac (if S 0 then 1 else 0)

private instance (S : Fin 1 → Bool) : IsProbabilityMeasure (deterministicRelease S) := by
  unfold deterministicRelease
  infer_instance

example (ρ : ℝ) : ¬ ZeroConcentratedDifferentiallyPrivate
    (fun S S' ↦ hammingAdj S S' ∧ S ≠ S') deterministicRelease ρ := by
  intro h
  have hAdj : hammingAdj (fun _ : Fin 1 ↦ true) (fun _ ↦ false) :=
    Or.inr ⟨0, fun j hj ↦ (hj (Subsingleton.elim _ _)).elim⟩
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ ↦ false) := by
    intro heq
    have := congrFun heq 0
    cases this
  have hac := (((zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment
    deterministicRelease ρ).mp h).2 hAdj hne).1
  have hz : deterministicRelease (fun _ ↦ false) ({1} : Set ℝ) = 0 := by
    simp [deterministicRelease]
  have := hac hz
  simp [deterministicRelease] at this

end CSLibExtTest.ComputerScience.ZeroConcentratedDifferentialPrivacy
