/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.PerfusionDiffusionLimitation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the perfusion-versus-diffusion limitation criterion

The examples use flow and solubility `2`, alveolar pressure `3`, venous pressure `1`,
initial content `2`, and the bounded pressure domain `[1, 3]`. They check existence,
characterization, terminal disequilibrium, uptake and both normalized uptake ratios
at diffusing capacity `3`, and reject the constant venous-pressure profile.
Varying positive diffusing capacity gives a nonconstant
family whose normalized terminal uptakes have the two limiting regimes.

## Main results

* `DomainsTest.Biology.Physiology.PerfusionDiffusionLimitation.positive_capacity_solution`
  verifies existence for every positive diffusing capacity in this bounded domain.

* `DomainsTest.Biology.Physiology.PerfusionDiffusionLimitation.curve_mem` privately
  verifies that each positive-capacity curve stays in `[1, 3]`.
* `DomainsTest.Biology.Physiology.PerfusionDiffusionLimitation.criterion` privately
  specializes the criterion to this family.

The examples apply
`WantedExt.Biology.PerfusionDiffusionLimitationWanted.perfusion_diffusion_limitation_criterion`
to this family and derive limits with a pressure gap of `2`.

## References

* J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with
special reference to O₂ uptake in hypoxia", Respiration Physiology 46(3) (1981),
193–208, Section 2, https://doi.org/10.1016/0034-5687(81)90121-3;
J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology, 2nd ed.,
Springer (2009), Chapter 14, https://doi.org/10.1007/978-0-387-79388-7.
-/

public section

namespace DomainsTest.Biology.Physiology.PerfusionDiffusionLimitation

open Set WantedExt.Biology

private lemma curve_mem (d : ℝ) (hd : 0 < d) :
    ∀ x ∈ Icc (0 : ℝ) 1, 3 - (3 - 1) * Real.exp (-(d / (2 * 2)) * x) ∈ Icc 1 3 := by
  intro x hx
  have he : Real.exp (-(d / (2 * 2)) * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hd.le (by norm_num))) hx.1)
  have hp := Real.exp_pos (-(d / (2 * 2)) * x)
  constructor <;> nlinarith

private lemma criterion (d : ℝ) (hd : 0 < d) :
    0 < d/(2*2) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) (Icc 1 3) →
      (FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        2 d 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun x => 2 * P x) ↔
        ∀ x ∈ Icc (0:ℝ) 1, P x = 3 - (3 - 1) * Real.exp (-(d/(2*2)) * x))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) (Icc 1 3) →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        2 d 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun x => 2 * P x) →
        (3 - P 1) / (3 - 1) = Real.exp (-(d/(2*2)))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) (Icc 1 3) →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        2 d 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun x => 2 * P x) →
        2 * 2 * (P 1 - 1) = 2 * 2 * (3 - 1) * (1 - Real.exp (-(d/(2*2))))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) (Icc 1 3) →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        2 d 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun x => 2 * P x) →
        (2 * 2 * (P 1 - 1)) / (2 * 2 * (3 - 1)) = 1 - Real.exp (-(d/(2*2)))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) (Icc 1 3) →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        2 d 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun x => 2 * P x) →
        (2 * 2 * (P 1 - 1)) / (d * (3 - 1)) =
          (1 - Real.exp (-(d/(2*2)))) / (d/(2*2))) ∧
    Filter.Tendsto (fun Y => 1 - Real.exp (-Y)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun Y => (1 - Real.exp (-Y)) / Y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
 :=
  PerfusionDiffusionLimitationWanted.perfusion_diffusion_limitation_criterion
    2 d 3 2 1 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2)
    (by norm_num) hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by intro a ha b hb hab; dsimp; linarith)
    (contDiff_const.mul contDiff_id).contDiffOn
    (by intro p hp; dsimp; ring)
    (by norm_num) (by intro p hp; rfl) (curve_mem d hd)

example : 0 < (3 : ℝ) / (2 * 2) :=
  (criterion 3 (by norm_num)).1

example (P : ℝ → ℝ) (hP : MapsTo P (Icc (0 : ℝ) 1) (Icc 1 3)) :
    FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
      2 3 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun x => 2 * P x) ↔
      ∀ x ∈ Icc (0 : ℝ) 1, P x = 3 - 2 * Real.exp (-(3 / 4 : ℝ) * x) := by
  convert (criterion 3 (by norm_num)).2.1 P hP using 1
  norm_num

/-- `DomainsTest.Biology.Physiology.PerfusionDiffusionLimitation.positive_capacity_solution`
constructs a Fick solution for every positive diffusing capacity, with flow and
solubility `2`, venous pressure `1`, alveolar pressure `3`, and pressure domain `[1, 3]`. -/
public theorem positive_capacity_solution (d : ℝ) (hd : 0 < d) :
    FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
      2 d 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2)
      (fun x => 2 * (3 - 2 * Real.exp (-(d / 4) * x))) := by
  have hmaps : MapsTo (fun x => 3 - 2 * Real.exp (-(d / 4) * x))
      (Icc 0 1) (Icc 1 3) := by
    intro x hx
    convert curve_mem d hd x hx using 1
    norm_num
  apply ((criterion d hd).2.1 _ hmaps).mpr
  intro x hx
  norm_num

example : ¬ FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
    2 3 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun _ => 2) := by
  intro hsol
  have hmaps : MapsTo (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) (Icc 1 3) := by
    intro x hx
    norm_num
  have hsol' : FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
      2 3 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun _ => 2 * (1 : ℝ)) := by
    simpa using hsol
  have ht : (1 : ℝ) = 3 - 2 * Real.exp (-(3 / 4 : ℝ)) := by
    convert ((criterion 3 (by norm_num)).2.1 _ hmaps).mp hsol' 1 (by norm_num) using 1
    norm_num
  have he : Real.exp (-(3 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

example (P : ℝ → ℝ) (hP : MapsTo P (Icc (0 : ℝ) 1) (Icc 1 3))
    (hsol : FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
      2 3 3 2 (Icc 1 3) (fun p => 2 * p) (fun c => c / 2) (fun x => 2 * P x)) :
    (3 - P 1) / 2 = Real.exp (-(3 / 4 : ℝ)) ∧
      4 * (P 1 - 1) = 8 * (1 - Real.exp (-(3 / 4 : ℝ))) ∧
      (4 * (P 1 - 1)) / 8 = 1 - Real.exp (-(3 / 4 : ℝ)) ∧
      (4 * (P 1 - 1)) / 6 = (1 - Real.exp (-(3 / 4 : ℝ))) / (3 / 4) := by
  have h := criterion 3 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h.2.2.1 P hP hsol using 1 <;> norm_num
  · convert h.2.2.2.1 P hP hsol using 1 <;> norm_num
  · convert h.2.2.2.2.1 P hP hsol using 1 <;> norm_num
  · convert h.2.2.2.2.2.1 P hP hsol using 1 <;> norm_num

example : Filter.Tendsto (fun Y : ℝ => (4 * ((3 - 2 * Real.exp (-Y)) - 1)) / 8)
    Filter.atTop (nhds 1) := by
  have h := (criterion 3 (by norm_num)).2.2.2.2.2.2.1
  convert h using 1
  ext Y
  ring

example : Filter.Tendsto
    (fun Y : ℝ => (4 * ((3 - 2 * Real.exp (-Y)) - 1)) / ((4 * Y) * 2))
    (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have h := (criterion 3 (by norm_num)).2.2.2.2.2.2.2
  convert h using 1
  ext Y
  ring

end DomainsTest.Biology.Physiology.PerfusionDiffusionLimitation
