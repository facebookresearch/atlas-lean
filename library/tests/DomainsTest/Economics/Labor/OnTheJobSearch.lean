/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.OnTheJobSearch

/-!
# Tests for the on-the-job search values

* Without separations or contacts, `s = λ = 0`, outside the wanted construction's `s, λ > 0`, and
  for any output `x` and unemployment income `z`, `z ≥ x` included: the general construction's
  values are `E w = w / r` and `J w = (x - w) / r` on the wage interval, and `U = z / r`.
* A single wage `c`, the Dirac law at `c`, with `s, λ ≥ 0` and no relation between `x` and `z`:
  when `z ≤ c`, the general construction gives `E c - U = (c - z) / (r + s + λ)`, the source's
  closed form for a one-point law; with `s = 0`, or with `x < z`, this lies outside the wanted
  construction's hypotheses.
* The wanted construction's values `E`, `U` and `J` are the general construction's (`rfl`).
-/

open MeasureTheory Set Function
open Domains.Economics.Labor.OnTheJobSearch

namespace DomainsTest.Economics.Labor.OnTheJobSearch

/-- Without separations or contacts, each value is that of staying in the current state forever. -/
theorem values_of_no_flows (r x z wMin wMax : ℝ) (hr : 0 < r) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hSupport : μ (Icc wMin wMax)ᶜ = 0) :
    (∀ w ∈ Icc wMin wMax,
        (onTheJobSearchValues r 0 0 x z wMin wMax hr le_rfl le_rfl μ hSupport).1 w = w / r) ∧
      (onTheJobSearchValues r 0 0 x z wMin wMax hr le_rfl le_rfl μ hSupport).2.1 = z / r ∧
      ∀ w ∈ Icc wMin wMax,
        (onTheJobSearchValues r 0 0 x z wMin wMax hr le_rfl le_rfl μ hSupport).2.2.1 w =
          (x - w) / r := by
  obtain ⟨-, -, -, -, -, -, hE, hU, hJ⟩ :=
    (onTheJobSearchValues r 0 0 x z wMin wMax hr le_rfl le_rfl μ hSupport).2.2.2
  refine ⟨fun w hw => ?_, ?_, fun w hw => ?_⟩
  · have h := hE w hw
    simp only [zero_mul, add_zero] at h
    rw [eq_div_iff hr.ne']
    linear_combination h
  · simp only [zero_mul, add_zero] at hU
    rw [eq_div_iff hr.ne']
    linear_combination hU
  · have h := hJ w hw
    simp only [zero_mul, add_zero, sub_zero] at h
    rw [eq_div_iff hr.ne']
    linear_combination h

/-- The Dirac law at `c` gives no mass outside `[c, c]`. -/
theorem dirac_support (c : ℝ) : Measure.dirac c (Icc c c)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp

/-- With a single wage `c` and `z ≤ c`, the gain from employment at `c` over unemployment is
`(c - z) / (r + s + λ)`. -/
theorem gain_dirac (r s lam x z c : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam)
    (hzc : z ≤ c) :
    (onTheJobSearchValues r s lam x z c c hr hs hlam (Measure.dirac c) (dirac_support c)).1 c -
        (onTheJobSearchValues r s lam x z c c hr hs hlam (Measure.dirac c) (dirac_support c)).2.1 =
      (c - z) / (r + s + lam) := by
  set V := onTheJobSearchValues r s lam x z c c hr hs hlam (Measure.dirac c) (dirac_support c)
  obtain ⟨-, -, -, -, -, -, hE, hU, -⟩ := V.2.2.2
  have h1 := hE c ⟨le_rfl, le_rfl⟩
  rw [integral_dirac, sub_self, max_self, mul_zero, add_zero] at h1
  rw [integral_dirac] at hU
  have hd : 0 ≤ V.1 c - V.2.1 := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    rw [max_eq_right hneg.le, mul_zero, add_zero] at hU
    nlinarith [mul_pos (by linarith : (0 : ℝ) < r + s) (by linarith : 0 < V.2.1 - V.1 c)]
  rw [max_eq_left hd] at hU
  rw [eq_div_iff (by positivity)]
  linear_combination h1 - hU

/-- The wanted construction's values are the general construction's. -/
theorem wanted_values (v r s lam x z wMin wMax : ℝ) (hv : 0 < v) (hr : 0 < r) (hs : 0 < s)
    (hContact : 0 < lam) (hz : z < x) (hBounds : wMin ≤ wMax) (W : ℝ → ℝ) (hW : Measurable W)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hWageLaw : μ = (ProbabilityTheory.cond volume (Icc 0 v)).map W)
    (hSupport : μ (Icc wMin wMax)ᶜ = 0) (F : StieltjesFunction ℝ)
    (hF : F = ProbabilityTheory.cdf μ) :
    let V := WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues v r s lam x z wMin wMax
      hv hr hs hContact hz hBounds W hW μ hWageLaw hSupport F hF
    let G := onTheJobSearchValues r s lam x z wMin wMax hr hs.le hContact.le μ hSupport
    V.1 = G.1 ∧ V.2.1 = G.2.1 ∧ V.2.2.1 = G.2.2.1 :=
  ⟨rfl, rfl, rfl⟩

end DomainsTest.Economics.Labor.OnTheJobSearch
