/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Desymmetrization

/-!
# Tests for desymmetrization

* A class with one constant function `c` and one sample: `R_1(F) = |c|` while the uniform deviation
  is `0`, so the term `b / √n` of the bound cannot be dropped, and the bound is attained at
  `b = |c|`.
* A class of two functions: the bound applies.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.UniformLawsWanted MathlibExt.Probability.Desymmetrization

namespace MathlibExtTest.Probability.Desymmetrization

variable {𝓧 : Type*} [MeasurableSpace 𝓧] (P : Measure 𝓧) [IsProbabilityMeasure P]

/-- One constant function and one sample: the Rademacher complexity is `|c|`. -/
theorem rademacherComplexity_const (c : ℝ) :
    rademacherComplexity P (fun (_ : Unit) (_ : 𝓧) => c) (le_refl 1) = |c| := by
  have h : ∀ s : Fin 1 → Bool,
      (⨆ _ : Unit, |1 / ((1 : ℕ) : ℝ) * ∑ k, (if s k then (1 : ℝ) else -1) * c|) = |c| := by
    intro s
    rw [ciSup_const]
    cases hs : s 0 <;> simp [hs]
  simp only [rademacherComplexity, h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ, one_smul]
  push_cast
  ring

/-- One constant function: the uniform deviation is `0`. -/
theorem uniformDeviation_const (c : ℝ) (x : Fin 1 → 𝓧) :
    uniformDeviation P (fun (_ : Unit) (_ : 𝓧) => c) (le_refl 1) x = 0 := by
  simp [uniformDeviation, integral_const, probReal_univ]

/-- The term `b / √n` cannot be dropped: for one constant function `c` and one sample, the
Rademacher complexity is `|c|` and the uniform deviation is `0`, and the bound with `b = |c|` is
an equality. -/
example (c : ℝ) :
    rademacherComplexity P (fun (_ : Unit) (_ : 𝓧) => c) (le_refl 1) =
      2 * ∫ x, uniformDeviation P (fun (_ : Unit) (_ : 𝓧) => c) (le_refl 1) x
          ∂(Measure.pi fun _ : Fin 1 => P) + |c| / Real.sqrt 1 := by
  simp [rademacherComplexity_const, uniformDeviation_const]

/-- A class of two functions bounded by `1`: the bound applies for every sample size. -/
example {n : ℕ} (hn : 1 ≤ n) {f g : 𝓧 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ y, |f y| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1) :
    rademacherComplexity P (fun i : Bool => if i then f else g) hn ≤
      2 * ∫ x, uniformDeviation P (fun i : Bool => if i then f else g) hn x
          ∂(Measure.pi fun _ : Fin n => P) + 1 / Real.sqrt n :=
  rademacherComplexity_le_two_mul_integral_uniformDeviation_add P _
    (fun i => by cases i <;> simpa) zero_le_one (fun i y => by cases i <;> simp [hf1, hg1]) hn

end MathlibExtTest.Probability.Desymmetrization
