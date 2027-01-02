/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LevyKhintchinUniqueness
import MathlibExt.Probability.SpectrallyNegativeLevy

/-! # Tests for `MathlibExt.Probability.SpectrallyNegativeLevy` -/

namespace MathlibExtTest.Probability.SpectrallyNegativeLevy

open MeasureTheory MathlibExt.Probability.SpectrallyNegativeLevy
open scoped NNReal

/-- With no jumps, the Laplace exponent of a triple is the quadratic `γ λ + σ² λ² / 2`. -/
example (γ σ l : ℝ) : laplaceExponentOfTriple γ σ 0 l = γ * l + σ ^ 2 / 2 * l ^ 2 := by
  simp [laplaceExponentOfTriple]

/-- A jump at `-1` lies in `(-∞, 0)` and inside the truncation `|x| ≤ 1`, so it adds
`e^{-λ} - 1 + λ` to the exponent. -/
example (γ σ l : ℝ) :
    laplaceExponentOfTriple γ σ (Measure.dirac (-1)) l =
      γ * l + σ ^ 2 / 2 * l ^ 2 + (Real.exp (-l) - 1 + l) := by
  have hind : Set.indicator {y : ℝ | |y| ≤ 1} (fun y => l * y) (-1) = -l := by
    rw [Set.indicator_of_mem (by norm_num : (-1 : ℝ) ∈ {y : ℝ | |y| ≤ 1})]
    ring
  simp only [laplaceExponentOfTriple, setIntegral_dirac,
    ite_eq_left (show (-1 : ℝ) ∈ Set.Iio 0 by norm_num), hind, mul_neg_one]
  ring

/-- A jump at `1` lies outside `(-∞, 0)`, so it leaves the exponent unchanged. -/
example (γ σ l : ℝ) :
    laplaceExponentOfTriple γ σ (Measure.dirac 1) l = γ * l + σ ^ 2 / 2 * l ^ 2 := by
  simp only [laplaceExponentOfTriple, setIntegral_dirac,
    ite_eq_right (show (1 : ℝ) ∉ Set.Iio 0 by norm_num), add_zero]

/-- A point mass at `a` has the Lévy–Khintchin triple `(a, 0, 0)`. -/
example (a : ℝ) : IsLevyKhintchinTriple (Measure.dirac a) a 0 0 := by
  refine ⟨le_rfl, by simp, by simp, fun t => ?_⟩
  rw [charFun_dirac, Real.inner_apply]
  congr 1
  simp only [integral_zero_measure, add_zero]
  push_cast
  ring

/-- The Laplace exponent of a process is that of any Lévy–Khintchin triple of its time-one law:
the triple is unique. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) {γ σ : ℝ}
    {ν : Measure ℝ} (h : IsLevyKhintchinTriple (P.map (X 1)) γ σ ν) (l : ℝ) :
    laplaceExponent P X l = laplaceExponentOfTriple γ σ ν l := by
  have hex : ∃ p : ℝ × ℝ × Measure ℝ, IsLevyKhintchinTriple (P.map (X 1)) p.1 p.2.1 p.2.2 :=
    ⟨(γ, σ, ν), h⟩
  rw [laplaceExponent, dite_eq_left hex]
  obtain ⟨hσ', hν0', hν', hc'⟩ := hex.choose_spec
  obtain ⟨hσ, hν0, hν, hc⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ :=
    MathlibExt.Probability.LevyKhintchinUniqueness.levyKhintchin_triple_unique _ hσ' hσ hν0' hν0
      hν' hν hc' hc
  rfl

/-- For the pure drift exponent `ψ(λ) = λ`, the right inverse is `Φ(q) = q` for `q ≥ 0`. -/
example (q : ℝ) (hq : 0 ≤ q) : laplaceExponentRightInverse (fun l => l) q = q := by
  have h : {l : ℝ | 0 ≤ l ∧ l = q} = {q} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hl => hl.2, fun hl => ⟨by rw [hl]; exact hq, hl⟩⟩
  show sSup {l : ℝ | 0 ≤ l ∧ l = q} = q
  rw [h, csSup_singleton]

/-- The zero process is not spectrally negative: its paths are monotone. -/
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : F.IsComplete P) (hright : F.IsRightContinuous) :
    ¬ IsSpectrallyNegative P F hcomplete hright (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) := by
  intro h
  unfold IsSpectrallyNegative at h
  exact h.2.2.1 (Filter.Eventually.of_forall fun _ => monotone_const)

end MathlibExtTest.Probability.SpectrallyNegativeLevy
