/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PosteriorGeneticLiability
import MathlibExt.Probability.Distributions.GaussianCdf

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted

-- The family vector has the offspring's two components, two parents and `n` siblings.
example (n : ℕ) : FamilySpace n = EuclideanSpace ℝ (Fin (n + 4)) :=
  rfl

-- A table entry is the mean of offspring genetics under the family law conditioned on the event.
example (n : ℕ) (h2 t : ℝ) (c : StatusConfiguration n) :
    posteriorTable n h2 t c = ∫ x, x 1 ∂cond (familyLaw n h2) (statusEvent n t c) :=
  rfl

-- Sibling `i` uses family coordinate `i + 4`; non-offspring individual `i` uses `i + 1`.
example (n : ℕ) (i : Fin n) : (i.addNat 4 : Fin (n + 4)).val = i.val + 4 :=
  rfl

example (n : ℕ) (i : Fin (n + 3)) : (i.succ : Fin (n + 4)).val = i.val + 1 :=
  rfl

-- An affected-sibling report is impossible with no siblings, even if nobody else was observed.
example (h t : ℝ) : posteriorTable 0 h t (fun _ => none, some true) = 0 := by
  have he : statusEvent 0 t (fun _ => none, some true) = ∅ := by
    ext x
    simp [statusEvent]
  simp [posteriorTable, he, ProbabilityTheory.cond]

-- A sibling exactly at the threshold counts as affected, without disclosing individual statuses.
example : observedStatuses 1 0 (fun _ => false) true 0 = (fun _ => none, some true) := by
  simp [observedStatuses]

open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability

-- At threshold zero each group has mass one half, so its mean is twice its truncated moment.
example (h : ℝ) (h₀ : 0 < h) (h₁ : h < 1) :
    (∫ x, x 1 ∂cond (familyLaw 1 h) {x | 0 ≤ familyLiability 1 0 x}) =
      2 * h * thresholdDensity 0 ∧
    (∫ x, x 1 ∂cond (familyLaw 1 h) {x | familyLiability 1 0 x < 0}) =
      -(2 * h * thresholdDensity 0) := by
  let : IsProbabilityMeasure (familyLaw 1 h) :=
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian 0 (familyCovariance 1 h)))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcase, hctrl, _⟩ :=
    posterior_genetic_liability 1 h 0 h₀ h₁ (familyLaw 1 h) id measurable_id HasLaw.id
  have hk : prevalence 0 = 1 / 2 := by simpa [prevalence] using cdf_gaussianReal_zero
  simp only [id_eq] at hcase hctrl
  rw [hcase, hctrl, hk]
  constructor <;> ring
