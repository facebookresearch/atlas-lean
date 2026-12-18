/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.LigationDiversityAdvantage
import Mathlib.Tactic.NormNum

/-!
# Tests for ligation advantage of compositionally diverse templates

On two candidate sites with annealing probability `1 / 2` and bond probability
`1 / 3`, both closed forms hold with values `11 / 36` and `5 / 18`, and the
advantage ratio is `11 / 10`, strictly above one; on a single site the ratio
equals one.

Sources: J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet,
I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms
increase compositional diversity of nucleic acid sequences", Nucleic Acids
Research 40 (2012), 4711–4722, Results ("Experimental: compositional diversity
in template-directed ligation of DNA"), https://doi.org/10.1093/nar/gks065.
-/

namespace DomainsTest.Biology.LigationDiversityAdvantage

open WantedExt.Biology.LigationDiversityAdvantageWanted

/-- On two sites the diverse closed form holds. -/
example : diverseEventProb 2 (1 / 2 : ℝ) (1 / 3 : ℝ) =
    diverseLigationProb 2 (1 / 2 : ℝ) (1 / 3 : ℝ) :=
  (ligation_diversity_advantage 2 (by norm_num) (1 / 2 : ℝ) (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

/-- On two sites the repetitive closed form holds. -/
example : repetitiveEventProb 2 (1 / 2 : ℝ) (1 / 3 : ℝ) =
    repetitiveLigationProb 2 (1 / 2 : ℝ) (1 / 3 : ℝ) :=
  (ligation_diversity_advantage 2 (by norm_num) (1 / 2 : ℝ) (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1

/-- On two sites the advantage ratio is at least one. -/
example : 1 ≤ ligationAdvantageRatio 2 (1 / 2 : ℝ) (1 / 3 : ℝ) :=
  (ligation_diversity_advantage 2 (by norm_num) (1 / 2 : ℝ) (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1

/-- On two sites the advantage ratio is strictly above one. -/
example : 1 < ligationAdvantageRatio 2 (1 / 2 : ℝ) (1 / 3 : ℝ) := by
  have h := ligation_diversity_advantage 2 (by norm_num) (1 / 2 : ℝ) (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hne : (1 : ℝ) ≠ ligationAdvantageRatio 2 (1 / 2 : ℝ) (1 / 3 : ℝ) :=
    fun heq => absurd (h.2.2.2.mp heq.symm) (by norm_num)
  exact lt_of_le_of_ne h.2.2.1 hne

/-- On a single site the advantage ratio equals one. -/
example : ligationAdvantageRatio 1 (1 / 2 : ℝ) (1 / 3 : ℝ) = 1 :=
  (ligation_diversity_advantage 1 (by norm_num) (1 / 2 : ℝ) (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.mpr rfl

/-- On two sites the diverse at-least-one-ligation probability is `11 / 36`. -/
example : diverseEventProb 2 (1 / 2 : ℝ) (1 / 3 : ℝ) = 11 / 36 := by
  have h := (ligation_diversity_advantage 2 (by norm_num) (1 / 2 : ℝ) (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]
  simp only [diverseLigationProb]
  norm_num

/-- On two sites the repetitive at-least-one-ligation probability is `5 / 18`. -/
example : repetitiveEventProb 2 (1 / 2 : ℝ) (1 / 3 : ℝ) = 5 / 18 := by
  have h := (ligation_diversity_advantage 2 (by norm_num) (1 / 2 : ℝ) (1 / 3 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
  rw [h]
  simp only [repetitiveLigationProb]
  norm_num

/-- On two sites the advantage ratio is `11 / 10`. -/
example : ligationAdvantageRatio 2 (1 / 2 : ℝ) (1 / 3 : ℝ) = 11 / 10 := by
  simp only [ligationAdvantageRatio, diverseLigationProb, repetitiveLigationProb]
  norm_num

end DomainsTest.Biology.LigationDiversityAdvantage
