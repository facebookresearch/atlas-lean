/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Immunology.AntibodyEscapeScore
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

@[expose] public section

open Finset
open Domains.Biology.Immunology.AntibodyEscapeScore

namespace DomainsTest.Biology.Immunology.AntibodyEscapeScore

/-! ### A worked example

A variant with `30` of `300` barcodes in the antibody-selected sample and `20` of `400` in the
reference sample has frequencies `0.1` and `0.05`, so its frequency ratio is `2`. With the scaling
factor `F = 0.4` its escape score is `0.8`, and with `F = 1` the raw score `2` is truncated
to `1`. -/

example : frequencyRatio 30 300 20 400 = 2 := by
  norm_num [frequencyRatio]

example : escapeScore (2 / 5) 30 300 20 400 = 4 / 5 := by
  norm_num [escapeScore, frequencyRatio]

example : truncatedEscapeScore (2 / 5) 30 300 20 400 = 4 / 5 := by
  rw [truncatedEscapeScore, truncate_eq_self (by norm_num [escapeScore, frequencyRatio])
    (by norm_num [escapeScore, frequencyRatio])]
  norm_num [escapeScore, frequencyRatio]

/-- A raw score above `1` is truncated to `1`. -/
example : truncatedEscapeScore 1 30 300 20 400 = 1 := by
  rw [truncatedEscapeScore, truncate_eq_one (by norm_num [escapeScore, frequencyRatio])]

/-- A fully neutralized variant, absent from the selected sample, scores `0`. -/
example : truncatedEscapeScore (2 / 5) 0 300 20 400 = 0 := by
  rw [truncatedEscapeScore, truncate_eq_zero (by norm_num [escapeScore, frequencyRatio])]

/-! ### Sequencing depth

Sequencing the selected sample ten times as deeply leaves the frequency ratio unchanged, while
scaling only the variant's count multiplies it. -/

example : frequencyRatio 300 3000 20 400 = frequencyRatio 30 300 20 400 := by
  have h := frequencyRatio_mul_left (by norm_num : (10 : ℝ) ≠ 0) 30 300 20 400
  norm_num at h
  exact h

example : frequencyRatio 60 300 20 400 = 4 := by
  norm_num [frequencyRatio]

/-- A variant of unchanged frequency has ratio `1`. -/
example : frequencyRatio 30 300 40 400 = 1 :=
  frequencyRatio_eq_one (by norm_num) (by norm_num)

/-- A variant absent from the reference sample scores `0`, by the convention that division by
zero is `0`. -/
example : escapeScore (2 / 5) 30 300 0 400 = 0 := by
  rw [escapeScore, frequencyRatio_of_reference_eq_zero, mul_zero]

/-! ### Sites

A site with three scored mutations, of escape scores `0.4`, `0.2` and `0.05`, has site-level
escape `0.65`. With a median site score of `0.1` it passes the noise filter; a site of total
escape `0.2` does not, since `0.2 < 3 · 0.1`. -/

/-- The three mutations at the example site. -/
noncomputable def siteScores : Fin 3 → ℝ := ![2 / 5, 1 / 5, 1 / 20]

example : siteEscape univ siteScores = 13 / 20 := by
  rw [siteEscape, Fin.sum_univ_three]
  norm_num [siteScores]

example : SiteRetained (13 / 20) (1 / 10) := by
  constructor <;> norm_num

example : ¬ SiteRetained (1 / 5) (1 / 10) := by
  rintro ⟨-, h⟩
  norm_num at h

/-- A site below the absolute floor fails the filter whatever the median. -/
example : ¬ SiteRetained (1 / 1000) 0 := by
  rintro ⟨h, -⟩
  norm_num at h

/-- A retained site has a positive escape score. -/
example {s m : ℝ} (h : SiteRetained s m) : 0 < s :=
  siteRetained_pos h

/-! ### General properties -/

/-- Nonnegative counts give a nonnegative escape score. -/
example {F nAb NAb nRef NRef : ℝ} (hF : 0 ≤ F) (h1 : 0 ≤ nAb) (h2 : 0 ≤ NAb) (h3 : 0 ≤ nRef)
    (h4 : 0 ≤ NRef) : 0 ≤ escapeScore F nAb NAb nRef NRef :=
  escapeScore_nonneg hF h1 h2 h3 h4

/-- Every truncated escape score lies in `[0, 1]`. -/
example (F nAb NAb nRef NRef : ℝ) : truncatedEscapeScore F nAb NAb nRef NRef ≤ 1 :=
  (truncatedEscapeScore_mem_Icc F nAb NAb nRef NRef).2

/-- A site with no scored mutation has site-level escape `0`, so it fails the filter. -/
example : ¬ SiteRetained (siteEscape (∅ : Finset (Fin 3)) siteScores) 0 := by
  rw [siteEscape_empty]
  rintro ⟨h, -⟩
  norm_num at h

end DomainsTest.Biology.Immunology.AntibodyEscapeScore
