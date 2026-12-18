/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticComplexityIsTheta
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Growth tests for the meta-automatic factor complexities

Both concrete meta-automatic sequences have factor complexities tending to infinity.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Proposition 34 (`jis-2026-26.4.1-prop-34`).
-/

namespace MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticComplexityIsTheta

open Filter MetaMathlibExt

example : Tendsto (fun n : ℕ => (wordFactorComplexity metaAutomaticOne n : ℝ)) atTop atTop := by
  have h := metaAutomatic_complexity_isTheta.1.tendsto_norm_atTop_iff
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.norm_natCast] using h.mpr
    (by simpa only [Function.comp_def, Real.norm_natCast] using hnat)

example : Tendsto (fun n : ℕ => (wordFactorComplexity metaAutomaticTwo n : ℝ)) atTop atTop := by
  have h := metaAutomatic_complexity_isTheta.2.tendsto_norm_atTop_iff
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.norm_natCast] using h.mpr
    (by simpa only [Function.comp_def, Real.norm_natCast] using hnat)

end MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesMetaAutomaticComplexityIsTheta
