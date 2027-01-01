/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.LDContrast

/-!
# Tests for composite linkage disequilibrium and the LD contrast test

The composite linkage disequilibrium of a genotype under random union of gametes is the gametic
linkage disequilibrium; the LD contrast statistic takes the stated value, is nonnegative, and
vanishes exactly when the two composite-LD estimates agree.
-/

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.LDContrast
open MathlibExt.Biology.StatisticalGenetics.DominanceLD

-- Under random union of gametes the composite LD is the gametic LD.
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : RandomUnion P) :
    cld (∫ ω, (G.x1 ω * G.y1 ω + G.x2 ω * G.y2 ω) / 2 ∂P)
      (∫ ω, (G.x1 ω * G.y2 ω + G.x2 ω * G.y1 ω) / 2 ∂P) G.freqA G.freqB = G.ldD :=
  (cld_randomUnion_eq_ldD G).2

-- Allele frequencies 1/2 and same-gamete and different-gamete frequencies 0.3: the composite
-- linkage disequilibrium is 0.1.
example : cld 0.3 0.3 0.5 0.5 = 0.1 := by
  rw [cld_eq]
  norm_num

-- Equal composite LD in cases and controls gives a zero statistic.
example (c : ℝ) (v₁ v₂ : {x : ℝ // 0 < x}) : ldContrastStat c c v₁ v₂ = 0 :=
  (ldContrastStat_eq_zero_iff c c v₁ v₂).mpr rfl

-- A contrast of 0.1 with variances 0.01 and 0.03 gives the statistic 0.25.
example : ldContrastStat 0.3 0.2 ⟨0.01, by norm_num⟩ ⟨0.03, by norm_num⟩ = 0.25 := by
  rw [ldContrastStat_eq]
  norm_num

-- The statistic is nonnegative, here for a negative contrast.
example : 0 ≤ ldContrastStat 0.2 0.5 ⟨0.02, by norm_num⟩ ⟨0.02, by norm_num⟩ :=
  ldContrastStat_nonneg _ _ _ _
