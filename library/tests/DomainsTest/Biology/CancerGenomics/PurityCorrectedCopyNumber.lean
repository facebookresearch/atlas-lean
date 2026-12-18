/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.PurityCorrectedCopyNumber
import Mathlib.Tactic.NormNum

/-! Tests for the purity-corrected copy number: the inversion and the corrected ratio at
purity `1/2` and ploidy `3`, the contraction factor, the diploid and pure cases, and a ploidy at
which the `τ = 2` form `R / α - 2 (1 - α) / (α τ)` is not the corrected ratio. -/

namespace DomainsTest.Biology.CancerGenomics.PurityCorrectedCopyNumber

open MathlibExt.Biology.CancerGenomics.Absolute
  Domains.Biology.CancerGenomics.PurityCorrectedCopyNumber

/-! ### Purity `1/2`, ploidy `3` (`D = 5/2`) -/

/-- A four-copy locus is observed at `R = 3 / (5/2) = 6/5`. -/
example : copyRatio (1 / 2) 3 4 = 6 / 5 := by norm_num [copyRatio, mixCopy]

/-- The inversion recovers `q = 4` from `R = 6/5`: `(5/2) (6/5) / (1/2) - 1 / (1/2) = 4`. -/
example : mixCopy (1 / 2) 3 * (6 / 5) / (1 / 2) - 2 * (1 - 1 / 2) / (1 / 2) = 4 := by
  norm_num [mixCopy]

/-- The inversion clause of the theorem at the same locus (the hypotheses are satisfiable). -/
example : ((4 : ℕ) : ℝ) =
    mixCopy (1 / 2) 3 * copyRatio (1 / 2) 3 (4 : ℕ) / (1 / 2) - 2 * (1 - 1 / 2) / (1 / 2) :=
  (copyRatio_purity_correction (α := 1 / 2) (τ := 3) (by norm_num) (by norm_num)
    (by norm_num)).1.2.2 4

/-- The corrected ratio is `q / τ = 4 / 3`. -/
example : (mixCopy (1 / 2) 3 * copyRatio (1 / 2) 3 4 - 2 * (1 - 1 / 2)) / (1 / 2 * 3) =
    4 / 3 := by
  norm_num [copyRatio, mixCopy]

/-- The slope of the correction is `D / (α τ) = 5/3`, and the contraction factor
`α τ / D = 3/5`. -/
example : mixCopy (1 / 2) 3 / (1 / 2 * 3) = 5 / 3 := by norm_num [mixCopy]

example : 1 / 2 * 3 / mixCopy (1 / 2) 3 = 3 / 5 := by norm_num [mixCopy]

/-! ### The diploid and pure cases -/

/-- A diploid tumour of purity `1/2`: `D = τ = 2`, from the last clause of the theorem. -/
example : mixCopy (1 / 2) 2 = 2 :=
  ((copyRatio_purity_correction (α := 1 / 2) (τ := 2) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2 (Or.inl rfl)).1

/-- A pure tumour observes the corrected ratio: `R = q / τ` at `α = 1`. -/
example : copyRatio 1 3 4 = 4 / 3 := by norm_num [copyRatio, mixCopy]

/-! ### The `τ = 2` form off the diploid case

Purity `1/2`, ploidy `4` and copy number `4` give `D = 3`, `R = 1` and corrected ratio
`q / τ = 1`, while `R / α - 2 (1 - α) / (α τ) = 3/2`. -/

example : copyRatio (1 / 2) 4 4 = 1 := by norm_num [copyRatio, mixCopy]

example : (mixCopy (1 / 2) 4 * copyRatio (1 / 2) 4 4 - 2 * (1 - 1 / 2)) / (1 / 2 * 4) = 1 := by
  norm_num [copyRatio, mixCopy]

example : copyRatio (1 / 2) 4 4 / (1 / 2) - 2 * (1 - 1 / 2) / (1 / 2 * 4) = 3 / 2 := by
  norm_num [copyRatio, mixCopy]

end DomainsTest.Biology.CancerGenomics.PurityCorrectedCopyNumber
