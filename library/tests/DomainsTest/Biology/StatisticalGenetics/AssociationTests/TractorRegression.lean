/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.TractorRegression
import Mathlib.Tactic.NormNum

/-!
# Tests for the Tractor local ancestry regression model

For one individual whose two haplotypes come from ancestries `0` and `1` and both carry the risk
allele, each ancestry has dosage one and allele count one, the genotype count is two, the success
probability at zero coefficients is one half, and the association test removes two parameters.
-/

public section

namespace DomainsTest.Biology.StatisticalGenetics.AssociationTests.TractorRegression

open WantedExt.Biology.TractorRegressionWanted

example : ancestryDosage (n := 1) (extra := 0) (fun _ h => h) 0 0 = 1 := by
  decide

example : ancestryDosage (n := 1) (extra := 0) (fun _ h => h) 0 1 = 1 := by
  decide

example : ancestryAlleleCount (n := 1) (extra := 0) (fun _ h => h) (fun _ _ => true) 0 0 = 1 := by
  decide

example : ancestryAlleleCount (n := 1) (extra := 0) (fun _ h => h) (fun _ _ => true) 0 1 = 1 := by
  decide

example : genotypeAlleleCount (n := 1) (fun _ _ => true) 0 = 2 := by
  decide

example : (tractorRegression 1 0 0 (fun _ h => h) (fun _ _ => true)
    (fun _ j => j.elim0)).successProbability 0 0 = 1 / 2 := by
  simp [tractorRegression, MathlibExt.Probability.Statistics.GLM.glmPredictor, Real.sigmoid_zero]

example : (tractorRegression 1 0 0 (fun _ h => h) (fun _ _ => true)
    (fun _ j => j.elim0)).removedParameterCount = 2 :=
  rfl

end DomainsTest.Biology.StatisticalGenetics.AssociationTests.TractorRegression
