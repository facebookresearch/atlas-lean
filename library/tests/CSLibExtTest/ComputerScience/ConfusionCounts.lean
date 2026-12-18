/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ConfusionCounts

/-!
# Confusion-count tests

A six-record sample covers all four truth/decision cells, including repeated records.
Its unequal error counts and unequal nonnegative costs distinguish false positives from
false negatives: the error rate is `1/2` and the mean cost for costs `2` and `5` is `3/2`.
-/

namespace CSLibExtTest.ComputerScience.ConfusionCounts

open CSLibExt.MachineLearning (confusionCount empiricalRisk_eq_confusion_counts)
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk)
open MathlibExt.Probability.Decision.BinaryCostAdapter (binaryCost)

private def sample : Fin 6 → Bool × Bool :=
  ![(false, false), (false, false), (true, true), (true, false), (true, false), (false, true)]

private theorem sample_counts : confusionCount id sample false false = 2 ∧
    confusionCount id sample true true = 1 ∧
    confusionCount id sample false true = 2 ∧
    confusionCount id sample true false = 1 := by
  decide

example : empiricalRisk (fun f z =>
      (Cslib.MachineLearning.BayesClassifier.zeroOneLoss z.2 (f z.1)).toReal) sample id =
        (1 / 2 : ℝ) ∧
    empiricalRisk (fun f z => binaryCost 0 5 2 0 (f z.1) z.2) sample id = (3 / 2 : ℝ) := by
  have h := empiricalRisk_eq_confusion_counts id sample 2 5 (by norm_num) (by norm_num)
  norm_num [sample_counts.2.2.1, sample_counts.2.2.2] at h
  exact h

end CSLibExtTest.ComputerScience.ConfusionCounts
