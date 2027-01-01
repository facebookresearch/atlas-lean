/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.AnnotatorAgreement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the agreement of annotators and the best accuracy

* Two comparisons of weight $1/2$ with $p = 1$ and $p = 1/2$: the agreement and the best accuracy
  are both $3/4$.
* With $70\%$ agreement, the best accuracy lies between $7/10$ and $(1 + \sqrt{2/5})/2$, about
  $81.6\%$.

The second example assumes weights $m(x) \ge 0$ of sum $1$, probabilities $p(x) \in [0, 1]$ and an
agreement of $7/10$.
-/

namespace CSLibExtTest.MachineLearning.AnnotatorAgreement

open Cslib.MachineLearning.AnnotatorAgreement
open Cslib.MachineLearning.LanguageModels.AgreementAndAccuracy

/-- Two comparisons of weight $1/2$ with $p = 1$ and $p = 1/2$: the agreement and the best accuracy
are both $3/4$. -/
example : agreement ![(1 : ℝ) / 2, 1 / 2] (labelLaw ![1, 1 / 2]) = 3 / 4 ∧
    bestAccuracy ![(1 : ℝ) / 2, 1 / 2] ![1, 1 / 2] = 3 / 4 := by
  constructor
  · simp only [agreement, MathlibExt.InformationTheory.CollisionSeedObstruction.collision,
      labelLaw, Fin.sum_univ_two, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [bestAccuracy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- With $70\%$ agreement, the best accuracy lies between $7/10$ and $(1 + \sqrt{2/5})/2$. -/
example {X : Type*} [Fintype X] (m p : X → ℝ) (hm : ∀ x, 0 ≤ m x) (hm1 : ∑ x, m x = 1)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hA : agreement m (labelLaw p) = 7 / 10) :
    7 / 10 ≤ bestAccuracy m p ∧ bestAccuracy m p ≤ (1 + √(2 / 5)) / 2 := by
  obtain ⟨-, h1, h2⟩ := agreement_bounds hm hm1 hp
  rw [hA] at h1 h2
  refine ⟨h1, h2.trans_eq ?_⟩
  norm_num

end CSLibExtTest.MachineLearning.AnnotatorAgreement
