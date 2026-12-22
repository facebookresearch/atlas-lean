/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetrizedTestTail
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory in
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (a t : ℝ) :
    (μ.prod μ).real {z | t ≤ |z.1-z.2|} ≤ 2 * (μ.prod μ).real {z | t/2 ≤ |z.1-a|} :=
  symmetrized_test_tail (μ.prod μ) Prod.fst Prod.snd
    ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
      (measurePreserving_fst (μ := μ) (ν := μ)).map_eq.trans
        (measurePreserving_snd (μ := μ) (ν := μ)).map_eq.symm⟩ a t
