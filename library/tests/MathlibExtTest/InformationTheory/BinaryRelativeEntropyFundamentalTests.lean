/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryRelativeEntropyFundamental
import Mathlib.Tactic

/-!
# Tests for the fundamental binary relative-entropy inequality

* The scalar theorem includes the endpoint `q = 1`.
* The event theorem supplies both the divergence inequality and the exponential consequence.
-/

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropyFundamental

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal unitInterval
open MathlibExt.InformationTheory

-- At `q = 1`, the logarithmic term is zero for every `p`.
example (p : unitInterval) :
    ENNReal.ofReal ((p : ℝ) * log (1 / ((1 : unitInterval) : ℝ))) ≤
      binaryRelativeEntropy p 1 + ENNReal.ofReal (log 2) :=
  ofReal_mul_log_inv_le_binaryRelativeEntropy_add_log_two p 1 one_ne_zero

-- A concrete interior pair.
example :
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let q : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    ENNReal.ofReal ((p : ℝ) * log (1 / (q : ℝ))) ≤
      binaryRelativeEntropy p q + ENNReal.ofReal (log 2) := by
  exact ofReal_mul_log_inv_le_binaryRelativeEntropy_add_log_two _ _ (by
    intro h
    have := congrArg Subtype.val h
    norm_num at this)

-- Both clauses of the event theorem in its general probability-measure setting.
example {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    (hQA : 0 < Q.real A) :
    ENNReal.ofReal (P.real A * log (1 / Q.real A)) ≤
        _root_.InformationTheory.klDiv P Q + ENNReal.ofReal (log 2) ∧
      (0 < P.real A →
        (if _root_.InformationTheory.klDiv P Q = ∞ then 0
          else exp (-(((_root_.InformationTheory.klDiv P Q).toReal + log 2) / P.real A))) ≤
            Q.real A) :=
  measureReal_mul_log_inv_le_klDiv_add_log_two P Q hA hQA

end MathlibExtTest.InformationTheory.BinaryRelativeEntropyFundamental
