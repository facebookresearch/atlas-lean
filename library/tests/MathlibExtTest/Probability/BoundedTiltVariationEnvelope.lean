/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BoundedTiltVariationEnvelope
import Mathlib.Tactic

/-! # Sharp variation under bounded reweighting

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan gives the half-norm description of statistical distance. The sharp finite-law reweighting envelope and its attaining distribution are derived here. -/

open MathlibExt.Probability.BoundedTiltVariationEnvelope Finset
namespace BoundedTiltVariationEnvelopeTest
-- Tilting weights 1 and 4 against masses 2/3 and 1/3 gives masses 1/3 and 2/3.
-- The bound (2-1)/(2+1) is attained, not just approached in a limit.
private noncomputable def p (i : Bool) : ℝ := if i then 1/3 else 2/3
private def w (i : Bool) : ℝ := if i then 4 else 1
example : variation p w = 1/3 := by norm_num [variation,p,w,Fintype.sum_bool]
end BoundedTiltVariationEnvelopeTest
