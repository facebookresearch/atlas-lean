/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalOrbitEvaluationWords
import Mathlib.Tactic

/-! # Polynomial evaluation with unoriented reciprocal symbols

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, univariate root bound, pp. 13–14; §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan bounds agreements of evaluation words by polynomial roots. The reciprocal-orbit observation and its error certificate are proved here. -/

open MathlibExt.InformationTheory.ReciprocalOrbitEvaluationWords
namespace ReciprocalOrbitEvaluationWordsTest
-- Two and one half are indistinguishable, but zero has only one representative.
example : symbol (2:ℚ)=symbol (1/2:ℚ) ∧ symbol (0:ℚ)={0} := by
  norm_num [symbol,Finset.pair_comm]
end ReciprocalOrbitEvaluationWordsTest
