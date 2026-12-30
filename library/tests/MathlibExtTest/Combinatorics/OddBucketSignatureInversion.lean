/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OddBucketSignatureInversion
import Mathlib.Tactic

/-! # Identification from odd bucket-load probabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random address tables, pp. 64–67; Problem 3.6, frequency moments, pp. 75–76. Vadhan uses random hash addresses and stream frequencies. The iid bucket-parity readout and complete ambiguity criterion are proved here. -/

open MathlibExt.Combinatorics.OddBucketSignatureInversion
namespace OddBucketSignatureInversionTest
-- Two independent addresses hit a quarter-probability bucket oddly with probability 3/8.
example : oddLoad (1/4) 2=3/8 := by norm_num [oddLoad]
end OddBucketSignatureInversionTest
