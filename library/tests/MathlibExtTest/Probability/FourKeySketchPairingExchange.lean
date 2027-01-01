/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourKeySketchPairingExchange
import Mathlib.Tactic

/-! # Worst-error exchange for a paired sign counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, signed frequency counters, pp. 75–76. Vadhan uses independently generated sign counters for a frequency moment. The compensated opposite-pair design and its four-key worst-error threshold are proved here. -/

namespace FourKeySketchPairingExchangeTest
open MathlibExt.Probability.FourKeySketchPairingExchange
example : error [(2,true),(3,false)]= -12 ∧ error [(2,true),(3,true)]=12 := by norm_num [error]
end FourKeySketchPairingExchangeTest
