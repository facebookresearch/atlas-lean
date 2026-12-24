/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FlatRectangleEntryInversion
import Mathlib.Tactic

/-! # Inverting two flat-source averages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources and Lemma 6.10, pp. 173–174; §8.2.4, two independent sources, p. 302. Vadhan describes flat sources and two independent source blocks. The sharp inverse inequality is for arbitrary real score tables and is proved here. -/

open MathlibExt.Probability.FlatRectangleEntryInversion
namespace FlatRectangleEntryInversionTest
-- The one-point rectangle detects an exceptional entry of the real score table.
example : rectangle (fun i j : Bool ↦ if i && j then 3 else -1) {true} {true}=3 := by
  norm_num [rectangle]
end FlatRectangleEntryInversionTest
