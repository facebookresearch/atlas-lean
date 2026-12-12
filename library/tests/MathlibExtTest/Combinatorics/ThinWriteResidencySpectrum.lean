/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ThinWriteResidencySpectrum
import Mathlib.Tactic

/-! # Tagged-key load calibration from thinned writes

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan
describes dictionary storage by hash address. The retention curve assumes uniform relative write
rank and independent thinning; the inversion for its coefficients and the identification are proved
in the main file. -/

open MathlibExt.Combinatorics.ThinWriteResidencySpectrum
namespace ThinWriteResidencySpectrumTest
-- With one competitor retained surely, the tagged key wins half of the two possible orders.
example : live 1 0=1/2 := by norm_num [live,Finset.sum_range_succ]
end ThinWriteResidencySpectrumTest
