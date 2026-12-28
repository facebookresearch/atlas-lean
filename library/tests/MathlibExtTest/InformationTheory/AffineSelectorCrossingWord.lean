/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AffineSelectorCrossingWord
import Mathlib.Tactic

/-! # Changing selector odds across polynomial evaluation addresses

Vadhan forms codewords by evaluating polynomials over finite fields. The real two-word selector
and its moment observations are derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§5.1, Construction 5.14, p.
139)][vadhan2012pseudorandomness]. -/

namespace AffineSelectorCrossingWordTest
open MathlibExt.InformationTheory.AffineSelectorCrossingWord Polynomial

example : readout 0 2 (C 3) (C 1) 1 = readout 0 2 (C 3+2*X) (C (-1)) 1 := by
  norm_num [readout]

end AffineSelectorCrossingWordTest
