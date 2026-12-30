/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.SmallBlocks

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : Small.weight [(7, 3)] 1 1 1 = 0 := by decide

example : Small.weight [(7, 3)] 1 1 0 = 1 := by decide

example : Small.weight [(7, 3), (23, 11)] 2 3 0 = 8 * 24 := by decide

end MathlibExt.NumberTheory.EvenPseudoprimeSum
