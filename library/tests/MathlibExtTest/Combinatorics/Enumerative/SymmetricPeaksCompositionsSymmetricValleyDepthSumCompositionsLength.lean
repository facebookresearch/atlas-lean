/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyDepthSumCompositionsLength

/-!
# Fixed-length symmetric valley depth examples

The total depth formula is applied to nonzero examples with four and five parts and
to a composition size below the required number of parts.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 4(a).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyDepthSumCompositionsLength

open MetaMathlibExt

example :
    ∑ c ∈ Finset.univ.filter (fun c : Composition 6 => c.length = 4),
      symmetricValleyDepthSum c.blocks = 2 :=
  (symmetricValleyDepthSum_compositions_length 6 4 (by decide)).trans (by decide)

example :
    ∑ c ∈ Finset.univ.filter (fun c : Composition 8 => c.length = 5),
      symmetricValleyDepthSum c.blocks = 6 :=
  (symmetricValleyDepthSum_compositions_length 8 5 (by decide)).trans (by decide)

example :
    ∑ c ∈ Finset.univ.filter (fun c : Composition 10 => c.length = 4),
      symmetricValleyDepthSum c.blocks = 14 :=
  (symmetricValleyDepthSum_compositions_length 10 4 (by decide)).trans (by decide)

example :
    ∑ c ∈ Finset.univ.filter (fun c : Composition 3 => c.length = 4),
      symmetricValleyDepthSum c.blocks = 0 :=
  (symmetricValleyDepthSum_compositions_length 3 4 (by decide)).trans (by decide)

end MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyDepthSumCompositionsLength
