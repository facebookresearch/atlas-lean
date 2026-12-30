/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Alignments

/-!
# The first two one-label coefficient lists

Slot 2 has matching signs and slot 3 has opposite signs. Both base slots
cancel in the odd part.
-/

namespace MathlibExt.NielsenLengths.Alignments

example : packet .even .fresh .fresh = [(2,0), (2,1), (-1,2), (-1,3)] := by decide +kernel

example : packet .odd .fresh .fresh = [(0,0), (0,1), (-1,2), (1,3)] := by decide +kernel

example : word (2,2) 3 =
    [((0,true),(1,false)),((0,false),(3,true))] := by decide +kernel

example : placed (number none (some false) none) (2,true) = (4,true) := by decide +kernel

end MathlibExt.NielsenLengths.Alignments
