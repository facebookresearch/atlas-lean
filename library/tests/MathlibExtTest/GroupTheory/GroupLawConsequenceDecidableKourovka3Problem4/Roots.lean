/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Roots

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

example : bin (-5) ≠ 0 := bin_ne (by decide)

example (u : Bit fun _ => 0) : u.val (bin 6) = 0 :=
  u.value (by decide)

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
