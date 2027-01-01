/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Extra

/-!
# Disjoint suffixes and the star contribution
-/

namespace MathlibExt.NielsenLengths.Evaluator.Extra

example : correction 370302 =
    [(1,Odd.decode 3 370302), (-1,Odd.decode 2 302), (-1,Odd.decode 2 3702),
      (1,Odd.decode 1 2)] := by decide +kernel

example : correction 20302 = [] := by decide +kernel

example : (starTerms 0 1).length = 16 := by decide +kernel

end MathlibExt.NielsenLengths.Evaluator.Extra
