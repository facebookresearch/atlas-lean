/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

import MathlibExt.GroupTheory.NielsenLengths.Relabel

/-!
# Reduced image verification with nonzero witnesses

Use the identity signed permutation both on an inverse pair of moves and
on a nontrivial move. Also test a substitution with repeated indices.
-/

namespace MathlibExt.NielsenLengths.Relabel

example : verify (Odd.decode 4 702) 0 43210 = true := by decide +kernel
example : verify (Odd.decode 4 2) 0 43210 = false := by decide +kernel
example : verify [] 0 43211 = false := by decide +kernel

end MathlibExt.NielsenLengths.Relabel
