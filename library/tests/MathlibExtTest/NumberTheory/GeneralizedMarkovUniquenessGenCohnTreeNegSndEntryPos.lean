/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEntryPos

/-!
# Tests for positivity of the generalized Cohn corner entry

The two continuations of the path to $1/2$ give $1/3$ and $2/3$.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEntryPos

open MetaMathlibExt

example : 0 < (genCohnTree 0 0 [false, false]).2.1 0 0 := by
  exact genCohnTree_neg_snd_entry_pos 0 [false, false] (by decide) (by decide)

example (k : ℕ) : 0 < (genCohnTree k (-k) [false, true]).2.1 0 0 := by
  exact genCohnTree_neg_snd_entry_pos k [false, true] (by decide) (by decide)

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEntryPos
