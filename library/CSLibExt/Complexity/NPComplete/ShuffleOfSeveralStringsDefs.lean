/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RegularShuffle

/-!
# Shuffle of a list of strings

The several-string and iterated shuffle problems use the same right-nested shuffle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShuffleOfSeveralStrings

/-- The shuffle `u₁ ⧢ u₂ ⧢ ⋯ ⧢ u_k` of the strings of the list, as a language: the
right-nested shuffle of the singleton languages `{uᵢ}`, ending with `{ε}`. -/
def shuffleAll (us : List (List ℕ)) : Language ℕ :=
  us.foldr (fun u L => Cslib.Language.shuffle {u} L) 1

end MetaMathlibExt.Complexity.NPComplete.ShuffleOfSeveralStrings
