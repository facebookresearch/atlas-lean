/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.PositionalIndex

/-!
# Tests for positional indexes
-/

namespace Cslib.InformationRetrieval

private def documents : TermListCollection 4 ℕ
  | 0 => [7, 1, 7]
  | 1 => []
  | 2 => [9, 1]
  | _ => [7, 7]

example : documents.positionalIndex 7 = [(1, [1, 3]), (4, [1, 2])] := by decide
example : (documents.positionalIndex 1).map Prod.fst = [1, 3] := by decide
example : ((documents.positionalIndex 7).map fun entry => entry.2.length).sum = 4 := by
  rw [TermListCollection.sum_lengths_positionalIndex]
  decide
example : documents.positionalIndex 8 = [] := by decide
example : (D : TermListCollection 0 ℕ) → D.positionalIndex 7 = [] := fun _ => rfl

end Cslib.InformationRetrieval
