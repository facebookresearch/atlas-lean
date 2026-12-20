/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.PhraseQueryMatch

/-!
# Tests for phrase queries
-/

namespace Cslib.InformationRetrieval

private def docs : TermListCollection 2 ℕ := fun d => if d = 0 then [1, 2, 2, 3] else []

-- Prefix, interior, last possible start and whole document.
example : docs.matchesPhrase [1, 2] 0 := by decide
example : docs.matchesPhrase [2, 2] 0 := by decide
example : docs.matchesPhrase [2, 3] 0 := by decide
example : docs.matchesPhrase [3] 0 := by decide
example : docs.matchesPhrase [1, 2, 2, 3] 0 := by decide

-- Gaps, wrong order, missing repetitions and an overlong query.
example : ¬ docs.matchesPhrase [1, 2, 3] 0 := by decide
example : ¬ docs.matchesPhrase [3, 2] 0 := by decide
example : ¬ docs.matchesPhrase [2, 2, 2] 0 := by decide
example : ¬ docs.matchesPhrase [1, 2, 2, 3, 4] 0 := by decide

-- Empty queries never match, nor does any phrase in the empty document.
example : ¬ docs.matchesPhrase [] 0 := by decide
example : ¬ docs.matchesPhrase [] 1 := by decide
example : ¬ docs.matchesPhrase [1] 1 := by decide

end Cslib.InformationRetrieval
