/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.ProximityQueryMatch

namespace Cslib.InformationRetrieval

private def exampleCollection : TermListCollection 1 ℕ := fun _ => [2, 0, 1]

-- Reverse order at distance exactly two.
example : exampleCollection.matchesProximityQuery 1 2 2 0 := by
  unfold TermListCollection.matchesProximityQuery
  decide

example : ¬ exampleCollection.matchesProximityQuery 1 2 1 0 := by
  unfold TermListCollection.matchesProximityQuery
  decide

-- A single occurrence can supply both positions.
example : TermListCollection.matchesProximityQuery (fun _ => [1] : TermListCollection 1 ℕ)
    1 1 1 0 := by
  unfold TermListCollection.matchesProximityQuery
  decide

example : ¬ TermListCollection.matchesProximityQuery (fun _ => [] : TermListCollection 1 ℕ)
    1 1 1 0 := by
  unfold TermListCollection.matchesProximityQuery
  decide

end Cslib.InformationRetrieval
