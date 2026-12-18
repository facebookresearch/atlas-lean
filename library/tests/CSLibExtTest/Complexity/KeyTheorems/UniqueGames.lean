/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.UniqueGames

namespace MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture

/-- The empty edge list is a unique game for every number of labels and of vertices. -/
example (n V : ℕ) : IsUniqueGame n V [] := by
  simp [IsUniqueGame]

/-- One edge from vertex `0` to vertex `1` whose bijection swaps the labels `0` and `1`. -/
example : IsUniqueGame 2 2 [(0, 1, [1, 0])] := by
  unfold IsUniqueGame
  decide

/-- A list with a repeated entry lists no bijection. -/
example : ¬ IsUniqueGame 2 2 [(0, 1, [0, 0])] := by
  unfold IsUniqueGame
  decide

/-- A list of the wrong length lists no bijection of the label set. -/
example : ¬ IsUniqueGame 3 2 [(0, 1, [1, 0])] := by
  unfold IsUniqueGame
  decide

/-- An endpoint index must name a vertex. -/
example : ¬ IsUniqueGame 1 1 [(0, 1, [0])] := by
  unfold IsUniqueGame
  decide

end MetaMathlibExt.Complexity.KeyTheorems.UniqueGamesConjecture
