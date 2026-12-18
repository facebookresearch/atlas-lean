/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Moves

/-! A zero-price loop is legal, but shortening need not keep its occurrences. -/

namespace Cslib.Algorithms.Lean.StackerCrane.TestsMoves
open MetaMathlibExt.Complexity.NPComplete.StackerCrane

private abbrev M : Catalog := [(0,0,0),(0,1,2)]
example : ∃ q : List (Fin 2), Walk M 0 1 q ∧ q.Nodup ∧ charge M q ≤ 2 :=
  shorten (M := M) (s := 0) (t := 1) (c := ([0,0,1] : List (Fin 2))) (by rfl)

end Cslib.Algorithms.Lean.StackerCrane.TestsMoves
