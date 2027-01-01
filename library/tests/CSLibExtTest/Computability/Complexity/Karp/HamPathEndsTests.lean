/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.HamPathEnds
public meta import CSLibExt.Computability.Complexity.Karp.HamPathEnds

/-! Tests for the ends of Sipser's HAMPATH graph. -/

namespace Cslib.Complexity.Karp.HamPathEndsTests

open Cslib.CookLevin Cslib.Logic.LegacyPL

/-- Some small CNF formulas. -/
private def cnfs : List CNF :=
  [[], [[]], [[(0, true)]], [[(0, true)], [(0, false)]], [[(0, true), (1, false)], [(1, true)]],
    [[(2, true), (0, false), (1, true)], [(1, false)], [(2, false), (0, true)]]]

-- No arc enters the source and none leaves the target.
#guard cnfs.all fun φ => (hamEdges φ).all fun e => e.2 != hpT φ.length 0
#guard cnfs.all fun φ => (hamEdges φ).all fun e => e.1 != hpT φ.length (hamVars φ).length

example (φ : CNF) (u : ℕ) : (u, hpT φ.length 0) ∉ hamEdges φ := hamEdges_not_to_source φ u

example : (3 : ℕ) ∈ [2, 0, 1, 3] :=
  mem_of_nodup_of_length (by decide) rfl (by decide) (by decide)

end Cslib.Complexity.Karp.HamPathEndsTests
