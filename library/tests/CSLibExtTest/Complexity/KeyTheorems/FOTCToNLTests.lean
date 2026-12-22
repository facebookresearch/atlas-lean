/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.FOTCToNL

namespace Cslib.Complexity.FOTC.Internal

open Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- `foDepth` counts maximum nested existential quantifier depth.
example : foDepth (.eq 0 1) = 0 := rfl
example : foDepth (.exists (.and (.rel 0 [0, 1]) (.exists (.rel 1 [0, 1])))) = 2 := rfl

-- `varReg` maps quantifier variables, source/target tuples, and outer variables to distinct slots.
example : varReg 2 3 2 (by omega) 0 = rQ 2 3 ⟨1, by omega⟩ := rfl
example : varReg 2 3 2 (by omega) 1 = rQ 2 3 ⟨0, by omega⟩ := rfl
example : varReg 2 3 2 (by omega) 2 = rU 2 3 ⟨0, by omega⟩ := rfl
example : varReg 2 3 2 (by omega) 4 = rV 2 3 ⟨0, by omega⟩ := rfl
example : varReg 2 3 2 (by omega) 6 = rZero 2 3 := rfl

-- End-to-end `mem_NL_of_tcDefinable` on two concrete `FO + TC`-definable ordered-graph classes:
-- (1) graphs with an edge `(0, 0)` (rejecting `n = 0`);
-- (2) graphs containing a directed path from `0` to `n - 1` (accepting `n = 0`).
private def hasSelfLoopAtZero : TCFO := .rel 1 [0, 0]

example : tcEncodings {G : TCOrderedGraph |
    G.2.length = G.1 * G.1 ∧
    if h : 0 < G.1 then tcSat G h hasSelfLoopAtZero else False} ∈ NL :=
  mem_NL_of_tcDefinable ⟨hasSelfLoopAtZero, false, fun G hG => by simp [hG]⟩

private def hasMinToMaxPath : TCFO :=
  .exists (.exists (.and (.not (.exists (.rel 0 [0, 2])))
    (.and (.not (.exists (.rel 0 [1, 0])))
      (.tc (.rel 1 [0, 1]) [1] [0]))))

example : tcEncodings {G : TCOrderedGraph |
    G.2.length = G.1 * G.1 ∧
    if h : 0 < G.1 then tcSat G h hasMinToMaxPath else True} ∈ NL :=
  mem_NL_of_tcDefinable ⟨hasMinToMaxPath, true, fun G hG => by simp [hG]⟩

end Cslib.Complexity.FOTC.Internal
