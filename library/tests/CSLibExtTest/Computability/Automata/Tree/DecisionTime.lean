/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Computability.Automata.Tree.EmptinessTime
import all CSLibExt.Computability.Automata.Tree.MembershipTime
import all CSLibExt.Computability.Automata.Tree.DeterministicMembershipTime

/-!
# Tests for the programs that decide emptiness and membership for tree automata

Each program is run on the words of a small automaton, and of a term where it needs one. The
automata have one state `0`, which is final, and the symbols `a`, a constant with number `0`, and
`g`, a unary symbol with number `1`.
-/

namespace CSLibExtTest.Computability.Automata.Tree.DecisionTime

open Cslib.Decidability Cslib.Decidability.RAMCmd Cslib.Automata

/-- Whether the machine program made from `c` has halted on the input words `w` after `t` steps,
and its accumulator. -/
private def result (c : RAMCmd) (w : List ℕ) (t : ℕ) : Bool × ℕ :=
  let prog := (seq (relocate 16) c).compile 0 ++ [.load (.dir 15)]
  let s := ramExecN prog t (ramInit (w.length :: w))
  (decide (prog.length ≤ s.pc), s.acc)

/-- The rules `a → 0` and `g(0) → 0`. -/
private def both : List ℕ := [2, 1, 1, 0, 2, 0, 0, 0, 1, 1, 0, 0]

/-- The rule `a → 0` alone. -/
private def onlyConstant : List ℕ := [2, 1, 1, 0, 1, 0, 0, 0]

/-- The rule `g(0) → 0` alone. -/
private def onlyUnary : List ℕ := [2, 1, 1, 0, 1, 1, 1, 0, 0]

-- Some term reaches the state `0` with the rule `a → 0`, but none with `g(0) → 0` alone.
example : result EmptinessTime.markAndCheck onlyConstant 520 = (true, 0) := by decide +kernel
example : result EmptinessTime.markAndCheck onlyUnary 520 = (true, 1) := by decide +kernel

-- The term `g(a)` is accepted with both rules, but not with `a → 0` alone.
example : result MembershipTime.decideMembership (both ++ [1, 1, 0, 0]) 800 = (true, 1) := by
  decide +kernel
example : result MembershipTime.decideMembership (onlyConstant ++ [1, 1, 0, 0]) 700 =
    (true, 0) := by
  decide +kernel
example : result DeterministicMembershipTime.decideMembership (both ++ [1, 1, 0, 0]) 700 =
    (true, 1) := by
  decide +kernel
example : result DeterministicMembershipTime.decideMembership (onlyConstant ++ [1, 1, 0, 0]) 700 =
    (true, 0) := by
  decide +kernel

end CSLibExtTest.Computability.Automata.Tree.DecisionTime
