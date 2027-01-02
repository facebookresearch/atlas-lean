/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.SussmanAnomaly
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Tests for Sussman's anomaly

The examples check the plan of $3$ moves that reaches both goals ($C$ to the table, $B$ onto $C$,
$A$ onto $B$), and show that along every plan that keeps $A$ on $B$ from the end of the least plan
for $A$ on $B$, block $B$ stays on the table, and along every plan that keeps $B$ on $C$ from the
end of the least plan for $B$ on $C$, block $A$ stays on the table. The first example checks one
plan. The other two are conditional: they assume a plan of legal moves that keeps the first goal in
every state.
-/

namespace Cslib.Planning.SussmanAnomaly

open MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

/-- From the start, putting $C$ on the table, then $B$ on $C$, then $A$ on $B$ is a plan of $3$
moves. -/
example : List.IsChain Move [sussmanStart, ![none, none, none], ![none, some 2, none],
    ![some 1, some 2, none]] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  unfold Move Clear
  decide +kernel

/-- From $A$ on $B$ with $B$ and $C$ on the table, along every plan that keeps $A$ on $B$, block
$B$ stays on the table. -/
example (q : List (State 3)) (hc : List.IsChain Move (![some 1, none, none] :: q))
    (hq : ∀ u ∈ ![some 1, none, none] :: q, u 0 = some 1) :
    ∀ u ∈ ![some 1, none, none] :: q, u 1 = none := fun u hu =>
  protected_column _ q hc 0 1 hq 1 Relation.ReflTransGen.refl u hu

/-- From $B$ on $C$ and $C$ on $A$, along every plan that keeps $B$ on $C$, block $A$ stays on the
table. -/
example (q : List (State 3)) (hc : List.IsChain Move (![none, some 2, some 0] :: q))
    (hq : ∀ u ∈ ![none, some 2, some 0] :: q, u 1 = some 2) :
    ∀ u ∈ ![none, some 2, some 0] :: q, u 0 = none := fun u hu =>
  protected_column _ q hc 1 2 hq 0 (Relation.ReflTransGen.single rfl) u hu

end Cslib.Planning.SussmanAnomaly
