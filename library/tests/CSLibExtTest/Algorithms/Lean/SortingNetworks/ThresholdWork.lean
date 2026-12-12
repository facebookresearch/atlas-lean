/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.SortingNetworks.ThresholdWork
public meta import CSLibExt.Algorithms.Lean.SortingNetworks.ThresholdWork

open NetworkWork Cslib.Algorithms.Lean.SortingNetworks
private def net : Network 3 := [(0,2),(0,1),(1,2)]
private def v (i : Fin 3) : Nat := if i=0 then 5 else if i=1 then 0 else 2
#guard log (· - ·) net v == [3,2,0]
#guard log (fun a b : Bool => (a && !b).toNat) net (Nat.blt 1 ∘ v) == [0,1,0]
#guard log (fun a b : Bool => (a && !b).toNat) net (Nat.blt 3 ∘ v) == [1,0,0]
