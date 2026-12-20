/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.VariableRingCovers
public meta import MathlibExt.Combinatorics.VariableRingCovers

open VariableRing

#guard destination (finRotate 4) (fun _ => true) 3 == 0
#guard destination (finRotate 4) (fun _ => false) 3 == 3
#guard !decide (Function.Injective (destination (finRotate 3) (fun x => x == 0)))
#guard decide (Function.Injective (destination (finRotate 3) (fun _ => true)))
example (n : Nat) :
    (Finset.univ.filter fun m : Fin (n+1) → Bool =>
      Function.Injective (destination (finRotate (n+1)) m)).card = 2 := by
  rw [masks]; have h : (fun _ : Fin (n+1) => false) ≠ (fun _ => true) := by
    intro h; have := congrFun h 0; contradiction
  simp [h]

#guard edgeMap 2 (fun _ => false) (some 0) == none
#guard edgeMap 2 (fun _ => true) (some 0) == some 1
#guard edgeMap 2 (fun _ => false) (some 2) == some 2
#guard edgeMap 2 (fun _ => true) (some 2) == none
#guard edgeMap 2 (fun _ => true) none == some 0
