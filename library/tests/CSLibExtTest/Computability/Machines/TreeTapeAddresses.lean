/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.TreeTapeAddresses
public meta import CSLibExt.Computability.Machines.TreeTapeAddresses

open TreeTape
#guard cell 9 [false,false] (spine [1,2,3]) == 3
#guard cell 9 [true,false] (spine [1,2,3]) == 9
private def act (_ : Nat) (a : Nat) : Option (Nat × Nat × Option Bool) := some (a,a+1,some true)
#guard (step 9 act (0,[],spine [1,2])).map (fun x => (x.1,x.2.1,cell 9 [] x.2.2)) ==
  some (1,[true],2)
