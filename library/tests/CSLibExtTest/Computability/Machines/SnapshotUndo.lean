/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.SnapshotUndo
public meta import CSLibExt.Computability.Machines.SnapshotUndo

open SnapshotUndo
private def watch (ops : List (Op Nat)) :=
  (ops.foldlM (fun x op => step op x) (0,fun _ => 1,[])).map fun x => (x.1,x.2.1 0,x.2.1 1)
#guard watch [.save,.write 2,.write 3,.save,.right,.write 4,.restore] == some (1,3,1)
#guard watch [.save,.write 2,.write 3,.save,.right,.write 4,.restore,.restore] == some (1,1,1)
#guard watch [.write 0,.restore] == none
#guard watch [.save,.restore,.restore] == none
