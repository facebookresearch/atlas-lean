/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GuardedArrayBlocks
public meta import CSLibExt.Computability.Machines.GuardedArrayBlocks

open ArrayBlock
private def z := source 3 [.right,.put (some true),.left,.jump 7,.output false] 0 (fun _ => none)
#guard z.1 == Sum.inl 7 && z.2.1 == 0 && z.2.2 1 == some true
#guard (source 1 [.output false,.right] 2 (fun _ => none)).1 == Sum.inr false
