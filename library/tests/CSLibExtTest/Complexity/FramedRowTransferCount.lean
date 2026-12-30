/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.FramedRowTransferCount
public meta import CSLibExt.Complexity.FramedRowTransferCount

open TileTransfer Cslib.Decidability
private def palette (_ : Bool) : WangTile Bool :=
  { west := true, east := true, north := false, south := false }
#guard ways palette 1 [(true,true),(true,true)] (fun _ => false) (fun _ => false) == 16
#guard ways palette 1 [(false,true)] (fun _ => false) (fun _ => false) == 0
#guard ways palette 0 [] (fun _ => false) (fun _ => true) == 0
