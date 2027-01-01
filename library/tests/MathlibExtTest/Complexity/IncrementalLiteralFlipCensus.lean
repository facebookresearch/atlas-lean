/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.IncrementalLiteralFlipCensus
public meta import MathlibExt.Complexity.IncrementalLiteralFlipCensus

open LiteralCensus
private def state := (fun _ : Nat => false,[([(0,false),(0,false),(0,true)],2),([],0)])
#guard ((update state 0).2.map Prod.snd) == [1,0]
#guard (((update state 0 |> fun s => update s 0).2).map Prod.snd) == [2,0]
