/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.BinaryParseWeightGaugeIdentification
public meta import CSLibExt.Computability.Languages.BinaryParseWeightGaugeIdentification

open ParseGauge FreeMagma
private def t : FreeMagma Bool := .mul (.of true) (.of false)
-- One step of a context: `true` puts the sibling on the right of the current tree.
private def step (s : FreeMagma Bool) (e : Bool × FreeMagma Bool) : FreeMagma Bool :=
  if e.1 then .mul s e.2 else .mul e.2 s
#guard (run id Bool.and (fun _ => 2) (fun _ _ => 3) t).2 == 12
#guard (run id Bool.and (fun _ => 2) (fun _ _ => 3) ([(true,t)].foldl step t)).2 == 432
private def factor (b : Bool) : Rat := if b then 2 else 1
private def weight (b c : Bool) := factor (b && c)/(factor b*factor c)
#guard (run id Bool.and factor weight t).2 == 1
#guard (run id Bool.and factor weight (.mul (.of true) (.of true))).2 == 2
#guard (run id Bool.and factor weight ([(false,.of false)].foldl step (.of true))).2 == 1
