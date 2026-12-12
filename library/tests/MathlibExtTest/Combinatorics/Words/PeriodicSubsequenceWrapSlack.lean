/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PeriodicSubsequenceWrapSlack
public meta import MathlibExt.Combinatorics.Words.PeriodicSubsequenceWrapSlack

open WrapSlack
private def pos (i : Fin 3) : Fin 2 := if i=1 then 0 else 1
#guard schedule pos (fun _ => 0) 2 == 1
#guard schedule pos (fun _ => 1) 2 == 4
example : schedule (fun _ : Fin 3 => (0 : Fin 1)) (fun _ => 0) 2=2 := by decide
example : ¬∃ r : Fin 3 → Fin 1,1+(∑ i,wrap r i)≤2 := by decide
