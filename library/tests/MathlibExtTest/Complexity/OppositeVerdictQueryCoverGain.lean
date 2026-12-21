/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.OppositeVerdictQueryCoverGain
public meta import MathlibExt.Complexity.OppositeVerdictQueryCoverGain

open QueryGain
private def W : Finset (Fin 3) := Finset.univ
private def label (x : Fin 3) := decide (x=2)
private def q (b : Bool) (x : Fin 3) := if b then label x else decide (x=0)
#guard (conflicts W label q ∅).card == 2
#guard gain W label q ∅ true == 2
#guard gain W label q {false} true == 1
