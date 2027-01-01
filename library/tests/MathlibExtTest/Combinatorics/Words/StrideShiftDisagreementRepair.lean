/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.StrideShiftDisagreementRepair
public meta import MathlibExt.Combinatorics.Words.StrideShiftDisagreementRepair

open StrideRepair
private def w (_ : Unit) (i : Fin 3) := decide (i.val=1)
#guard miss w 1 == 2
#guard bill w (fun _ => false) == 1
#guard (Finset.univ : Finset (Fin 3)).sum (miss w) == 4
#guard miss w 0 == 0
