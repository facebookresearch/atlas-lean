/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.StableInversionDigitWordFibers
public meta import MathlibExt.Combinatorics.Words.StableInversionDigitWordFibers

open InversionDigits
#guard digit (fun i : Fin 3 => if i.val=0 then 2 else 1) 2 == 1
