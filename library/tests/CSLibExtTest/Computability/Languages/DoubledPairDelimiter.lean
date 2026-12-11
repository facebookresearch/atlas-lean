/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.DoubledPairDelimiter
public meta import CSLibExt.Computability.Languages.DoubledPairDelimiter

open DoubledPair
#guard decode [false,true] == some ([],[])
#guard decode [true,true,false,true,false,false] == some ([true],[false])
#guard decode [false,false] == none
#guard decode [true,false] == none
#guard decode [false,true,false,true] == none
#guard decode [false,true,true] == none
