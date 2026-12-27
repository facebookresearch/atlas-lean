/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.SignedXorCertificateFold
public meta import MathlibExt.Complexity.SignedXorCertificateFold

open SignedParity
private def v (x b : Bool) (u : Nat) := x==b && u==0
#guard check v [true,false] [(true,0),(false,0)]
#guard !(check v [true,false] [(true,0)])
#guard !(check v [true] [(false,0)])
#guard parity [true,false,true] == false
