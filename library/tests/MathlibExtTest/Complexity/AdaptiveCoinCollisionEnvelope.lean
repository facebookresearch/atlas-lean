/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AdaptiveCoinCollisionEnvelope
public meta import MathlibExt.Complexity.AdaptiveCoinCollisionEnvelope

open CoinEnvelope
private def p (h : List Bool) : ℚ := if h.head?=some true then 3/4 else 1/4
#guard mass p [] [true,true] == 3/16
#guard mass p [] [false,false] == 9/16
#guard ((UnreadCoins.tapes 2).map (mass p [])).sum == 1
