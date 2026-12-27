/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AnchoredDirectedTour
public meta import MathlibExt.Combinatorics.AnchoredDirectedTour

open AnchoredTour
private def d (i j : ZMod 3) := if j = i+1 then 2 else 9
#guard cost d (Equiv.refl (ZMod 3)) == 6
#guard shift (Equiv.refl (ZMod 3)) 2 0 == 2
example := canonical d (Equiv.refl _) 1
