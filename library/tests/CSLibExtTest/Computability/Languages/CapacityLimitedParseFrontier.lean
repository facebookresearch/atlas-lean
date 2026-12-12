/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.CapacityLimitedParseFrontier
public meta import CSLibExt.Computability.Languages.CapacityLimitedParseFrontier

open ParseCapacity ParseDirectory.Tree
private def t := fork (fork (leaf 0) (leaf 2)) (leaf 1)
#guard stop 2 t == .fork .tip .tip
#guard stop 3 t == .tip
#guard overflow 1 t == 2
example : ¬∃ c,Legal 1 t c := fun h => (by decide : ¬largest t≤1) ((minimum 1 t).1.mp h)
