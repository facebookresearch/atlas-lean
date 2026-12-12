/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.UnaryDecoratedParseFibers
public meta import CSLibExt.Computability.Languages.UnaryDecoratedParseFibers

open UnaryFiber
open TreeFrontier (Shape)
private def s := Shape.fork .leaf .leaf
example : Nat.card {p : Parse s // budget p=2}=6 := by
  rw [(census s 2).2]; change (Nat.card (Unit ⊕ Unit ⊕ Unit)+2-1).choose 2=6
  simp; decide
example : Nat.card {p : Parse .leaf // budget p=0}=1 := by
  rw [(census .leaf 0).2]; simp
