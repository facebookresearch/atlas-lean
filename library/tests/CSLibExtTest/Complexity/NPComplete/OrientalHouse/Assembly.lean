/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Assembly

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- Subdivide one side of a two-corner cycle. The unmarked step remains direct.
private def labels : Orbit.OrderLabels (Equiv.swap false true) (fun _ : Unit => false) 1 where
  label _ := ()
  atMark _ := rfl
  past _ := rfl
  same _ _ := rfl

example : labels.insertPair (.inl false) = .inr (.inl ()) ∧
    labels.insertPair (.inr (.inl ())) = .inr (.inr ()) ∧
    labels.insertPair (.inr (.inr ())) = .inl true ∧
    labels.insertPair (.inl true) = .inl false := by decide
