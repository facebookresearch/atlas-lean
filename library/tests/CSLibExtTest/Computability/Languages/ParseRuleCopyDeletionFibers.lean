/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ParseRuleCopyDeletionFibers
public meta import CSLibExt.Computability.Languages.ParseRuleCopyDeletionFibers

open RuleCopies Tree
private def t := fork true (leaf false) (leaf true)
#guard (rules t).count true == 2
example : Nat.card (Decor (fun b => if b then 3 else 2) t)=18 := by
  rw [(deletion (fun b : Bool => if b then 3 else 2) true ∅).1]; decide
example : Nat.card (Decor (fun b => if b then 3 else 2) t)-
    Nat.card (Decor (Function.update (fun b => if b then 3 else 2) true 2) t)=10 := by
  exact ((deletion (fun b : Bool => if b then 3 else 2) true ∅).2.1 t).trans (by decide)
