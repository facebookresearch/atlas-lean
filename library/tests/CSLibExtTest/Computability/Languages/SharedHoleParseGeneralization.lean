/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.SharedHoleParseGeneralization
public meta import CSLibExt.Computability.Languages.SharedHoleParseGeneralization

open CommonParse
private def pair (n : Nat) : Tree Nat := .mul (.of n) (.of n)
#guard common (pair 1) (pair 2) ==
  FreeMagma.mul (.of (.inr (.of 1,.of 2))) (.of (.inr (.of 1,.of 2)))
