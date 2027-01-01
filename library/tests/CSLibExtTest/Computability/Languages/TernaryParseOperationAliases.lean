/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TernaryParseOperationAliases
public meta import CSLibExt.Computability.Languages.TernaryParseOperationAliases

open TernaryOp
example : Same Bool.xor (fun x y => !(x ^^ y)) := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
