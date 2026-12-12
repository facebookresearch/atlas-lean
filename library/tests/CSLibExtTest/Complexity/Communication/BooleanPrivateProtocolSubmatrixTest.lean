/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Communication.BooleanPrivateProtocolSubmatrixTest
public meta import CSLibExt.Complexity.Communication.BooleanPrivateProtocolSubmatrixTest

open PrivateCuts
example (A B : Finset Bool) : Solves (fun _ _ : Bool => true) A B := .leaf true (by simp)
