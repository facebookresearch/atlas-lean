/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SharedRoleMessageAlphabet
public meta import CSLibExt.Complexity.BooleanFunctions.SharedRoleMessageAlphabet

open RoleCode
#guard (profile (fun i j : Bool => i && !j) true).1 false
#guard !(profile (fun i j : Bool => i && !j) true).2 false
