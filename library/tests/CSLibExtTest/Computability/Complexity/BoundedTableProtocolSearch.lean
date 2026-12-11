/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BoundedTableProtocolSearch
public meta import CSLibExt.Computability.Complexity.BoundedTableProtocolSearch

open TableProtocol
#guard !(check (· ^^ ·) 1 {true,false} {true,false})
#guard check (· ^^ ·) 2 {true,false} {true,false}
#guard check (· && ·) 0 {} {true,false}
