/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.MinimumSharedParseDirectory
public meta import CSLibExt.Computability.Languages.MinimumSharedParseDirectory

open ParseDirectory Tree
private def x := fork (leaf true) (leaf false)
#guard (store (fork x x) []).length == 4
#guard (nodes (fork (leaf true) (leaf true))).card == 2
#guard expand [.join 0 0,.terminal true] == some [fork (leaf true) (leaf true),leaf true]
#guard expand ([.join 0 0] : List (Entry Bool)) == none
