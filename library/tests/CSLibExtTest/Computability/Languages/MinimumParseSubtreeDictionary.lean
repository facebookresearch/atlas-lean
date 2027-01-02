/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.MinimumParseSubtreeDictionary
public meta import CSLibExt.Computability.Languages.MinimumParseSubtreeDictionary

open ParseDirectory (nodes)
#guard (nodes (.fork (.leaf true) (.leaf true))).card == 2
#guard (nodes (.fork (.leaf false) (.leaf true))).card == 3
