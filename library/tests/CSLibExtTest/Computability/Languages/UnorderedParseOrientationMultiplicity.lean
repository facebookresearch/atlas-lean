/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.UnorderedParseOrientationMultiplicity
public meta import CSLibExt.Computability.Languages.UnorderedParseOrientationMultiplicity

open OrientParse ParseDirectory.Tree
private def a := fork (leaf true) (leaf false)
private def b := fork (leaf false) (leaf true)
#guard (orbit (fork a b)).card == 4
#guard asym (fork a b) == 2
#guard (orbit (fork (leaf true) (leaf true))).card == 1
