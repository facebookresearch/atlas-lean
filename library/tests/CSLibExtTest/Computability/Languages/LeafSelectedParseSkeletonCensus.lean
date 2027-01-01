/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.LeafSelectedParseSkeletonCensus
public meta import CSLibExt.Computability.Languages.LeafSelectedParseSkeletonCensus

open LeafSkeleton ParseDirectory.Tree
private def t := fork (leaf true) (fork (leaf true) (leaf false))
#guard ways t (leaf true) == 2
#guard ways t (fork (leaf true) (leaf false)) == 2
#guard ways t (fork (leaf false) (leaf true)) == 0
