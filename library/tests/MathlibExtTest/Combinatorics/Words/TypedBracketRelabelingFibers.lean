/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.TypedBracketRelabelingFibers
public meta import MathlibExt.Combinatorics.Words.TypedBracketRelabelingFibers

open BracketLabels Forest
private def two : Forest Nat := pair 3 4 (pair 2 2 empty empty) empty
#guard defects two == 1
#guard loss two (3,(2,(),()),()) == 1
#guard loss two (5,(2,(),()),()) == 2
