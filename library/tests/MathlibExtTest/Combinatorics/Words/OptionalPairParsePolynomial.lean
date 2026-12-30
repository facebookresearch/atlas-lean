/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.OptionalPairParsePolynomial
public meta import MathlibExt.Combinatorics.Words.OptionalPairParsePolynomial

open OptionalPairs
#guard (parses [false,true,false,true]).length == 4
#guard ((parses [false,true,false,true]).filter (fun p => p.count none=1)).length == 2
#guard parses [] == [[]]
