/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.WordComparisonSignatureAlphabetSpectrum
public meta import MathlibExt.Combinatorics.Words.WordComparisonSignatureAlphabetSpectrum

open OrderPattern
#guard ways 3 [.lt,.gt] 0 == 3
#guard ways 3 [.eq,.lt] 1 == 1
#guard ways 1 [.lt] 0 == 0
