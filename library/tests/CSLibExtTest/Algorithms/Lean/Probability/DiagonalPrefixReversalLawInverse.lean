/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.DiagonalPrefixReversalLawInverse
public meta import CSLibExt.Algorithms.Lean.Probability.DiagonalPrefixReversalLawInverse

open DiagFlip
#guard strip 2 (moved [1/3,1/4]) == [1/3,1/4]
#guard moved [1/3,1/4] 1 == 1/4
