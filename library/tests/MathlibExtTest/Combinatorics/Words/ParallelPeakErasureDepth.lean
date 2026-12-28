/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.ParallelPeakErasureDepth
public meta import MathlibExt.Combinatorics.Words.ParallelPeakErasureDepth

open PeakRounds Forest
#guard peel (pair (pair nil nil) (pair nil nil)) == pair nil nil
#guard depth (pair (pair (pair nil nil) nil) nil) == 3
