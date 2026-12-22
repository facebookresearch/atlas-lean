/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fewest edges of a graph of dimension four (Erdős Problem 1007)

Erdős Problem 1007: the dimension of a graph `G` is the least `n` such that `G` embeds in `ℝⁿ` with
every edge a unit segment. What is the smallest number of edges in a graph of dimension `4`?
-/

module

public import MathlibExt.GraphTheory.UnitDistanceDimension
