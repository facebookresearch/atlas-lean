/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomLinkMutualNeighbors.EdgeOrders

open MathlibExt.Probability.RandomLinkMutualNeighbors

-- A later edge can be first at one endpoint without being a mutual choice.
example : firstEdge [{0,1}, {1,2}, {2,3}] 2 = some {1,2} := by decide
example : reciprocal [{0,1}, {1,2}, {2,3}] = {{0,1}} := by decide
