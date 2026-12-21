/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalDominatingSetMemNP

/-!
# TOTAL DOMINATING SET

The wanted statements for bipartite graphs and undirected path graphs import the unrestricted
problem through this module. Membership in NP (`totalDominatingSet_mem_NP`) is proved in
`CSLibExt.Complexity.NPComplete.TotalDominatingSetMemNP`. The SAT reduction is proved in
`CSLibExt.Complexity.NPComplete.TotalDominatingSet`.
-/
