/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionNetworkWithEntry

/-!
# GDP when the production network can adjust

An operating vector specifies which firms incur fixed labor costs to operate.
At each positive productivity vector, compare two responses to a change in productivity.
One lets the planner choose the operating vector again. The other keeps the original
operating vector and allows the planner to reallocate inputs and consumption.

Both responses start from the same efficient allocation. The change in GDP under the
first policy is at least the change under the second. If GDP for each fixed operating
vector is continuous in productivity, optimal GDP is continuous even when the planner
switches operating vectors.

## References

* [M. Taschereau-Dumouchel, *Cascades and Fluctuations in an Economy with an Endogenous
  Production Network* (§3, (3)–(5), p. 1360 and §5.3.3, Propositions 9 and 11,
  pp. 1380–1381)][taschereaudumouchel2026cascades].
-/
