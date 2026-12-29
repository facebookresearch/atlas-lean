/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Branch degrees in a leafless bicyclic graph

A finite connected simple graph is bicyclic when it has one more edge than vertices.
Suppose that no vertex has degree one. The sum of the degrees in excess of two is
$\sum_v (\deg(v)-2)=2$. Either one vertex has degree four or two distinct vertices
have degree three. Every other vertex has degree two.

Smirnov counts the branch vertices separately for graphs of maximum degree at most
three and graphs of larger maximum degree. The classification here combines those
counts across all orders, independently of the index maximization problem.

## References

* [N. Smirnov, *Bicyclic Graphs with Maximum Complementary Diminished Sombor Index*
  (§1, p. 100, §3.1, proof of Lemma 3.1, the display preceding (8), (8) and case (i),
  p. 102, §3.2, Lemma 3.2, row $L=0$ and (14), p. 103, and §4, order four and the
  proofs of Lemmas 4.1 and 4.2, p. 105)][smirnov2026bicyclic].
-/
