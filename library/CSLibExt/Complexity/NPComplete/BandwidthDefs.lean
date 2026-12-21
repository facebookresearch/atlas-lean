/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Nat.Dist

/-!
# Instances shared by BANDWIDTH and CYCLIC BANDWIDTH

The edge list represents a simple undirected graph, with each edge listed in one orientation.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), BANDWIDTH; C. H.
Papadimitriou, "The NP-completeness of the bandwidth minimization problem" (1976).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Bandwidth

/-- **BANDWIDTH instances.** An instance of BANDWIDTH is a triple $(n, E, K)$ of a natural number
$n$ (the number of vertices), a list $E$ of ordered pairs of natural numbers (the edges) and a
natural number $K$ (the bound). -/
abbrev BandwidthInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- **Well-formed BANDWIDTH instances.** A BANDWIDTH instance $(n, E, K)$ is well formed when the
list $E$ has no repeated entries and every pair $(u, v)$ in $E$ satisfies $u < n$, $v < n$ and
$u \ne v$, and its reverse $(v, u)$ does not occur in $E$. Thus $E$ lists the edges of a loopless
undirected graph on the vertices $0, \dots, n-1$, each edge exactly once. -/
def WellFormed (i : BandwidthInstance) : Prop :=
  i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

end MetaMathlibExt.Complexity.NPComplete.Bandwidth
