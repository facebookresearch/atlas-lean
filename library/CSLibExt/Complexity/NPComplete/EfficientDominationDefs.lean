/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color

/-!
# EFFICIENT DOMINATION (PERFECT CODE): definitions

These are the definitions of EFFICIENT DOMINATION (PERFECT CODE) used by
`CSLibExt.Complexity.NPComplete.EfficientDominationHardness` and
`CSLibExt.Complexity.NPComplete.EfficientDominationMemNP`.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EFFICIENT DOMINATION; D.
G. Corneil and Y. Perl, "Clustering and domination in perfect graphs" (1984) and the perfect-
code literature.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

/-- **Efficient Domination instances.** An instance of EFFICIENT DOMINATION is a pair $(n, E)$
of a natural number $n$, the number of vertices, and a list $E$ of pairs of natural numbers, the
edges. -/
abbrev EfficientDominationInstance := ℕ × List (ℕ × ℕ)

/-- **Graph of an Efficient Domination instance.** For an instance $(n, E)$, its graph is the
simple graph on the vertex set $\{0, \dots, n - 1\}$ in which distinct vertices $u$ and $v$ are
adjacent when $(u, v)$ or $(v, u)$ belongs to $E$. -/
def Graph (i : EfficientDominationInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

/-- **Well-formed Efficient Domination instances.** An instance $(n, E)$ is well formed when the
list $E$ has no repeated entries and every pair $(a, b)$ in $E$ satisfies $a < n$, $b < n$ and
$a \ne b$, and $(b, a)$ does not belong to $E$. -/
def WellFormed (i : EfficientDominationInstance) : Prop :=
  i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2

/-- **Instances with an efficient dominating set.** An instance $(n, E)$ of EFFICIENT DOMINATION
is feasible when its graph has an efficient dominating set (a perfect code): a set $S$ of
vertices such that every vertex $v$ has exactly one vertex $u \in S$ with $u = v$ or $u$
adjacent to $v$. -/
def EfficientDominationFeasible
    (i : EfficientDominationInstance) : Prop :=
  ∃ S : Finset (Fin i.1),
    ∀ v : Fin i.1, ∃! u ∈ S, u = v ∨ (Graph i).Adj u v

open Classical in
/-- **EFFICIENT DOMINATION (PERFECT CODE) as a decision problem.** The decision problem
EFFICIENT DOMINATION accepts a bitstring $x$ exactly when $x$ decodes, under the canonical
bitstring encoding of instances, to an instance $(n, E)$ that is well formed and whose graph has
an efficient dominating set. Bitstrings that do not decode to an instance are rejected. -/
noncomputable def efficientDominationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EfficientDominationInstance) x with
  | some i => decide (WellFormed i ∧ EfficientDominationFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
