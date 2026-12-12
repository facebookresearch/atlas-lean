/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Complexity.NPComplete.BinaryCspDefs

/-!
# Karp reductions on the canonical classes: 3-COLOR to BINARY CONSTRAINT SATISFACTION

Specification module for 3-COLOR ≤ BINARY CONSTRAINT SATISFACTION on
`MetaMathlibExt.ComplexityTheory`. The source language is `col3Dec` (graphs in the unary format
`encodeE`); the target is `MetaMathlibExt.Complexity.NPComplete.BinaryCsp.binaryCspDec`
(instances in the canonical `BitstringEncoding` of
`BinaryCspInstance = List (List ℕ) × List (ℕ × ℕ × List (ℕ × ℕ))`).

* `cspOfGraph n es`: one variable per vertex `0, …, n - 1`, each with domain `[0, 1, 2]`, and,
  for each pair `(u, v)` of `es` in order, the constraint `(u, v, cspEdgeRel u v)`. For `u ≠ v` the
  relation lists the six pairs of distinct colors. For `u = v` it lists the three pairs of equal
  colors: `edgeGraph` drops loops, so a loop forbids nothing, but its endpoint must still be a
  vertex, as in `col3Dec`, which `WellFormed` checks.
* `noCsp`: one variable with an empty domain, an infeasible instance.
* `reduceCsp`: decode the graph with `decodeE`; undecodable input goes to `noCsp`.

-/

@[expose] public section

namespace Cslib.Complexity.Karp

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.BinaryCsp

/-- **The palette.** The domain $[0, 1, 2]$ of every variable of the binary CSP of a graph. -/
def cspColors : List ℕ := [0, 1, 2]

/-- **Pairs of distinct colors.** The six pairs $(a, b)$ with $a, b \in \{0, 1, 2\}$ and
$a \ne b$. -/
def cspNe : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

/-- **Pairs of equal colors.** The three pairs $(a, a)$ with $a \in \{0, 1, 2\}$. -/
def cspEq : List (ℕ × ℕ) := [(0, 0), (1, 1), (2, 2)]

/-- **Relation of an edge constraint.** For natural numbers $u$ and $v$, the pairs of distinct
colors if $u \ne v$, and the pairs of equal colors if $u = v$. -/
def cspEdgeRel (u v : ℕ) : List (ℕ × ℕ) := if u = v then cspEq else cspNe

/-- **Binary CSP of a graph.** For a natural number $n$ and a list $es$ of pairs of natural
numbers, the binary CSP instance with $n$ variables, each with domain $[0, 1, 2]$, and, for each
pair $(u, v)$ of $es$ in order, the constraint $(u, v, R)$, where $R$ is the relation of the edge
constraint of $u$ and $v$. -/
def cspOfGraph (n : ℕ) (es : List (ℕ × ℕ)) : BinaryCspInstance :=
  (List.replicate n cspColors, es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))

/-- **An infeasible binary CSP instance.** One variable with an empty domain and no
constraints. -/
def noCsp : BinaryCspInstance := ([[]], [])

/-- **The 3-COLOR to BINARY CSP reduction map on bit strings.** The map sends a bit string that
decodes as a graph encoding of $n$ and $es$ to the canonical bitstring encoding of the binary CSP
of $n$ and $es$, and every other bit string to the canonical bitstring encoding of the infeasible
instance. -/
def reduceCsp (x : List Bool) : List Bool :=
  match decodeE x with
  | some (n, es) => bitEncode (cspOfGraph n es)
  | none => bitEncode noCsp

end Cslib.Complexity.Karp
