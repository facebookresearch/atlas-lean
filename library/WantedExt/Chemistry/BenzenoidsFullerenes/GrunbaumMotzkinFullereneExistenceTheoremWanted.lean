/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.BenzenoidsFullerenes.FullereneModels

/-!
# Grünbaum–Motzkin existence theorem for fullerenes

Every fullerene has exactly twelve pentagonal faces, and a fullerene with exactly $h$ hexagonal
faces exists if and only if $h \ne 1$; equivalently a fullerene with $n$ vertices exists exactly
for $n = 20$ and for even $n \ge 24$.

Fullerenes are fullerene graphs with their faces: cubic polyhedra all of whose faces are
pentagons or hexagons.

## References

B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on Certain
Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751,
https://doi.org/10.4153/cjm-1963-071-3.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- Grünbaum–Motzkin, part 1: every fullerene graph with $n$ vertices and $h = f_6$ hexagonal faces
has $f_5 = 12$ pentagonal faces, $n = 20 + 2h$ and $30 + 3h$ edges.

Source: B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on
Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751 (§1, equation (1),
p. 744), https://doi.org/10.4153/cjm-1963-071-3, the relation $\sum_k (6 - k) f_k = 12$ for convex
trivalent polyhedra with $f_k$ faces with $k$ edges, of which $f_5 = 12$ is the case of pentagons
and hexagons only. The source does not prove the counts of vertices and edges. -/
public theorem_wanted grunbaumMotzkin_counts {V : Type*} (F : FullereneGraph V) :
    F.pentagonCount = 12 ∧ Nat.card V = 20 + 2 * F.hexagonCount ∧
      Nat.card F.graph.edgeSet = 30 + 3 * F.hexagonCount

/-- Grünbaum–Motzkin, part 2: for every natural number $h$ there is a fullerene graph with exactly
$h$ hexagonal faces if and only if $h \ne 1$.

Source: B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on
Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751 (Theorem 1, p. 744, and
§2, pp. 745–748), https://doi.org/10.4153/cjm-1963-071-3. -/
public theorem_wanted grunbaumMotzkin_existence (h : ℕ) :
    (∃ (V : Type) (F : FullereneGraph V), F.hexagonCount = h) ↔ h ≠ 1

/-- Grünbaum–Motzkin, vertex counts: there is a fullerene graph with exactly $n$ vertices if and
only if $n = 20$, or $n$ is even and $n \ge 24$.

Source: B. Grünbaum and T. S. Motzkin, *The Number of Hexagons and the Simplicity of Geodesics on
Certain Polyhedra*, Canadian Journal of Mathematics 15 (1963), 744–751 (Theorem 1, p. 744, and
§2, pp. 745–748), https://doi.org/10.4153/cjm-1963-071-3, which counts hexagonal faces. The
source does not prove the relation $n = 20 + 2 f_6$ that turns hexagon counts into vertex
counts. -/
public theorem_wanted grunbaumMotzkin_vertexCount (n : ℕ) :
    (∃ (V : Type) (_ : FullereneGraph V), Nat.card V = n) ↔ n = 20 ∨ (Even n ∧ 24 ≤ n)

end WantedExt.Chemistry.BenzenoidsFullerenes
