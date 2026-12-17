/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Gutman's benzenoid Kekulé parity theorem

In a benzenoid system every cycle alternating with respect to a Kekulé structure has length
congruent to $2$ modulo $4$, so all Kekulé structures have the same parity and the determinant of
the adjacency matrix is $(-1)^{n/2} K^2$ for an even number $n$ of vertices and zero for odd $n$.

## Interior of a cycle

For a cycle $Z$ of a benzenoid system, a lattice hexagon lies inside $Z$ when an odd number of
the vertical lattice edges to its right are edges of $Z$, and a vertex lies strictly inside $Z$
when it is not on $Z$ and lies on a hexagon inside $Z$. The adjacency matrix is the Hückel matrix
with $\alpha = 0$ and $\beta = 1$.

## References

S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8 (not read; unverified);
M. J. S. Dewar and H. C. Longuet-Higgins, *The correspondence between the resonance and molecular
orbital theories*, Proceedings of the Royal Society of London, Series A 214 (1952), 482–493,
https://doi.org/10.1098/rspa.1952.0184 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- A closed walk $Z$ in a benzenoid system is alternating for a subgraph $M$ of its graph when
every vertex $v$ of $Z$ is adjacent in $M$ to a vertex $w$ such that $vw$ is an edge of $Z$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
def IsAlternatingCycle (B : BenzenoidSystem) (M : B.graph.Subgraph) {u : B.Vertex}
    (Z : B.graph.Walk u u) : Prop :=
  ∀ v ∈ Z.support, ∃ w : B.Vertex, M.Adj v w ∧ s(v, w) ∈ Z.edges

open BenzenoidSystem

/-- Gutman, part 1, as Cyvin and Gutman state it (Ch. 3, pp. 24–32), the statement to prove here:
a benzenoid system with $n$ vertices, $h$ hexagons and $n_i$ internal vertices has
$n = 4h + 2 - n_i$, and every cycle $Z$ of it has length
$\lvert Z\rvert = 4 h(Z) + 2 - 2 n_i(Z)$, where $h(Z)$ is the number of lattice hexagons
inside $Z$ and $n_i(Z)$ is the number of vertices of the system strictly inside $Z$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_vertex_count (B : BenzenoidSystem) :
    (B.vertices.card : ℤ) = 4 * B.hexagons.card + 2 - Set.ncard {v : B.Vertex | B.IsInternal v} ∧
      ∀ (u : B.Vertex) (Z : B.graph.Walk u u), Z.IsCycle →
        (Z.length : ℤ) = 4 * Set.ncard {s : ℤ × ℤ | Encloses B Z s} + 2 -
          2 * Set.ncard (innerVertices B Z)

/-- Gutman, part 2, as Cyvin and Gutman state it (Ch. 3, pp. 24–32), the statement to prove here:
if a cycle $Z$ of a benzenoid system is alternating for a perfect matching $M$, then the number of
vertices strictly inside $Z$ is even and
$\lvert Z\rvert \equiv 2 \pmod 4$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_alternating_cycle (B : BenzenoidSystem) (M : B.graph.Subgraph)
    (hM : M.IsPerfectMatching) (u : B.Vertex) (Z : B.graph.Walk u u) (hZ : Z.IsCycle)
    (halt : IsAlternatingCycle B M Z) :
    Even (Set.ncard (innerVertices B Z)) ∧ Z.length % 4 = 2

/-- Gutman, part 3 (cycles), as Cyvin and Gutman state it (Ch. 3, pp. 24–32), the statement to
prove here: for perfect matchings $M_1$ and $M_2$ of a benzenoid system, every edge of
$M_1 \triangle M_2$ lies on a cycle all of whose edges lie in $M_1 \triangle M_2$, and
every cycle all of whose edges lie in $M_1 \triangle M_2$ has length congruent to $2$ modulo $4$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_symmDiff_cycles (B : BenzenoidSystem) (M₁ M₂ : B.graph.Subgraph)
    (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching) :
    (∀ e ∈ symmDiff M₁.edgeSet M₂.edgeSet, ∃ (u : B.Vertex) (Z : B.graph.Walk u u),
      Z.IsCycle ∧ e ∈ Z.edges ∧ ∀ e' ∈ Z.edges, e' ∈ symmDiff M₁.edgeSet M₂.edgeSet) ∧
    ∀ (u : B.Vertex) (Z : B.graph.Walk u u), Z.IsCycle →
      (∀ e' ∈ Z.edges, e' ∈ symmDiff M₁.edgeSet M₂.edgeSet) → Z.length % 4 = 2

/-- Gutman, part 3 (signs), as Cyvin and Gutman state it (Ch. 3, pp. 24–32), the statement to
prove here: let $\beta_0, \dots, \beta_{m-1}$ list the black vertices and
$\omega_0, \dots, \omega_{m-1}$ the white vertices of a benzenoid system. If the perfect matchings
$M_1$ and $M_2$ match $\beta_i$ with $\omega_{\sigma_1(i)}$ and with $\omega_{\sigma_2(i)}$
respectively, for every $i$, then the permutations $\sigma_1$ and $\sigma_2$ have the same sign.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_kekule_sign (B : BenzenoidSystem) (m : ℕ)
    (β : Fin m ≃ {v : B.Vertex // IsBlack v.1}) (ω : Fin m ≃ {v : B.Vertex // ¬ IsBlack v.1})
    (M₁ M₂ : B.graph.Subgraph) (h₁ : M₁.IsPerfectMatching) (h₂ : M₂.IsPerfectMatching)
    (σ₁ σ₂ : Equiv.Perm (Fin m)) (hσ₁ : ∀ i, M₁.Adj (β i).1 (ω (σ₁ i)).1)
    (hσ₂ : ∀ i, M₂.Adj (β i).1 (ω (σ₂ i)).1) :
    Equiv.Perm.sign σ₁ = Equiv.Perm.sign σ₂

/-- Gutman, part 4, as Cyvin and Gutman state it (Ch. 3, pp. 24–32, and Ch. 14, pp. 245–272), the
statement to prove here: for a benzenoid system $B$ with $n$ vertices and adjacency matrix $A$,
the Hückel matrix with $\alpha = 0$ and $\beta = 1$: $n$ is even or $K(B) = 0$;
$\det A = (-1)^{n/2} K(B)^2$ when $n$ is even and $\det A = 0$ when $n$ is odd; and $A$ has a
nonzero real null vector exactly when $K(B) = 0$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 3, pp. 24–32, and Ch. 14, pp. 245–272 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gutman_det_adjMatrix (B : BenzenoidSystem) [DecidableRel B.graph.Adj] :
    (Even B.vertices.card ∨ kekuleCount B.graph = 0) ∧
      (Even B.vertices.card → (B.graph.adjMatrix ℤ).det =
        (-1) ^ (B.vertices.card / 2) * (kekuleCount B.graph : ℤ) ^ 2) ∧
      (¬ Even B.vertices.card → (B.graph.adjMatrix ℤ).det = 0) ∧
      ((∃ x : B.Vertex → ℝ, x ≠ 0 ∧ (B.graph.adjMatrix ℝ).mulVec x = 0) ↔
        kekuleCount B.graph = 0)

end WantedExt.Chemistry.BenzenoidsFullerenes
