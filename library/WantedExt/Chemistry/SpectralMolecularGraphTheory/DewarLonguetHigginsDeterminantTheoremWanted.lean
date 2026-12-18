/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UnitInterval
public import Domains.Chemistry.SpectralMolecularGraphTheory.KekuleStructures

/-!
# Dewar–Longuet-Higgins determinant and algebraic structure count theorem

For a bipartite graph, the determinant of the adjacency matrix is determined by the numbers of
Kekulé structures (perfect matchings) of each parity, and for a plane graph whose bounded faces are
cycles of length $2$ modulo $4$ all Kekulé structures have the same parity.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Bounded faces of length $2$ modulo $4$.** A plane drawing of a graph $G$ has this property
when every bounded face (a bounded connected component of the complement of the union of its
vertex points and edge arcs) has as frontier the union of the drawn arcs of the edges of some
cycle of $G$ whose length is congruent to $2$ modulo $4$.

Source: [I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. VIII. Kekulé structures and permutations*, Croat. Chem. Acta 45(4) (1973) 539–545 (Theorem 3 and Eq. (15), pp. 543–544)](https://hrcak.srce.hr/file/290240#page=5):
$(-1)^{N/2} \det A \le K^2$, with equality exactly when no superposition of two Kekulé
structures contains a cycle whose length is divisible by $4$, which holds for benzenoid
hydrocarbons; the face condition is a sufficient condition chosen here. -/
def PlaneDrawing.BoundedFacesTwoModFour {V : Type*} {G : SimpleGraph V}
    (D : PlaneDrawing G) : Prop :=
  ∀ x : ℂ, x ∉ D.image → Bornology.IsBounded (connectedComponentIn D.imageᶜ x) →
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length % 4 = 2 ∧
      frontier (connectedComponentIn D.imageᶜ x) =
        {z | ∃ e : G.edgeSet, (e : Sym2 V) ∈ w.edges ∧ z ∈ Set.range (D.arc e)}

/-- **Dewar–Longuet-Higgins theorem, unbalanced parts.** If a finite simple graph $G$ is bipartite
with parts $S$ and its complement of different sizes, then its adjacency matrix $A$ has
$\det A = 0$, and $G$ has no perfect matching.

Source: [I. Gutman and B. Borovićanin, *Nullity of graphs: an updated survey*, in *Selected Topics on Applications of Graph Spectra*, Zb. Rad. (Beogr.) 14(22), Mathematical Institute SANU, Belgrade, 2011, 137–154 (§3, Theorem 3 and Corollary 5, p. 143)](https://turing.mi.sanu.ac.rs/projects/ZbR14-22.pdf#page=143):
a bipartite graph with parts $X$ and $Y$ has nullity at least $\big| |X| - |Y| \big|$, crediting
H. C. Longuet-Higgins (J. Chem. Phys. 18, 1950) and D. M. Cvetković and I. Gutman (Mat. Vesnik 9,
1972); the cited source does not prove the absence of a perfect matching. -/
public theorem_wanted dewarLonguetHiggins_unbalanced {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ → S.card ≠ Sᶜ.card →
      (G.adjMatrix ℝ).det = 0 ∧ ¬ ∃ M : G.Subgraph, M.IsPerfectMatching

/-- **Dewar–Longuet-Higgins determinant theorem.** Let $G$ be a finite simple graph that is
bipartite with parts $S$ and its complement, labeled $S = \{u_1, \dots, u_m\}$ and
$V \setminus S = \{w_1, \dots, w_m\}$ (so both parts have $m$ elements), with adjacency matrix
$A$, and let $K_+$ and $K_-$ be the numbers of permutations $\sigma$ of $\{1, \dots, m\}$ of sign
$1$ and of sign $-1$ for which $u_i w_{\sigma(i)}$ is an edge for every $i$. Then the number of
perfect matchings (Kekulé structures) of $G$ is $K = K_+ + K_-$, and
$\det A = (-1)^m (K_+ - K_-)^2$. In particular the algebraic structure count $|K_+ - K_-|$ is
determined by $\det A$ and does not depend on the labelings.

Source: [I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. VIII. Kekulé structures and permutations*, Croat. Chem. Acta 45(4) (1973) 539–545 (p. 542, Eqs. (9)–(12))](https://hrcak.srce.hr/file/290240#page=4),
crediting M. J. S. Dewar and H. C. Longuet-Higgins (Proc. R. Soc. Lond. A 214, 1952), where
$\det A = (-1)^{N/2} (K_+ - K_-)^2$ with $K_+ + K_- = K$. -/
public theorem_wanted dewarLonguetHiggins_det {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (m : ℕ)
    (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      Nat.card {M : G.Subgraph // M.IsPerfectMatching} =
          kekuleSignCount G ePos eNeg 1 + kekuleSignCount G ePos eNeg (-1) ∧
        (G.adjMatrix ℝ).det = (-1 : ℝ) ^ m *
          (((kekuleSignCount G ePos eNeg 1 : ℤ) -
            (kekuleSignCount G ePos eNeg (-1) : ℤ)).natAbs : ℝ) ^ 2

/-- **Dewar–Longuet-Higgins theorem for plane graphs.** With $G$, $m$, $A$, $K_+$, $K_-$ and $K$
as in the determinant theorem, suppose moreover that $G$ has a plane drawing in which every bounded
face has as frontier the drawn arcs of a cycle of length congruent to $2$ modulo $4$. Then
$K_+ = 0$ or $K_- = 0$, $\det A = (-1)^m K^2$, and $\det A \ne 0$ if and only if $G$ has a perfect
matching.

Source: [I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. VIII. Kekulé structures and permutations*, Croat. Chem. Acta 45(4) (1973) 539–545 (Theorem 3 and Eq. (15), pp. 543–544)](https://hrcak.srce.hr/file/290240#page=5):
$(-1)^{N/2} \det A = K^2$ exactly when no superposition of two Kekulé structures contains a
cycle whose length is divisible by $4$; the cited source does not prove the passage from the
face condition to this criterion. -/
public theorem_wanted dewarLonguetHiggins_plane {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (m : ℕ)
    (ePos : Fin m ≃ {v // v ∈ S}) (eNeg : Fin m ≃ {v // v ∉ S}) (D : PlaneDrawing G) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ → PlaneDrawing.BoundedFacesTwoModFour D →
      (kekuleSignCount G ePos eNeg 1 = 0 ∨ kekuleSignCount G ePos eNeg (-1) = 0) ∧
        (G.adjMatrix ℝ).det = (-1 : ℝ) ^ m *
          (Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℝ) ^ 2 ∧
        ((G.adjMatrix ℝ).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
