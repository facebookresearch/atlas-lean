/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.QuiverGIT
public import MathlibExt.GroupTheory.UniqueIrreducibleRepresentationsSU2Kourovka16Problem58
public import MathlibExt.RepresentationTheory.RepresentationMultiplicity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining

@[expose] public section

namespace WantedExt.GroupTheory.McKayGraphWanted

open MathlibExt.AlgebraicGeometry.QuiverGIT (FiniteQuiver)
open MathlibExt.GroupTheory.UniqueIrreducibleRepresentationsSU2Kourovka16Problem58Wanted
  (IsIrreducibleRep)

structure McKayData (G : Type*) [Group G] [Fintype G] (W : Type*)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : Representation ℂ G W) where
  quiver : FiniteQuiver
  dim : quiver.Vertex → ℕ
  mrep : (v : quiver.Vertex) → (G →* Matrix.GeneralLinearGroup (Fin (dim v)) ℂ)
  lrep : (v : quiver.Vertex) → Representation ℂ G (Fin (dim v) → ℂ)
  edge : quiver.Vertex → quiver.Vertex → ℕ

def arrowCount {G : Type*} [Group G] [Fintype G] {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρV : Representation ℂ G W} (D : McKayData G W ρV)
    (u w : D.quiver.Vertex) : ℕ :=
  Fintype.card {a : D.quiver.Arrow // D.quiver.source a = u ∧ D.quiver.target a = w}

/-- **McKay graph of a finite-group representation.** Let $G$ be a finite group and $V$ a
finite-dimensional complex representation. The McKay graph of $(G, V)$ is the directed
multigraph, as a `FiniteQuiver`, whose vertices are the isomorphism classes of irreducible
complex representations of $G$: every vertex carries an irreducible representation
(`IsIrreducibleRep`), vertex representations are pairwise non-equivalent, and every
irreducible representation is equivalent to some vertex representation. For vertex
representations $U$ and $W$, the number of arrows from $U$ to $W$ is the multiplicity of $W$
in $V \otimes U$, with $G$ acting on both tensor factors, counted as
$\dim \mathrm{Hom}_G(W, V \otimes U)$ (see
`CharacterTheory.multiplicity_eq_finrank_intertwiningMap`). When the adjacency matrix is
symmetric, the undirected convention keeps that matrix: for distinct vertices $U, W$ the
number of edges between them equals the number of arrows from $U$ to $W$.

Source: A. Aizenbud and I. Entova-Aizenbud, *McKay trees*, Algebraic Combinatorics 6 (2023),
§2.3, Definition 2.9, p. 518; see also §1.1, p. 513,
https://alco.centre-mersenne.org/item/10.5802/alco.270.pdf. -/
def_wanted mckayGraph (G : Type*) [Group G] [Fintype G] (W : Type*)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : Representation ℂ G W) :
    {D : McKayData G W ρV //
      (∀ v, IsIrreducibleRep (D.mrep v)) ∧
      (∀ v, D.lrep v = (Units.coeHom _).comp
        ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp (D.mrep v))) ∧
      (∀ v w, v ≠ w → ¬Nonempty (Representation.Equiv (D.lrep v) (D.lrep w))) ∧
      (∀ n (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ), IsIrreducibleRep ρ →
        ∃ v, Nonempty (Representation.Equiv
          ((Units.coeHom _).comp
            ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ρ)) (D.lrep v))) ∧
      (∀ u w, arrowCount D u w = Module.finrank ℂ
        ((D.lrep w).IntertwiningMap (Representation.tprod ρV (D.lrep u)))) ∧
      ((∀ u w, arrowCount D u w = arrowCount D w u) →
        ∀ u w, u ≠ w → D.edge u w = arrowCount D u w)}

end WantedExt.GroupTheory.McKayGraphWanted
