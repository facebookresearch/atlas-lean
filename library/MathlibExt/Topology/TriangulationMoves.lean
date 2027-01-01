/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Computability.Partrec
public import Mathlib.Topology.Algebra.Ring.Real
public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-!
# Computational ergodicity of triangulation moves

Represent a fixed PL manifold by any one of its finite triangulations `T`. Only its PL type
enters `Triangulates`, so the same definitions also make sense for finite polyhedra in general.
`MoveSystem.IsComputationallyErgodic` bounds the number of moves in terms of the sizes of the
endpoints, not the sizes of the triangulations visited along the way.
-/

@[expose] public section

namespace MathlibExt.Topology.TriangulationMoves

open Geometry MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-- **Face family code.** A finite family of finite sets of natural number labels. The codes
that represent finite abstract simplicial complexes satisfy `IsSimplicialComplex`. -/
abbrev Code := Finset (Finset ℕ)

/-- **Geometric realization of a finite complex.** Each vertex is a coordinate unit vector.
The nonempty faces give Mathlib's abstract complex, with unused labels allowed. Its geometric
realization carries the subspace topology from `ℕ → ℝ`: only finitely many coordinates occur. -/
noncomputable def realization {K : Code} (hK : IsSimplicialComplex K) : Set (ℕ → ℝ) :=
  let A : PreAbstractSimplicialComplex ℕ :=
    { faces := {s | s ∈ K ∧ s.Nonempty}
      isRelLowerSet_faces := fun {_} hs => ⟨hs.2, fun _ ht hn => ⟨hK _ hs.1 _ ht, hn⟩⟩ }
  Finsupp.lcoeFun (R := ℝ) '' (SimplicialComplex.onFinsupp (𝕜 := ℝ) A).space

/-- **Piecewise affine map.** The domain is a finite union of polytopes, each the convex hull
of finitely many points. On each polytope the map agrees with an affine map. -/
def IsPiecewiseAffine {A B : Set (ℕ → ℝ)} (f : A → B) : Prop :=
  ∃ pieces : Finset (Finset (ℕ → ℝ)), (⋃ P ∈ pieces, convexHull ℝ (P : Set (ℕ → ℝ))) = A ∧
    ∀ P ∈ pieces, ∃ g : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ),
      ∀ x : A, x.val ∈ convexHull ℝ (P : Set _) → (f x).val = g x.val

variable {T : Code}

/-- **Triangulating a fixed PL type.** The code `K` describes a finite simplicial complex whose
realization is homeomorphic to that of `T` by a map piecewise affine in both directions. -/
def Triangulates (hT : IsSimplicialComplex T) (K : Code) : Prop :=
  ∃ hK : IsSimplicialComplex K, ∃ f : realization hK ≃ₜ realization hT,
    IsPiecewiseAffine f ∧ IsPiecewiseAffine f.symm

/-- **Simplicial isomorphism.** A relabeling takes the entire face family of `K` onto that of
`L`. A bijection of the finite vertex sets extends to a permutation of `ℕ` by
`Equiv.extendSubtype`, and any such relabeling restricts to a bijection of the vertices. -/
def Isomorphic (K L : Code) : Prop :=
  ∃ e : Equiv.Perm ℕ, K.map e.finsetCongr.toEmbedding = L

/-- **Size of a triangulation.** Count all its nonempty simplices, in every dimension. -/
def size (K : Code) : ℕ := (K.erase ∅).card

/-- **One elementary move.** One of the rules takes a representative of `K` to a representative
of `L`. Relabeling either complex costs no moves. -/
def Step (moves : Finset (Code → Code → Prop)) (K L : Code) : Prop :=
  ∃ m ∈ moves, ∃ K' L', Isomorphic K K' ∧ m K' L' ∧ Isomorphic L' L

/-- **Effective moves on triangulations.** A finite set of rules has a single partial recursive
procedure listing its one-step successors up to simplicial isomorphism. It must halt on every
triangulation of the fixed PL type, but need not recognize which codes are triangulations. -/
structure MoveSystem (hT : IsSimplicialComplex T) where
  /-- The elementary moves as directed relations on codes. -/
  moves : Finset (Code → Code → Prop)
  /-- One list of successors for the whole set of moves. -/
  neighbors : Code →. List Code
  /-- The procedure uses the standard encodings of finite sets and lists. -/
  effective : Partrec neighbors
  /-- On a valid input the list exists, contains only triangulations of the same PL type,
  and represents exactly the classes reachable by one move. -/
  enumerates : ∀ K, Triangulates hT K → ∃ l ∈ neighbors K, (∀ L ∈ l, Triangulates hT L) ∧
    ∀ L, Step moves K L ↔ ∃ L' ∈ l, Isomorphic L' L

variable {hT : IsSimplicialComplex T}

/-- **Reachability in at most `n` moves.** Starting at `K`, each move gives the next
triangulation in the list. The last triangulation (`K` for the empty list) is isomorphic to `L`.
There is no size restriction on intermediate triangulations. -/
def MoveSystem.Within (M : MoveSystem hT) (n : ℕ) (K L : Code) : Prop :=
  ∃ p : List Code, p.length ≤ n ∧
    (K :: p).IsChain (fun X Y => Step M.moves X Y ∧ Triangulates hT Y) ∧
    Isomorphic (p.getLastD K) L

/-- **Computational ergodicity of triangulation moves.** Fix a PL manifold represented by a
finite triangulation `T` and an effective finite move system `M`. A single total computable
function `r` must work for every natural number `N`: for every ordered pair of triangulations
of that manifold with at most `N` nonempty simplices each, the first reaches the second up to
simplicial isomorphism in at most `r N` moves. Only the two endpoints have a size bound.

Source: A. Nabutovsky and R. Ben-Av, *Noncomputability arising in dynamical triangulation
model of four-dimensional quantum gravity*, Communications in Mathematical Physics 157(1):93–98
(1993), doi:10.1007/BF02098020; arXiv:hep-lat/9208014v1 (1992), pp. 2–3, definition preceding
Proposition 1 (not read; unverified). -/
def MoveSystem.IsComputationallyErgodic (M : MoveSystem hT) : Prop :=
  ∃ r : ℕ → ℕ, Computable r ∧ ∀ N K L, Triangulates hT K → Triangulates hT L →
    size K ≤ N → size L ≤ N → M.Within (r N) K L

end MathlibExt.Topology.TriangulationMoves
