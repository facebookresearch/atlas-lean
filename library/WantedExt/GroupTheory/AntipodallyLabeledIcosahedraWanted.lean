/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Image
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace WantedExt.GroupTheory.AntipodallyLabeledIcosahedraWanted

/-- **Icosahedron faces.** The $20$ triangular faces of the icosahedron whose $12$ vertices are the
pairs $(p, s)$ with $p \in \{1, \dots, 6\}$ and $s \in \{+,-\}$, where flipping $s$ is the
antipodal map. The faces are $\{(1,-),(2,+),(5,-)\}$, $\{(1,-),(2,+),(6,+)\}$,
$\{(1,-),(3,-),(4,+)\}$, $\{(1,-),(3,-),(5,-)\}$, $\{(1,-),(4,+),(6,+)\}$,
$\{(1,+),(2,-),(5,+)\}$, $\{(1,+),(2,-),(6,-)\}$, $\{(1,+),(3,+),(4,-)\}$,
$\{(1,+),(3,+),(5,+)\}$, $\{(1,+),(4,-),(6,-)\}$, $\{(2,-),(3,-),(4,+)\}$,
$\{(2,-),(3,-),(6,-)\}$, $\{(2,-),(4,+),(5,+)\}$, $\{(2,+),(3,+),(4,-)\}$,
$\{(2,+),(3,+),(6,+)\}$, $\{(2,+),(4,-),(5,-)\}$, $\{(3,-),(5,-),(6,-)\}$,
$\{(3,+),(5,+),(6,+)\}$, $\{(4,-),(5,-),(6,-)\}$, $\{(4,+),(5,+),(6,+)\}$.
They form the face structure of a combinatorial icosahedron. Each face meets three distinct
antipodal pairs, and opposite faces differ by flipping every $s$. -/
def icosahedronFaces : Finset (Finset (Fin 6 × Bool)) :=
  {{((0 : Fin 6), false), ((1 : Fin 6), true), ((4 : Fin 6), false)},
   {((0 : Fin 6), false), ((1 : Fin 6), true), ((5 : Fin 6), true)},
   {((0 : Fin 6), false), ((2 : Fin 6), false), ((3 : Fin 6), true)},
   {((0 : Fin 6), false), ((2 : Fin 6), false), ((4 : Fin 6), false)},
   {((0 : Fin 6), false), ((3 : Fin 6), true), ((5 : Fin 6), true)},
   {((0 : Fin 6), true), ((1 : Fin 6), false), ((4 : Fin 6), true)},
   {((0 : Fin 6), true), ((1 : Fin 6), false), ((5 : Fin 6), false)},
   {((0 : Fin 6), true), ((2 : Fin 6), true), ((3 : Fin 6), false)},
   {((0 : Fin 6), true), ((2 : Fin 6), true), ((4 : Fin 6), true)},
   {((0 : Fin 6), true), ((3 : Fin 6), false), ((5 : Fin 6), false)},
   {((1 : Fin 6), false), ((2 : Fin 6), false), ((3 : Fin 6), true)},
   {((1 : Fin 6), false), ((2 : Fin 6), false), ((5 : Fin 6), false)},
   {((1 : Fin 6), false), ((3 : Fin 6), true), ((4 : Fin 6), true)},
   {((1 : Fin 6), true), ((2 : Fin 6), true), ((3 : Fin 6), false)},
   {((1 : Fin 6), true), ((2 : Fin 6), true), ((5 : Fin 6), true)},
   {((1 : Fin 6), true), ((3 : Fin 6), false), ((4 : Fin 6), false)},
   {((2 : Fin 6), false), ((4 : Fin 6), false), ((5 : Fin 6), false)},
   {((2 : Fin 6), true), ((4 : Fin 6), true), ((5 : Fin 6), true)},
   {((3 : Fin 6), false), ((4 : Fin 6), false), ((5 : Fin 6), false)},
   {((3 : Fin 6), true), ((4 : Fin 6), true), ((5 : Fin 6), true)}}

/-- **Icosahedron symmetry.** A permutation $g$ of the $12$ vertices is an *icosahedron symmetry*
when it sends each antipodal pair into a single antipodal pair and sends each face to a face;
these are exactly the rotations and reflections of the icosahedron. -/
def isIcosahedronSymmetry (g : Equiv.Perm (Fin 6 × Bool)) : Prop :=
  (∀ p b₁ b₂, (g (p, b₁)).1 = (g (p, b₂)).1) ∧
  ∀ F ∈ icosahedronFaces, Finset.image ⇑g F ∈ icosahedronFaces

/-- **Equivalence of antipodal labelings.** Two bijective labelings $\sigma_1, \sigma_2$ of the six
antipodal pairs by $\{1, \dots, 6\}$ are *equivalent* when an icosahedron symmetry carries one to
the other: $\sigma_2$ of the image pair equals $\sigma_1$ of the original pair at every vertex. -/
def labelingRel (σ₁ σ₂ : Equiv.Perm (Fin 6)) : Prop :=
  ∃ g : Equiv.Perm (Fin 6 × Bool), isIcosahedronSymmetry g ∧
    ∀ v : Fin 6 × Bool, σ₂ (g v).1 = σ₁ v.1

/-- **Face-label triples of a labeling.** For a bijective labeling $\sigma$ of the six antipodal
pairs, the *face-label triple set* is the set of triples of labels appearing on the $20$ faces
(ten distinct triples, since opposite faces carry the same labels); each is a three-element subset
of $\{1, \dots, 6\}$ since every face meets three distinct pairs. -/
def labelingFaceTriples (σ : Equiv.Perm (Fin 6)) : Finset (Finset (Fin 6)) :=
  icosahedronFaces.image (fun F => F.image (fun v : Fin 6 × Bool => σ v.1))

/-- **Antipodally labeled icosahedra.** Let $X = \{1, \dots, 6\}$. An *antipodally labeled
icosahedron* is a bijective labeling of the six antipodal vertex pairs of an icosahedron by $X$,
up to rotation and reflection; $\mathcal{I}$ is the set of these. For $I \in \mathcal{I}$, the
*face-label triple set* $F(I)$ is the set of triples of labels on the faces, each a three-element
subset of $X$. The pair $(\mathcal{I}, F)$ is characterized by: every element comes from a labeling,
two labelings give the same element exactly when equivalent, and $F$ of a labeling is its triple
set.

Source: B. Howard, J. Millson, A. Snowden and R. Vakil, *A description of the outer automorphism of
$S_6$, and the invariants of six points in projective space*, J. Combin. Theory Ser. A 115 (2008),
1296–1303, §1.3, https://arxiv.org/pdf/0710.5916v1. -/
public def_wanted antipodallyLabeledIcosahedra :
  { p : (Σ C : Type, (C → Finset (Finset (Fin 6)))) //
    ∃ mk : Equiv.Perm (Fin 6) → p.1, Function.Surjective mk ∧
      (∀ σ₁ σ₂, mk σ₁ = mk σ₂ ↔ labelingRel σ₁ σ₂) ∧
      ∀ σ, p.2 (mk σ) = labelingFaceTriples σ }

end WantedExt.GroupTheory.AntipodallyLabeledIcosahedraWanted
