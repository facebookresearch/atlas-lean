/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

namespace Geometry.SimplicialComplex

variable {d : ℕ}

/-- **Regular triangulation with prescribed vertices.** A geometric simplicial complex
$T$ is a regular triangulation with vertex set $A$ if it contains $\{a\}$ for every
$a\in A$ and there are heights $h$ on $A$ with the following property: a nonempty
finite set $\sigma$ is a face of $T$ precisely when $\sigma\subseteq A$ and some
affine function $\ell$ satisfies $\ell(a)\le h(a)$ on $A$ with equality on $\sigma$. -/
def IsRegularWithVertices (A : Finset (Fin d → ℝ))
    (T : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) : Prop :=
  (∀ a ∈ A, {a} ∈ T.faces) ∧
    ∃ h : (Fin d → ℝ) → ℝ, ∀ σ : Finset (Fin d → ℝ), σ.Nonempty →
      (σ ∈ T.faces ↔ σ ⊆ A ∧
        ∃ ℓ : AffineMap ℝ (Fin d → ℝ) ℝ,
          (∀ a ∈ A, ℓ a ≤ h a) ∧ (∀ a ∈ σ, ℓ a = h a))

open Classical in
/-- **Geometric bistellar flip.** A flip from $T$ to $U$ exchanges the two
triangulations of a circuit with a common link. The circuit is a disjoint union
$C=P\sqcup N\subseteq A$ whose two nonempty parts have intersecting convex hulls;
deleting any point of $C$ leaves an affinely independent set. The common link $L$
is a family of subsets of $A\setminus C$ containing $\varnothing$ and closed under
taking subsets. The faces removed from $T$ are exactly the $\sigma$ satisfying
$N\subseteq\sigma$, $P\not\subseteq\sigma$, and $(\sigma\setminus C)\in L$.
The faces added to obtain $U$ are given by the same conditions with $P$ and $N$
exchanged. -/
def IsGeometricBistellarFlip (A : Finset (Fin d → ℝ))
    (T U : Geometry.SimplicialComplex ℝ (Fin d → ℝ)) : Prop :=
  ∃ P N : Finset (Fin d → ℝ),
    let C := P ∪ N
    C ⊆ A ∧ P.Nonempty ∧ N.Nonempty ∧ Disjoint P N ∧
      (convexHull ℝ (P : Set (Fin d → ℝ)) ∩
        convexHull ℝ (N : Set (Fin d → ℝ))).Nonempty ∧
      (∀ a ∈ C, AffineIndependent ℝ (fun x : ↥(C.erase a) => x.val)) ∧
      ∃ L : Set (Finset (Fin d → ℝ)),
        ∅ ∈ L ∧
        (∀ σ ∈ L, σ ⊆ (A \ C)) ∧
        (∀ σ ∈ L, ∀ τ ⊆ σ, τ ∈ L) ∧
        T.faces \ U.faces = {σ | N ⊆ σ ∧ ¬ (P ⊆ σ) ∧ (σ \ C) ∈ L} ∧
        U.faces \ T.faces = {σ | P ⊆ σ ∧ ¬ (N ⊆ σ) ∧ (σ \ C) ∈ L}

end Geometry.SimplicialComplex
