/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
the definitions in this file are taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.PlatonicClassification`
(problem `platonic_classification`, submitted by Kim Morrison), distributed under the Apache
License, Version 2.0. lean-eval ships no `NOTICE` file. Changes made: ATLAS rewrote the
docstrings, placed the definitions in the `MathlibExt.Geometry.PlatonicClassificationWanted`
namespace next to the wanted statement `platonic_classification`, and later moved them,
otherwise unchanged, to this module.
-/
module

public import Mathlib
public import MathlibExt.Geometry.Polytope.Projection

/-!
# Flags and regular polytopes

For the convex polytopes of `MathlibExt.Geometry.Polytope.Projection`, this module defines flags of
faces of increasing dimension, symmetries, regular polytopes, similarity, and the number of regular
polytopes in each dimension up to similarity. The classification of the regular polytopes is
the wanted statement `platonic_classification` of
`WantedExt.Geometry.PlatonicClassificationWanted`, which imports this module.
-/

@[expose] public section

-- Keep the names these definitions have on `main`, whose namespace repeats `Geometry`.
set_option linter.dupNamespace false

namespace MathlibExt.Geometry.PlatonicClassificationWanted
namespace Geometry
namespace PlatonicClassification

open scoped Topology

namespace ConvexPolytope

/-- **Flag of a convex polytope.** A flag of a convex polytope $P \subseteq \mathbb{R}^n$ is a
sequence $F_0, F_1, \dots, F_{n-1}$ of faces of $P$ such that each $F_k$ has affine dimension $k$
and $F_i \subsetneq F_j$ whenever $i < j$.

The definition applies to every $P$; it is used for full-dimensional $P$. -/
structure Flag {n : ℕ} (P : ConvexPolytope n) where
  face : Fin n → Set (E n)
  isFace : ∀ k, P.IsFace (face k)
  dim_eq : ∀ k : Fin n, faceDim (face k) = k.val
  strict_mono : ∀ i j : Fin n, i < j → face i ⊂ face j

/-- **Rigid motions.** The rigid motions of $\mathbb{R}^n$ are the affine isometric bijections
$\mathbb{R}^n \to \mathbb{R}^n$. -/
abbrev Isom (n : ℕ) := E n ≃ᵃⁱ[ℝ] E n

/-- **Symmetry of a convex polytope.** An affine isometry $\varphi$ of $\mathbb{R}^n$ is a
symmetry of a convex polytope $P \subseteq \mathbb{R}^n$ if $\varphi(P) = P$. -/
def isSymmetry {n : ℕ} (P : ConvexPolytope n) (φ : Isom n) : Prop :=
  ((φ : E n → E n)) '' P.toSet = P.toSet

/-- **Regular convex polytope.** A convex polytope $P \subseteq \mathbb{R}^n$ is regular
(Platonic) if it is full-dimensional and for any two flags $(F_0, \dots, F_{n-1})$ and
$(G_0, \dots, G_{n-1})$ of $P$ there is an affine isometry $\varphi$ of $\mathbb{R}^n$ with
$\varphi(P) = P$ and $\varphi(F_k) = G_k$ for every $k < n$. -/
def IsRegular {n : ℕ} (P : ConvexPolytope n) : Prop :=
  P.IsFullDim ∧
    ∀ F G : P.Flag, ∃ φ : Isom n,
      P.isSymmetry φ ∧
        ∀ k : Fin n, ((φ : E n → E n)) '' F.face k = G.face k

/-- **Similar polytopes.** Two convex polytopes $P$ and $Q$ in $\mathbb{R}^n$ are **similar** when
there are a real number $a > 0$ and an affine isometry $\varphi$ of $\mathbb{R}^n$ such that the
underlying set of $Q$ is $\{a\,\varphi(x) : x \in P\}$. -/
def Similar {n : ℕ} (P Q : ConvexPolytope n) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ φ : Isom n,
    Q.toSet = (fun x : E n => a • x) '' ((φ : E n → E n) '' P.toSet)

end ConvexPolytope

-- This field moves unchanged from `main`; the structure docstring describes it.
attribute [nolint docBlame] ConvexPolytope.Flag.face

/-- **Regular polytopes.** For $d \in \mathbb{N}$, this is the set of regular (Platonic) convex
polytopes in $\mathbb{R}^d$: the convex polytopes in $\mathbb{R}^d$ that are full-dimensional and
whose symmetry group acts transitively on their flags. -/
def regularPolytopes (d : ℕ) : Set (ConvexPolytope d) :=
  {P | P.IsRegular}

/-- **Similarity of regular polytopes.** For regular convex polytopes $P$ and $Q$ in
$\mathbb{R}^d$, $P$ is related to $Q$ when they are similar as convex polytopes, that is, when
there are a real number $a > 0$ and an affine isometry $\varphi$ of $\mathbb{R}^d$ such that the
underlying set of $Q$ is $\{a\,\varphi(x) : x \in P\}$. -/
def regularSimilar (d : ℕ) (P Q : regularPolytopes d) : Prop :=
  ConvexPolytope.Similar (P : ConvexPolytope d) (Q : ConvexPolytope d)

/-- **Number of Platonic polytopes.** For $d \in \mathbb{N}$, $p_d \in \mathbb{N} \cup \{\infty\}$
is the number of similarity classes of regular convex polytopes in $\mathbb{R}^d$, with
$p_d = \infty$ when there are infinitely many classes. -/
noncomputable def platonicCount (d : ℕ) : ℕ∞ :=
  Set.encard {S : Set (regularPolytopes d) |
    ∃ P, S = {Q : regularPolytopes d | regularSimilar d P Q}}

end PlatonicClassification
end Geometry

end MathlibExt.Geometry.PlatonicClassificationWanted
