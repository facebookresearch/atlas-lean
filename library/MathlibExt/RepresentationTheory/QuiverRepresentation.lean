/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.QuiverGIT

/-!
# Representations of a finite quiver

A representation of a finite quiver $Q$ over a field $k$ places a $k$-vector space at each vertex
and a $k$-linear map along each arrow, from the space at its source to the space at its target. A
morphism of representations is a family of linear maps, one at each vertex, that commutes with
the arrow maps, and it is an isomorphism when every one of these maps is bijective. The spaces
may have any dimension.

## Main definitions

* `MathlibExt.RepresentationTheory.QuiverRepresentation`: a representation of a finite quiver
  over a field.
* `MathlibExt.RepresentationTheory.QuiverRepresentation.Hom`: a morphism of representations.
* `MathlibExt.RepresentationTheory.QuiverRepresentation.Hom.IsIso`: a morphism whose linear maps
  are all bijective.

## Main results

* `MathlibExt.RepresentationTheory.QuiverRepresentation.Hom.isIso_iff_exists_inverse`: a morphism
  is an isomorphism exactly when some morphism in the opposite direction is inverse to it at every
  vertex.

## Conventions

The quiver is a `MathlibExt.AlgebraicGeometry.QuiverGIT.FiniteQuiver`: finitely many vertices and
arrows, with source and target maps, so parallel arrows and loops are allowed.

Related declarations: `MathlibExt.CategoryTheory.DerivedQuiverStability.Representations`,
`MathlibExt.AlgebraicGeometry.QuiverGIT.Representation`.

## References

* [H. Krause, *Representations of quivers via reflection functors* (Bielefeld course notes,
  arXiv:0804.1428v2, §1.2, p. 2, and §1.3, pp. 2–3 (isomorphisms); the base field is arbitrary
  (§1, p. 1))][krauseQuiverReflectionV2] (not read; unverified)
* P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59,
  authors’ book copy (§2.8, Definitions 2.8.3 and 2.8.10, pp. 19 and 21) (the repository page
  gives no full reference) (not read; unverified)
-/

public section

namespace MathlibExt.RepresentationTheory

open MathlibExt.AlgebraicGeometry.QuiverGIT (FiniteQuiver)

universe u v w

/-- **Representation of a finite quiver.** Let $Q$ be a finite quiver with vertex set $I$ and
arrow set $H$, where the arrow $h$ starts at $s(h)$ and ends at $t(h)$, and let $k$ be a field. A
representation $V$ of $Q$ over $k$ consists of a $k$-vector space $V_i$ for each vertex $i \in I$
and a $k$-linear map $V_h \colon V_{s(h)} \to V_{t(h)}$ for each arrow $h \in H$.

The spaces may have any dimension, the zero space and infinite-dimensional spaces included.
Parallel arrows carry unrelated maps, a loop at $i$ carries an arbitrary endomorphism of $V_i$,
and a quiver without arrows asks only for the spaces.

Source: as defined on the repository page [Representations of a finite
quiver](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Algebra/associative-algebras/quiver-representations-gabriel/representation.md),
which credits [H. Krause, *Representations of quivers via reflection functors* (Bielefeld course
notes, arXiv:0804.1428v2, §1.2, p. 2, and §1.3, pp. 2–3 (isomorphisms); the base field is
arbitrary (§1, p. 1))][krauseQuiverReflectionV2] (not read; unverified); P. Etingof et al.,
*Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy
(§2.8, Definitions 2.8.3 and 2.8.10, pp. 19 and 21) (the repository page gives no full reference)
(not read; unverified). -/
structure QuiverRepresentation (Q : FiniteQuiver) (k : Type u) [Field k] :
    Type (max u (v + 1)) where
  /-- The vector space $V_i$ at the vertex $i$. -/
  space : Q.Vertex → Type v
  /-- The additive group structure of each vertex space. -/
  [addCommGroup : ∀ i, AddCommGroup (space i)]
  /-- The $k$-vector space structure of each vertex space. -/
  [module : ∀ i, Module k (space i)]
  /-- The linear map $V_h \colon V_{s(h)} \to V_{t(h)}$ along the arrow $h$. -/
  map : ∀ h : Q.Arrow, space (Q.source h) →ₗ[k] space (Q.target h)

namespace QuiverRepresentation

attribute [instance] addCommGroup module

variable {Q : FiniteQuiver} {k : Type u} [Field k]

/-- **Morphism of representations of a finite quiver.** Let $V$ and $W$ be representations of a
finite quiver $Q$ over a field $k$. A morphism $f \colon V \to W$ is a family of $k$-linear maps
$f_i \colon V_i \to W_i$, one for each vertex $i$, such that
$W_h \circ f_{s(h)} = f_{t(h)} \circ V_h$ for every arrow $h$.

If $Q$ has no arrows, every family of linear maps is a morphism. The identity maps form a morphism
$V \to V$, and the zero maps form a morphism $V \to W$.

Source: as defined on the repository page [Representations of a finite
quiver](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Algebra/associative-algebras/quiver-representations-gabriel/representation.md),
which credits [H. Krause, *Representations of quivers via reflection functors* (Bielefeld course
notes, arXiv:0804.1428v2, §1.2, p. 2, and §1.3, pp. 2–3 (isomorphisms); the base field is
arbitrary (§1, p. 1))][krauseQuiverReflectionV2] (not read; unverified); P. Etingof et al.,
*Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy
(§2.8, Definitions 2.8.3 and 2.8.10, pp. 19 and 21) (the repository page gives no full reference)
(not read; unverified). -/
@[ext]
structure Hom (V : QuiverRepresentation.{u, v} Q k) (W : QuiverRepresentation.{u, w} Q k) where
  /-- The linear map $f_i \colon V_i \to W_i$ at the vertex $i$. -/
  app : ∀ i, V.space i →ₗ[k] W.space i
  /-- The square of each arrow commutes: $W_h \circ f_{s(h)} = f_{t(h)} \circ V_h$. -/
  comm : ∀ h, (W.map h).comp (app (Q.source h)) = (app (Q.target h)).comp (V.map h)

namespace Hom

variable {V : QuiverRepresentation.{u, v} Q k} {W : QuiverRepresentation.{u, w} Q k}

/-- **Isomorphism of representations of a finite quiver.** Let $f \colon V \to W$ be a morphism of
representations of a finite quiver $Q$ over a field $k$. Then $f$ is an isomorphism if the linear
map $f_i \colon V_i \to W_i$ is bijective for every vertex $i$.

If $Q$ has no vertices, every morphism is an isomorphism. The identity morphism of a
representation is an isomorphism, and the zero morphism $V \to W$ is one exactly when every $V_i$
and every $W_i$ is the zero space.

Source: as defined on the repository page [Representations of a finite
quiver](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Algebra/associative-algebras/quiver-representations-gabriel/representation.md),
which credits [H. Krause, *Representations of quivers via reflection functors* (Bielefeld course
notes, arXiv:0804.1428v2, §1.2, p. 2, and §1.3, pp. 2–3 (isomorphisms); the base field is
arbitrary (§1, p. 1))][krauseQuiverReflectionV2] (not read; unverified); P. Etingof et al.,
*Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy
(§2.8, Definitions 2.8.3 and 2.8.10, pp. 19 and 21) (the repository page gives no full reference)
(not read; unverified). -/
def IsIso (f : Hom V W) : Prop :=
  ∀ i, Function.Bijective (f.app i)

/-- **Isomorphisms of quiver representations, vertex by vertex.** A morphism $f \colon V \to W$
of representations of a finite quiver over a field is an isomorphism exactly when the linear map
$f_i \colon V_i \to W_i$ is bijective for every vertex $i$. If the quiver has no vertices, both
sides hold for every morphism.

Source: as defined on the repository page [Representations of a finite
quiver](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Algebra/associative-algebras/quiver-representations-gabriel/representation.md),
which credits [H. Krause, *Representations of quivers via reflection functors* (Bielefeld course
notes, arXiv:0804.1428v2, §1.2, p. 2, and §1.3, pp. 2–3 (isomorphisms); the base field is
arbitrary (§1, p. 1))][krauseQuiverReflectionV2] (not read; unverified); P. Etingof et al.,
*Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy
(§2.8, Definitions 2.8.3 and 2.8.10, pp. 19 and 21) (the repository page gives no full reference)
(not read; unverified). -/
theorem isIso_iff {f : Hom V W} : f.IsIso ↔ ∀ i, Function.Bijective (f.app i) :=
  Iff.rfl

/-- **Isomorphisms of quiver representations are the invertible morphisms.** Let
$f \colon V \to W$ be a morphism of representations of a finite quiver $Q$ over a field $k$. Then
$f$ is an isomorphism exactly when there is a morphism $g \colon W \to V$ with
$g_i \circ f_i = \mathrm{id}_{V_i}$ and $f_i \circ g_i = \mathrm{id}_{W_i}$ for every vertex $i$.

In particular, the inverse family of linear maps of an isomorphism again commutes with the arrow
maps. If $Q$ has no vertices, both sides hold for every morphism.

Source: derived here. -/
theorem isIso_iff_exists_inverse {f : Hom V W} :
    f.IsIso ↔ ∃ g : Hom W V, (∀ i, (g.app i).comp (f.app i) = LinearMap.id) ∧
      ∀ i, (f.app i).comp (g.app i) = LinearMap.id := by
  constructor
  · intro hf
    let e : ∀ i, V.space i ≃ₗ[k] W.space i := fun i => LinearEquiv.ofBijective (f.app i) (hf i)
    refine ⟨⟨fun i => (e i).symm.toLinearMap, fun h => ?_⟩, fun i => ?_, fun i => ?_⟩
    · ext y
      apply (hf (Q.target h)).injective
      have hc := LinearMap.congr_fun (f.comm h) ((e (Q.source h)).symm y)
      simp only [LinearMap.comp_apply] at hc
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← hc]
      have hs : f.app (Q.source h) ((e (Q.source h)).symm y) = y :=
        (e (Q.source h)).apply_symm_apply y
      have ht : f.app (Q.target h) ((e (Q.target h)).symm (W.map h y)) = W.map h y :=
        (e (Q.target h)).apply_symm_apply (W.map h y)
      rw [hs, ht]
    · ext x
      exact (e i).symm_apply_apply x
    · ext y
      exact (e i).apply_symm_apply y
  · rintro ⟨g, hgf, hfg⟩ i
    refine ⟨fun x y hxy => ?_, fun y => ⟨g.app i y, LinearMap.congr_fun (hfg i) y⟩⟩
    have hx := LinearMap.congr_fun (hgf i) x
    have hy := LinearMap.congr_fun (hgf i) y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]

end Hom

end QuiverRepresentation

end MathlibExt.RepresentationTheory
