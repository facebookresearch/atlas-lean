/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.StdBasis

/-!
# Piecewise-linear embeddings of finite simplicial complexes into Euclidean space

Let $K$ be a finite family of finite subsets of $\mathbb{N}$, such as a finite abstract simplicial
complex (`IsSimplicialComplex K`). Each vertex $v$ of $K$ is realized as the coordinate unit
vector $e_v$ of the real vector space $\mathbb{R}^{V(K)}$ of functions on the vertex set $V(K)$,
and the geometric realization $|K|$ is the union of the convex hulls of the unit vectors of the
nonempty faces of $K$. A finite simplicial subdivision of $K$ is a geometric simplicial complex
in $\mathbb{R}^{V(K)}$ with finitely many faces whose simplices have union $|K|$ and each lie in
the realization of a face of $K$. A map $|K| \to \mathbb{R}^m$ is piecewise linear (PL) when it
is affine on every simplex of some finite simplicial subdivision, and a PL embedding is an
injective PL map.

## Main definitions

* `vertices`, `faceRealization`, `realization`: the vertex set $V(K)$, the realization of a face
  and the geometric realization $|K| \subseteq \mathbb{R}^{V(K)}$.
* `IsSubdivision`: finite simplicial subdivisions of $K$.
* `IsPLMap`, `IsPLEmbedding`, `PLEmbeds`: PL maps $|K| \to \mathbb{R}^m$, PL embeddings, and
  PL embeddability of $K$ in $\mathbb{R}^m$.

## Main results

* `exists_isSubdivision`: a finite abstract simplicial complex has a finite simplicial
  subdivision.
* `isPLMap_affineMap`: for a finite abstract simplicial complex, the restriction of an affine map
  to $|K|$ is PL.
* `plEmbeds_of_card_vertices_le`: a finite abstract simplicial complex with $n$ vertices
  PL-embeds in $\mathbb{R}^m$ for every $m \ge n$.
* `plEmbeds_zero_iff`: a finite abstract simplicial complex PL-embeds in $\mathbb{R}^0$ exactly
  when $|K|$ has at most one point.
* `plEmbeds_of_realization_eq_empty`: a family with empty realization, such as $\emptyset$ or
  $\{\emptyset\}$, PL-embeds in every $\mathbb{R}^m$.

## References

* [J. Matoušek, M. Tancer and U. Wagner, *Hardness of embedding simplicial complexes in
  $\mathbb{R}^d$* (Section 2)][matousek2009hardness]
-/

public section

namespace MathlibExt.Topology.PLEmbedding

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-- **Vertices of a finite family of finite sets.** For a finite family $K$ of finite subsets of
$\mathbb{N}$, such as a finite abstract simplicial complex, the vertex set $V(K)$ is the union of
the members of $K$.

Source: the ATLAS roadmap page *Piecewise-linear embedding into Euclidean space*. -/
def vertices (K : Finset (Finset ℕ)) : Finset ℕ :=
  K.biUnion id

/-- **Realization of a face.** For a finite family $K$ of finite subsets of $\mathbb{N}$, let
$\mathbb{R}^{V(K)}$ be the real vector space of functions from the vertex set $V(K)$ to
$\mathbb{R}$, with basis the coordinate unit vectors $e_v$ for $v \in V(K)$ ($e_v(v) = 1$ and
$e_v(w) = 0$ for $w \ne v$). For a finite set $\sigma \subseteq \mathbb{N}$, the realization of
$\sigma$ is the convex hull in $\mathbb{R}^{V(K)}$ of the unit vectors $e_v$ of the vertices
$v \in V(K)$ with $v \in \sigma$. It is empty when no vertex of $K$ lies in $\sigma$.

Source: the ATLAS roadmap page *Piecewise-linear embedding into Euclidean space*. -/
def faceRealization (K : Finset (Finset ℕ)) (σ : Finset ℕ) : Set (vertices K → ℝ) :=
  convexHull ℝ ((fun v : vertices K => Pi.single v (1 : ℝ)) '' {v | (v : ℕ) ∈ σ})

/-- **Geometric realization.** For a finite family $K$ of finite subsets of $\mathbb{N}$, the
geometric realization $|K| \subseteq \mathbb{R}^{V(K)}$ is the union of the realizations
(`faceRealization`) of the nonempty faces $\sigma \in K$, the convex hulls of the coordinate unit
vectors of their elements. It is empty when $K$ has no nonempty face, as for $K = \emptyset$ and
$K = \{\emptyset\}$.

Source: the ATLAS roadmap page *Piecewise-linear embedding into Euclidean space*;
[J. Matoušek, M. Tancer and U. Wagner, *Hardness of embedding simplicial complexes in
$\mathbb{R}^d$* (Section 2, p. 5)][matousek2009hardness], for the polyhedron of a geometric
simplicial complex, the union of its simplices. -/
def realization (K : Finset (Finset ℕ)) : Set (vertices K → ℝ) :=
  ⋃ σ ∈ K, ⋃ (_ : σ.Nonempty), faceRealization K σ

/-- **Finite simplicial subdivision.** Let $K$ be a finite family of finite subsets of
$\mathbb{N}$. A geometric simplicial complex $S$ in $\mathbb{R}^{V(K)}$ is a set of nonempty,
affinely independent finite sets of points, its faces, closed under nonempty subsets, whose
simplices (the convex hulls of the faces) meet pairwise inside the simplex of their common
points. It is a finite simplicial subdivision of $K$ when it has finitely many faces, the union
of its simplices is the geometric realization $|K|$, and the simplex of each face of $S$ lies in
the realization of some face of $K$.

Source: [J. Matoušek, M. Tancer and U. Wagner, *Hardness of embedding simplicial complexes in
$\mathbb{R}^d$* (Section 2, p. 5)][matousek2009hardness]; the ATLAS roadmap page
*Piecewise-linear embedding into Euclidean space*. -/
def IsSubdivision (K : Finset (Finset ℕ))
    (S : Geometry.SimplicialComplex ℝ (vertices K → ℝ)) : Prop :=
  S.faces.Finite ∧ S.space = realization K ∧
    ∀ s ∈ S.faces, ∃ σ ∈ K, convexHull ℝ (s : Set (vertices K → ℝ)) ⊆ faceRealization K σ

/-- **PL maps.** For a finite family $K$ of finite subsets of $\mathbb{N}$ and $m \in \mathbb{N}$,
a map $f : |K| \to \mathbb{R}^m$ into the Euclidean space of dimension $m$ is piecewise linear
(PL) when it is affine on every simplex of some finite simplicial subdivision $S$ of $K$: for
every face $s$ of $S$ there is an affine map $g : \mathbb{R}^{V(K)} \to \mathbb{R}^m$ with
$f(x) = g(x)$ for every point $x$ of the simplex of $s$.

Source: [J. Matoušek, M. Tancer and U. Wagner, *Hardness of embedding simplicial complexes in
$\mathbb{R}^d$* (Section 2, pp. 5–6)][matousek2009hardness]; the ATLAS roadmap page
*Piecewise-linear embedding into Euclidean space*. -/
def IsPLMap (K : Finset (Finset ℕ)) (m : ℕ) (f : realization K → EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∃ S : Geometry.SimplicialComplex ℝ (vertices K → ℝ), IsSubdivision K S ∧
    ∀ s ∈ S.faces, ∃ g : (vertices K → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x : realization K, (x : vertices K → ℝ) ∈ convexHull ℝ (s : Set (vertices K → ℝ)) →
        f x = g x

/-- **PL embeddings.** For a finite family $K$ of finite subsets of $\mathbb{N}$ and
$m \in \mathbb{N}$, a PL embedding of $K$ into $\mathbb{R}^m$ is an injective map
$f : |K| \to \mathbb{R}^m$ that is PL (`IsPLMap`): affine on every simplex of some finite
simplicial subdivision of $K$.

Source: [J. Matoušek, M. Tancer and U. Wagner, *Hardness of embedding simplicial complexes in
$\mathbb{R}^d$* (Section 2, p. 6)][matousek2009hardness]; the ATLAS roadmap page
*Piecewise-linear embedding into Euclidean space*. -/
def IsPLEmbedding (K : Finset (Finset ℕ)) (m : ℕ)
    (f : realization K → EuclideanSpace ℝ (Fin m)) : Prop :=
  Function.Injective f ∧ IsPLMap K m f

/-- **PL embeddability.** For $m \in \mathbb{N}$, a finite family $K$ of finite subsets of
$\mathbb{N}$ PL-embeds into $\mathbb{R}^m$ when some map $|K| \to \mathbb{R}^m$ is a PL
embedding (`IsPLEmbedding`).

Source: [J. Matoušek, M. Tancer and U. Wagner, *Hardness of embedding simplicial complexes in
$\mathbb{R}^d$* (Section 1, p. 2, and Section 2, p. 6)][matousek2009hardness]. -/
def PLEmbeds (K : Finset (Finset ℕ)) (m : ℕ) : Prop :=
  ∃ f : realization K → EuclideanSpace ℝ (Fin m), IsPLEmbedding K m f

/-! ### Unfolding the definitions -/

-- Membership in the vertex set.
theorem mem_vertices {K : Finset (Finset ℕ)} {v : ℕ} : v ∈ vertices K ↔ ∃ σ ∈ K, v ∈ σ := by
  rw [vertices, Finset.mem_biUnion]
  rfl

-- `faceRealization` as a convex hull.
theorem faceRealization_def (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    faceRealization K σ =
      convexHull ℝ ((fun v : vertices K => Pi.single v (1 : ℝ)) '' {v | (v : ℕ) ∈ σ}) := by
  rw [faceRealization]

-- Membership in the geometric realization.
theorem mem_realization {K : Finset (Finset ℕ)} {x : vertices K → ℝ} :
    x ∈ realization K ↔ ∃ σ ∈ K, σ.Nonempty ∧ x ∈ faceRealization K σ := by
  rw [realization]
  simp only [Set.mem_iUnion, exists_prop]

-- The conditions of `IsSubdivision`.
theorem isSubdivision_iff {K : Finset (Finset ℕ)}
    {S : Geometry.SimplicialComplex ℝ (vertices K → ℝ)} :
    IsSubdivision K S ↔ S.faces.Finite ∧ S.space = realization K ∧
      ∀ s ∈ S.faces, ∃ σ ∈ K, convexHull ℝ (s : Set (vertices K → ℝ)) ⊆ faceRealization K σ := by
  rw [IsSubdivision]

-- The condition of `IsPLMap`.
theorem isPLMap_iff {K : Finset (Finset ℕ)} {m : ℕ}
    {f : realization K → EuclideanSpace ℝ (Fin m)} :
    IsPLMap K m f ↔ ∃ S : Geometry.SimplicialComplex ℝ (vertices K → ℝ), IsSubdivision K S ∧
      ∀ s ∈ S.faces, ∃ g : (vertices K → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
        ∀ x : realization K, (x : vertices K → ℝ) ∈ convexHull ℝ (s : Set (vertices K → ℝ)) →
          f x = g x := by
  rw [IsPLMap]

-- The conditions of `IsPLEmbedding`.
theorem isPLEmbedding_iff {K : Finset (Finset ℕ)} {m : ℕ}
    {f : realization K → EuclideanSpace ℝ (Fin m)} :
    IsPLEmbedding K m f ↔ Function.Injective f ∧ IsPLMap K m f := by
  rw [IsPLEmbedding]

-- The condition of `PLEmbeds`.
theorem plEmbeds_iff {K : Finset (Finset ℕ)} {m : ℕ} :
    PLEmbeds K m ↔ ∃ f : realization K → EuclideanSpace ℝ (Fin m), IsPLEmbedding K m f := by
  rw [PLEmbeds]

/-! ### The realization of a simplicial complex as a subdivision -/

open Classical in
/-- The finite set of the coordinate unit vectors of the vertices of `K` that lie in `σ`. -/
private noncomputable def facePoints (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    Finset (vertices K → ℝ) :=
  (Finset.univ.filter fun v : vertices K => (v : ℕ) ∈ σ).image fun v => Pi.single v (1 : ℝ)

private theorem coe_facePoints (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    (facePoints K σ : Set (vertices K → ℝ)) =
      (fun v : vertices K => Pi.single v (1 : ℝ)) '' {v | (v : ℕ) ∈ σ} := by
  ext x
  simp [facePoints]

private theorem mem_facePoints {K : Finset (Finset ℕ)} {σ : Finset ℕ} {x : vertices K → ℝ} :
    x ∈ facePoints K σ ↔ ∃ v : vertices K, (v : ℕ) ∈ σ ∧ Pi.single v (1 : ℝ) = x := by
  rw [← Finset.mem_coe, coe_facePoints]
  rfl

/-- All coordinate unit vectors together are affinely independent. -/
private theorem affineIndependent_range (K : Finset (Finset ℕ)) :
    AffineIndependent ℝ ((↑) : Set.range (fun v : vertices K => Pi.single v (1 : ℝ)) →
      (vertices K → ℝ)) :=
  (Pi.linearIndependent_single_one (vertices K) ℝ).affineIndependent.range

private theorem coe_facePoints_subset_range (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    (facePoints K σ : Set (vertices K → ℝ)) ⊆
      Set.range fun v : vertices K => Pi.single v (1 : ℝ) := by
  rw [coe_facePoints]
  exact Set.image_subset_range _ _

private theorem facePoints_subset_all (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    facePoints K σ ⊆ facePoints K (vertices K) := fun x hx => by
  obtain ⟨v, -, rfl⟩ := mem_facePoints.1 hx
  exact mem_facePoints.2 ⟨v, v.2, rfl⟩

private theorem affineIndependent_facePoints (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    AffineIndependent ℝ ((↑) : facePoints K σ → (vertices K → ℝ)) :=
  (affineIndependent_range K).mono (coe_facePoints_subset_range K σ)

/-- The geometric simplicial complex whose faces are the sets of coordinate unit vectors of the
nonempty faces of a simplicial complex `K`. -/
private noncomputable def stdComplex (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    Geometry.SimplicialComplex ℝ (vertices K → ℝ) :=
  Geometry.SimplicialComplex.ofErase (facePoints K '' (K : Set (Finset ℕ)))
    (fun _ ⟨σ, _, hσ⟩ => hσ ▸ affineIndependent_facePoints K σ)
    (by
      classical
      rintro _ t hts ⟨σ, hσ, rfl⟩
      refine ⟨σ.filter fun v => ∃ hv : v ∈ vertices K, Pi.single ⟨v, hv⟩ (1 : ℝ) ∈ t,
        hK σ hσ _ (Finset.filter_subset _ _), ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨v, hv, rfl⟩ := mem_facePoints.1 hx
        obtain ⟨-, hv', hvt⟩ := Finset.mem_filter.1 hv
        exact hvt
      · intro hx
        obtain ⟨v, hv, rfl⟩ := mem_facePoints.1 (hts hx)
        exact mem_facePoints.2 ⟨v, Finset.mem_filter.2 ⟨hv, v.2, hx⟩, rfl⟩)
    (fun _ ⟨σ, _, hσ⟩ _ ⟨τ, _, hτ⟩ => by
      subst hσ hτ
      exact ((affineIndependent_facePoints K (vertices K)).convexHull_inter
        (facePoints_subset_all K σ) (facePoints_subset_all K τ)).ge)

private theorem mem_faces_stdComplex {K : Finset (Finset ℕ)} {hK : IsSimplicialComplex K}
    {s : Finset (vertices K → ℝ)} :
    s ∈ (stdComplex K hK).faces ↔ s ∈ facePoints K '' (K : Set (Finset ℕ)) ∧ s ≠ ∅ :=
  Iff.rfl

private theorem space_stdComplex (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    (stdComplex K hK).space = realization K := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff, mem_realization]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨⟨σ, hσ, rfl⟩, -⟩ := mem_faces_stdComplex.1 hs
    refine ⟨σ, hσ, ?_, by rwa [faceRealization_def, ← coe_facePoints]⟩
    obtain ⟨y, hy⟩ := convexHull_nonempty_iff.1 ⟨x, hx⟩
    obtain ⟨v, hv, -⟩ := mem_facePoints.1 (Finset.mem_coe.1 hy)
    exact ⟨v, hv⟩
  · rintro ⟨σ, hσ, ⟨v, hv⟩, hx⟩
    refine ⟨facePoints K σ, mem_faces_stdComplex.2 ⟨⟨σ, hσ, rfl⟩, ?_⟩,
      by rwa [coe_facePoints, ← faceRealization_def]⟩
    have hvK : v ∈ vertices K := mem_vertices.2 ⟨σ, hσ, hv⟩
    exact Finset.ne_empty_of_mem (mem_facePoints.2 ⟨⟨v, hvK⟩, hv, rfl⟩)

private theorem isSubdivision_stdComplex (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    IsSubdivision K (stdComplex K hK) := by
  refine isSubdivision_iff.2 ⟨?_, space_stdComplex K hK, fun s hs => ?_⟩
  · refine ((K.finite_toSet.image (facePoints K)).subset fun s hs => ?_)
    exact (mem_faces_stdComplex.1 hs).1
  · obtain ⟨⟨σ, hσ, rfl⟩, -⟩ := mem_faces_stdComplex.1 hs
    exact ⟨σ, hσ, by rw [faceRealization_def, ← coe_facePoints]⟩

/-! ### Main results -/

/-- **Finite simplicial subdivisions exist.** Every finite abstract simplicial complex $K$
(`IsSimplicialComplex K`) has a finite simplicial subdivision.

Source: derived here. -/
theorem exists_isSubdivision {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    ∃ S : Geometry.SimplicialComplex ℝ (vertices K → ℝ), IsSubdivision K S :=
  ⟨stdComplex K hK, isSubdivision_stdComplex K hK⟩

/-- **Affine maps are PL.** For a finite abstract simplicial complex $K$, $m \in \mathbb{N}$ and an
affine map $g : \mathbb{R}^{V(K)} \to \mathbb{R}^m$, the restriction of $g$ to the geometric
realization $|K|$ is a PL map.

Source: derived here. -/
theorem isPLMap_affineMap {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) {m : ℕ}
    (g : (vertices K → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsPLMap K m fun x => g x := by
  obtain ⟨S, hS⟩ := exists_isSubdivision hK
  exact isPLMap_iff.2 ⟨S, hS, fun _ _ => ⟨g, fun _ _ => rfl⟩⟩

/-- A linear map from the coordinate space of `K` into `ℝ^m`, which is injective when `K` has at
most `m` vertices: it copies the coordinates of the vertices, listed in some order, to the first
coordinates. -/
private noncomputable def coordMap (K : Finset (Finset ℕ)) (m : ℕ) :
    (vertices K → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun j : Fin m =>
    if h : (j : ℕ) < Fintype.card (vertices K) then
      LinearMap.proj ((Fintype.equivFin (vertices K)).symm ⟨j, h⟩)
    else 0

private theorem coordMap_injective {K : Finset (Finset ℕ)} {m : ℕ} (h : (vertices K).card ≤ m) :
    Function.Injective (coordMap K m) := by
  intro x y hxy
  funext v
  have hv : ((Fintype.equivFin (vertices K) v : Fin _) : ℕ) < m :=
    lt_of_lt_of_le (Fintype.equivFin (vertices K) v).2 (by simpa using h)
  have hlt : ((Fintype.equivFin (vertices K) v : Fin _) : ℕ) < (vertices K).card := by
    simpa using (Fintype.equivFin (vertices K) v).2
  have := congrFun hxy ⟨_, hv⟩
  simpa [coordMap, hlt] using this

/-- **Embeddings by coordinates.** Let $K$ be a finite abstract simplicial complex with $n$
vertices. Then $K$ PL-embeds into $\mathbb{R}^m$ for every $m \ge n$.

Source: derived here. -/
theorem plEmbeds_of_card_vertices_le {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K)
    {m : ℕ} (h : (vertices K).card ≤ m) : PLEmbeds K m := by
  let g : (vertices K → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ coordMap K m).toAffineMap
  refine plEmbeds_iff.2 ⟨fun x => g x, isPLEmbedding_iff.2 ⟨fun x y hxy => ?_,
    isPLMap_affineMap hK g⟩⟩
  apply Subtype.ext
  apply coordMap_injective h
  simpa [g] using hxy

/-- **Embeddings into a point.** A finite abstract simplicial complex $K$ PL-embeds into
$\mathbb{R}^0$ exactly when its geometric realization $|K|$ has at most one point.

Source: derived here. -/
theorem plEmbeds_zero_iff {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    PLEmbeds K 0 ↔ (realization K).Subsingleton := by
  constructor
  · rintro ⟨f, hf, -⟩ x hx y hy
    have : f ⟨x, hx⟩ = f ⟨y, hy⟩ :=
      (EuclideanSpace.equiv (Fin 0) ℝ).injective (Subsingleton.elim _ _)
    exact congrArg Subtype.val (hf this)
  · intro h
    exact ⟨_, fun x y _ => Subtype.ext (h x.2 y.2),
      isPLMap_affineMap hK (AffineMap.const ℝ (vertices K → ℝ) 0)⟩

/-- **Empty realizations.** A finite family $K$ of finite subsets of $\mathbb{N}$ whose geometric
realization $|K|$ is empty, such as $K = \emptyset$ or $K = \{\emptyset\}$, PL-embeds into
$\mathbb{R}^m$ for every $m \in \mathbb{N}$.

Source: derived here. -/
theorem plEmbeds_of_realization_eq_empty {K : Finset (Finset ℕ)} (h : realization K = ∅)
    (m : ℕ) : PLEmbeds K m := by
  have hx : ∀ x : realization K, False := fun ⟨x, hx⟩ => by
    rw [h] at hx
    exact hx
  refine ⟨fun x => (hx x).elim, fun x => (hx x).elim, ⊥, ⟨?_, ?_, fun s hs => ?_⟩,
    fun s hs => ?_⟩
  · rw [Geometry.SimplicialComplex.faces_bot]
    exact Set.finite_empty
  · rw [Geometry.SimplicialComplex.space_bot, h]
  all_goals
    rw [Geometry.SimplicialComplex.faces_bot] at hs
    exact hs.elim

end MathlibExt.Topology.PLEmbedding
