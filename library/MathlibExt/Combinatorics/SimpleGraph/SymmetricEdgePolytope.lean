/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence

/-!
# Facets of the symmetric edge polytope

The two ends of an edge give a difference of coordinate vectors. The convex hull of all those
vectors, in both directions, is a polytope in real vertex coordinates. A supporting potential
selects the oriented edges across which it drops by one. Their incidence rank determines the
affine dimension of the face; connectivity then integrates unit drops to integral heights.
-/
namespace SimpleGraph.SymmetricEdgePolytope
open Set Module Submodule
open scoped BigOperators Matrix
variable {V : Type*} [DecidableEq V]

-- Swapping the endpoints negates the vector.
/-- **Oriented edge vector.** `edgeVector u v` is the vector with entry one at `u` minus the vector
with entry one at `v`.

Source: Higashitani, Jochemko and Michałek, [*Arithmetic aspects of symmetric edge polytopes*, §1](https://arxiv.org/pdf/1807.07678v1#page=1), the signed edge generators. -/
@[expose] public def edgeVector (u v : V) : V → ℝ := Pi.single u 1 - Pi.single v 1

private lemma flip (a b : V) : edgeVector b a = -edgeVector a b := by simp [edgeVector]

private def generators (R : V → V → Prop) : Set (V → ℝ) := {x | ∃ a b, R a b ∧ edgeVector a b = x}

/-- **Symmetric edge polytope.** `polytope G` is the convex hull in real vertex coordinates of the
vectors `edgeVector a b` over all ordered adjacent pairs `(a, b)`. Both signs occur, even though the
graph is undirected.

Source: Higashitani, Jochemko and Michałek, [§1](https://arxiv.org/pdf/1807.07678v1#page=1), definition of the symmetric edge polytope. -/
@[expose] public def polytope (G : SimpleGraph V) : Set (V → ℝ) := convexHull ℝ
    {x | ∃ a b, G.Adj a b ∧ edgeVector a b = x}

/-- **Tight spanning graph of a potential.** Keep every vertex and exactly those
edges on which the potential changes by one in absolute value. Isolated vertices are not omitted.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), the tight edge set. -/
@[expose] public def tight {K : Type*} [AddCommGroup K] [Lattice K] [One K]
    (G : SimpleGraph V) (f : V → K) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ |f a - f b| = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, (abs_sub_comm ..).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

-- The face results assume all edge differences are at most one in absolute value.
/-- **Unit level-one section.** For a finite vertex set, `face G f` is the set of points `x` of the
polytope with $\sum_v f(v)\,x(v) = 1$.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), the facet hyperplane. -/
@[expose] public def face [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : Set (V → ℝ) :=
    {x ∈ polytope G | ∑ v, f v * x v = 1}

/-- **Geometric facet.** `IsFacet G F` holds when `F` is a nonempty exposed face of the real
symmetric edge polytope with `finrank (vectorSpan F) + 1 = finrank (vectorSpan (polytope G))`.
Dimensions are the `Module.finrank` of the direction spaces of the affine hulls, not of the ambient
vertex space; `Module.finrank` is `0` on an infinite-dimensional space.

Source: Higashitani, Jochemko and Michałek, [§3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), relative facets. -/
@[expose] public def IsFacet (G : SimpleGraph V) (F : Set (V → ℝ)) := F.Nonempty ∧ IsExposed ℝ
    (polytope G) F ∧ finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ (polytope G))

private noncomputable def eval [Fintype V] (f : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ :=
    ∑ v, f v • LinearMap.proj v

omit [DecidableEq V] in
private lemma eval_apply [Fintype V] (f x : V → ℝ) : eval f x = ∑ v, f v * x v := by
  simp [eval, LinearMap.sum_apply]

private lemma eval_edge [Fintype V] (f : V → ℝ) (a b : V) : eval f (edgeVector a b) = f a - f b :=
    by
  rw [edgeVector, map_sub]; simp [eval_apply, Pi.single_apply]

omit [DecidableEq V] in
private lemma hull_bound (S : Set (V → ℝ)) (L : (V → ℝ) →ₗ[ℝ] ℝ) {c : ℝ} (h : ∀ x ∈ S, L x ≤ c) :
    ∀ x ∈ convexHull ℝ S, L x ≤ c := by
  apply convexHull_min (t := {x | L x ≤ c}) h
  intro x hx y hy a b ha hb eq
  change L (a • x + b • y) ≤ c
  simp only [map_add, map_smul, smul_eq_mul]
  change L x ≤ c at hx
  change L y ≤ c at hy
  nlinarith [congrArg (fun t : ℝ => t * c) eq, mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hb
    (sub_nonneg.mpr hy)]

omit [DecidableEq V] in
private lemma hull_slice (S : Set (V → ℝ)) (L : (V → ℝ) →ₗ[ℝ] ℝ) {c : ℝ} (h : ∀ x ∈ S, L x ≤ c) :
    {x ∈ convexHull ℝ S | L x = c} = convexHull ℝ {x ∈ S | L x = c} := by
  let B := convexHull ℝ {x ∈ S | L x = c}; apply le_antisymm
  · have sub : S ⊆ {x | L x ≤ c ∧ (L x = c → x ∈ B)} :=
      fun x hx => ⟨h x hx, fun eq => subset_convexHull ℝ _ ⟨hx, eq⟩⟩
    have cv : Convex ℝ {x | L x ≤ c ∧ (L x = c → x ∈ B)} := by
      intro x hx y hy a b ha hb eq; obtain ⟨lx, tx⟩ := hx; obtain ⟨ly, ty⟩ := hy
      change L (a • x + b • y) ≤ c ∧ _; simp only [map_add, map_smul, smul_eq_mul]; constructor
      · nlinarith [congrArg (fun t : ℝ => t * c) eq, mul_nonneg ha (sub_nonneg.mpr lx),
          mul_nonneg hb (sub_nonneg.mpr ly)]
      · intro top; by_cases az : a = 0
        · subst a; simp at eq; subst b; simpa using ty (by simpa using top)
        by_cases bz : b = 0
        · subst b; simp at eq; subst a; simpa using tx (by simpa using top)
        apply convex_convexHull ℝ _ (tx ?_) (ty ?_) ha hb eq
        · by_contra! z
          have lt := lt_of_le_of_ne lx z
          nlinarith [congrArg (fun t : ℝ => t * c) eq, mul_pos (lt_of_le_of_ne ha (Ne.symm az))
            (sub_pos.mpr lt), mul_nonneg hb (sub_nonneg.mpr ly)]
        · by_contra! z
          have lt := lt_of_le_of_ne ly z
          nlinarith [congrArg (fun t : ℝ => t * c) eq, mul_pos (lt_of_le_of_ne hb (Ne.symm bz))
            (sub_pos.mpr lt), mul_nonneg ha (sub_nonneg.mpr lx)]
    intro x hx; exact (convexHull_min sub cv hx.1).2 hx.2
  · intro x hx; refine ⟨convexHull_mono (show {x ∈ S | L x = c} ⊆ S from fun _ h => h.1) hx, ?_⟩
    have inc : {x ∈ S | L x = c} ⊆ {x | L x = c} := fun _ m => m.2
    apply convexHull_min inc _ hx
    intro x hx y hy a b _ _ eq
    change L (a • x + b • y) = c
    change L x = c at hx
    change L y = c at hy; simp only [map_add, map_smul, smul_eq_mul, hx, hy, ← add_mul, eq, one_mul]

/-- **Generators on a supporting face.** Suppose the absolute difference of the potential
is at most one on every edge of a finite graph. Its level-one section is the convex hull
of the oriented edge vectors on which the potential drops by exactly one.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, proof, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), the set of tight edge vectors. -/
public theorem face_eq_hull [Fintype V] (G : SimpleGraph V) (f : V → ℝ) (valid :
    ∀ a b, G.Adj a b → |f a - f b| ≤ 1) : face G f = convexHull ℝ {x | ∃ a b, G.Adj a b ∧
      f a - f b = 1 ∧ edgeVector a b = x} := by
  unfold face; simp_rw [← eval_apply]
  change {x ∈ convexHull ℝ (generators G.Adj) | eval f x = 1} = _
  rw [hull_slice]
  · congr 1; ext x; constructor
    · rintro ⟨⟨a, b, h, rfl⟩, v⟩; exact ⟨a, b, h, (eval_edge ..).symm.trans v, rfl⟩
    · rintro ⟨a, b, h, v, rfl⟩; exact ⟨⟨a, b, h, rfl⟩, (eval_edge ..).trans v⟩
  · rintro _ ⟨a, b, h, rfl⟩; rw [eval_edge]; exact (abs_le.mp (valid a b h)).2

private lemma order_rank [Fintype V] (R : V → V → Prop) (H : SimpleGraph V) (sym :
    ∀ a b, H.Adj a b ↔ R a b ∨ R b a) : finrank ℝ (span ℝ
      (generators R)) + Nat.card H.ConnectedComponent = Fintype.card V := by
  classical
  let I := {p : V × V // R p.1 p.2}; let u (e : I) := e.val.1; let v (e : I) := e.val.2
  let B := EndpointMapMultigraph.orientedIncidence u v
  have loop (e : I) : u e ≠ v e := ((sym _ _).mpr (Or.inl e.property)).ne
  have und : EndpointMapMultigraph.underlyingGraph u v = H := by
    ext a b; rw [EndpointMapMultigraph.underlyingGraph_adj, sym]; constructor
    · rintro ⟨_, e, j | j⟩
      · exact Or.inl (j.1 ▸ j.2 ▸ e.property : R a b)
      · exact Or.inr (j.1 ▸ j.2 ▸ e.property : R b a)
    · intro h; refine ⟨((sym _ _).mpr h).ne, ?_⟩; rcases h with m | m
      · exact ⟨⟨(a, b), m⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨(b, a), m⟩, Or.inr ⟨rfl, rfl⟩⟩
  have col (e : I) : B.col e = edgeVector (u e) (v e) := by
    ext x
    simp [B, Matrix.col, EndpointMapMultigraph.orientedIncidence_apply, edgeVector,
      Pi.single_apply, eq_comm]
  have ran : Set.range B.col = generators R := by
    ext x; constructor
    · rintro ⟨e, rfl⟩; exact ⟨_, _, e.property, (col e).symm⟩
    · rintro ⟨a, b, m, rfl⟩; exact ⟨⟨(a, b), m⟩, col _⟩
  have num := EndpointMapMultigraph.rank_orientedIncidence_add_card_connectedComponent u v loop
  change B.rank + _ = _ at num; rwa [Matrix.rank_eq_finrank_span_cols, ran, und] at num

omit [DecidableEq V] in
private lemma hull_direction (S : Set (V → ℝ)) : vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S :=
    by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

omit [DecidableEq V] in
private lemma level_rank [Finite V] (S : Set (V → ℝ)) (L : (V → ℝ) →ₗ[ℝ] ℝ) (lev :
    ∀ x ∈ S, L x = 1) (non : S.Nonempty) : finrank ℝ (vectorSpan ℝ S) + 1 =
      finrank ℝ (span ℝ S) := by
  classical
  obtain ⟨p, hp⟩ := non
  let D := vectorSpan ℝ S; let K := span ℝ ({p} : Set (V → ℝ)); have lp := lev p hp
  have dk : D ≤ LinearMap.ker L := by
    rw [show D = span ℝ ((fun x : V → ℝ => x - p) '' S) from
      vectorSpan_eq_span_vsub_set_right ℝ hp, span_le]
    rintro _ ⟨x, h, rfl⟩; change L (x - p) = 0; rw [map_sub, lev _ h, lp, sub_self]
  have pn : p ≠ 0 := by rintro rfl; simp at lp
  have dis : Disjoint D K := disjoint_span_singleton_of_notMem (fun h => one_ne_zero
    (lp.symm.trans (dk h)))
  -- Split the linear span into its level-zero directions and one level-one point.
  have join : D ⊔ K = span ℝ S := by
    apply le_antisymm
    · apply sup_le
      · rw [show D = span ℝ ((fun x : V → ℝ => x - p) '' S) from
          vectorSpan_eq_span_vsub_set_right ℝ hp, span_le]
        rintro _ ⟨x, h, rfl⟩; exact sub_mem (subset_span h) (subset_span hp)
      · exact span_mono (singleton_subset_iff.mpr hp)
    · rw [span_le]
      intro x hx
      have diff : x - p ∈ D := vsub_mem_vectorSpan ℝ hx hp
      exact (sub_add_cancel x p) ▸ Submodule.add_mem_sup diff (subset_span
        (mem_singleton p) : p ∈ K)
  have num := finrank_sup_add_finrank_inf_eq D K
  rw [dis.eq_bot, finrank_bot, add_zero, join] at num
  simpa only [K, finrank_span_singleton pn] using num.symm

-- In particular the dimension is |V| - 1 for a connected nontrivial graph.
/-- **Dimension of the symmetric edge polytope.** If a graph on a finite vertex set has an edge, the
affine dimension of its symmetric edge polytope plus its number of connected components equals the
number of vertices.

Source: Higashitani, Jochemko and Michałek, [§3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6),
for the sum-zero lattice containing the vertices; the dimension formula is derived here. -/
public theorem polytope_dimension [Fintype V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    finrank ℝ (vectorSpan ℝ (polytope G)) + Nat.card G.ConnectedComponent = Fintype.card V := by
  have pos : edgeVector u v ∈ polytope G := subset_convexHull ℝ _ ⟨u, v, h, rfl⟩
  have neg : -edgeVector u v ∈ polytope G := flip u v ▸ (subset_convexHull ℝ _ ⟨v, u, h.symm,
    rfl⟩ : edgeVector v u ∈ polytope G)
  have zero : 0 ∈ polytope G := by
    rw [← midpoint_self_neg ℝ (edgeVector u v)]; exact (convex_convexHull ℝ _).midpoint_mem pos neg
  have sp : span ℝ (polytope G) = span ℝ (generators G.Adj) :=
    le_antisymm (span_le.mpr (convexHull_min subset_span (span ℝ (generators G.Adj)).convex))
      (span_mono (subset_convexHull ..))
  rw [vectorSpan_eq_span_vsub_set_right ℝ zero]
  have eq : ((fun x : V → ℝ => x -ᵥ (0 : V → ℝ)) '' polytope G) = polytope G := by
    ext x; constructor <;> simp [vsub_eq_sub]
  rw [eq, sp]; exact order_rank G.Adj G (fun x y => ⟨Or.inl, fun h => h.elim id Adj.symm⟩)

-- Isolated vertices of the tight graph count as components as well.
/-- **Dimension of a supporting face.** Suppose the potential `f` changes by at most one in absolute
value along every edge of a graph on a finite vertex set, and its level-one section is nonempty.
Then the affine dimension of the section, plus one, plus the number of connected components of the
tight graph equals the number of vertices.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p.
6](https://arxiv.org/pdf/1807.07678v1#page=6); the formula for general nonempty sections is derived
here. -/
public theorem face_dimension [Fintype V] (G : SimpleGraph V) (f : V → ℝ) (valid :
    ∀ a b, G.Adj a b → |f a - f b| ≤ 1) (non : (face G f).Nonempty) : finrank ℝ (vectorSpan ℝ
      (face G f)) + 1 + Nat.card (tight G f).ConnectedComponent = Fintype.card V := by
  let R (a b : V) := G.Adj a b ∧ f a - f b = 1
  have sym (a b : V) : (tight G f).Adj a b ↔ R a b ∨ R b a := by
    change (G.Adj a b ∧ |f a - f b| = 1) ↔ (_ ∨ _); constructor
    · rintro ⟨adj, h⟩; rcases le_total (f b) (f a) with t | t
      · rw [abs_of_nonneg (sub_nonneg.mpr t)] at h; exact Or.inl ⟨adj, h⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr t)] at h; exact Or.inr ⟨adj.symm, by linarith⟩
    · rintro (⟨a', h⟩ | ⟨a', h⟩)
      · exact ⟨a', by rw [h, abs_one]⟩
      · exact ⟨a'.symm, by rw [abs_sub_comm, h, abs_one]⟩
  have eq : face G f = convexHull ℝ (generators R) := by
    rw [face_eq_hull G f valid]; congr 1; ext x; simp only [generators, R, mem_ofPred_eq, and_assoc]
  rw [eq, convexHull_nonempty_iff] at non
  rw [eq, hull_direction, level_rank (generators R) (eval f) _ non]
  · exact order_rank R _ sym
  · rintro _ ⟨a, b, h, rfl⟩; exact (eval_edge f a b).trans h.2

private lemma edge_mem {G : SimpleGraph V} {a b} (h : G.Adj a b) : edgeVector a b ∈ polytope G :=
    subset_convexHull ℝ _ ⟨a, b, h, rfl⟩

/-- **Membership of an oriented edge in a unit section.** For an edge `ab` of a graph on a finite
vertex set, `edgeVector a b` lies in the level-one section of `f` exactly when $f(a) - f(b) = 1$.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, proof, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), tight oriented generators. -/
public theorem edge_mem_face_iff [Fintype V] {G : SimpleGraph V} {a b} (h : G.Adj a b) (f :
    V → ℝ) : edgeVector a b ∈ face G f ↔ f a - f b = 1 := by
  unfold face; simp only [mem_ofPred_eq, edge_mem h, true_and, ← eval_apply, eval_edge]

private lemma exposed [Fintype V] (G : SimpleGraph V) (f : V → ℝ) (valid :
    ∀ a b, G.Adj a b → |f a - f b| ≤ 1) : IsExposed ℝ (polytope G) (face G f) := by
  let L := eval f
  have upper : ∀ x ∈ polytope G, L x ≤ 1 := hull_bound _ _ (by rintro _ ⟨a, b, h, rfl⟩; exact
    (eval_edge f a b) ▸ (abs_le.mp (valid a b h)).2)
  rintro ⟨w, m⟩
  have eq : L w = 1 := (eval_apply ..).trans m.2
  refine ⟨L.toContinuousLinearMap, ?_⟩
  ext x
  change (x ∈ polytope G ∧ _) ↔ (x ∈ polytope G ∧ _); apply and_congr_right; intro hx; constructor
  · intro t y hy; change L y ≤ L x; rw [show L x = 1 from (eval_apply ..).trans t]; exact upper y hy
  · intro t; rw [← eval_apply]; exact (upper x hx).antisymm (eq ▸ t w m.1)

private lemma nonempty_face_of_tight [Fintype V] [Nontrivial V] {G : SimpleGraph V} {f : V → ℝ}
    (h : (tight G f).Connected) : (face G f).Nonempty := by
  let a : V := Classical.arbitrary V; obtain ⟨b, e⟩ := h.preconnected.exists_adj_of_nontrivial a
  obtain ⟨ed, eq⟩ := e; by_cases le : f b ≤ f a
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at eq; exact ⟨_, (edge_mem_face_iff ed f).mpr eq⟩
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge le))] at eq
    exact ⟨_, (edge_mem_face_iff ed.symm f).mpr (by linarith)⟩

/-- **Facet criterion for a real supporting potential.** On a connected graph with at least two
vertices and a finite vertex set, a potential with edge differences of absolute value at most one
defines a facet exactly when its tight edges connect every vertex.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6); real-potential form before root normalization. -/
public theorem facet_iff_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V} (conn :
    G.Connected) (f : V → ℝ) (valid : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) : IsFacet G (face G f) ↔
      (tight G f).Connected := by
  let a : V := Classical.arbitrary V
  obtain ⟨b, adj⟩ := conn.preconnected.exists_adj_of_nontrivial a
  have dim := polytope_dimension G adj; rw [card_connectedComponent_eq_one_iff.mpr conn] at dim
  constructor
  · rintro ⟨non, _, codim⟩
    apply card_connectedComponent_eq_one_iff.mp; have num := face_dimension G f valid non; omega
  · intro h
    have non := nonempty_face_of_tight h
    refine ⟨non, exposed G f valid, ?_⟩
    have num := face_dimension G f valid non
    rw [card_connectedComponent_eq_one_iff.mpr h] at num; omega

omit [DecidableEq V] in
private lemma path_lift {G : SimpleGraph V} {P : V → Prop} (step : ∀
    {a b}, G.Adj a b → P a → P b) {a b : V} (p : G.Walk a b) (pa : P a) : P b := by
  induction p with
  | nil => exact pa
  | cons h _ ih => exact ih (step h pa)

omit [DecidableEq V] in
private lemma integral {G : SimpleGraph V} {f : V → ℝ} {o : V} (root : f o = 0) (conn :
    (tight G f).Connected) : ∃ g : V → ℤ, g o = 0 ∧ ∀ u, (g u : ℝ) = f u := by
  have vals (u : V) : ∃ z : ℤ, (z : ℝ) = f u := by
    obtain ⟨p⟩ := conn o u
    apply path_lift (P := fun a => ∃ z : ℤ, (z : ℝ) = f a) _ p ⟨0, by simpa using root.symm⟩
    intro a b h; rintro ⟨z, e⟩; have eq := h.2; by_cases le : f b ≤ f a
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at eq; exact ⟨z - 1, by push_cast; linarith⟩
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge le))] at eq; exact ⟨z + 1, by push_cast; linarith⟩
  choose g hg using vals; refine ⟨g, ?_, hg⟩; exact_mod_cast ((hg o).trans root)

-- The root condition removes the freedom of adding a constant.
/-- **Rooted integer facet labels.** `Label G o g` holds when `g o = 0`, $|g(a) - g(b)| \le 1$ on
every edge, and the edges with unit difference connect all the vertices.

Source: Higashitani, Jochemko and Michałek, [§3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), vertex functions modulo constants. -/
@[expose] public def Label (G : SimpleGraph V) (o : V) (g : V → ℤ) := g o = 0 ∧
    (∀ a b, G.Adj a b → |g a - g b| ≤ 1) ∧ (tight G (fun v => (g v : ℝ))).Connected

omit [DecidableEq V] in
private lemma real_valid {G : SimpleGraph V} {o : V} {g : V → ℤ} (h : Label G o g) (a b : V) (e :
    G.Adj a b) : |(g a : ℝ) - g b| ≤ 1 := by
  exact_mod_cast h.2.1 a b e

private lemma recover [Fintype V] [Nontrivial V] {G : SimpleGraph V} (conn : G.Connected) (o :
    V) {F : Set (V → ℝ)} (facet : IsFacet G F) : ∃ g : V → ℤ, Label G o g ∧ F =
      face G (fun v => (g v : ℝ)) := by
  classical
  have base := facet
  obtain ⟨non, exp, codim⟩ := facet
  obtain ⟨w, wm⟩ := non
  obtain ⟨L, ex⟩ := exp ⟨w, wm⟩
  let c := L w; have wh := ex ▸ wm; change w ∈ polytope G ∧ ∀ x ∈ polytope G, L x ≤ c at wh
  have feq : F = {x ∈ polytope G | L x = c} := by
    rw [ex]; ext x; constructor
    · rintro ⟨hx, m⟩; exact ⟨hx, (wh.2 x hx).antisymm (m w wh.1)⟩
    · rintro ⟨hx, m⟩; exact ⟨hx, fun y hy => m ▸ wh.2 y hy⟩
  let R := generators G.Adj
  have slice : F = convexHull ℝ {x ∈ R | L x = c} :=
    feq.trans (hull_slice R L.toLinearMap (fun x hx => wh.2 x (subset_convexHull ℝ _ hx)))
  have sides {a b} (h : G.Adj a b) : L (edgeVector a b) ≤ c ∧ -L (edgeVector a b) ≤ c := by
    refine ⟨wh.2 _ (edge_mem h), ?_⟩; rw [← map_neg, ← flip]; exact wh.2 _ (edge_mem h.symm)
  -- A nonpositive maximum would tie every generator with its negative, exposing all of P.
  have pos : 0 < c := by
    by_contra! no
    have all : {x ∈ R | L x = c} = R := by
      ext x; constructor
      · exact And.left
      · rintro hx
        refine ⟨hx, ?_⟩; obtain ⟨a, b, h, rfl⟩ := hx; have z := sides h; linarith [z.1, z.2]
    have full : F = polytope G := by rw [slice, all]; rfl
    rw [full] at codim; omega
  let f (v : V) := (L (Pi.single v 1) - L (Pi.single o 1)) / c
  have diff (a b : V) : f a - f b = L (edgeVector a b) / c := by simp [f, edgeVector, map_sub]; ring
  have valid (a b : V) (h : G.Adj a b) : |f a - f b| ≤ 1 := by
    rw [diff, abs_div, abs_of_pos pos, div_le_one pos, abs_le]
    have s := sides h; exact ⟨by linarith [s.2], s.1⟩
  have actual : F = face G f := by
    rw [slice, face_eq_hull G f valid]; congr 1; ext x; constructor
    · rintro ⟨⟨a, b, h, rfl⟩, m⟩
      exact ⟨a, b, h, by rw [diff, m, div_self pos.ne'], rfl⟩
    · rintro ⟨a, b, h, m, rfl⟩
      refine ⟨⟨a, b, h, rfl⟩, ?_⟩; rwa [diff, div_eq_one_iff_eq pos.ne'] at m
  have tightC := (facet_iff_connected conn f valid).mp (actual ▸ base)
  obtain ⟨g, zero, hg⟩ := integral (o := o) (by simp [f]) tightC
  have castEq : (fun v => (g v : ℝ)) = f := funext hg
  refine ⟨g, ⟨zero, ?_, castEq ▸ tightC⟩, castEq ▸ actual⟩
  intro a b h; have t := valid a b h; rw [← hg a, ← hg b] at t; exact_mod_cast t

private lemma same_label [Fintype V] {G : SimpleGraph V} {o : V} {g h : V → ℤ} (a :
    Label G o g) (b : Label G o h) (same : face G (fun v => (g v : ℝ)) =
      face G (fun v => (h v : ℝ))) : g = h := by
  funext v
  obtain ⟨p⟩ := a.2.2 o v; apply path_lift (P := fun v => g v = h v) _ p (a.1.trans b.1.symm)
  intro u v ed eq
  obtain ⟨e, sl⟩ := ed
  have transfer (x y : V) (hxy : G.Adj x y) (d : (g x : ℝ) - g y = 1) : (h x : ℝ) - h y = 1 :=
    (edge_mem_face_iff hxy _).mp (same ▸ (edge_mem_face_iff hxy _).mpr d)
  change |(g u : ℝ) - g v| = 1 at sl; have eq' : (g u : ℝ) = h u := by exact_mod_cast eq
  apply Int.cast_injective (α := ℝ); by_cases le : (g v : ℝ) ≤ g u
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at sl; linarith [transfer _ _ e sl]
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge le))] at sl
    linarith [transfer _ _ e.symm (by linarith)]

-- The exposing functional need not be given by integer coefficients.
/-- **Geometric facets are exactly the uniquely labeled sections.** Fix a root `o` in a finite
connected graph with at least two vertices. A set `F` is a facet exactly when exactly one label `g`
(`Label G o g`) has `F` as its level-one section: each facet arises from exactly one such label, and
a set cut out by exactly one such label is a facet.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), with explicit recovery and root normalization. -/
public theorem facet_iff_unique [Fintype V] [Nontrivial V] {G : SimpleGraph V} (conn :
    G.Connected) (o : V) (F : Set (V → ℝ)) : IsFacet G F ↔ ∃! g : V → ℤ, Label G o g ∧ F =
      face G (fun v => (g v : ℝ)) := by
  constructor
  · intro h
    obtain ⟨g, ok, eq⟩ := recover conn o h
    exact ⟨g, ⟨ok, eq⟩, fun h ⟨ok', eq'⟩ => same_label ok' ok (eq'.symm.trans eq)⟩
  · rintro ⟨g, ⟨ok, rfl⟩, _⟩; exact (facet_iff_connected conn _ (real_valid ok)).mpr ok.2.2

-- This counts geometric facet subsets, not choices of a normal or of a tight spanning tree.
/-- **Bijection from labels to facet subsets.** For a finite connected graph with at least two
vertices, `labelEquiv` sends a label `g` (`Label G o g`) to its level-one section, a bijection onto
the facets.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), facet functions modulo additive constants. -/
public noncomputable def labelEquiv [Fintype V] [Nontrivial V] {G : SimpleGraph V} (conn :
    G.Connected) (o : V) : {g : V → ℤ // Label G o g} ≃ {F : Set (V → ℝ) // IsFacet G F} :=
  Equiv.ofBijective (fun g => ⟨face G (fun x => (g.val x : ℝ)), (facet_iff_connected conn _
    (real_valid g.property)).mpr g.property.2.2⟩) (by
    constructor
    · intro g h eq; exact Subtype.ext (same_label g.property h.property (congrArg Subtype.val eq))
    · intro F; obtain ⟨g, h, eq⟩ := recover conn o F.property; exact ⟨⟨g, h⟩, Subtype.ext eq.symm⟩)

omit [DecidableEq V] in
private lemma tree_labels [Finite V] {G : SimpleGraph V} (tree : G.IsTree) (o : V) : Nat.card
    {g : V → ℤ // Label G o g} = 2 ^ Nat.card G.edgeSet := by
  classical
  let _ := Fintype.ofFinite V
  let u (e : G.edgeSet) := e.val.out.1; let v (e : G.edgeSet) := e.val.out.2
  have ends (e : G.edgeSet) : s(u e, v e) = e.val := Sym2.mk_fst_out_snd_out _
  have adj (e : G.edgeSet) : G.Adj (u e) (v e) := (show s(u e, v e) ∈ G.edgeSet from
    (ends e).symm ▸ e.property)
  have orient {a b : V} (h : G.Adj a b) : ∃ e : G.edgeSet, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e =
    a) := ⟨⟨s(a, b), h⟩, Sym2.eq_iff.mp (ends _)⟩
  have und : EndpointMapMultigraph.underlyingGraph u v = G := by
    ext a b; rw [EndpointMapMultigraph.underlyingGraph_adj]; constructor
    · rintro ⟨_, e, h | h⟩
      · exact h.1 ▸ h.2 ▸ adj e
      · exact h.1 ▸ h.2 ▸ (adj e).symm
    · intro m; exact ⟨m.ne, orient m⟩
  let B := EndpointMapMultigraph.orientedIncidence u v
  have rank := EndpointMapMultigraph.rank_orientedIncidence_add_card_connectedComponent u v
    (fun e => (adj e).ne)
  rw [und, card_connectedComponent_eq_one_iff.mpr tree.connected] at rank
  have cnt := (isTree_iff_connected_and_card.mp tree).2
  rw [Nat.card_eq_fintype_card (α := G.edgeSet), Nat.card_eq_fintype_card (α := V)] at cnt
  -- On a tree the incidence matrix has full column rank. Thus arbitrary edge signs
  -- are gradients, not just sign choices that happen to satisfy cycle constraints.
  have onto : Function.Surjective B.vecMul := Matrix.vecMul_surjective_iff_rank_eq_card.mpr
    (by change (EndpointMapMultigraph.orientedIncidence u v).rank = _; omega)
  let S := {g : V → ℤ // Label G o g}
  let signs (g : S) (e : G.edgeSet) : Bool := decide (g.val (u e) - g.val (v e) = 1)
  have slopes (g : S) (e : G.edgeSet) : g.val (u e) - g.val (v e) =
    1 ∨ g.val (u e) - g.val (v e) = -1 := by
    let H := tight G (fun x => (g.val x : ℝ)); have sub : H ≤ G := fun _ _ h => h.1
    have rev : G ≤ H := (isTree_iff_minimal_connected.mp tree).le_of_le g.property.2.2 sub
    have t := (rev (adj e)).2
    change |(g.val (u e) : ℝ) - g.val (v e)| = 1 at t
    have z : |g.val (u e) - g.val (v e)| = 1 := by
      exact_mod_cast t
    by_cases le : g.val (v e) ≤ g.val (u e)
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at z; exact Or.inl z
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge le))] at z; exact Or.inr (by omega)
  have inj : Function.Injective signs := by
    intro g h eq
    have gradients (e : G.edgeSet) : g.val (u e) - g.val (v e) = h.val (u e) - h.val (v e) := by
      have se := congrFun eq e
      have iff : (g.val (u e) - g.val (v e) = 1) ↔ (h.val (u e) - h.val (v e) = 1) := by
        simpa [signs] using se
      rcases slopes g e with m | m <;> rcases slopes h e with n | n <;> omega
    apply Subtype.ext
    funext x
    obtain ⟨p⟩ := tree.connected o x
    apply path_lift (P := fun z => g.val z = h.val z) _ p (g.property.1.trans h.property.1.symm)
    intro a b ed m
    obtain ⟨e, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := orient ed <;> have t :=
      gradients e <;> rw [hu, hv] at t <;> omega
  have surj : Function.Surjective signs := by
    intro bit
    let target (e : G.edgeSet) : ℝ := if bit e then 1 else - 1
    obtain ⟨f, hf⟩ := onto target; let p (x : V) := f x - f o
    have grad (e : G.edgeSet) : p (u e) - p (v e) = target e := by
      have eq := congrFun hf e
      change (f ᵥ* EndpointMapMultigraph.orientedIncidence u v) e = _ at eq
      rw [EndpointMapMultigraph.vecMul_orientedIncidence_apply] at eq; dsimp [p]; linarith
    have unit (a b : V) (h : G.Adj a b) : |p a - p b| = 1 := by
      obtain ⟨e, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := orient h
      · have t := grad e; rw [hu, hv] at t; rw [t]; cases k : bit e <;> simp [target, k]
      · have t := grad e
        rw [hu, hv] at t; rw [abs_sub_comm, t]; cases k : bit e <;> simp [target, k]
    have teq : tight G p = G := by ext a b; exact and_iff_left_of_imp (unit a b)
    have hc : (tight G p).Connected := by rw [teq]; exact tree.connected
    obtain ⟨g, zero, gp⟩ := integral (o := o) (by simp [p]) hc
    have funEq : (fun x => (g x : ℝ)) = p := funext gp
    have good : Label G o g := by
      refine ⟨zero, ?_, ?_⟩
      · intro a b h; have t := unit a b h; rw [← gp a, ← gp b] at t; exact_mod_cast t.le
      · rw [funEq, teq]; exact tree.connected
    refine ⟨⟨g, good⟩, ?_⟩; funext e; have t := grad e; rw [← gp _, ← gp _] at t; cases b : bit e
    · have z : g (u e) - g (v e) = -1 := by
        exact_mod_cast (show (g (u e) : ℝ) - g (v e) = -1 from by simpa [target, b] using t)
      simp [signs, z]
    · have z : g (u e) - g (v e) = 1 := by
        exact_mod_cast (show (g (u e) : ℝ) - g (v e) = 1 from by simpa [target, b] using t)
      simp [signs, z]
  have eq := Nat.card_congr (Equiv.ofBijective signs ⟨inj, surj⟩)
  rw [Nat.card_fun] at eq
  simpa only [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using eq

-- Each edge has two independent choices of unit difference, and either sign extends uniquely to a
-- rooted labeling.
/-- **Number of facets for a tree.** The symmetric edge polytope of a tree on a finite set of at
least two vertices has exactly `2^(|V|−1)` facets.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p.
6](https://arxiv.org/pdf/1807.07678v1#page=6); the count for trees is derived here (the star case is
Proposition 3.4, p. 6). -/
public theorem tree_facet_count [Fintype V] [Nontrivial V] {G : SimpleGraph V} (tree :
    G.IsTree) : Nat.card {F : Set (V → ℝ) // IsFacet G F} = 2 ^ (Fintype.card V - 1) := by
  let o : V := Classical.arbitrary V
  rw [← Nat.card_congr (labelEquiv tree.connected o), tree_labels tree o]
  congr 1
  have eq := (isTree_iff_connected_and_card.mp tree).2
  rw [Nat.card_eq_fintype_card (α := V)] at eq; omega

omit [DecidableEq V] in
private lemma cast_graph (G : SimpleGraph V) (g : V → ℤ) : tight G g = tight G (fun v => (g v :
    ℝ)) := by
  ext a b
  change (G.Adj a b ∧ _) ↔ (G.Adj a b ∧ _)
  apply and_congr_right; intro _; change |g a - g b| = 1 ↔ |(g a : ℝ) - g b| = 1; norm_cast

-- It uses only integer comparisons and connectivity of the retained unit-difference edges; no
-- real-polytope computation is required.
/-- **Finite verifier for an offered facet potential.** `check G o g` is true exactly when
`g o = 0`, $|g(a) - g(b)| \le 1$ on every edge, and the edges with $|g(a) - g(b)| = 1$ connect all
the vertices; that is, it decides `Label G o g` (`check_iff`).

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), the two graph tests with normalization. -/
@[expose] public def check [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (g :
    V → ℤ) : Bool := by
  let _ : DecidableRel (tight G g).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a b ∧
    |g a - g b| = 1))
  exact decide (g o = 0 ∧ (∀ a b, G.Adj a b → |g a - g b| ≤ 1) ∧ (tight G g).Connected)

-- The geometric correspondence (`labelEquiv`) applies when the input graph is connected and
-- nontrivial.
/-- **Correctness of the verifier.** For a graph on a finite vertex set, `check G o g` is true
exactly when `Label G o g`.

Source: Higashitani, Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6), finite integer formulation. -/
public theorem check_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (g :
    V → ℤ) : check G o g = true ↔ Label G o g := by
  let _ : DecidableRel (tight G g).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a b ∧
    |g a - g b| = 1))
  unfold check Label; rw [decide_eq_true_eq, cast_graph]

omit [DecidableEq V] in
private lemma walk_bound {G : SimpleGraph V} {g : V → ℤ} (valid :
    ∀ a b, G.Adj a b → |g a - g b| ≤ 1) {a b : V} (p : G.Walk a b) : |g a - g b| ≤
      (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have t := abs_sub_le (g u) (g v) (g w)
    have b := valid _ _ e; simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega

omit [DecidableEq V] in
private lemma height [Finite V] {G : SimpleGraph V} {g : V → ℤ} {o : V} (ok : Label G o g) (v :
    V) : |g v|<Nat.card V := by
  obtain ⟨p, hp⟩ := ok.2.2.exists_isPath o v
  have b := walk_bound (G := tight G (fun v => (g v : ℝ))) (fun a b h => ok.2.1 a b h.1) p
  rw [ok.1, zero_sub, abs_neg] at b; have len := hp.length_lt_natCard; omega

-- No valid label is lost: along a simple path from the root, each step changes the label by at most
-- one (`mem_labels_iff`).
/-- **Finite inventory of rooted facet labels.** `labels G o` is the set of integer functions with
all values in $[1-|V|, |V|-1]$ that pass `check G o`.

Source: derived here, a bounded enumeration of the facet labels of Higashitani, Jochemko and
Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6). -/
@[expose] public def labels [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) :
    Finset (V → ℤ) := (Fintype.piFinset (fun _ : V => Finset.Icc (1 - (Fintype.card V : ℤ))
      ((Fintype.card V : ℤ) - 1))).filter (fun g => check G o g)

/-- **Exact inventory membership.** For a graph on a finite vertex set, `g ∈ labels G o` exactly
when `Label G o g`.

Source: derived here, completeness of our bounded enumeration of the facet labels of Higashitani,
Jochemko and Michałek, [Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6). -/
public theorem mem_labels_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (g :
    V → ℤ) : g ∈ labels G o ↔ Label G o g := by
  rw [labels, Finset.mem_filter, check_iff, and_iff_right_iff_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro v
  have b := height h v; rw [Nat.card_eq_fintype_card, abs_lt] at b; apply Finset.mem_Icc.mpr; omega

-- Nothing is counted twice when a face has several tight spanning trees.
/-- **Counting facets by the finite inventory.** For a connected graph on a finite set of at least
two vertices, the number of elements of `labels G o` is the number of facets of the symmetric edge
polytope.

Source: derived here, our enumeration of the facet labels of Higashitani, Jochemko and Michałek,
[Theorem 3.1, p. 6](https://arxiv.org/pdf/1807.07678v1#page=6). -/
public theorem card_labels [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (o : V) : (labels G o).card = Nat.card {F : Set (V →
      ℝ) // IsFacet G F} := by
  rw [← Nat.card_congr (labelEquiv conn o)]
  have eq : ↥(labels G o) ≃ {g : V → ℤ // Label G o g} :=
    Equiv.subtypeEquivRight (mem_labels_iff G o)
  simpa only [Nat.card_eq_fintype_card (α := ↥(labels G o)), Fintype.card_coe] using
    Nat.card_congr eq

end SimpleGraph.SymmetricEdgePolytope
