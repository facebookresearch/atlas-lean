/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Data.List.Chain
import Mathlib.Order.Preorder.Finite

/-!
# Chromatic number and directed paths

Choose an inclusion-maximal set of arcs that go downhill under some integer labelling. Within
this acyclic subgraph, label each vertex by the largest number of edges on a path starting there.
These heights still decrease on every chosen arc. If an omitted arc joined two equal heights,
breaking that tie in its favor would keep every chosen arc and add one more. Hence the heights
color the original graph, not merely the acyclic subgraph. In the opposite direction, orienting
edges by a proper coloring bounds the order of every directed path by the number of colors.
-/

namespace Digraph

variable {V : Type*} [Finite V]

/-- **Maximum number of vertices on a directed path.** For a finite digraph $D$, take the largest
number of vertices in a list without repetitions whose consecutive vertices follow arcs of $D$.
The empty list has order zero, so the value on a graph without vertices is zero.

Source: B. Roy, *Nombre chromatique et plus longs chemins d’un graphe*,
[Theorem 1, pp. 129–131](https://www.numdam.org/item/M2AN_1967__1_5_129_0.pdf#page=2);
the empty graph uses the zero-order convention. -/
public noncomputable def longestPathOrder (D : Digraph V) : ℕ :=
  D.finite_paths.toFinset.sup List.length

/-- **Attainment of the greatest directed path order.** In a finite digraph the set of vertex
counts of directed paths has a greatest element, its longest path order. The empty list is
allowed, also when the vertex type is empty.

Source: B. Roy, *Nombre chromatique et plus longs chemins d’un graphe*,
[maximum in the bound on p. 131](https://www.numdam.org/item/M2AN_1967__1_5_129_0.pdf#page=4).
The empty case uses order zero. -/
public theorem longestPathOrder_isGreatest (D : Digraph V) :
    IsGreatest (List.length '' D.paths) D.longestPathOrder := by
  have h : [] ∈ D.paths := ⟨by simp, by simp⟩
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup D.finite_paths.toFinset
    ⟨[], D.finite_paths.mem_toFinset.mpr h⟩ List.length
  refine ⟨⟨p, D.finite_paths.mem_toFinset.mp hp, he.symm⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact Finset.le_sup (f := List.length) (D.finite_paths.mem_toFinset.mpr hq)

omit [Finite V] in
private lemma acyclic_of_descent {A : Digraph V} (f : V → ℕ)
    (h : ∀ u v, A.Adj u v → f v < f u) : A.IsAcyclic := by
  intro u cycle
  have descend {x y} (path : Relation.TransGen A.Adj x y) : f y < f x := by
    induction path with
    | single hxy => exact h _ _ hxy
    | tail _ hyz ih => exact (h _ _ hyz).trans ih
  exact (lt_irrefl _) (descend cycle)

private lemma path_heights (A : Digraph V) (ha : A.IsAcyclic) :
    ∃ h : V → ℕ, (∀ u v, A.Adj u v → h v < h u) ∧
      ∀ v, ∃ t : List V, v :: t ∈ A.paths ∧ t.length = h v := by
  classical
  let := Fintype.ofFinite V
  let tails (v : V) := {t : List V | v :: t ∈ A.paths}
  have finiteTails (v : V) : (tails v).Finite :=
    A.finite_paths.preimage (f := List.cons v) (fun _ _ _ _ he => (List.cons.inj he).2)
  have best (v : V) : ∃ t ∈ tails v, ∀ s ∈ tails v, s.length ≤ t.length := by
    have h : [] ∈ tails v := ⟨by simp, by simp⟩
    simpa using (finiteTails v).toFinset.exists_max_image List.length
      ⟨[], (finiteTails v).mem_toFinset.mpr h⟩
  choose t ht hmax using best
  refine ⟨fun v => (t v).length, fun u v huv => ?_, fun v => ⟨_, ht v, rfl⟩⟩
  have hc : (u :: v :: t v).IsChain A.Adj := List.isChain_cons_cons.mpr ⟨huv, (ht v).1⟩
  exact hmax u (v :: t v) ⟨hc, ha.nodup_of_isChain hc⟩

private def downhill (D : Digraph V) (f : V → ℕ) : Digraph V :=
  ⟨fun u v => D.Adj u v ∧ f v < f u⟩

private lemma color_by_path_order (D : Digraph V) :
    D.toSimpleGraphInclusive.Colorable D.longestPathOrder := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨_, ⟨f, rfl⟩, maximal⟩ := (Set.range (downhill D)).toFinite.exists_maximal
    (Set.range_nonempty (downhill D))
  let A := downhill D f
  have ha : A.IsAcyclic := acyclic_of_descent f fun _ _ he => he.2
  obtain ⟨h, desc, att⟩ := path_heights A ha
  have sep (u v : V) (huv : D.Adj u v) (hne : u ≠ v) : h u ≠ h v := by
    intro he
    let g (x : V) := 2 * h x + if x = u then 1 else 0
    have keep : A ≤ downhill D g := by
      intro x y hxy
      refine ⟨hxy.1, ?_⟩
      have := desc x y hxy
      simp only [g]; split_ifs <;> omega
    have extra : (downhill D g).Adj u v := ⟨huv, by simp [g, he, hne.symm]⟩
    have old : A.Adj u v := maximal (Set.mem_range_self g) keep extra
    exact he.not_gt (desc u v old)
  have bound (v : V) : h v < D.longestPathOrder := by
    obtain ⟨t, ht, len⟩ := att v
    have hd : v :: t ∈ D.paths := ⟨ht.1.imp (fun _ _ e => e.1), ht.2⟩
    have := (D.longestPathOrder_isGreatest).2 (Set.mem_image_of_mem List.length hd)
    simp only [List.length_cons, len] at this
    omega
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨h v, bound v⟩) ?_⟩
  rintro u v ⟨hne, huv | hvu⟩ he
  · exact sep u v huv hne (congrArg Fin.val he)
  · exact sep v u hvu hne.symm (congrArg Fin.val he.symm)

/-- **A directed path witnesses the chromatic number.** In a finite digraph some directed path
has at least as many distinct vertices as the chromatic number of its underlying simple graph.
Two different vertices are adjacent in that graph if there is an arc in either direction.
The witness may be empty when there are no vertices.

Source: B. Roy, *Nombre chromatique et plus longs chemins d’un graphe*,
[Theorem 1, pp. 129–131](https://www.numdam.org/item/M2AN_1967__1_5_129_0.pdf#page=2).
The simple underlying graph ignores loops. -/
public theorem exists_path_ge_chromaticNumber (D : Digraph V) :
    ∃ p ∈ D.paths, D.toSimpleGraphInclusive.chromaticNumber ≤ (p.length : ℕ∞) := by
  obtain ⟨p, hp, len⟩ := D.longestPathOrder_isGreatest.1
  exact ⟨p, hp, len ▸ (color_by_path_order D).chromaticNumber_le⟩

end Digraph

namespace SimpleGraph

variable {V : Type*} [Finite V]

/-- **A coloring gives an acyclic orientation with short paths.** If a finite simple graph
admits a proper $k$-coloring, there is an acyclic orientation in which each directed path has
at most $k$ vertices.

Source: B. Roy, *Nombre chromatique et plus longs chemins d’un graphe*,
[Theorem 2 and proof, pp. 131–132](https://www.numdam.org/item/M2AN_1967__1_5_129_0.pdf#page=4);
this is the path-order consequence of orienting by colors, without the extra layer properties. -/
public theorem Colorable.exists_acyclic_orientation_longestPathOrder_le {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : ∃ D : Digraph V, G.IsOrientation D.Adj ∧ D.IsAcyclic ∧
      D.longestPathOrder ≤ k := by
  obtain ⟨c⟩ := hc
  let D : Digraph V := ⟨fun u v => G.Adj u v ∧ c v < c u⟩
  have ho : G.IsOrientation D.Adj := by
    refine ⟨fun _ _ h => h.1, fun u v huv => ?_⟩
    rcases lt_or_gt_of_ne (c.valid huv) with h | h
    · exact Or.inr ⟨⟨huv.symm, h⟩, fun e => h.asymm e.2⟩
    · exact Or.inl ⟨⟨huv, h⟩, fun e => h.asymm e.2⟩
  refine ⟨D, ho, Digraph.acyclic_of_descent (fun v => (c v).val) (fun _ _ e => e.2), ?_⟩
  obtain ⟨p, hp, len⟩ := D.longestPathOrder_isGreatest.1
  have hchain : (p.map c).IsChain (· > ·) := (List.isChain_map c).2 (hp.1.imp fun _ _ e => e.2)
  have hn := (List.isChain_iff_pairwise.mp hchain).imp ne_of_gt
  simpa [len] using (List.Nodup.length_le_card hn)

/-- **Chromatic number as a minimum over orientations.** For a finite simple graph $G$, the
least possible order of a longest directed path among all orientations of $G$ is its chromatic
number. Path order counts vertices; the empty graph has value zero.

Source: B. Roy, *Nombre chromatique et plus longs chemins d’un graphe*,
[p. 131, before Theorem 2](https://www.numdam.org/item/M2AN_1967__1_5_129_0.pdf#page=4). -/
public theorem isLeast_longestPathOrder_orientations (G : SimpleGraph V) :
    IsLeast {k : ℕ | ∃ D : Digraph V, G.IsOrientation D.Adj ∧ D.longestPathOrder = k}
      G.chromaticNumber.toNat := by
  classical
  let := Fintype.ofFinite V
  have lower (D : Digraph V) (ho : G.IsOrientation D.Adj) :
      G.chromaticNumber.toNat ≤ D.longestPathOrder := by
    have he : D.toSimpleGraphInclusive = G := by
      ext u v
      constructor
      · rintro ⟨_, huv | hvu⟩
        · exact ho.1 _ _ huv
        · exact (ho.1 _ _ hvu).symm
      · intro huv
        exact ⟨huv.ne, (ho.2 u v huv).imp And.left And.left⟩
    have hc := (Digraph.color_by_path_order D).chromaticNumber_le
    rw [he] at hc
    simpa using ENat.toNat_le_toNat hc (ENat.natCast_ne_top _)
  obtain ⟨D, ho, _, hle⟩ := (colorable_chromaticNumber (colorable_of_fintype G))
    |>.exists_acyclic_orientation_longestPathOrder_le
  refine ⟨⟨D, ho, le_antisymm hle (lower D ho)⟩, ?_⟩
  rintro _ ⟨D', hD', rfl⟩
  exact lower D' hD'

end SimpleGraph
