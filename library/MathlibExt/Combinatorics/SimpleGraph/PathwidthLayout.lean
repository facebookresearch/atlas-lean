/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Order.Lattice.Nat

/-!
# Pathwidth, vertex separation, and interval completions

A layout introduces one vertex at a time. Immediately before the next introduction, remember
exactly the earlier vertices with a neighbor still to come. Together with the new vertex they
form one bag. In the other direction, sort the vertices by the first bag containing them,
breaking ties arbitrarily. This produces the same optimum without requiring the given bags
to introduce just one vertex at a time.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- **Path decomposition by a sequence of bags.** A finite sequence of finite vertex sets covers
the vertices and contains the ends of each edge together in some bag. The bags containing any
fixed vertex occur consecutively.

Source: H. L. Bodlaender, M. R. Fellows and D. M. Thilikos, *Derivation of algorithms for
cutwidth and related graph layout parameters*, [§2, Definition 1, pp. 2–3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2002/2002-032.pdf#page=3),
crediting Robertson and Seymour for pathwidth. -/
@[expose] public def IsPathDecomposition {r : ℕ} (B : Fin r → Finset V) : Prop :=
  (∀ v, ∃ t, v ∈ B t) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    ∀ v i j l, i ≤ j → j ≤ l → v ∈ B i → v ∈ B l → v ∈ B j

/-- **Pathwidth at most a given bound.** Some path decomposition has every bag of size at
most $k+1$. The nonnegative bound convention includes graphs with no vertices.

Source: H. L. Bodlaender, M. R. Fellows and D. M. Thilikos, *Derivation of algorithms for
cutwidth and related graph layout parameters*, [§2, p. 3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2002/2002-032.pdf#page=4),
for pathwidth as the minimum of the largest bag size minus one. -/
@[expose] public def HasPathwidthAtMost (k : ℕ) : Prop :=
  ∃ r, ∃ B : Fin r → Finset V, G.IsPathDecomposition B ∧ ∀ t, (B t).card ≤ k + 1

variable [Fintype V] {n : ℕ}

/-- **Live vertices of a layout.** The frontier just before position $i$ is the set of earlier
vertices with at least one neighbor at or beyond $i$.

Source: H. L. Bodlaender, M. R. Fellows and D. M. Thilikos, *Derivation of algorithms for
cutwidth and related graph layout parameters*, [§2, Definition 3(5), p. 3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2002/2002-032.pdf#page=4). -/
@[expose] public def layoutFrontier [DecidableRel G.Adj] (e : V ≃ Fin n) (i : Fin n) : Finset V :=
  univ.filter fun x => e x < i ∧ ∃ y, G.Adj x y ∧ i ≤ e y

variable {G} {r k : ℕ}

private lemma front [DecidableRel G.Adj] {e : V ≃ Fin n} {i : Fin n} {v : V} :
    v ∈ G.layoutFrontier e i ↔ e v < i ∧ ∃ w, G.Adj v w ∧ i ≤ e w := by simp [layoutFrontier]

private abbrev bag [DecidableRel G.Adj] [DecidableEq V] (e : V ≃ Fin n) (i : Fin n) :=
  insert (e.symm i) (G.layoutFrontier e i)

private lemma mem_bag [DecidableRel G.Adj] [DecidableEq V] {e : V ≃ Fin n} {i : Fin n} {v : V} :
    v ∈ bag (G := G) e i ↔ e v = i ∨ e v < i ∧ ∃ w, G.Adj v w ∧ i ≤ e w := by
  simp only [bag, mem_insert, front, Equiv.eq_symm_apply]

private lemma bags_valid [DecidableRel G.Adj] [DecidableEq V] (e : V ≃ Fin n) :
    G.IsPathDecomposition (bag (G := G) e) := by
  refine ⟨fun v => ⟨e v, mem_bag.mpr (.inl rfl)⟩, ?_, ?_⟩
  · intro x y h
    rcases lt_trichotomy (e x) (e y) with lt | eq | gt
    · exact ⟨e y, mem_bag.mpr (.inr ⟨lt, y, h, le_rfl⟩), mem_bag.mpr (.inl rfl)⟩
    · exact (h.ne (e.injective eq)).elim
    · exact ⟨e x, mem_bag.mpr (.inl rfl), mem_bag.mpr (.inr ⟨gt, x, h.symm, le_rfl⟩)⟩
  · intro x i j l ij jl left right
    have xi : e x ≤ i := (mem_bag.mp left).elim Eq.le (fun p => p.1.le)
    rcases (xi.trans ij).eq_or_lt with eq | lt
    · exact mem_bag.mpr (.inl eq)
    · obtain eq | ⟨_, y, adj, ly⟩ := mem_bag.mp right
      · exact (lt.not_ge (jl.trans_eq eq.symm)).elim
      · exact mem_bag.mpr (.inr ⟨lt, y, adj, jl.trans ly⟩)

private lemma size_bag [DecidableRel G.Adj] [DecidableEq V] (e : V ≃ Fin n) (i : Fin n) :
    (bag (G := G) e i).card = (G.layoutFrontier e i).card + 1 := by
  apply card_insert_of_notMem; intro h; simpa using (front.mp h).1

-- Break equal keys by an arbitrary initial numbering. No choice of ordering within a tie
-- will affect the argument: only monotonicity of the original keys is used.
private lemma sorted_layout {α : Type*} [LinearOrder α] (key : V → α) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ x y, e x ≤ e y → key x ≤ key y := by
  classical
  let a := Fintype.equivFin V
  let f := key ∘ a.symm
  let e := a.trans (Tuple.sort f).symm
  refine ⟨e, fun x y h ↦ ?_⟩
  simpa [e, f, Function.comp_def] using Tuple.monotone_sort f (show e x ≤ e y from h)

omit [Fintype V] in
private lemma first_bags {B : Fin r → Finset V} (h : G.IsPathDecomposition B) :
    ∃ start : V → Fin r, ∀ v, v ∈ B (start v) ∧ ∀ t, v ∈ B t → start v ≤ t := by
  classical
  let times v := univ.filter (fun t => v ∈ B t)
  have ne (v) : (times v).Nonempty := by obtain ⟨t, ht⟩ := h.1 v; exact ⟨t, by simpa [times]⟩
  exact ⟨fun v => (times v).min' (ne v), fun v => ⟨(mem_filter.mp (min'_mem (times v) (ne v))).2,
    fun t ht => min'_le (times v) t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩⟩

/-- **Kinnersley's vertex-separation theorem.** A finite graph has pathwidth at most $k$
exactly when some ordering has at most $k$ live earlier vertices before each introduction.
The vertices, rather than edges crossing a cut, are counted.

Source: H. L. Bodlaender, M. R. Fellows and D. M. Thilikos, *Derivation of algorithms for
cutwidth and related graph layout parameters*, [§2, pp. 3–4, after Definition 3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2002/2002-032.pdf#page=5),
crediting N. G. Kinnersley for equality of vertex separation number and pathwidth. -/
public theorem hasPathwidthAtMost_iff_layout [DecidableRel G.Adj] : G.HasPathwidthAtMost k ↔
    ∃ e : V ≃ Fin (Fintype.card V), ∀ i, (G.layoutFrontier e i).card ≤ k := by
  classical
  constructor
  · rintro ⟨r, B, h, small⟩
    obtain ⟨start, hs⟩ := first_bags h
    obtain ⟨e, sorted⟩ := sorted_layout start
    refine ⟨e, fun i => ?_⟩
    let v := e.symm i
    have sub : bag (G := G) e i ⊆ B (start v) := by
      intro x hx; obtain eq | ⟨lt, y, adj, after⟩ := mem_bag.mp hx
      · exact (e.injective (eq.trans (e.apply_symm_apply i).symm)) ▸ (hs v).1
      · obtain ⟨t, xt, yt⟩ := h.2.1 x y adj
        have xi := sorted x v (by simpa [v] using lt.le)
        have iy := sorted v y (by simpa [v] using after)
        exact h.2.2 x _ _ _ xi (iy.trans ((hs y).2 t yt)) (hs x).1 xt
    have bound := (card_le_card sub).trans (small _); rw [size_bag] at bound; omega
  · rintro ⟨e, bound⟩; refine ⟨_, bag (G := G) e, bags_valid e, fun i => ?_⟩
    rw [size_bag]; exact Nat.succ_le_succ (bound i)

/-- **Interval representation of a graph.** Assign one closed, nonempty real interval to each
vertex. Two distinct vertices are adjacent precisely when their intervals meet.

Source: K. Suchan and I. Todinca, *Pathwidth of circular-arc graphs*,
[§2, p. 2](https://www.univ-orleans.fr/lifo/membres/todinca/PS/PCA.pdf#page=2), for interval
intersection representations. -/
@[expose] public def IsIntervalRepresentation (H : SimpleGraph V) (l r : V → ℝ) : Prop :=
  (∀ v, l v ≤ r v) ∧ ∀ x y, x ≠ y → (H.Adj x y ↔
    (Set.Icc (l x) (r x) ∩ Set.Icc (l y) (r y)).Nonempty)

-- Any interval completion that starts its intervals in layout order must cover the whole
-- current bag at the left endpoint of its newly introduced vertex, even when starts tie.
private lemma bag_hits [DecidableRel G.Adj] [DecidableEq V] {H : SimpleGraph V} (ext : G ≤ H)
    {l r : V → ℝ} (rep : H.IsIntervalRepresentation l r) {e : V ≃ Fin n}
    (sorted : ∀ x y, e x ≤ e y → l x ≤ l y) (i : Fin n) {x : V} (hx : x ∈ bag (G := G) e i) :
    l (e.symm i) ∈ Set.Icc (l x) (r x) := by
  obtain eq | ⟨lt, y, adj, after⟩ := mem_bag.mp hx
  · have same := e.injective (eq.trans (e.apply_symm_apply i).symm)
    rw [same]; exact ⟨le_rfl, rep.1 _⟩
  · obtain ⟨p, xp, yp⟩ := (rep.2 x y adj.ne).mp (ext adj)
    exact ⟨sorted x _ (by simpa using lt.le),
      (sorted _ y (by simpa using after)).trans (yp.1.trans xp.2)⟩

/-- **Interval completion associated with a vertex layout.** Join distinct vertices that
occur together in a bag formed by the next vertex and the live earlier vertices.

Source: K. Suchan and I. Todinca, *Pathwidth of circular-arc graphs*,
[§4, p. 4, PathFill](https://www.univ-orleans.fr/lifo/membres/todinca/PS/PCA.pdf#page=4),
for completing path bags into cliques. Here the bags come from the specified vertex layout. -/
@[expose] public def layoutIntervalCompletion (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V]
    (e : V ≃ Fin n) : SimpleGraph V := fromRel fun x y => ∃ i,
      x ∈ insert (e.symm i) (G.layoutFrontier e i) ∧
      y ∈ insert (e.symm i) (G.layoutFrontier e i)

public instance [DecidableRel G.Adj] [DecidableEq V] (e : V ≃ Fin n) :
    DecidableRel (layoutIntervalCompletion (G := G) e).Adj := fun x y =>
  inferInstanceAs (Decidable ((fromRel (fun u v => ∃ i,
    u ∈ insert (e.symm i) (G.layoutFrontier e i) ∧
    v ∈ insert (e.symm i) (G.layoutFrontier e i))).Adj x y))

private lemma fill_adj [DecidableRel G.Adj] [DecidableEq V] {e : V ≃ Fin n} {x y : V} :
    (layoutIntervalCompletion (G := G) e).Adj x y ↔ x ≠ y ∧ ∃ i,
      x ∈ bag (G := G) e i ∧ y ∈ bag (G := G) e i := by
  rw [layoutIntervalCompletion, fromRel_adj]; tauto

private lemma end_times [DecidableRel G.Adj] [DecidableEq V] (e : V ≃ Fin n) :
    ∃ last : V → Fin n, ∀ v i, v ∈ bag (G := G) e i ↔ e v ≤ i ∧ i ≤ last v := by
  classical
  let times v := univ.filter (fun i => v ∈ bag (G := G) e i)
  have birth (v) : v ∈ bag (G := G) e (e v) := mem_bag.mpr (.inl rfl)
  have ne v : (times v).Nonempty := ⟨e v, mem_filter.mpr ⟨mem_univ _, birth v⟩⟩
  let last v := (times v).max' (ne v)
  refine ⟨last, fun v i => ⟨fun hit => ⟨(mem_bag.mp hit).elim Eq.le (fun h => h.1.le), ?_⟩, ?_⟩⟩
  · exact le_max' (times v) i (mem_filter.mpr ⟨mem_univ _, hit⟩)
  · rintro ⟨left, right⟩
    exact (bags_valid (G := G) e).2.2 v _ i _ left right (birth v)
      ((mem_filter.mp (max'_mem (times v) (ne v))).2)

/-- **Least interval completion for a fixed vertex order.** The layout completion contains
$G$ and has a closed interval representation starting each vertex at its position. It is
contained in every interval supergraph of $G$ whose left endpoints respect that order,
including representations with ties. Least here is for this order, not among all completions.

Source: K. Suchan and I. Todinca, *Pathwidth of circular-arc graphs*, [§4, p. 4, PathFill](https://www.univ-orleans.fr/lifo/membres/todinca/PS/PCA.pdf#page=4),
for completing path bags to cliques. The leastness for a prescribed left-endpoint order is
not stated there and is proved here. -/
public theorem layoutIntervalCompletion_least [DecidableRel G.Adj] [DecidableEq V] (e : V ≃ Fin n) :
    let J := layoutIntervalCompletion (G := G) e
    G ≤ J ∧ (∃ r : V → ℝ, J.IsIntervalRepresentation (fun x => ((e x).val : ℝ)) r) ∧
    ∀ (H : SimpleGraph V) (l r : V → ℝ), G ≤ H → H.IsIntervalRepresentation l r →
      (∀ x y, e x ≤ e y → l x ≤ l y) → J ≤ H := by
  refine ⟨fun {x y} adj => fill_adj.mpr ⟨adj.ne, (bags_valid e).2.1 x y adj⟩, ?_, ?_⟩
  · obtain ⟨last, spec⟩ := end_times (G := G) e
    refine ⟨fun x => ((last x).val : ℝ), fun x => ?_, fun x y ne => ?_⟩
    · have h := ((spec x (e x)).mp (mem_bag.mpr (.inl rfl))).2
      exact Nat.cast_le.mpr (show (e x).val ≤ (last x).val from h)
    · constructor
      · intro adj; obtain ⟨_, i, hx, hy⟩ := fill_adj.mp adj
        obtain ⟨a,b⟩ := (spec x i).mp hx; obtain ⟨c,d⟩ := (spec y i).mp hy
        exact ⟨(i.val : ℝ), ⟨Nat.cast_le.mpr a, Nat.cast_le.mpr b⟩,
          ⟨Nat.cast_le.mpr c, Nat.cast_le.mpr d⟩⟩
      · rintro ⟨z, ⟨xl, xr⟩, ⟨yl, yr⟩⟩
        have a : (e x).val ≤ (last y).val := Nat.cast_le (α := ℝ) |>.mp (xl.trans yr)
        have b : (e y).val ≤ (last x).val := Nat.cast_le (α := ℝ) |>.mp (yl.trans xr)
        have self (v) := ((spec v (e v)).mp (mem_bag.mpr (.inl rfl))).2
        exact fill_adj.mpr ⟨ne, max (e x) (e y), (spec ..).mpr ⟨le_max_left .., max_le (self x) b⟩,
          (spec ..).mpr ⟨le_max_right .., max_le a (self y)⟩⟩
  · intro H l r ext rep sorted x y adj
    obtain ⟨ne, i, hx, hy⟩ := fill_adj.mp adj
    exact (rep.2 x y ne).mpr
      ⟨l (e.symm i), bag_hits ext rep sorted i hx, bag_hits ext rep sorted i hy⟩

private lemma clique_in_bag [DecidableRel G.Adj] [DecidableEq V] (e : V ≃ Fin n) (C : Finset V)
    (cl : (layoutIntervalCompletion (G := G) e).IsClique C) (ne : C.Nonempty) :
    ∃ i, C ⊆ bag (G := G) e i := by
  obtain ⟨v, hv, largest⟩ := exists_max_image C e ne
  obtain ⟨last, spec⟩ := end_times (G := G) e
  refine ⟨e v, fun x hx => ?_⟩
  by_cases eq : x = v
  · subst x; exact mem_bag.mpr (.inl rfl)
  obtain ⟨_, i, xi, vi⟩ := fill_adj.mp (cl hx hv eq)
  exact (spec ..).mpr ⟨largest x hx, ((spec v i).mp vi).1.trans ((spec x i).mp xi).2⟩

/-- **Clique number of the layout completion.** For a nonempty finite graph the clique
number in the interval completion determined by a layout is exactly one plus its largest
frontier size. This is a statement about the supplied layout, not just an optimal one.

Source: K. Suchan and I. Todinca, *Pathwidth of circular-arc graphs*,
[§§3–4, Lemma 1 and PathFill, pp. 3–4](https://www.univ-orleans.fr/lifo/membres/todinca/PS/PCA.pdf#page=3),
for the clique-path description of interval graphs. The formula for an individual layout
in terms of its live vertices is not stated there and is proved here. -/
public theorem cliqueNum_layoutIntervalCompletion [Nonempty V] [DecidableRel G.Adj] [DecidableEq V]
    (e : V ≃ Fin n) : (layoutIntervalCompletion (G := G) e).cliqueNum =
      univ.sup (fun i => (G.layoutFrontier e i).card) + 1 := by
  let H := layoutIntervalCompletion (G := G) e
  obtain ⟨C, cl⟩ := H.exists_isNClique_cliqueNum
  have pos : 0 < H.cliqueNum := Nat.pos_of_ne_zero H.cliqueNum_ne_zero_of_finite
  have ne : C.Nonempty := card_pos.mp (cl.card_eq.trans_gt pos)
  obtain ⟨j, inc⟩ := clique_in_bag e C cl.isClique ne
  have upper := (card_le_card inc).trans_eq (size_bag (G := G) e j)
  have low (i : Fin n) : (G.layoutFrontier e i).card + 1 ≤ H.cliqueNum := by
    rw [← size_bag]; apply IsClique.card_le_cliqueNum
    exact fun x hx y hy ne => fill_adj.mpr ⟨ne, i, hx, hy⟩
  apply le_antisymm
  · have peak := le_sup (f := fun i => (G.layoutFrontier e i).card) (mem_univ j)
    exact cl.card_eq ▸ upper.trans (Nat.succ_le_succ peak)
  · have h : univ.sup (fun i => (G.layoutFrontier e i).card) ≤ H.cliqueNum - 1 :=
      Finset.sup_le (fun i _ => by have := low i; omega)
    change _ ≤ H.cliqueNum; omega

omit [Fintype V] in
/-- **Pathwidth via interval completion.** A finite simple graph has pathwidth at most $k$
exactly when it has an interval supergraph on the same vertex set with clique number at
most $k+1$. Disconnected graphs, isolated vertices and the empty graph are allowed.

Source: K. Suchan and I. Todinca, *Pathwidth of circular-arc graphs*,
[abstract, p. 1; §3, Lemma 1, p. 3](https://www.univ-orleans.fr/lifo/membres/todinca/PS/PCA.pdf#page=1),
for the minimum clique number minus one characterization. Section 2 treats connected graphs;
it notes that components can be handled separately. The empty graph has width zero here. -/
public theorem hasPathwidthAtMost_iff_interval_completion [Finite V] : G.HasPathwidthAtMost k ↔
    ∃ H : SimpleGraph V, G ≤ H ∧ H.cliqueNum ≤ k + 1 ∧ ∃ l r, H.IsIntervalRepresentation l r := by
  classical
  let := Fintype.ofFinite V
  constructor
  · intro h; obtain ⟨e, bound⟩ := hasPathwidthAtMost_iff_layout.mp h
    obtain ⟨ext, ⟨r, rep⟩, _⟩ := layoutIntervalCompletion_least (G := G) e
    refine ⟨_, ext, ?_, _, r, rep⟩
    obtain ⟨C, cl⟩ := (layoutIntervalCompletion (G := G) e).exists_isNClique_cliqueNum
    rw [← cl.card_eq]; rcases C.eq_empty_or_nonempty with eq | nonempty
    · simp [eq]
    · obtain ⟨i, hi⟩ := clique_in_bag e C cl.isClique nonempty
      exact (card_le_card hi).trans ((size_bag (G := G) e i).trans_le (Nat.succ_le_succ (bound i)))
  · rintro ⟨H, ext, bound, l, r, rep⟩
    obtain ⟨e, sorted⟩ := sorted_layout l
    apply hasPathwidthAtMost_iff_layout.mpr; refine ⟨e, fun i => ?_⟩
    have cl : H.IsClique (bag (G := G) e i) := by
      intro x hx y hy ne
      exact (rep.2 x y ne).mpr ⟨_, bag_hits ext rep sorted i hx, bag_hits ext rep sorted i hy⟩
    have size := cl.card_le_cliqueNum.trans bound; rw [size_bag] at size; omega

/-- **Pathwidth as a natural number.** The least nonnegative $k$ bounding the pathwidth is
the usual pathwidth for nonempty finite graphs. With this convention the empty graph has
value zero.

Source: H. L. Bodlaender, M. R. Fellows and D. M. Thilikos, *Derivation of algorithms for
cutwidth and related graph layout parameters*, [§2, p. 3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2002/2002-032.pdf#page=4),
for the minimum width convention on nonempty graphs. -/
@[expose] public noncomputable def pathwidth [Finite V] (G : SimpleGraph V) : ℕ := by
  classical
  let := Fintype.ofFinite V
  apply Nat.find (p := G.HasPathwidthAtMost)
  refine ⟨Fintype.card V, 1, fun _ => univ, ?_, by simp⟩
  exact ⟨fun _ => ⟨0, mem_univ _⟩, fun _ _ _ => ⟨0, mem_univ _, mem_univ _⟩,
    fun _ _ _ _ _ _ _ _ => mem_univ _⟩

omit [Fintype V] in
/-- **Pathwidth bounds are attained.** For a finite graph, its numerical pathwidth is at
most $k$ exactly when there is a path decomposition with bags of size at most $k+1$.

Source: H. L. Bodlaender, M. R. Fellows and D. M. Thilikos, *Derivation of algorithms for
cutwidth and related graph layout parameters*, [§2, p. 3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2002/2002-032.pdf#page=4),
for pathwidth as a minimum. -/
public theorem pathwidth_le_iff [Finite V] : G.pathwidth ≤ k ↔ G.HasPathwidthAtMost k := by
  classical
  unfold pathwidth
  refine ⟨fun le => ?_, fun h => Nat.find_min' _ h⟩
  obtain ⟨r, B, valid, width⟩ := Nat.find_spec (p := G.HasPathwidthAtMost) _
  exact ⟨r, B, valid, fun t => (width t).trans (Nat.succ_le_succ le)⟩

/-- **Pathwidth is the attained minimum vertex separation number.** Minimize over all
vertex orderings the largest number of live earlier vertices. This gives pathwidth,
including zero for an empty vertex type.

Source: H. L. Bodlaender, M. R. Fellows and D. M. Thilikos, *Derivation of algorithms for
cutwidth and related graph layout parameters*, [§2, pp. 3–4](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2002/2002-032.pdf#page=5),
for Kinnersley's equality of the two minima. -/
public theorem isLeast_layout_separation [DecidableRel G.Adj] :
    IsLeast (Set.range (fun e : V ≃ Fin (Fintype.card V) =>
      univ.sup (fun i => (G.layoutFrontier e i).card)))
      G.pathwidth := by
  have lower (e : V ≃ Fin (Fintype.card V)) :
      G.pathwidth ≤ univ.sup (fun i => (G.layoutFrontier e i).card) :=
    pathwidth_le_iff.mpr (hasPathwidthAtMost_iff_layout.mpr
      ⟨e, fun i => le_sup (f := fun j => (G.layoutFrontier e j).card) (mem_univ i)⟩)
  obtain ⟨e, h⟩ := hasPathwidthAtMost_iff_layout.mp (pathwidth_le_iff.mp (le_rfl : G.pathwidth ≤ _))
  exact ⟨⟨e, (Finset.sup_le (fun i _ => h i)).antisymm (lower e)⟩, fun _ ⟨t, eq⟩ => eq ▸ lower t⟩

/-- **Minimum degree bounds pathwidth from below.** A nonempty finite graph has pathwidth at
least its minimum degree.

Source: K. Suchan and I. Todinca, *Pathwidth of circular-arc graphs*,
[abstract and §2, pp. 1–2](https://www.univ-orleans.fr/lifo/membres/todinca/PS/PCA.pdf#page=1),
for the interval-completion characterization. The minimum-degree consequence is not stated
there and is proved here. -/
public theorem minDegree_le_pathwidth [Nonempty V] [DecidableRel G.Adj] :
    G.minDegree ≤ G.pathwidth := by
  classical
  obtain ⟨e, bound⟩ := hasPathwidthAtMost_iff_layout.mp (pathwidth_le_iff.mp (le_refl G.pathwidth))
  obtain ⟨v, _, last⟩ := exists_max_image (univ : Finset V) e univ_nonempty
  have sub : G.neighborFinset v ⊆ G.layoutFrontier e (e v) := by
    intro x hx
    have adj := G.mem_neighborFinset v x |>.mp hx
    have lt := (last x (mem_univ _)).lt_of_ne (e.injective.ne adj.ne.symm)
    exact mem_filter.mpr ⟨mem_univ _, lt, v, adj.symm, le_rfl⟩
  exact (G.minDegree_le_degree v).trans ((card_le_card sub).trans (bound _))

private lemma support_between {a b c : Fin r} (le : a ≤ b) (p : (pathGraph r).Walk a b)
    (path : p.IsPath) (mem : c ∈ p.support) : a ≤ c ∧ c ≤ b := by
  obtain ⟨q, t, h⟩ := p.mem_support_iff_exists_append.mp mem
  have hp : (q.append t).IsPath := h ▸ path
  constructor
  · by_contra! hc
    have ha := Walk.mem_support_hasse_of_ge_of_le (Fin r) t hc.le le
    exact hp.ne_of_mem_support_of_append hc.ne' q.start_mem_support ha rfl
  · by_contra! hc
    have hb := Walk.mem_support_hasse_of_ge_of_le (Fin r) q le hc.le
    exact hp.ne_of_mem_support_of_append hc.ne hb t.end_mem_support rfl

omit [Fintype V] in
/-- **Treewidth is at most pathwidth.** A finite graph admitting a path decomposition of
width at most $k$ also has a tree decomposition of width at most $k$.

Source: K. Suchan and I. Todinca, *Pathwidth of circular-arc graphs*,
[§1, p. 1 and §3, Definition 3, p. 3](https://www.univ-orleans.fr/lifo/membres/todinca/PS/PCA.pdf#page=1),
for the inequality and the path and tree decomposition conventions. -/
public theorem HasPathwidthAtMost.hasTreewidthAtMost [Finite V] (h : G.HasPathwidthAtMost k) :
    G.HasTreewidthAtMost k := by
  classical
  let := Fintype.ofFinite V
  cases isEmpty_or_nonempty V
  · exact G.hasTreewidthAtMost_of_encard_le (by simp)
  obtain ⟨e, small⟩ := hasPathwidthAtMost_iff_layout.mp h
  let P := pathGraph (Fintype.card V)
  let iso := Iso.comap e P
  have valid := bags_valid (G := G) e
  let D : G.TreeDecomposition := {
    ι := V
    T := P.comap e
    isTree := iso.isTree_iff.mpr (isTree_pathGraph.mpr Fintype.card_ne_zero)
    bag := fun x => bag (G := G) e (e x)
    cover := fun x => ⟨x, mem_bag.mpr (.inl rfl)⟩
    edge_mem := fun x y adj => by
      obtain ⟨t, hx, hy⟩ := valid.2.1 x y adj
      exact ⟨e.symm t, by simpa using hx, by simpa using hy⟩
    coherent := fun a b c p path mem x ⟨hx, hy⟩ => by
      let q := p.map iso.toHom
      have hq : q.IsPath := path.map iso.injective
      have hc : e c ∈ q.support := by rw [Walk.support_map]; exact List.mem_map.mpr ⟨c, mem, rfl⟩
      rcases le_total (e a) (e b) with le | le
      · obtain ⟨ac, cb⟩ := support_between le q hq hc
        exact valid.2.2 x _ _ _ ac cb hx hy
      · have rev : e c ∈ q.reverse.support := by simpa [Walk.support_reverse] using hc
        obtain ⟨bc, ca⟩ := support_between le q.reverse (q.isPath_reverse_iff.mpr hq) rev
        exact valid.2.2 x _ _ _ bc ca hy hx }
  refine ⟨D, fun t => ?_⟩
  change ((bag (G := G) e (e t) : Finset V) : Set V).encard ≤ k + 1
  rw [Set.encard_coe_eq_coe_finsetCard, size_bag]; exact_mod_cast Nat.succ_le_succ (small (e t))

end SimpleGraph
