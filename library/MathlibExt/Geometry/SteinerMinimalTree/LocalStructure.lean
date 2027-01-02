/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Path
public import MathlibExt.Geometry.SteinerMinimalTree
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import MathlibExt.Geometry.SteinerRatio.Fork
import MathlibExt.Geometry.SteinerRatio.Networks

/-!
# Local structure of planar Steiner minimal trees

The edges of a Steiner minimal tree in the Euclidean plane are straight segments, its vertices of
degree one are terminals, two edges with a common vertex make an angle of at least `2 * π / 3`
there, and the two edges at a nonterminal of degree two continue each other (`local_structure`).

Two private lemmas carry the proof. `range_eq_segment` says that in a strictly convex space a path
whose length is the distance between its ends covers exactly the segment between them.
`sum_edgeLength_le` compares some edges of the tree with new links that could take their place: if
the links and the other edges together still connect all terminals, the links are at least as long
as the edges they replace. The statements about vertices apply it to the edge at a leaf and to two
edges at a common vertex.
-/

public section

namespace MathlibExt.Geometry.SteinerMinimalTree

open MathlibExt.Geometry.SteinerRatio
open WantedExt.Geometry.SteinerMinimalTreeWanted (IsSteinerMinimalTree isSteinerMinimalTree)
open scoped EuclideanGeometry Real

/-! ### Curves of least length -/

private theorem range_eq_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {x y : E} (γ : Path x y)
    (h : eVariationOn γ Set.univ = edist x y) : Set.range γ = segment ℝ x y := by
  have between (t : unitInterval) : Wbtw ℝ x (γ t) y := by
    have h₁ := eVariationOn.edist_le γ (s := Set.univ ∩ Set.Icc 0 t) (x := 0) (y := t)
      ⟨trivial, le_rfl, unitInterval.nonneg'⟩ ⟨trivial, unitInterval.nonneg', le_rfl⟩
    have h₂ := eVariationOn.edist_le γ (s := Set.univ ∩ Set.Icc t 1) (x := t) (y := 1)
      ⟨trivial, le_rfl, unitInterval.le_one'⟩ ⟨trivial, unitInterval.le_one', le_rfl⟩
    have h₃ : edist (γ 0) (γ t) + edist (γ t) (γ 1) ≤ edist x y := calc
      _ ≤ _ := add_le_add h₁ h₂
      _ = eVariationOn γ (Set.univ ∩ Set.Icc 0 1) :=
        eVariationOn.Icc_add_Icc γ unitInterval.nonneg' unitInterval.le_one' trivial
      _ ≤ eVariationOn γ Set.univ := eVariationOn.mono γ Set.inter_subset_left
      _ = _ := h
    rw [γ.source, γ.target, edist_dist, edist_dist, edist_dist,
      ← ENNReal.ofReal_add dist_nonneg dist_nonneg, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h₃
    exact dist_add_dist_eq_iff.mp (h₃.antisymm (dist_triangle ..))
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact (between t).mem_segment
  · intro z hz
    obtain ⟨r, ⟨hr₀, hr₁⟩, rfl⟩ := mem_segment_iff_wbtw.mp hz
    obtain ⟨t, ht⟩ : ∃ t, dist x (γ t) = r * dist x y :=
      intermediate_value_univ 0 1 (continuous_const.dist γ.continuous)
        ⟨by simpa using mul_nonneg hr₀ dist_nonneg,
          by simpa using mul_le_of_le_one_left dist_nonneg hr₁⟩
    exact ⟨t, eq_lineMap_of_dist_eq_mul_of_dist_eq_mul ht
      (by linarith [(between t).dist_add_dist])⟩

/-! ### Replacing edges of a Steiner minimal tree -/

variable {M W : Finset Plane} {G : SimpleGraph W} {v a b : W}

private theorem steinerLength_le_linkCost (hM : M.Nonempty) {es : Links} (h : Spans es M) :
    steinerLength M ≤ linkCost es := by
  classical
  have ⟨o, ho⟩ := hM
  obtain ⟨s, _, hs, ⟨fs, hf, hi, rfl⟩, hle⟩ := h.grow ho
    (fun s t => ∃ fs : Links, Spans fs s ∧ Internal fs s ∧ linkCost fs = t)
    ⟨[], by simp [Spans], by simp [Internal], linkCost_nil⟩ (by
      rintro s _ x y hx _ ⟨fs, hf, hi, rfl⟩
      refine ⟨(x, y) :: fs, fun P hP => ?_, ?_, by rw [linkCost_cons, add_comm]⟩
      · obtain ⟨hxy, hP⟩ := stable_cons.mp hP
        have key (z : Plane) (hz : z ∈ insert y s) : P z ↔ P x := by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hxy.symm
          · exact hf P hP z hz x hx
        exact fun p hp q hq => (key p hp).trans (key q hq).symm
      · exact List.forall_mem_cons.mpr
          ⟨⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self ..⟩, fun e he =>
            (hi e he).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩)
  have hn := hM.mono hs
  refine (csInf_le_csInf (steinerTreeLengths_bddBelow M) (spanningTreeLengths_nonempty hn) ?_).trans
    ((mst_le_links hn hf hi).trans hle)
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨s, hs, T, hT, rfl⟩

/-- In a Steiner minimal tree the edges in `F` are together no longer than any links `fs` which,
with the other edges, still connect all terminals: no cut stable on `fs` and crossed by no edge
outside `F` separates two terminals. -/
private theorem sum_edgeLength_le (hM : M.Nonempty) (hG : IsSteinerMinimalTree M W G)
    (F : Finset (Sym2 W)) (hF : ∀ e ∈ F, e ∈ G.edgeSet) (fs : Links)
    (hcut : ∀ P : Plane → Prop, Stable fs P →
      (∀ i j : W, G.Adj i j → s(i, j) ∉ F → (P i ↔ P j)) → ∀ x ∈ M, ∀ y ∈ M, P x ↔ P y) :
    ∑ e ∈ F, edgeLength (e.map Subtype.val) ≤ linkCost fs := by
  classical
  let g (e : Sym2 W) : ℝ := edgeLength (e.map Subtype.val)
  let f (e : Sym2 W) : Plane × Plane := (e.out.1, e.out.2)
  have hout (e : Sym2 W) : s(e.out.1, e.out.2) = e := Quot.out_eq e
  let E := G.edgeFinset \ F
  have hspan : Spans (E.toList.map f ++ fs) M := by
    intro P hP
    obtain ⟨hE, hfs⟩ := stable_append.mp hP
    refine hcut P hfs fun i j hij hn => ?_
    have h : P s(i, j).out.1 ↔ P s(i, j).out.2 :=
      hE _ (List.mem_map_of_mem (f := f) (by simp [E, hij, hn]))
    rcases Sym2.eq_iff.mp (hout s(i, j)) with e | e
    · rwa [e.1, e.2] at h
    · rw [e.1, e.2] at h
      exact h.symm
  have hcost : linkCost (E.toList.map f) = ∑ e ∈ E, g e := by
    rw [linkCost, List.map_map, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact (dist_eq_norm ..).symm.trans (congrArg g (hout e))
  have hsum : ∑ e ∈ E, g e + ∑ e ∈ F, g e = totalLength G := by
    rw [Finset.sum_sdiff fun e he => SimpleGraph.mem_edgeFinset.mpr (hF e he)]
    unfold totalLength
    congr!
  have hle := steinerLength_le_linkCost hM hspan
  rw [linkCost_append, hcost, ← hG.2.2.2, ← hsum] at hle
  exact le_of_add_le_add_left hle

private theorem iff_of_forall_adj (hG : G.Connected) {P : Plane → Prop}
    (h : ∀ i j : W, G.Adj i j → (P i ↔ P j)) (x y : W) : P x ↔ P y := by
  obtain ⟨p⟩ := hG.preconnected x y
  induction p with
  | nil => exact Iff.rfl
  | cons hij _ ih => exact (h _ _ hij).trans ih

/-- A cut that no edge crosses except at a nonterminal `v` separates no two terminals if all
neighbours of `v` lie on one side of it. -/
private theorem iff_of_forall_adj_ne (hG : IsSteinerMinimalTree M W G) (hv : (v : Plane) ∉ M)
    {P : Plane → Prop} (c : Prop) (hc : ∀ j, G.Adj v j → (P j ↔ c))
    (h : ∀ i j : W, G.Adj i j → i ≠ v → j ≠ v → (P i ↔ P j)) :
    ∀ x ∈ M, ∀ y ∈ M, P x ↔ P y := by
  classical
  let Q (p : Plane) : Prop := if p = v then c else P p
  have hQv : Q v ↔ c := by simp [Q]
  have hQ {p : Plane} (hp : p ≠ v) : Q p ↔ P p := by simp [Q, hp]
  have hadj (i j : W) (hij : G.Adj i j) : Q i ↔ Q j := by
    by_cases hi : i = v
    · subst hi
      rw [hQv, hQ (fun e => hij.ne (Subtype.ext e.symm))]
      exact (hc j hij).symm
    by_cases hj : j = v
    · subst hj
      rw [hQv, hQ (fun e => hi (Subtype.ext e))]
      exact hc i hij.symm
    · rw [hQ (fun e => hi (Subtype.ext e)), hQ (fun e => hj (Subtype.ext e))]
      exact h i j hij hi hj
  intro x hx y hy
  rw [← hQ (p := x) (fun e => hv (e ▸ hx)), ← hQ (p := y) (fun e => hv (e ▸ hy))]
  exact iff_of_forall_adj hG.2.1.connected hadj ⟨x, hG.1 hx⟩ ⟨y, hG.1 hy⟩

/-! ### Vertices of a Steiner minimal tree -/

private theorem mem_of_degree_eq_one [DecidableRel G.Adj] (hM : M.Nonempty)
    (hG : IsSteinerMinimalTree M W G) (hv : G.degree v = 1) : (v : Plane) ∈ M := by
  by_contra hvM
  obtain ⟨u, hu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have h := sum_edgeLength_le hM hG {s(v, u)} (by simpa using hu) [] fun P _ hP =>
    iff_of_forall_adj_ne hG hvM (P u) (fun j hj => by rw [huniq j hj]) fun i j hij hi hj =>
      hP i j hij (by simp [hi, hj])
  rw [Finset.sum_singleton, linkCost_nil] at h
  exact hu.ne (Subtype.ext (dist_le_zero.mp h))

private theorem sum_pair_edgeLength (hab : a ≠ b) :
    ∑ e ∈ {s(v, a), s(v, b)}, edgeLength (e.map Subtype.val) =
      dist (v : Plane) a + dist (v : Plane) b :=
  Finset.sum_pair fun e => hab (Sym2.congr_right.mp e)

private theorem two_pi_div_three_le_angle {v a b : Plane} (ha : v ≠ a) (hb : v ≠ b)
    (h : inner ℝ (bearing v a) (bearing v b) ≤ -(1 / 2 : ℝ)) : 2 * π / 3 ≤ ∠ a v b := by
  rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (bearing_unit ha) (bearing_unit hb),
    bearing, bearing, InnerProductGeometry.angle_normalize_left,
    InnerProductGeometry.angle_normalize_right] at h
  refine (Real.strictAntiOn_cos.le_iff_ge
    ⟨EuclideanGeometry.angle_nonneg .., EuclideanGeometry.angle_le_pi ..⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩).mp ?_
  rwa [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem two_pi_div_three_le_angle_of_adj (hM : M.Nonempty)
    (hG : IsSteinerMinimalTree M W G) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    2 * π / 3 ≤ ∠ (a : Plane) v b := by
  have ha' : (v : Plane) ≠ a := fun e => ha.ne (Subtype.ext e)
  have hb' : (v : Plane) ≠ b := fun e => hb.ne (Subtype.ext e)
  refine two_pi_div_three_le_angle ha' hb' (no_shortening ha' hb' fun z => ?_)
  have h := sum_edgeLength_le hM hG {s(v, a), s(v, b)} (by simp [ha, hb])
    [(↑v, z), (z, ↑a), (z, ↑b)] fun P hP h x hx y hy => by
      simp only [stable_cons] at hP
      refine iff_of_forall_adj hG.2.1.connected (fun i j hij => ?_) ⟨x, hG.1 hx⟩ ⟨y, hG.1 hy⟩
      by_cases hm : s(i, j) ∈ ({s(v, a), s(v, b)} : Finset (Sym2 W))
      · rw [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hm
        grind
      · exact h i j hij hm
  simpa [sum_pair_edgeLength hab, dist_eq_norm, add_assoc] using h

private theorem angle_eq_pi_of_degree_eq_two [DecidableRel G.Adj] (hM : M.Nonempty)
    (hG : IsSteinerMinimalTree M W G) (hv : (v : Plane) ∉ M) (hdeg : G.degree v = 2)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) : ∠ (a : Plane) v b = π := by
  have hn : {a, b} = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb])
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab])
  have h := sum_edgeLength_le hM hG {s(v, a), s(v, b)} (by simp [ha, hb]) [(↑a, ↑b)]
    fun P hP hP' => by
      have hP : P a ↔ P b := hP _ List.mem_cons_self
      refine iff_of_forall_adj_ne hG hv (P a) (fun j hj => ?_) fun i j hij hi hj =>
        hP' i j hij (by simp [hi, hj])
      have hj : j ∈ ({a, b} : Finset W) := hn ▸ (G.mem_neighborFinset v j).mpr hj
      grind
  rw [sum_pair_edgeLength hab, linkCost_cons, linkCost_nil, add_zero, ← dist_eq_norm,
    dist_comm (v : Plane) a] at h
  exact EuclideanGeometry.angle_eq_pi_iff_sbtw.mpr
    ⟨dist_add_dist_eq_iff.mp (h.antisymm (dist_triangle ..)), fun e => ha.ne (Subtype.ext e),
      fun e => hb.ne (Subtype.ext e)⟩

/-- **Local structure of a planar Steiner minimal tree.** Let $M$ be a nonempty finite set of
points in the Euclidean plane, and let $G$ be a Steiner minimal tree for $M$: a tree whose vertex
set is a finite set $W \supseteq M$ of points of the plane, and whose total length, the sum of the
distances $|x - y|$ over its edges $\{x, y\}$, equals both the minimum spanning tree length of $W$
and the Steiner length of $M$. In a geometric realisation of $G$ an edge $\{x, y\}$ is drawn as a
curve from $x$ to $y$ of length $|x - y|$, the length which the edge has in $G$. Then:

* every edge is a straight segment: each such curve from $x$ to $y$ has the segment $[x, y]$ as its
  image;
* every vertex of degree one belongs to $M$;
* at any vertex $v$, the angle $\angle avb$ between two distinct incident edges $\{v, a\}$ and
  $\{v, b\}$ is at least $2\pi/3$, that is $120^\circ$;
* at a vertex $v$ of degree two outside $M$, the two incident edges $\{v, a\}$ and $\{v, b\}$ make
  a straight angle: $\angle avb = \pi$, that is $180^\circ$.

A curve is a continuous path, and its length is its total variation.

Source: A. O. Ivanov and A. A. Tuzhilin, *Optimal Networks*, arXiv:1210.6228v1, §3.2, Theorem 3.1
(planar case). -/
theorem local_structure {M W : Finset Plane} {hM : M.Nonempty} {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : (isSteinerMinimalTree M hM W G).1) :
    (∀ ⦃x y : W⦄, G.Adj x y → ∀ γ : Path (x : Plane) y,
      eVariationOn γ Set.univ = edist (x : Plane) y → Set.range γ = segment ℝ (x : Plane) y) ∧
    (∀ v : W, G.degree v = 1 → (v : Plane) ∈ M) ∧
    (∀ ⦃v a b : W⦄, G.Adj v a → G.Adj v b → a ≠ b → 2 * π / 3 ≤ ∠ (a : Plane) v b) ∧
    ∀ v : W, (v : Plane) ∉ M → G.degree v = 2 →
      ∀ ⦃a b : W⦄, G.Adj v a → G.Adj v b → a ≠ b → ∠ (a : Plane) v b = π :=
  have hG := (isSteinerMinimalTree M hM W G).2.mp hG
  ⟨fun _ _ _ => range_eq_segment, fun _ => mem_of_degree_eq_one hM hG,
    fun _ _ _ => two_pi_div_three_le_angle_of_adj hM hG,
    fun _ hv hdeg _ _ => angle_eq_pi_of_degree_eq_two hM hG hv hdeg⟩

end MathlibExt.Geometry.SteinerMinimalTree
