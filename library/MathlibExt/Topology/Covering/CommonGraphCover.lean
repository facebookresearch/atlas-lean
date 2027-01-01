/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.NumberOfSheets
public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! # Finite graphs with a common double cover but no common covered space

`baseGraph false` is a subdivided theta graph and `baseGraph true` a subdivided dumbbell,
with a pendant edge 2--3 in each. Both are quotients of the same 16-vertex graph by
covering projections of degree two. All public spatial statements use the geometric
simplicial complex of the indicated simple graph, in its finite real coordinates.

This construction answers an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 11, printed p. 80. The whiskered examples are derived here.
-/

public section

noncomputable section
open Set Function Topology
namespace ForkCover
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
local notation "I" => unitInterval
private def basis (i : V) : V → ℝ :=
  Pi.single i 1

private abbrev seg (i j : V) := (AffineMap.lineMap (k := ℝ) (basis i) (basis j) : ℝ → V → ℝ)

private lemma seg_apply (i j k : V) (t : ℝ) :
    seg i j t k = (if i = k then 1 - t else 0) + (if j = k then t else 0) := by
  by_cases e : i = k <;> by_cases h : j = k <;>
    simp [seg, AffineMap.lineMap_apply_module, basis, e, h, Ne.symm]

private lemma seg_zero (i j : V) : seg i j 0 = basis i := AffineMap.lineMap_apply_zero ..
private lemma seg_one (i j : V) : seg i j 1 = basis j := AffineMap.lineMap_apply_one ..
private lemma seg_self (i : V) (t : ℝ) : seg i i t = basis i := AffineMap.lineMap_same_apply ..
private lemma seg_flip (i j : V) (t : ℝ) : seg j i (1-t) = seg i j t :=
  AffineMap.lineMap_apply_one_sub ..
private lemma cont_seg (i j : V) : Continuous (seg i j) := by
  change Continuous (fun t : ℝ ↦ AffineMap.lineMap (basis i) (basis j) t)
  simp only [AffineMap.lineMap_apply_module]; fun_prop

private lemma basis_inj : Injective (basis (V := V)) := by
  intro i j h; by_contra ne
  have e := congrFun h i; simp [basis, ne] at e

private lemma seg_inj {i j : V} (ne : i ≠ j) : Injective (seg i j) :=
  AffineMap.lineMap_injective ℝ (fun h ↦ ne (basis_inj h))

-- A finite graph is realized by its closed straight edges between distinct coordinate vertices.
private def Space (r : V → V → Prop) :=
  { x : V → ℝ // ∃ i j, r i j ∧ ∃ t : I, x = seg i j t.val }

private instance topSpace (r : V → V → Prop) : TopologicalSpace (Space r) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

private instance hausSpace (r : V → V → Prop) : T2Space (Space r) :=
  inferInstanceAs (T2Space (Subtype _))

variable {r : V → V → Prop} {s : W → W → Prop}
private def pt (i : V) (h : r i i) : Space r :=
  ⟨basis i, i, i, h, 0, (seg_zero ..).symm⟩

private def atEdge {i j : V} (h : r i j) (t : I) : Space r :=
  ⟨seg i j t.val, i, j, h, t, rfl⟩

private lemma edge_cont {i j : V} (h : r i j) : Continuous (atEdge h) :=
  ((cont_seg i j).comp continuous_subtype_val).subtype_mk _

private lemma coord_cont (i : V) : Continuous (fun x : Space r ↦ x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

private lemma pos_some (x : Space r) : ∃ i, 0 < x.val i := by
  obtain ⟨i, j, _, t, e⟩ := x.property; rw [e]; by_cases ne : i = j
  · subst j; exact ⟨i, by simp [seg_self, basis]⟩
  · by_cases h : t.val = 1
    · exact ⟨j, by simp [h, basis]⟩
    · exact
        ⟨i, by
          simpa [seg_apply, Ne.symm ne] using (show t.val < 1 from lt_of_le_of_ne t.2.2 h)⟩

private lemma star_shape (hr : ∀ ⦃i j⦄, r i j → r j i) {x : Space r} {i : V}
    (hx : 0 < x.val i) : ∃ j, r i j ∧ ∃ t : I, x.val = seg i j t.val := by
  obtain ⟨u, v, h, t, e⟩ := x.property; by_cases eu : u = i
  · subst u; exact ⟨v, h, t, e⟩
  · have ev : v = i := by by_contra ne; rw [e, seg_apply] at hx; simp [eu, ne] at hx
    subst v; exact ⟨u, hr h, unitInterval.symm t, e.trans (seg_flip u i _).symm⟩

variable [Fintype V] [Fintype W]
private def ambient (f : V → W) :=
  FunOnFinite.linearMap ℝ ℝ f

private lemma ambient_seg (f : V → W) (i j : V) (t : ℝ) :
    ambient f (seg i j t) = seg (f i) (f j) t := by
  simp only [seg, AffineMap.lineMap_apply_module]
  rw [map_add, map_smul, map_smul]; congr 1 <;> congr 1 <;> simp [ambient, basis]

private def proj (f : V → W) (hf : ∀ i j, r i j → s (f i) (f j)) (x : Space r) : Space s :=
  ⟨ambient f x.val, by
    obtain ⟨i, j, h, t, e⟩ := x.property
    exact ⟨f i, f j, hf _ _ h, t, e ▸ ambient_seg ..⟩⟩

private lemma proj_cont (f : V → W) (hf : ∀ i j, r i j → s (f i) (f j)) :
    Continuous (proj f hf) :=
  ((FunOnFinite.continuous_linearMap ℝ ℝ f).comp continuous_subtype_val).subtype_mk _

omit [Fintype V] in
private instance compactModel [Finite V] (r : V → V → Prop) : CompactSpace (Space r) := by
  let _ : TopologicalSpace V := ⊥
  let _ : DiscreteTopology V := ⟨rfl⟩
  let F : ({ z : V × V // r z.1 z.2 } × I) → Space r := fun (z, t) ↦ atEdge z.property t
  have c : Continuous F := continuous_prod_of_discrete_left.mpr fun z ↦ edge_cont z.property
  have sur : Surjective F := by
    intro x; obtain ⟨i, j, h, t, e⟩ := x.property
    exact ⟨(⟨(i, j), h⟩, t), Subtype.ext e.symm⟩
  exact ⟨by rw [← sur.range_eq]; exact isCompact_range c⟩

-- Positive coordinate stars form the charts. A local inverse on the vertex star yields a
-- linear inverse on all its incident segments, with their actual subspace topology.
private lemma geom_cover (hr : ∀ ⦃i j⦄, r i j → r j i) (hs : ∀ ⦃i j⦄, s i j → s j i)
    (f : V → W) (hf : ∀ i j, r i j → s (f i) (f j))
    (loc : ∀ i w, s (f i) w → ∃! j, r i j ∧ f j = w) (refl : ∀ i, r i i) :
    IsCoveringMap (proj f hf) := by
  classical
  suffices L : IsLocalHomeomorph (proj f hf) from fun x ↦
    IsEvenlyCovered.of_openPartialHomeomorph (proj_cont f hf)
      (fun e _ ↦ by obtain ⟨u, hu, h⟩ := L e; exact ⟨u, hu, h.symm⟩)
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr; intro x
  obtain ⟨i, hi⟩ := pos_some x
  let g (w : W) : V := if h : s (f i) w then (loc i w h).choose else i
  have gl (w : W) (h : s (f i) w) : r i (g w) ∧ f (g w) = w := by
    simpa [g, h] using (loc i w h).choose_spec.1
  have gf (j : V) (h : r i j) : g (f j) = j :=
    ((loc i _ (hf i j h)).unique (gl _ (hf i j h)) ⟨h, rfl⟩)
  have gi := gf i (refl i)
  let U : Set (Space r) := {y | 0 < y.val i}; let T : Set (Space s) := {y | 0 < y.val (f i)}
  have opU : IsOpen U := isOpen_lt (continuous_const (y := (0 : ℝ))) (coord_cont i)
  have opT : IsOpen T := isOpen_lt (continuous_const (y := (0 : ℝ))) (coord_cont (f i))
  have nat (j : V) (h : r i j) (t : ℝ) : seg (f i) (f j) t (f i) = seg i j t i := by
    have iff : f j = f i ↔ j = i :=
      ⟨fun e ↦ (gf j h).symm.trans ((congrArg g e).trans gi), congrArg f⟩
    simp [seg_apply, iff]
  have forw (y : U) : proj f hf y.val ∈ T := by
    obtain ⟨j, h, t, e⟩ := star_shape hr y.property; change 0 < ambient f y.val.val (f i)
    rw [e, ambient_seg, nat j h]; exact e ▸ y.property
  have back (y : T) : ∃ z : U, z.val.val = ambient g y.val.val := by
    obtain ⟨w, h, t, e⟩ := star_shape hs y.property; let j := g w; have hj := gl w h
    have eq : seg i j t.val = ambient g y.val.val := by rw [e, ambient_seg, gi]
    refine ⟨⟨atEdge hj.1 t, ?_⟩, eq⟩; change 0 < seg i j t.val i
    rw [← nat j hj.1, hj.2]; exact e ▸ y.property
  let H : U ≃ₜ T :=
    { toFun y := ⟨_, forw y⟩
      invFun y := (back y).choose
      left_inv
        y := by
        apply Subtype.ext; apply Subtype.ext; rw [(back _).choose_spec]
        obtain ⟨j, h, t, e⟩ := star_shape hr y.property
        change ambient g (ambient f y.val.val) = y.val.val
        rw [e, ambient_seg, ambient_seg, gi, gf j h]
      right_inv
        y := by
        apply Subtype.ext; apply Subtype.ext; change ambient f _ = y.val.val
        rw [(back _).choose_spec]
        obtain ⟨w, h, t, e⟩ := star_shape hs y.property
        rw [e, ambient_seg, ambient_seg, gi, (gl w h).2]
      continuous_toFun := ((proj_cont f hf).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        apply continuous_induced_rng.mpr; apply continuous_induced_rng.mpr
        exact
          ((FunOnFinite.continuous_linearMap ℝ ℝ g).comp
                (continuous_subtype_val.comp continuous_subtype_val)).congr
            (fun y ↦ (back y).choose_spec.symm) }
  exact ⟨U, opU.mem_nhds hi, opT.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding⟩

/-! ## The three subdivided graphs -/
abbrev branches (d : Bool) : List (Fin 8 × Fin 8) :=
  [(0, 2), (1, 2), (2, 3), (0, 4), (4, 5), (if d then 0 else 1, 5), (if d then 1 else 0, 6),
    (6, 7), (1, 7)]

private def link (d : Bool) (i j : Fin 8) : Prop :=
  i = j ∨ (i, j) ∈ branches d ∨ (j, i) ∈ branches d

private instance decLink (d : Bool) (i j : Fin 8) : Decidable (link d i j) := by
  unfold link; infer_instance

private lemma link_symm (d : Bool) : ∀ ⦃i j⦄, link d i j → link d j i := fun _ _ ↦
  (by decide : ∀ d, ∀ i j, link d i j → link d j i) d _ _

local notation "U" => Fin 8 × Bool
private def above (i j : U) :=
  link false i.1 j.1 ∧
    (if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then i.2 ≠ j.2 else i.2 = j.2)

private instance decAbove (i j : U) : Decidable (above i j) := by
  unfold above
  infer_instance

private lemma above_symm : ∀ ⦃i j⦄, above i j → above j i := fun _ _ h ↦
  (by decide : ∀ i j, above i j → above j i) _ _ h

private def fold (z : U) : Fin 8 :=
  (if z.2 then ![1, 1, 2, 3, 6, 7, 7, 6] else ![0, 0, 2, 3, 4, 5, 5, 4]) z.1

private def forget (z : U) : Fin 8 :=
  z.1

local notation "Theta" => Space (link false)
local notation "Dumbbell" => Space (link true)
local notation "Upstairs" => Space above
private lemma maps_forget : ∀ i j, above i j → link false (forget i) (forget j) := by decide

private lemma maps_fold : ∀ i j, above i j → link true (fold i) (fold j) := by decide

private def toTheta : Upstairs → Theta :=
  proj forget maps_forget

private def toDumbbell : Upstairs → Dumbbell :=
  proj fold maps_fold

private lemma cover_theta : IsCoveringMap toTheta :=
  geom_cover above_symm (link_symm false) forget maps_forget
    (by unfold ExistsUnique; decide) (by decide)

private lemma cover_dumbbell : IsCoveringMap toDumbbell :=
  geom_cover above_symm (link_symm true) fold maps_fold (by unfold ExistsUnique; decide)
    (by decide)

omit [Fintype V] in
private lemma edge_basis {i j v : V} {t : I} (h : seg i j t.val = basis v) :
    (i = v ∧ (t.val = 0 ∨ j = v)) ∨ (j = v ∧ t.val = 1) := by
  by_cases ei : i = v
  · left; refine ⟨ei, ?_⟩; by_cases ej : j = v
    · exact .inr ej
    · left; have e := congrFun h j
      simpa [seg_apply, basis, ei, Ne.symm ej, Pi.single_apply, ej] using e
  · right; have e := congrFun h v; by_cases ej : j = v
    · exact ⟨ej, by simpa [seg_apply, basis, ei, ej] using e⟩
    · simp [seg_apply, basis, ei, ej] at e

private def fibreVertices (f : V → W) (hf : ∀ i j, r i j → s (f i) (f j)) (hr : ∀ i, r i i)
    (hs : ∀ w, s w w) (localInj : ∀ i j, r i j → f i = f j → i = j) (w : W) :
    { i // f i = w } ≃ (proj f hf) ⁻¹' {pt w (hs w)} := by
  let F (i : { i // f i = w }) : (proj f hf) ⁻¹' {pt w (hs w)} :=
    ⟨pt i.val (hr _), by
      apply Subtype.ext; change ambient f (basis i.val) = basis w
      rw [← seg_zero i.val i.val, ambient_seg, seg_zero, i.property]⟩
  apply Equiv.ofBijective F; constructor
  · intro i j e; apply Subtype.ext; apply basis_inj
    exact congrArg (fun x : (proj f hf) ⁻¹' {pt w (hs w)} ↦ x.val.val) e
  · intro x; obtain ⟨i, j, h, t, e⟩ := x.val.property
    have he : seg (f i) (f j) t.val = basis w :=
      (ambient_seg f i j _).symm.trans
        ((congrArg (ambient f) e.symm).trans (congrArg Subtype.val x.property))
    rcases edge_basis he with ⟨hi, h0 | hj⟩ | ⟨hj, h1⟩
    · exact ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext (e.trans (h0 ▸ seg_zero i j)).symm)⟩
    · obtain rfl := localInj i j h (hi.trans hj.symm)
      exact ⟨⟨i, hi⟩, Subtype.ext (Subtype.ext (e.trans (seg_self i _)).symm)⟩
    · exact ⟨⟨j, hj⟩, Subtype.ext (Subtype.ext (e.trans (h1 ▸ seg_one i j)).symm)⟩

private def stepPath (rr : ∀ i, r i i) {i j : V} (h : r i j) :
    Path (pt i (rr i)) (pt j (rr j)) :=
  ⟨⟨atEdge h, edge_cont h⟩, Subtype.ext (seg_zero i j), Subtype.ext (seg_one i j)⟩

private abbrev Reach (r : V → V → Prop) : ℕ → V → V → Prop
  | 0 => r
  | n + 1 => fun i j ↦ ∃ k, Reach r n i k ∧ Reach r n k j

omit [Fintype V] in
private lemma reach_join (rr : ∀ i, r i i) (n : ℕ) {i j : V} (h : Reach r n i j) :
    Joined (pt i (rr i)) (pt j (rr j)) := by
  induction n generalizing i j with
  | zero => exact ⟨stepPath rr h⟩
  | succ n ih => obtain ⟨k, l, h⟩ := h; exact (ih l).trans (ih h)

omit [Fintype V] in
private lemma graph_connected [Nonempty V] (rr : ∀ i, r i i) (h : ∀ i j, Reach r 3 i j) :
    PathConnectedSpace (Space r) := by
  inhabit V; constructor
  · exact ⟨pt default (rr _)⟩
  · intro x y
    have near (x : Space r) : ∃ i, Joined (pt i (rr i)) x := by
      obtain ⟨i, j, h, t, e⟩ := x.property; let P := stepPath rr h
      exact ⟨i, ⟨(P.subpath 0 t).cast P.source.symm (Subtype.ext e)⟩⟩
    obtain ⟨i, hi⟩ := near x; obtain ⟨j, hj⟩ := near y
    exact hi.symm.trans ((reach_join rr 3 (h i j)).trans hj)

private lemma conn_base (d : Bool) : PathConnectedSpace (Space (link d)) := by
  apply graph_connected (r := link d) (fun i ↦ Or.inl rfl)
  exact (by simp only [Reach]; decide : ∀ d i j, Reach (link d) 3 i j) d

private lemma conn_up : PathConnectedSpace Upstairs :=
  graph_connected (r := above) (by decide)
    (by simp only [Reach, Prod.forall, Prod.exists]; decide)

private lemma count_forget :
    Nat.card (toTheta ⁻¹' {pt 2 (show link false 2 2 from Or.inl rfl)}) = 2 := by
  unfold toTheta
  rw [←
    Nat.card_congr (fibreVertices forget maps_forget (by decide) (by decide) (by decide) 2),
    Nat.card_eq_fintype_card]
  decide

private lemma count_fold :
    Nat.card (toDumbbell ⁻¹' {pt 2 (show link true 2 2 from Or.inl rfl)}) = 2 := by
  unfold toDumbbell
  rw [← Nat.card_congr (fibreVertices fold maps_fold (by decide) (by decide) (by decide) 2),
    Nat.card_eq_fintype_card]
  decide

private lemma sheets_theta (x : Theta) : Nat.card (toTheta ⁻¹' {x}) = 2 := by
  let _ := conn_base false
  exact (congrArg Cardinal.toNat (cover_theta.cardinalMk_fiber_eq x _)).trans count_forget

private lemma sheets_dumbbell (x : Dumbbell) : Nat.card (toDumbbell ⁻¹' {x}) = 2 := by
  let _ := conn_base true
  exact (congrArg Cardinal.toNat (cover_dumbbell.cardinalMk_fiber_eq x _)).trans count_fold

/-! ## An intrinsic endpoint -/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
-- There is a continuous injection from a real neighbourhood of zero through the point (an embedded
-- arc germ for Hausdorff `X`). No chart on the graph is part of this test.
def Through (x : X) :=
  ∃ (g : ℝ → X) (S : Set ℝ), S ∈ 𝓝 0 ∧ ContinuousOn g S ∧ InjOn g S ∧ g 0 = x

private lemma transfer (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    (h : Through x) : Through (e x) := by
  obtain ⟨g, S, hs, c, i, h⟩ := h
  have mem : g ⁻¹' e.source ∈ 𝓝 0 := (c.continuousAt hs) (e.open_source.mem_nhds (h ▸ hx))
  exact
    ⟨e ∘ g, S ∩ g ⁻¹' e.source, Filter.inter_mem hs mem,
      e.continuousOn.comp (c.mono inter_subset_left) (fun _ hu ↦ hu.2),
      e.injOn.comp (i.mono inter_subset_left) (fun _ hu ↦ hu.2), congrArg e h⟩

private lemma through_iff {f : X → Y} (hf : IsLocalHomeomorph f) (x : X) :
    Through (f x) ↔ Through x := by
  obtain ⟨e, h, rfl⟩ := hf x
  exact ⟨fun H ↦ (e.left_inv h) ▸ transfer e.symm (e.map_source h) H, transfer e h⟩

private def edgeReal {i j : V} (h : r i j) (u : ℝ) : Space r :=
  atEdge h (projIcc 0 1 zero_le_one u)

omit [Fintype V] in
private lemma edge_real_at {i j : V} (h : r i j) {u : ℝ} (hu : u ∈ Icc 0 1) :
    (edgeReal h u).val = seg i j u := by
  change seg i j (projIcc 0 1 _ u).val = _
  rw [projIcc_of_mem _ hu]

omit [Fintype V] in
private lemma edge_real_cont {i j : V} (h : r i j) : Continuous (edgeReal h) :=
  (edge_cont h).comp continuous_projIcc

omit [Fintype V] in
private lemma through_edge {i j : V} (ne : i ≠ j) (h : r i j) (t : I) (ht : 0 < t.val)
    (ht' : t.val < 1) : Through (atEdge h t) := by
  let S : Set ℝ := Ioo (-t.val) (1 - t.val); let g := fun u : ℝ ↦ edgeReal h (u + t.val)
  have cg : Continuous g := (edge_real_cont h).comp (continuous_id.add continuous_const)
  have formula (u : ℝ) (hu : u ∈ S) : (g u).val = seg i j (u + t.val) := by
    apply edge_real_at; obtain ⟨l, r⟩ := hu; constructor <;> linarith
  have m : 0 ∈ S := ⟨neg_neg_of_pos ht, sub_pos.mpr ht'⟩
  refine
    ⟨g, S, isOpen_Ioo.mem_nhds m, cg.continuousOn, ?_,
      Subtype.ext (by simpa only [zero_add, atEdge] using formula 0 m)⟩
  intro u hu v hv eq
  have :=
    seg_inj ne ((formula u hu).symm.trans ((congrArg Subtype.val eq).trans (formula v hv)))
  linarith

omit [Fintype V] in
private lemma through_joint (rr : ∀ i, r i i) {i j k : V} (hj : r i j) (hk : r i k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : Through (pt i (rr i)) := by
  let g (u : ℝ) := if u ≤ 0 then edgeReal hj (-u) else edgeReal hk u
  have c : Continuous g := by
    apply
      Continuous.if_le ((edge_real_cont hj).comp continuous_neg) (edge_real_cont hk)
        continuous_id continuous_const
    intro x e; change x = 0 at e; subst x; apply Subtype.ext
    simp [edgeReal, atEdge]
  have formula (v : ℝ) (hv : v ∈ Ioo (-1 : ℝ) 1) : (g v).val k - (g v).val j = v := by
    obtain ⟨lo, hi⟩ := hv; dsimp [g]; split_ifs with h
    · rw [edge_real_at hj (show -v ∈ Icc 0 1 by constructor <;> linarith)]
      simp [seg_apply, ik, ij, jk]
    · rw [edge_real_at hk (show v ∈ Icc 0 1 by constructor <;> linarith)]
      simp [seg_apply, ik, ij, jk.symm]
  refine
    ⟨g, _, isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num),
      c.continuousOn, ?_, ?_⟩
  · intro v hv w hw eq
    exact
      (formula v hv).symm.trans
        ((congrArg (fun z : Space r ↦ z.val k - z.val j) eq).trans (formula w hw))
  · apply Subtype.ext; change (g 0).val = basis i; simp [g, edgeReal, atEdge]

private lemma no_through_max (x : X) (F : X → ℝ) (cF : Continuous F) (S : Set X)
    (hs : S ∈ 𝓝 x) (iF : InjOn F S) (mx : ∀ y ∈ S, F y ≤ F x) : ¬Through x := by
  rintro ⟨g, T, hT, cg, ig, rfl⟩; have m := Filter.inter_mem hT ((cg.continuousAt hT) hs)
  obtain ⟨ε, he, hε⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).mem_iff.mp m
  have sub : Icc (-ε / 2) (ε / 2) ⊆ T ∩ g ⁻¹' S := by
    intro v hv; apply hε
    rcases hv with ⟨lo, hi⟩; constructor <;> linarith
  have c : ContinuousOn (F ∘ g) (Icc (-ε / 2) (ε / 2)) :=
    cF.comp_continuousOn (cg.mono (sub.trans inter_subset_left))
  have inj : InjOn (F ∘ g) (Icc (-ε / 2) (ε / 2)) :=
    iF.comp (ig.mono (sub.trans inter_subset_left)) (fun v hv ↦ (sub hv).2)
  have l : -ε / 2 < 0 := by linarith
  have r' : 0 < ε / 2 := by linarith
  have lo := left_mem_Icc.mpr (l.trans r').le; have hi := right_mem_Icc.mpr (l.trans r').le
  have mid : (0 : ℝ) ∈ Icc (-ε / 2) (ε / 2) := ⟨l.le, r'.le⟩
  rcases c.strictMonoOn_of_injOn_Icc' (l.trans r').le inj with h | h
  · exact (mx _ (sub hi).2).not_gt (h mid hi r')
  · exact (mx _ (sub lo).2).not_gt (h lo mid l)

omit [Fintype V] in
private lemma locate (rr : ∀ i, r i i) (x : Space r) :
    (∃ v, x = pt v (rr v)) ∨
      ∃ (i j : V) (h : r i j) (t : I), i ≠ j ∧ 0 < t.val ∧ t.val < 1 ∧ x = atEdge h t := by
  obtain ⟨i, j, h, t, e⟩ := x.property; by_cases eq : i = j
  · subst j; exact .inl ⟨i, Subtype.ext (e.trans (seg_self i _))⟩
  by_cases z : t.val = 0
  · exact .inl ⟨i, Subtype.ext (e.trans (z ▸ seg_zero i j))⟩
  by_cases o : t.val = 1
  · exact .inl ⟨j, Subtype.ext (e.trans (o ▸ seg_one i j))⟩
  exact
    .inr
      ⟨i, j, h, t, eq, lt_of_le_of_ne t.2.1 (Ne.symm z), lt_of_le_of_ne t.2.2 o,
        Subtype.ext e⟩

private def tip (d : Bool) : Space (link d) :=
  pt 3 (Or.inl rfl)

private lemma tip_exclusive (d : Bool) (x : Space (link d)) : ¬Through x ↔ x = tip d := by
  constructor
  · intro H
    obtain ⟨v, rfl⟩ : ∃ v, x = pt v (show link d v v from Or.inl rfl) := by
      rcases locate (r := link d) (fun _ ↦ Or.inl rfl) x with vertex | ⟨i, j, h, t, ne, lo, hi, rfl⟩
      · exact vertex
      · exact (H (through_edge ne h t lo hi)).elim
    by_contra ne
    have nv : v ≠ 3 := fun eq ↦ ne (by subst v; rfl)
    obtain ⟨j, k, hj, hk, ij, ik, jk⟩ :=
      (by decide :
          ∀ d (v : Fin 8), v ≠ 3 → ∃ j k, link d v j ∧ link d v k ∧ v ≠ j ∧ v ≠ k ∧ j ≠ k)
        d v nv
    exact H (through_joint (r := link d) (fun i ↦ Or.inl rfl) hj hk ij ik jk)
  · rintro rfl; let S : Set (Space (link d)) := {y | 0 < y.val 3}
    have formula (y : Space (link d)) (h : y ∈ S) :
      y.val = seg 3 2 (1 - y.val 3) ∧ y.val 3 ≤ 1 := by
      obtain ⟨j, hj, t, e⟩ := star_shape (link_symm d) h; rw [e]
      rcases (by decide : ∀ d (j : Fin 8), link d 3 j → j = 3 ∨ j = 2) d j hj with rfl | rfl
      · simp [seg_self, basis]
      · have ne : (2 : Fin 8) ≠ 3 := by decide
        simp [seg_apply, ne, t.2.1]
    refine
      no_through_max _ _ (coord_cont 3) S
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) (coord_cont 3)).mem_nhds
          (show 0 < (tip d).val 3 by simp [tip, pt, basis]))
        ?_ ?_
    · intro y hy z hz eq; apply Subtype.ext
      exact
        (formula y hy).1.trans
          ((congrArg (fun t : ℝ ↦ seg (3 : Fin 8) 2 (1 - t)) eq).trans
            (formula z hz).1.symm)
    · intro y hy; simpa [tip, pt, basis] using (formula y hy).2

private lemma cover_rigid (d : Bool) (f : Space (link d) → Y) (hf : IsCoveringMap f)
    (onto : Surjective f) : IsHomeomorph f := by
  let _ := conn_base d
  let _ : PreconnectedSpace Y :=
    ⟨by
      rw [← onto.range_eq, ← image_univ]
      exact isPreconnected_univ.image _ hf.continuous.continuousOn⟩
  let e := tip d
  have uniq : Subsingleton (f ⁻¹' {f e}) :=
    ⟨fun x y ↦
      by
      have leaf : ∀ z : f ⁻¹' {f e}, z.val = e := by
        intro z; apply (tip_exclusive d _).mp; intro hz
        have he : Through (f e) := z.property ▸ (through_iff hf.isLocalHomeomorph _).mpr hz
        exact (tip_exclusive d _).mpr rfl ((through_iff hf.isLocalHomeomorph _).mp he)
      exact Subtype.ext ((leaf x).trans (leaf y).symm)⟩
  have H (y : Y) : Subsingleton (f ⁻¹' {y}) := by
    obtain ⟨u⟩ := Cardinal.eq.mp (hf.cardinalMk_fiber_eq y (f e)); exact u.subsingleton
  refine ⟨hf.continuous, hf.isLocalHomeomorph.isOpenMap, ?_, onto⟩
  intro x y eq; let _ := H (f y)
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, eq⟩ : f ⁻¹' {f y}) ⟨y, rfl⟩)

/-! ## Distinguishing the two underlying spaces -/
private abbrev vert (d : Bool) (i : Fin 8) : Space (link d) :=
  pt i (Or.inl rfl)

private def Cut3 (x : X) :=
  ∃ f : X → Fin 3, ContinuousOn f {x}ᶜ ∧ ∀ k, ∃ y, y ≠ x ∧ f y = k

private lemma cut_image (H : X ≃ₜ Y) (x : X) (h : Cut3 x) : Cut3 (H x) := by
  obtain ⟨f, c, h⟩ := h; refine ⟨f ∘ H.symm, c.comp H.symm.continuous.continuousOn ?_, ?_⟩
  · intro y hy eq; exact hy (H.symm_apply_eq.mp eq)
  · intro k; obtain ⟨y, ne, e⟩ := h k
    exact ⟨H y, fun w ↦ ne (H.injective w), by simpa using e⟩

omit [Fintype V] in
private lemma outside_support {i j k : V} {t : ℝ} (pos : 0 < seg i j t k) : k = i ∨ k = j :=
  by by_contra! h; simp [seg_apply, Ne.symm h.1, Ne.symm h.2] at pos

omit [Fintype V] in
private lemma interior_pos {i j : V} (ne : i ≠ j) {t : I} (lo : 0 < t.val)
    (hi : t.val < 1) : 0 < seg i j t.val i ∧ 0 < seg i j t.val j := by
  simp [seg_apply, ne, Ne.symm ne, lo, hi]

omit [Fintype V] in
private lemma pos_link (hr : ∀ ⦃i j⦄, r i j → r j i) (rr : ∀ i, r i i) (x : Space r)
    (i j : V) (hi : 0 < x.val i) (hj : 0 < x.val j) : r i j := by
  obtain ⟨v, h, t, e⟩ := star_shape hr hi; rw [e] at hj
  rcases outside_support hj with rfl | rfl
  · exact rr _
  · exact h

private def dye : Fin 8 → Fin 3 :=
  ![0, 1, 0, 2, 0, 0, 1, 1]

private lemma cut_bridge : Cut3 (vert true 2) := by
  classical
  let ok (x : Dumbbell) (v : Fin 8) := v ≠ 2 ∧ 0 < x.val v
  have ex (x : Dumbbell) (hx : x ≠ vert true 2) : ∃ v, ok x v := by
    rcases locate (r := link true) (fun i ↦ Or.inl rfl) x with ⟨v, rfl⟩ |
      ⟨i, j, h, t, ne, lo, hi, rfl⟩
    · exact ⟨v, fun e ↦ hx (by subst v; rfl), by change 0 < basis v v; simp [basis]⟩
    · have ss := interior_pos ne lo hi; by_cases eq : i = 2
      · exact ⟨j, fun e ↦ ne (eq.trans e.symm), ss.2⟩
      · exact ⟨i, eq, ss.1⟩
  let F (x : Dumbbell) := if h : x ≠ vert true 2 then dye (ex x h).choose else 0
  have read (x : Dumbbell) (i : Fin 8) (h : ok x i) : F x = dye i := by
    have hx : x ≠ vert true 2 := fun e ↦ by
      have p := h.2; rw [e] at p
      change 0 < basis (2 : Fin 8) i at p; simp [basis, h.1] at p
    dsimp only [F]; rw [dite_eq_left hx]; have z := (ex x hx).choose_spec
    apply
      (by decide : ∀ i j : Fin 8, i ≠ 2 → j ≠ 2 → link true i j → dye i = dye j) _ _ z.1 h.1
    exact pos_link (link_symm true) (fun i ↦ Or.inl rfl) x _ _ z.2 h.2
  refine ⟨F, ?_, ?_⟩
  · intro x hx; obtain ⟨i, hi⟩ := ex x hx
    apply ContinuousAt.continuousWithinAt
    have mem := (isOpen_lt (continuous_const (y := (0 : ℝ))) (coord_cont i)).mem_nhds hi.2
    exact (continuousAt_const (y := dye i)).congr_of_eventuallyEq
      (Filter.mem_of_superset mem fun y hy ↦ read y i ⟨hi.1, hy⟩)
  · intro k
    obtain ⟨i, hi, eq⟩ := (by decide : ∀ c : Fin 3, ∃ i : Fin 8, i ≠ 2 ∧ dye i = c) k
    refine
      ⟨vert true i, fun e ↦ hi (basis_inj (congrArg Subtype.val e)),
        (read _ i ⟨hi, by change 0 < basis i i; simp [basis]⟩).trans eq⟩

omit [Fintype V] in
-- After deleting one point, every surviving point still reaches at least one surviving
-- vertex along its own edge: the two subintervals share only their starting point.
private lemma edge_vertex_color (rr : ∀ i, r i i) {z x : Space r} (ne : x ≠ z)
    {f : Space r → Fin 3} (c : ContinuousOn f {z}ᶜ) :
    ∃ v, pt v (rr v) ≠ z ∧ f x = f (pt v (rr v)) := by
  rcases locate rr x with ⟨v, rfl⟩ | ⟨i, j, h, t, ij, lo, hi, rfl⟩
  · exact ⟨v, ne, rfl⟩
  have L (l u : I) (avoid : ∀ v ∈ Icc l u, atEdge h v ≠ z) (le : l ≤ u) :
    f (atEdge h l) = f (atEdge h u) :=
    isPreconnected_Icc.constant (c.comp (edge_cont h).continuousOn avoid)
      (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  by_cases a : ∀ v ∈ Icc 0 t, atEdge h v ≠ z
  · have e : atEdge h 0 = pt i (rr i) := Subtype.ext (seg_zero i j)
    exact ⟨i, e ▸ a _ (left_mem_Icc.mpr t.2.1), (L 0 t a t.2.1).symm.trans (congrArg f e)⟩
  · push Not at a; obtain ⟨u, hu, uz⟩ := a
    have b : ∀ v ∈ Icc t 1, atEdge h v ≠ z := by
      intro v hv vz
      have eq : u = v := Subtype.ext (seg_inj ij (congrArg Subtype.val (uz.trans vz.symm)))
      exact ne ((congrArg (atEdge h) (le_antisymm (eq ▸ hv.1) hu.2)).trans uz)
    have e : atEdge h 1 = pt j (rr j) := Subtype.ext (seg_one i j)
    exact ⟨j, e ▸ b _ (right_mem_Icc.mpr t.2.2), (L t 1 b t.2.2).trans (congrArg f e)⟩

private lemma edge_color {z : Theta} {f : Theta → Fin 3} (c : ContinuousOn f {z}ᶜ)
    {i j : Fin 8} (h : link false i j) (safe : ∀ t : I, atEdge h t ≠ z) :
    f (vert false i) = f (vert false j) := by
  have H :=
    isPreconnected_univ.constant (c.comp (edge_cont h).continuousOn (fun x _ ↦ safe x))
      (mem_univ (0 : I)) (mem_univ (1 : I))
  exact
    (congrArg f (Subtype.ext (seg_zero i j) : atEdge h 0 = vert false i)).symm.trans
      (H.trans (congrArg f (Subtype.ext (seg_one i j) : atEdge h 1 = vert false j)))
        -- On the six-cycle the two directions give two detours. Vertex 2 may exit towards either
        -- 0 or 1; vertex 3 is the tip. The deleted point is coded by (a,a) for a discarded vertex
        -- and by (a,b) for an interior point on a-b. Only those two descriptions are needed.

-- On the six-cycle the two directions give two detours. Vertex 2 may exit towards either
-- 0 or 1; vertex 3 is the tip. The deleted point is coded by (a,a) for a discarded vertex
-- and by (a,b) for an interior point on a-b. Only those two descriptions are needed.
private abbrev present (a b i : Fin 8) :=
  a ≠ b ∨ i ≠ a

private abbrev safeStep (a b i j : Fin 8) :=
  link false i j ∧
    present a b i ∧ present a b j ∧ (a = b ∨ ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)))

private def anchor (a b : Fin 8) : Fin 8 :=
  if a = b ∧ a = 0 then 1 else 0

private def next (d : Bool) : Fin 8 → Fin 8 :=
  if d then ![4, 7, 0, 2, 5, 1, 0, 6] else ![6, 5, 1, 2, 0, 4, 7, 1]

private abbrev detour (a b : Fin 8) (d : Bool) : ℕ → Fin 8 → Prop
  | 0 => fun i ↦ i = anchor a b ∨ i = 3
  | n + 1 => fun i ↦
    (i = anchor a b ∨ i = 3) ∨ safeStep a b i (next d i) ∧ detour a b d n (next d i)

private def detourDec (a b : Fin 8) (d : Bool) :
    (n : ℕ) → (i : Fin 8) → Decidable (detour a b d n i)
  | 0, i => inferInstanceAs (Decidable (i = anchor a b ∨ i = 3))
  | n + 1, i => by
    let _ := detourDec a b d n (next d i)
    exact
      inferInstanceAs
        (Decidable
          ((i = anchor a b ∨ i = 3) ∨
            safeStep a b i (next d i) ∧ detour a b d n (next d i)))

private lemma detours :
    ∀ a b i : Fin 8, present a b i → detour a b true 6 i ∨ detour a b false 6 i := by
  let _ (a b : Fin 8) (d : Bool) (n : ℕ) (i : Fin 8) : Decidable (detour a b d n i) :=
    detourDec a b d n i
  decide

private lemma colors_detour {F : Fin 8 → Fin 3} {a b i : Fin 8}
    (e : ∀ i j, safeStep a b i j → F i = F j) (d : Bool) (n : ℕ) (h : detour a b d n i) :
    F i = F (anchor a b) ∨ F i = F 3 := by
  induction n generalizing i with
  | zero => exact h.imp (congrArg F) (congrArg F)
  | succ n ih =>
    rcases h with h | ⟨s, h⟩
    · exact h.imp (congrArg F) (congrArg F)
    · rw [e i _ s]; exact ih h

private lemma no_three (z : Theta) (a b : Fin 8)
    (keep : ∀ i, vert false i ≠ z → present a b i)
    (avoid : ∀ i j (h : safeStep a b i j) (t : I), atEdge h.1 t ≠ z) : ¬Cut3 z := by
  rintro ⟨f, c, all⟩; let F := fun i ↦ f (vert false i)
  have edge (i j : Fin 8) (h : safeStep a b i j) : F i = F j :=
    edge_color c h.1 (avoid i j h)
  obtain ⟨k, hk, hl⟩ :=
    (by decide : ∀ a b : Fin 3, ∃ k, k ≠ a ∧ k ≠ b) (F (anchor a b)) (F 3)
  obtain ⟨x, ne, eq⟩ := all k
  obtain ⟨i, surv, same⟩ := edge_vertex_color (r := link false) (fun i ↦ Or.inl rfl) ne c
  have ek : k = F i := eq.symm.trans same
  have res : F i = F (anchor a b) ∨ F i = F 3 :=
    (detours a b i (keep i surv)).elim (colors_detour edge true 6)
      (colors_detour edge false 6)
  exact res.elim (fun h ↦ hk (ek.trans h)) (fun h ↦ hl (ek.trans h))

private lemma theta_no_cut (z : Theta) : ¬Cut3 z := by
  rcases locate (r := link false) (fun i ↦ Or.inl rfl) z with ⟨v, rfl⟩ |
    ⟨a, b, h, t, ne, lo, hi, rfl⟩
  · apply no_three _ v v
    · intro i ne; right; intro eq; subst i; exact ne rfl
    · intro i j h t eq
      exact
        (edge_basis (congrArg Subtype.val eq)).elim
          (fun H ↦ (h.2.1.resolve_left (not_not_intro rfl)) H.1)
          (fun H ↦ (h.2.2.1.resolve_left (not_not_intro rfl)) H.1)
  · apply no_three _ a b (fun _ _ ↦ Or.inl ne); intro i j H u eq
    have E : seg a b t.val = seg i j u.val := congrArg Subtype.val eq.symm
    have ⟨hp, hq⟩ := interior_pos ne lo hi; rw [E] at hp hq
    have p := outside_support hp; have q := outside_support hq
    have n := H.2.2.2.resolve_left ne
    grind

private theorem not_homeomorphic : ¬Nonempty (Theta ≃ₜ Dumbbell) := by
  rintro ⟨H⟩
  exact theta_no_cut _ (cut_image H.symm _ cut_bridge)

/-! ## Native simplicial realizations -/

open Geometry
omit [Fintype V] in
abbrev Drawing [Finite V] (G : SimpleGraph V) :=
  Set.Elem
    ((Finsupp.equivFunOnFinite : (V →₀ ℝ) ≃ (V → ℝ)) ''
      (SimplicialComplex.ofSimpleGraph (𝕜 := ℝ) G).space)

-- Identify the segment carrier with Mathlib’s geometric simplicial complex without
-- choosing a second topology on finitely supported functions.
omit [Fintype V] in
private lemma geom_eq [Finite V] (r : V → V → Prop) (rr : ∀ i, r i i)
    (hr : ∀ ⦃i j⦄, r i j → r j i) :
    {x : V → ℝ | ∃ i j, r i j ∧ ∃ t : I, x = seg i j t.val} =
      (Finsupp.equivFunOnFinite : (V →₀ ℝ) ≃ (V → ℝ)) ''
        (SimplicialComplex.ofSimpleGraph (𝕜 := ℝ) (SimpleGraph.fromRel r)).space := by
  classical
  let G := SimpleGraph.fromRel r
  let b (i : V) : V →₀ ℝ := Finsupp.single i 1
  let E := Finsupp.linearEquivFunOnFinite ℝ ℝ V
  have eb (i : V) : E (b i) = basis i := by
    ext j
    simp [E, b, basis, Finsupp.single_apply, Pi.single_apply, eq_comm]
  have es (i j : V) (t : ℝ) : E ((1 - t) • b i + t • b j) = seg i j t := by
    rw [map_add, map_smul, map_smul, eb, eb]; exact (AffineMap.lineMap_apply_module ..).symm
  have face (S : Finset (V →₀ ℝ)) :
    S ∈ (SimplicialComplex.ofSimpleGraph (𝕜 := ℝ) G).faces ↔
      (∃ i, S = {b i}) ∨ ∃ i j, G.Adj i j ∧ S = {b i, b j} := by
    change
      (∃ s,
          s ∈ (({s : Finset V | ∃ v, s = {v}}) ∪ Sym2.toFinset '' G.edgeSet) ∧
            s.image b = S) ↔
        _
    constructor
    · rintro ⟨_, ⟨v, rfl⟩ | ⟨z, hz, rfl⟩, rfl⟩
      · left; exact ⟨v, by simp⟩
      · induction z using Sym2.inductionOn with
        | _ i j => exact Or.inr ⟨i, j, hz, by simp [Sym2.toFinset_mk_eq]⟩
    · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩)
      · exact ⟨{i}, .inl ⟨i, rfl⟩, by simp⟩
      · exact ⟨s(i, j).toFinset, .inr ⟨s(i, j), h, rfl⟩, by simp [Sym2.toFinset_mk_eq]⟩
  ext x; constructor
  · rintro ⟨i, j, h, t, rfl⟩
    refine ⟨(1 - t.val) • b i + t.val • b j, ?_, es i j _⟩
    apply SimplicialComplex.mem_space_iff.mpr; by_cases ne : i = j
    · subst j; refine ⟨{b i}, (face _).mpr (.inl ⟨i, rfl⟩), ?_⟩; rw [← add_smul]; simp
    · refine ⟨{b i, b j}, (face _).mpr (.inr ⟨i, j, ⟨ne, Or.inl h⟩, rfl⟩), ?_⟩
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image]
      exact ⟨t.val, t.property, rfl⟩
  · rintro ⟨v, h, rfl⟩; obtain ⟨S, hS, hv⟩ := SimplicialComplex.mem_space_iff.mp h
    rcases (face S).mp hS with ⟨i, rfl⟩ | ⟨i, j, adj, rfl⟩
    · simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hv
      subst v
      exact ⟨i, i, rr i, 0, (eb i).trans (seg_zero ..).symm⟩
    · rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact ⟨i, j, adj.2.elim id (fun e ↦ hr e), ⟨u, hu⟩, es i j u⟩

def baseGraph (d : Bool) :=
  SimpleGraph.fromRel (link d)

def sharedGraph :=
  SimpleGraph.fromRel above

private def native (d : Bool) : Space (link d) ≃ₜ Drawing (baseGraph d) :=
  Homeomorph.setCongr (geom_eq (link d) (fun _ ↦ Or.inl rfl) (link_symm d))

private def nativeUp : Upstairs ≃ₜ Drawing sharedGraph :=
  Homeomorph.setCongr (geom_eq _ (by decide) above_symm)

def projection (d : Bool) : Drawing sharedGraph → Drawing (baseGraph d) := fun x ↦
  match d with
  | false => native false (toTheta (nativeUp.symm x))
  | true => native true (toDumbbell (nativeUp.symm x))

/-- **A whiskered theta graph and a whiskered dumbbell have a common connected double cover.**

Start with a theta graph (three arcs between two vertices) and a dumbbell graph (two circles
joined by a bridge). Attach a pendant interval at the midpoint of one theta arc and at the
midpoint of the dumbbell bridge, respectively. There are covering maps from the same connected
finite graph to both resulting spaces. The common graph is a square with opposite sides
doubled and with a pendant interval at the midpoint of each undoubled side.

Source: The construction and the obstruction to a common base are posed as an exercise in A.
Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s
online edition, §1.3, Exercise 11, printed p. 80. The explicit whiskered graphs are derived
here. -/
theorem double_cover (d : Bool) : IsCoveringMap (projection d) := by
  cases d
  · exact (cover_theta.comp_homeomorph nativeUp.symm).homeomorph_comp (native false)
  · exact (cover_dumbbell.comp_homeomorph nativeUp.symm).homeomorph_comp (native true)

private def transferFiber {A B C D : Type*} (a : A ≃ B) (b : C ≃ D) (p : A → C) (x : D) :
    p ⁻¹' {b.symm x} ≃ (b ∘ p ∘ a.symm) ⁻¹' {x} :=
  a.subtypeEquiv fun y ↦ by
    change p y = b.symm x ↔ b (p (a.symm (a y))) = x
    rw [a.symm_apply_apply]; exact b.eq_symm_apply

/-- **Both projections of the common graph have two sheets at every point.**

For the theta graph with a pendant interval at the midpoint of one arc, and the dumbbell with
a pendant interval at the midpoint of its bridge, use the common square cover with two
opposite sides doubled and a pendant interval on each other side. Every fibre of either
projection contains exactly two points, including fibres at attachment vertices, pendant
endpoints, and edge interiors.

Source: The construction and the obstruction to a common base are posed as an exercise in A.
Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s
online edition, §1.3, Exercise 11, printed p. 80. The explicit whiskered graphs are derived
here. -/
theorem sheets (d : Bool) (x : Drawing (baseGraph d)) :
    Nat.card ((projection d) ⁻¹' {x}) = 2 := by
  cases d
  · exact
      (Nat.card_congr
            (transferFiber nativeUp.toEquiv (native false).toEquiv toTheta x).symm).trans
        (sheets_theta _)
  · exact
      (Nat.card_congr
            (transferFiber nativeUp.toEquiv (native true).toEquiv toDumbbell x).symm).trans
        (sheets_dumbbell _)

/-- **Every surjective covering out of either whiskered graph is a homeomorphism.**

Let $X$ be a theta graph with one pendant interval attached inside an arc, or a dumbbell graph
with one pendant interval attached inside its bridge. If $p:X\to Y$ is a surjective
topological covering, then $p$ is a homeomorphism. The target need not be presented as a
graph, and there is no Hausdorff or local path connectedness hypothesis on it.

Source: Derived here for the common-cover problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 11, printed p. 80. -/
theorem rigidity (d : Bool) (p : Drawing (baseGraph d) → Y) (hp : IsCoveringMap p)
    (onto : Surjective p) : IsHomeomorph p := by
  have h :=
    cover_rigid d (p ∘ native d) (hp.comp_homeomorph _) (onto.comp (native d).surjective)
  simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using
    h.comp (native d).symm.isHomeomorph

/-- **The whiskered theta and dumbbell graphs are not homeomorphic as topological spaces.**

Attach a pendant interval inside one of the three arcs of a theta graph, and attach a pendant
interval inside the bridge joining the two circles of a dumbbell graph. The resulting spaces
are not homeomorphic, without any requirement to preserve a vertex set, an edge numbering, or
the cover projections.

Source: Derived here for the common-cover problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 11, printed p. 80. -/
theorem not_homeomorphic_models :
    ¬Nonempty (Drawing (baseGraph false) ≃ₜ Drawing (baseGraph true)) := fun ⟨H⟩ ↦
  not_homeomorphic ⟨((native false).trans H).trans (native true).symm⟩

/-- **Two finite graphs with a common double cover have no common covered space.**

Attach a pendant interval at the midpoint of one arc of a theta graph and at the bridge
midpoint of a dumbbell graph, respectively. Although both resulting spaces are doubly covered
by the same connected finite graph, there is no topological space that is the image of a
surjective covering map from each of them. No cell structure or separation condition is
imposed on a proposed common target.

Source: The construction and the obstruction to a common base are posed as an exercise in A.
Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s
online edition, §1.3, Exercise 11, printed p. 80. The explicit whiskered graphs are derived
here. -/
theorem no_common_base (p : Drawing (baseGraph false) → Y)
    (q : Drawing (baseGraph true) → Y) (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (sp : Surjective p) (sq : Surjective q) : False :=
  not_homeomorphic_models ⟨(rigidity false p hp sp).homeomorph.trans
    (rigidity true q hq sq).homeomorph.symm⟩

instance connectedShared : PathConnectedSpace (Drawing sharedGraph) := by
  let _ := conn_up
  exact nativeUp.pathConnectedSpace

instance connectedBase (d : Bool) : PathConnectedSpace (Drawing (baseGraph d)) := by
  let _ := conn_base d; exact (native d).pathConnectedSpace

def baseVertex (d : Bool) (i : Fin 8) : Drawing (baseGraph d) :=
  native d (vert d i)

def sharedVertex (z : U) : Drawing sharedGraph :=
  nativeUp (pt z ((by decide : ∀ i, above i i) z))

def vertexMap (d : Bool) (z : U) : Fin 8 :=
  if d then fold z else forget z

lemma vertex_map_table (z : U) :
    vertexMap false z = z.1 ∧
      vertexMap true z =
        (if z.2 then ![1, 1, 2, 3, 6, 7, 7, 6] else ![0, 0, 2, 3, 4, 5, 5, 4]) z.1 :=
  ⟨rfl, rfl⟩

lemma on_vertex (d : Bool) (z : U) :
    projection d (sharedVertex z) = baseVertex d (vertexMap d z) := by
  cases d <;> apply Subtype.ext
  · change ambient forget (basis z) = basis (forget z)
    rw [← seg_zero z z, ambient_seg, seg_zero]
  · change ambient fold (basis z) = basis (fold z)
    rw [← seg_zero z z, ambient_seg, seg_zero]

private lemma forward {i j : U} (h : sharedGraph.Adj i j) : above i j :=
  h.2.elim id (fun e ↦ above_symm e)

def sharedEdge {i j : U} (h : sharedGraph.Adj i j) (t : I) : Drawing sharedGraph :=
  nativeUp (atEdge (forward h) t)

/-- **The two graph coverings preserve the affine parameter of each lifted edge.**

In the common square cover of the whiskered theta and dumbbell graphs, subdivide the edges so
that the vertex maps take adjacent vertices to adjacent vertices. On either projection, the
point at parameter $t$ of the oriented edge from $i$ to $j$ maps to the point with barycentric
coordinates $(1-t)e_{p(i)}+t e_{p(j)}$, where $e_v$ is the unit coordinate vector at the
vertex $v$ of the chosen target and $0\leq t\leq1$.

Source: Derived here for the common-cover problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 11, printed p. 80. -/
lemma on_edge (d : Bool) {i j : U} (h : sharedGraph.Adj i j) (t : I) :
    (projection d (sharedEdge h t)).val =
      (1 - t.val) • Pi.single (vertexMap d i) (1 : ℝ) +
        t.val • Pi.single (vertexMap d j) (1 : ℝ) := by
  cases d
  · exact (ambient_seg forget i j _).trans (AffineMap.lineMap_apply_module ..)
  · exact (ambient_seg fold i j _).trans (AffineMap.lineMap_apply_module ..)

/-- **Only the pendant endpoint fails to lie inside a two-sided arc in each target graph.**

Take either three arcs joining two vertices, with a pendant interval at the midpoint of one
arc, or two circles joined by a bridge, with a pendant interval at the midpoint of the bridge.
A point admits a continuous injective parametrization through it from a neighbourhood of zero
in the real line, taking zero to the point, if and only if it is not the free endpoint of the
pendant interval.

Source: Derived here for the common-cover problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 11, printed p. 80. -/
lemma through_except_tip (d : Bool) (x : Drawing (baseGraph d)) :
    ¬Through x ↔ x = baseVertex d 3 := by
  rw [← (native d).apply_symm_apply x, through_iff (native d).isLocalHomeomorph,
    tip_exclusive]
  exact (native d).injective.eq_iff.symm

private lemma puncture_iff {x : X} :
    Cut3 x ↔ ∃ f : C(Set.Elem ({x}ᶜ : Set X), Fin 3), Surjective f := by
  classical
  constructor
  · rintro ⟨f, c, onto⟩; refine ⟨⟨_, c.domRestrict⟩, ?_⟩; intro k
    obtain ⟨y, hy, e⟩ := onto k; exact ⟨⟨y, hy⟩, e⟩
  · rintro ⟨f, h⟩; let F (y : X) := if hy : y ≠ x then f ⟨y, hy⟩ else 0
    refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr ?_), ?_⟩
    · intro y; change f y = F y.val; dsimp only [F]
      rw [dite_eq_left (show y.val ≠ x from y.property)]
    · intro k; obtain ⟨y, rfl⟩ := h k; exact ⟨y.val, y.property, dite_eq_left y.property⟩

/-- **Deleting the pendant attachment in the dumbbell admits a discrete three-colouring.**

Join two circles by a bridge, attach a pendant interval at the bridge midpoint, and remove
that midpoint from the resulting space. There is a continuous surjection from the punctured
space onto a discrete three-point set, taking different values on the two circle sides and the
pendant side.

Source: Derived here for the common-cover problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 11, printed p. 80. -/
theorem punctured_dumbbell :
    ∃ f : C(Set.Elem ({baseVertex true 2}ᶜ : Set (Drawing (baseGraph true))), Fin 3),
      Surjective f :=
  puncture_iff.mp (cut_image (native true) _ cut_bridge)

/-- **No puncture of the whiskered theta graph admits a surjective discrete three-colouring.**

Let $X$ consist of three arcs joining two vertices, together with one pendant interval
attached at the midpoint of one arc. For every point $x\in X$, no continuous map from
$X\setminus\{x\}$ onto a discrete three-point set exists. This includes punctures at the three
branch vertices, at interior points of every edge, and at the free endpoint of the pendant
interval.

Source: Derived here for the common-cover problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online
edition, §1.3, Exercise 11, printed p. 80. -/
theorem punctured_theta (x : Drawing (baseGraph false)) :
    ¬∃ f : C(Set.Elem ({x}ᶜ : Set (Drawing (baseGraph false))), Fin 3), Surjective f :=
  fun h ↦ theta_no_cut _ (cut_image (native false).symm x (puncture_iff.mpr h))

lemma neighbor_unique (d : Bool) (z : U) (w : Fin 8)
    (h : (baseGraph d).Adj (vertexMap d z) w) :
    ∃! v, sharedGraph.Adj z v ∧ vertexMap d v = w := by
  have hh :
    ∀ (d : Bool) (z : U) (w : Fin 8),
      (vertexMap d z ≠ w ∧ link d (vertexMap d z) w) →
        ∃! v, (z ≠ v ∧ above z v) ∧ vertexMap d v = w :=
    by unfold ExistsUnique; decide
  obtain ⟨v, ⟨⟨ne, r⟩, e⟩, un⟩ := hh d z w ⟨h.1, h.2.elim id (fun k ↦ link_symm d k)⟩
  exact ⟨v, ⟨⟨ne, Or.inl r⟩, e⟩, fun u hu ↦ un u ⟨⟨hu.1.1, forward hu.1⟩, hu.2⟩⟩

lemma baseVertex_injective (d : Bool) : Injective (baseVertex d) := fun _ _ h ↦
  basis_inj (congrArg Subtype.val h)

lemma sharedVertex_injective : Injective sharedVertex := fun _ _ h ↦
  basis_inj (congrArg Subtype.val h)

lemma sharedEdge_continuous {i j : U} (h : sharedGraph.Adj i j) :
    Continuous (sharedEdge h) :=
  nativeUp.continuous.comp (edge_cont (forward h))

lemma base_adj (d : Bool) (i j : Fin 8) :
    (baseGraph d).Adj i j ↔ (i, j) ∈ branches d ∨ (j, i) ∈ branches d :=
  (by decide :
      ∀ d (i j : Fin 8),
        (i ≠ j ∧ (link d i j ∨ link d j i)) ↔ (i, j) ∈ branches d ∨ (j, i) ∈ branches d)
    d i j

lemma shared_adj (i j : U) :
    sharedGraph.Adj i j ↔
      (baseGraph false).Adj i.1 j.1 ∧
        (if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then i.2 ≠ j.2 else i.2 = j.2) := by
  change
    (i ≠ j ∧ (above i j ∨ above j i)) ↔
      (i.1 ≠ j.1 ∧ (link false i.1 j.1 ∨ link false j.1 i.1)) ∧ _
  exact
    (by decide :
        ∀ i j : U,
          (i ≠ j ∧ (above i j ∨ above j i)) ↔
            (i.1 ≠ j.1 ∧ (link false i.1 j.1 ∨ link false j.1 i.1)) ∧
              (if (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) then i.2 ≠ j.2 else i.2 = j.2))
      i j

private instance decBase (d : Bool) : DecidableRel (baseGraph d).Adj := by
  unfold baseGraph
  infer_instance

private instance decShared : DecidableRel sharedGraph.Adj := by
  unfold sharedGraph
  infer_instance

lemma graph_sizes (d : Bool) :
    Nat.card (baseGraph d).edgeSet = 9 ∧ Nat.card sharedGraph.edgeSet = 18 := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact
    (by decide :
        ∀ d, Fintype.card (baseGraph d).edgeSet = 9 ∧ Fintype.card sharedGraph.edgeSet = 18)
      d

theorem connected_base_obstruction [PreconnectedSpace Y] (p : Drawing (baseGraph false) → Y)
    (q : Drawing (baseGraph true) → Y) : ¬(IsCoveringMap p ∧ IsCoveringMap q) :=
  fun ⟨hp, hq⟩ ↦ no_common_base p q hp hq hp.surjective hq.surjective

end ForkCover
