/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.Projection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Silhouette edges

For a full-dimensional convex polytope in three-space, projection along a unit direction parallel
to no facet plane gives a bijection from edges incident to facets of opposite visibility to sides
of the projected polygon.

## References

* [M. Hasan and A. Lubiw, *Equiprojective Polyhedra*
  (CCCG 2003, opening of §3)][hasan2003equiprojective].
* [M. Hasan and A. Lubiw, *Equiprojective polyhedra*
  (2008, pp. 148–155)][hasan2008equiprojective] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Geometry.SilhouetteEdgesWanted

open MathlibExt.Geometry.PlatonicClassificationWanted.Geometry.PlatonicClassification
open MathlibExt.Geometry.EquiprojectivePolyhedraWanted
open MathlibExt.Geometry.CompensatingEdgeFacePairsWanted (IsPolyEdge IsOutwardNormal)
open scoped InnerProductSpace

def HasOppositeIncidentFacets (P : ConvexPolytope 3) (u : E 3) (e : Set (E 3)) : Prop :=
  ∃ f g : Set (E 3), ∃ n m : E 3,
    IsFacet P f ∧ IsFacet P g ∧ f ≠ g ∧ e ⊆ f ∧ e ⊆ g ∧
      IsOutwardNormal P f n ∧ IsOutwardNormal P g m ∧
        ⟪u, n⟫_ℝ * ⟪u, m⟫_ℝ < 0

open ConvexPolytope (faceDim)

private abbrev Dual := StrongDual ℝ (E 3)

private lemma span_le_ker_of_constant {s : Set (E 3)} {a : E 3} (ha : a ∈ s) (l : Dual)
    (h : ∀ y ∈ s, l y = l a) : vectorSpan ℝ s ≤ l.toLinearMap.ker := by
  rw [vectorSpan_eq_span_vsub_set_right_ne ℝ ha, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  change l (y - a) = 0
  rw [map_sub, h y hy.1, sub_self]

private lemma span_max_le_ker (l : Dual) {s : Set (E 3)} {a : E 3}
    (ha : a ∈ l.toExposed s) : vectorSpan ℝ (l.toExposed s) ≤ l.toLinearMap.ker :=
  span_le_ker_of_constant ha l fun y hy => (ha.2 y hy.1).antisymm (hy.2 a ha.1)

private lemma eq_of_faceDim_ge {A f g : Set (E 3)} (hf : IsExposed ℝ A f)
    (hne : f.Nonempty) (hfg : f ⊆ g) (hg : g ⊆ A) (hd : faceDim g ≤ faceDim f) : f = g := by
  obtain ⟨l, rfl⟩ := hf hne
  obtain ⟨a, ha⟩ := hne
  change a ∈ l.toExposed A at ha
  have heq := Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hfg) hd
  refine Set.Subset.antisymm hfg fun y hy => ⟨hg hy, fun z hz => ?_⟩
  have hm := vsub_mem_vectorSpan ℝ hy (hfg ha)
  rw [← heq] at hm
  have hz' : l (y - a) = 0 := span_max_le_ker l ha hm
  rw [map_sub, sub_eq_zero] at hz'
  exact hz' ▸ ha.2 z hz

private lemma dim_lt_of_ne {A f g : Set (E 3)} (hf : IsExposed ℝ A f)
    (hne : f.Nonempty) (hfg : f ⊆ g) (hg : g ⊆ A) (h : f ≠ g) : faceDim f < faceDim g :=
  lt_of_not_ge fun hd => h (eq_of_faceDim_ge hf hne hfg hg hd)

private lemma rank_ker {l : Dual} (hl : l ≠ 0) : Module.finrank ℝ l.toLinearMap.ker = 2 := by
  have hne : l.toLinearMap ≠ 0 := fun h =>
    hl (ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [finrank_euclideanSpace_fin] at h
  omega

private lemma dim_max_le_two {l : Dual} (hl : l ≠ 0) {A : Set (E 3)}
    {a : E 3} (ha : a ∈ l.toExposed A) : faceDim (l.toExposed A) ≤ 2 :=
  (Submodule.finrank_mono (span_max_le_ker l ha)).trans_eq (rank_ker hl)

private noncomputable def view (u : E 3) : E 3 →L[ℝ] E 3 :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ u).smulRight u

private lemma view_apply (u x : E 3) : view u x = x - ⟪u, x⟫_ℝ • u := rfl

private lemma proj_eq_view {u : E 3} (hu : ‖u‖ = 1) : proj u = view u := by
  funext x
  simp [proj, view_apply, hu, real_inner_comm x u]

private lemma view_self {u : E 3} (hu : ‖u‖ = 1) : view u u = 0 := by
  simp [view_apply, hu]

private lemma ker_view {u : E 3} (hu : ‖u‖ = 1) : (view u).toLinearMap.ker = ℝ ∙ u := by
  apply le_antisymm
  · intro x hx
    have he : x = ⟪u, x⟫_ℝ • u := sub_eq_zero.mp (show view u x = 0 from hx)
    exact Submodule.mem_span_singleton.mpr ⟨_, he.symm⟩
  · exact (Submodule.span_singleton_le_iff_mem u _).mpr (view_self hu)

private lemma view_rank {u : E 3} (hu : ‖u‖ = 1) (s : Set (E 3)) :
    faceDim (view u '' s) + Module.finrank ℝ ↥(vectorSpan ℝ s ⊓ ℝ ∙ u) = faceDim s := by
  let q := (view u).toLinearMap
  let V := vectorSpan ℝ s
  have him : V.map q = vectorSpan ℝ (view u '' s) := q.toAffineMap.map_vectorSpan
  have h := (q.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, him, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  rw [← ker_view hu]
  exact h

private lemma view_dim_of_notMem {u : E 3} (hu : ‖u‖ = 1) {s : Set (E 3)}
    (hs : u ∉ vectorSpan ℝ s) : faceDim (view u '' s) = faceDim s := by
  have h := view_rank hu s
  rw [(Submodule.disjoint_span_singleton_of_notMem hs).eq_bot, finrank_bot, add_zero] at h
  exact h

private lemma view_dim_of_mem {u : E 3} (hu : ‖u‖ = 1) {s : Set (E 3)}
    (hs : u ∈ vectorSpan ℝ s) : faceDim (view u '' s) + 1 = faceDim s := by
  have hne : u ≠ 0 := fun h => by simp [h] at hu
  have h := view_rank hu s
  rw [inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem u _).mpr hs),
    finrank_span_singleton hne] at h
  exact h

private lemma image_max (q : E 3 →L[ℝ] E 3) (l : Dual) (A : Set (E 3)) :
    q '' (l.comp q).toExposed A = l.toExposed (q '' A) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hx.2 z hz
  · rintro ⟨⟨x, hx, rfl⟩, hm⟩
    exact ⟨x, ⟨hx, fun z hz => hm _ ⟨z, hz, rfl⟩⟩, rfl⟩

/-- Pull back a side's exposing functional. Admissibility prevents its face gaining a dimension. -/
private lemma lift_side {P : ConvexPolytope 3} {u : E 3} (hP : P.IsFullDim)
    (hu : IsAdmissible P u) {s : Set (E 3)} (hs : s ∈ sides P u) :
    ∃ l : Dual, l u = 0 ∧ IsPolyEdge P (l.toExposed P.toSet) ∧
      u ∉ vectorSpan ℝ (l.toExposed P.toSet) ∧ proj u '' l.toExposed P.toSet = s ∧
      ∀ e, IsPolyEdge P e → proj u '' e = s → e = l.toExposed P.toSet := by
  obtain ⟨hex, hne, hd⟩ := hs
  obtain ⟨b, hb⟩ := hex hne
  rw [proj_eq_view hu.1] at hb ⊢
  change s = b.toExposed (view u '' P.toSet) at hb
  let l := b.comp (view u)
  let F := l.toExposed P.toSet
  have him : view u '' F = s := (image_max _ _ _).trans hb.symm
  have hF : P.IsFace F := ⟨ContinuousLinearMap.toExposed.isExposed,
    Set.image_nonempty.mp (him.symm ▸ hne)⟩
  have hi : faceDim (view u '' F) = 1 := him.symm ▸ hd
  have hut : u ∉ vectorSpan ℝ F := by
    intro hm
    have hr := view_dim_of_mem hu.1 hm
    have hfacet : IsFacet P F := ⟨hF, by rw [← hr, hi, show P.dim = 3 from hP]⟩
    exact hu.2 F hfacet hm
  have hdim : faceDim F = 1 := (view_dim_of_notMem hu.1 hut).symm.trans hi
  refine ⟨l, by simp [l, view_self hu.1], ⟨hF, hdim⟩, hut, him, ?_⟩
  intro e he heq
  have hsub : e ⊆ F := by
    intro x hx
    have hy : view u x ∈ s := heq ▸ Set.mem_image_of_mem _ hx
    rw [hb] at hy
    exact ⟨he.1.1.subset hx, fun z hz => hy.2 _ ⟨z, hz, rfl⟩⟩
  exact eq_of_faceDim_ge he.1.1 he.1.2 hsub hF.1.subset (hdim.trans he.2.symm).le

private lemma max_value {l : Dual} {A : Set (E 3)} {a x : E 3}
    (ha : a ∈ l.toExposed A) (hx : x ∈ A) : x ∈ l.toExposed A ↔ l x = l a :=
  ⟨fun h => (ha.2 x hx).antisymm (h.2 a ha.1), fun h => ⟨hx, h.symm ▸ ha.2⟩⟩

private lemma vertex_mem (P : ConvexPolytope 3) {x : E 3} (hx : x ∈ P.vertices) : x ∈ P.toSet :=
  subset_convexHull ℝ _ hx

private lemma exists_vertex_outside {P : ConvexPolytope 3} (hP : P.IsFullDim)
    {e : Set (E 3)} (he : IsPolyEdge P e) : ∃ z ∈ P.vertices, z ∉ e := by
  by_contra! h
  have hsub : P.toSet ⊆ e := convexHull_min h (he.1.1.convex (convex_convexHull ℝ _))
  have hd : faceDim P.toSet = 1 := (hsub.antisymm he.1.1.subset) ▸ he.2
  change faceDim P.toSet = 3 at hP
  omega

/-- Tilt an edge support until the first new vertex ties. Its maximizers then span a facet. -/
private lemma tilt_to_facet {P : ConvexPolytope 3} (hP : P.IsFullDim) {u : E 3}
    (l b : Dual) (hl : l u = 0) (hb : b u ≠ 0) (he : IsPolyEdge P (l.toExposed P.toSet))
    (hk : vectorSpan ℝ (l.toExposed P.toSet) ≤ b.toLinearMap.ker) :
    ∃ t : ℝ, let g := (b + t • l).toExposed P.toSet
      IsFacet P g ∧ l.toExposed P.toSet ⊆ g := by
  classical
  let e := l.toExposed P.toSet
  obtain ⟨a, ha⟩ := he.1.2
  let outside := P.vertices.filter (· ∉ e)
  obtain ⟨z, hz, hz'⟩ := exists_vertex_outside hP he
  have hne : outside.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hz'⟩⟩
  have gap (x) (hx : x ∈ outside) : 0 < l a - l x := by
    obtain ⟨hV, hnot⟩ := Finset.mem_filter.mp hx
    have hxP := vertex_mem P hV
    exact sub_pos.mpr ((ha.2 x hxP).lt_of_ne fun h => hnot ((max_value ha hxP).mpr h))
  -- This ratio is the least `t` for which `b + t • l` ranks `a` at least as high as `x`.
  let ratio (x : E 3) := (b x - b a) / (l a - l x)
  obtain ⟨y, hy, hmax⟩ := outside.exists_max_image ratio hne
  let t := ratio y
  let k := b + t • l
  have apply_k (x : E 3) : k x = b x + t * l x := rfl
  have flat (x) (hx : x ∈ e) : k x = k a := by
    have hbx : b (x - a) = 0 := hk (vsub_mem_vectorSpan ℝ hx ha)
    rw [map_sub, sub_eq_zero] at hbx
    rw [apply_k, apply_k, hbx, (max_value ha hx.1).mp hx]
  have bound : ∀ x ∈ P.toSet, k x ≤ k a := by
    apply convexHull_min (t := {x | k x ≤ k a}) _ (convex_halfSpace_le k.toLinearMap.isLinear _)
    intro x hx
    by_cases hxe : x ∈ e
    · exact (flat x hxe).le
    · have hxo : x ∈ outside := Finset.mem_filter.mpr ⟨hx, hxe⟩
      have hle : b x - b a ≤ t * (l a - l x) := (div_le_iff₀ (gap x hxo)).mp (hmax x hxo)
      change k x ≤ k a
      rw [apply_k, apply_k]
      linarith
  have ha' : a ∈ k.toExposed P.toSet := ⟨ha.1, bound⟩
  have hsub : e ⊆ k.toExposed P.toSet := fun x hx => (max_value ha' hx.1).mpr (flat x hx)
  have hy' : y ∈ k.toExposed P.toSet := by
    apply (max_value ha' (vertex_mem P (Finset.mem_filter.mp hy).1)).mpr
    have heq : t * (l a - l y) = b y - b a := (div_mul_cancel₀ _ (gap y hy).ne')
    rw [apply_k, apply_k]
    linarith
  have hgt := dim_lt_of_ne he.1.1 he.1.2 hsub (fun _ h => h.1)
    (fun h => (Finset.mem_filter.mp hy).2 (h ▸ hy' : y ∈ l.toExposed P.toSet))
  have hk0 : k ≠ 0 := fun h => hb (by simpa [apply_k, hl] using DFunLike.congr_fun h u)
  have hle := dim_max_le_two hk0 ha'
  refine ⟨t, ⟨⟨ContinuousLinearMap.toExposed.isExposed, ⟨a, ha'⟩⟩, ?_⟩, hsub⟩
  change faceDim (k.toExposed P.toSet) + 1 = P.dim
  rw [show P.dim = 3 from hP]
  rw [he.2] at hgt
  omega

private lemma add_supports {A : Set (E 3)} {a : E 3} {l b : Dual}
    (hl : a ∈ l.toExposed A) (hb : a ∈ b.toExposed A) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (r • l + t • b).toExposed A = l.toExposed A ∩ b.toExposed A := by
  let k := r • l + t • b
  have happ (x) : k x = r * l x + t * b x := rfl
  have ha : a ∈ k.toExposed A := ⟨hl.1, fun y hy =>
    add_le_add (mul_le_mul_of_nonneg_left (hl.2 y hy) hr.le)
      (mul_le_mul_of_nonneg_left (hb.2 y hy) ht.le)⟩
  ext x
  constructor
  · intro hx
    have hxA := hx.1
    have heq := (max_value ha hxA).mp hx
    rw [happ, happ] at heq
    have h₁ := hl.2 x hxA
    have h₂ := hb.2 x hxA
    refine ⟨(max_value hl hxA).mpr ?_, (max_value hb hxA).mpr ?_⟩
    · apply h₁.antisymm
      by_contra! h
      linarith [mul_lt_mul_of_pos_left h hr, mul_le_mul_of_nonneg_left h₂ ht.le]
    · apply h₂.antisymm
      by_contra! h
      linarith [mul_lt_mul_of_pos_left h ht, mul_le_mul_of_nonneg_left h₁ hr.le]
  · rintro ⟨hx, hy⟩
    apply (max_value ha hx.1).mpr
    rw [happ, happ, (max_value hl hx.1).mp hx, (max_value hb hy.1).mp hy]

private lemma support_not_facet {P : ConvexPolytope 3} {u : E 3} (hP : P.IsFullDim)
    (hu : IsAdmissible P u) {k : Dual} (hk : k u = 0) : ¬ IsFacet P (k.toExposed P.toSet) := by
  intro hf
  obtain ⟨a, ha⟩ := hf.1.2
  have hd := hf.2
  rw [show P.dim = 3 from hP] at hd
  have hne : k ≠ 0 := by
    rintro rfl
    have heq : (0 : Dual).toExposed P.toSet = P.toSet := by
      ext
      simp [ContinuousLinearMap.toExposed]
    rw [heq, show faceDim P.toSet = 3 from hP] at hd
    contradiction
  have hdim := rank_ker hne
  have heq := Submodule.eq_of_le_of_finrank_le (span_max_le_ker k ha)
    (show Module.finrank ℝ k.toLinearMap.ker ≤ faceDim _ by omega)
  exact hu.2 _ hf (heq.symm ▸ (show u ∈ k.toLinearMap.ker from hk))

private lemma normal_of_support {P : ConvexPolytope 3} {u : E 3} {k : Dual}
    (hk : k u ≠ 0) {a : E 3} (ha : a ∈ k.toExposed P.toSet) :
    ∃ n : E 3, IsOutwardNormal P (k.toExposed P.toSet) n ∧
      ∃ r > 0, ⟪u, n⟫_ℝ = r * k u := by
  let v := (InnerProductSpace.toDual ℝ (E 3)).symm k
  have hv (x) : ⟪v, x⟫_ℝ = k x := InnerProductSpace.toDual_symm_apply
  have hv0 : v ≠ 0 := fun h => hk (by simpa [h] using (hv u).symm)
  have hr := inv_pos.mpr (norm_pos_iff.mpr hv0)
  refine ⟨‖v‖⁻¹ • v, ⟨?_, ?_, ?_⟩, ‖v‖⁻¹, hr, ?_⟩
  · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · intro w hw
    rw [real_inner_smul_left, hv, show k w = 0 from span_max_le_ker k ha hw, mul_zero]
  · intro x hx y hy
    rw [real_inner_smul_left, hv, map_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (hy.2 x hx))
  · rw [real_inner_comm, real_inner_smul_left, hv]

private lemma opposite_of_support {P : ConvexPolytope 3} {u : E 3} (hP : P.IsFullDim)
    (hu : IsAdmissible P u) {l : Dual} (hl : l u = 0) (he : IsPolyEdge P (l.toExposed P.toSet))
    (hut : u ∉ vectorSpan ℝ (l.toExposed P.toSet)) :
    HasOppositeIncidentFacets P u (l.toExposed P.toSet) := by
  let V := vectorSpan ℝ (l.toExposed P.toSet)
  obtain ⟨d, hd, hdu⟩ : ∃ d ∈ V.dualAnnihilator, d u ≠ 0 := by
    by_contra! h
    exact hut ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V u).mp h)
  let b : Dual := LinearMap.toContinuousLinearMap d
  have hb : b u ≠ 0 := hdu
  have hk : V ≤ b.toLinearMap.ker := fun x hx => (Submodule.mem_dualAnnihilator d).mp hd x hx
  have hneg : (-b) u ≠ 0 := by simpa using hb
  have hnk : V ≤ (-b).toLinearMap.ker := by
    intro x hx
    change -(b x) = 0
    rw [show b x = 0 from hk hx, neg_zero]
  obtain ⟨t, hf, hef⟩ := tilt_to_facet hP l b hl hb he hk
  obtain ⟨s, hg, heg⟩ := tilt_to_facet hP l (-b) hl hneg he hnk
  let k := b + t • l
  let j := -b + s • l
  have hku : k u = b u := by simp [k, hl]
  have hju : j u = -b u := by simp [j, hl]
  obtain ⟨a, ha⟩ := he.1.2
  have haf : a ∈ k.toExposed P.toSet := hef ha
  have hag : a ∈ j.toExposed P.toSet := heg ha
  have hdiff : k.toExposed P.toSet ≠ j.toExposed P.toSet := by
    intro heq
    have hc := add_supports haf hag one_pos one_pos
    rw [one_smul, one_smul, ← heq, Set.inter_self] at hc
    exact support_not_facet hP hu (k := k + j) (by simp [hku, hju]) (hc.symm ▸ hf)
  obtain ⟨n, hn, r, hr, hen⟩ := normal_of_support (hku ▸ hb) haf
  obtain ⟨m, hm, v, hv, hem⟩ := normal_of_support (u := u) (k := j) (by rwa [hju, neg_ne_zero]) hag
  refine ⟨_, _, n, m, hf, hg, hdiff, hef, heg, hn, hm, ?_⟩
  rw [hen, hem, hku, hju]
  have hpos := mul_pos (mul_pos hr hv) (sq_pos_of_ne_zero hb)
  linarith only [hpos]

private lemma facet_eq_support {P : ConvexPolytope 3} (hP : P.IsFullDim) {f : Set (E 3)}
    (hf : IsFacet P f) {n : E 3} (hn : IsOutwardNormal P f n) :
    f = (innerSL ℝ n).toExposed P.toSet := by
  let l := innerSL ℝ n
  have hsub : f ⊆ l.toExposed P.toSet := by
    refine fun y hy => ⟨hf.1.1.subset hy, fun x hx => ?_⟩
    change ⟪n, x⟫_ℝ ≤ ⟪n, y⟫_ℝ
    simpa only [inner_sub_right, sub_nonpos] using hn.2.2 x hx y hy
  have hne : l ≠ 0 := by
    intro h
    have hz : ⟪n, n⟫_ℝ = 0 := DFunLike.congr_fun h n
    rw [real_inner_self_eq_norm_sq, hn.1] at hz
    norm_num at hz
  obtain ⟨a, ha⟩ := hf.1.2
  have hd := hf.2
  rw [show P.dim = 3 from hP] at hd
  have hle := dim_max_le_two hne (hsub ha)
  change f = l.toExposed P.toSet
  exact eq_of_faceDim_ge hf.1.1 ⟨a, ha⟩ hsub (fun _ hx => hx.1) (by omega)

private lemma incident_inter {P : ConvexPolytope 3} {e f g : Set (E 3)}
    (hP : P.IsFullDim) (he : IsPolyEdge P e) (hf : IsFacet P f) (hg : IsFacet P g)
    (hne : f ≠ g) (hef : e ⊆ f) (heg : e ⊆ g) : e = f ∩ g := by
  have hd := hf.2
  have hd' := hg.2
  rw [show P.dim = 3 from hP] at hd hd'
  have hfg : ¬ f ⊆ g := fun h => hne (eq_of_faceDim_ge hf.1.1 hf.1.2 h hg.1.1.subset (by omega))
  have hsub := Set.subset_inter hef heg
  have hlt := dim_lt_of_ne (hf.1.1.inter hg.1.1) (he.1.2.mono hsub) Set.inter_subset_left
    hf.1.1.subset (fun h => hfg (h ▸ Set.inter_subset_right (s := f) (t := g)))
  exact eq_of_faceDim_ge he.1.1 he.1.2 hsub (Set.inter_subset_left.trans hf.1.1.subset)
    (by rw [he.2]; omega)

private lemma cancelling_weights {a b : ℝ} (h : a * b < 0) :
    ∃ r > 0, ∃ t > 0, r * a + t * b = 0 := by
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨-b, neg_pos.mpr hb, a, ha, by ring⟩
  · exact ⟨b, hb, -a, neg_pos.mpr ha, by ring⟩

private lemma side_of_opposite {P : ConvexPolytope 3} {u : E 3} (hP : P.IsFullDim)
    (hu : IsAdmissible P u) {e : Set (E 3)} (he : IsPolyEdge P e)
    (hop : HasOppositeIncidentFacets P u e) : proj u '' e ∈ sides P u := by
  obtain ⟨f, g, n, m, hf, hg, hfg, hef, heg, hn, hm, hnm⟩ := hop
  obtain ⟨r, hr, t, ht, hzero⟩ := cancelling_weights hnm
  let k := r • innerSL ℝ n + t • innerSL ℝ m
  have hku : k u = 0 := by
    change r * ⟪n, u⟫_ℝ + t * ⟪m, u⟫_ℝ = 0
    rwa [real_inner_comm u n, real_inner_comm u m]
  have hcomp : k.comp (view u) = k := ContinuousLinearMap.ext fun x => by
    simp [view_apply, hku]
  obtain ⟨a, ha⟩ := he.1.2
  have hnf := facet_eq_support hP hf hn
  have hmg := facet_eq_support hP hg hm
  have hmax : k.toExposed P.toSet = e := by
    rw [incident_inter hP he hf hg hfg hef heg, hnf, hmg]
    exact add_supports (hnf ▸ hef ha) (hmg ▸ heg ha) hr ht
  have him := image_max (view u) k P.toSet
  rw [hcomp, hmax] at him
  change IsExposed ℝ (proj u '' P.toSet) (proj u '' e) ∧ (proj u '' e).Nonempty ∧ _
  rw [proj_eq_view hu.1]
  refine ⟨him.symm ▸ ContinuousLinearMap.toExposed.isExposed, he.1.2.image _, ?_⟩
  exact (view_dim_of_notMem hu.1 (fun h => hu.2 f hf (vectorSpan_mono ℝ hef h))).trans he.2

/-- **Silhouette edges in an admissible view of a convex polyhedron.** Let $P$ be a
full-dimensional convex polytope in $\mathbb{R}^3$ and let $u$ be a unit direction not parallel
to any facet plane. Classify each facet $f$ by the sign of $u \cdot n_f$, using an outward
unit normal $n_f$: it is perpendicular to the direction space of $f$ and satisfies
$n_f \cdot (x-y) \le 0$ for every $x \in P$ and $y \in f$.

An edge is a nonempty exposed face of affine dimension one. Its entire orthogonal projection
is a side of the projected polygon if and only if its two distinct incident facets have
outward normals with inner products against $u$ of strictly opposite signs. Incidence means
that the edge is contained in the facet. Sides are the nonempty one-dimensional exposed
faces of the projected polytope. The map $e \mapsto \pi_u(e)$ gives a bijection between these
edges with opposite incident facets and the sides of the projected polygon.

Source: M. Hasan and A. Lubiw, *Equiprojective polyhedra*, Computational Geometry 40 (2008),
148–155 (https://doi.org/10.1016/j.comgeo.2007.05.002); also the authors' CCCG 2003 version,
pp. 47–50, opening of §3, the correspondence between shadow sides and edges incident to
one visible and one invisible facet. -/
public theorem silhouette_edges (P : ConvexPolytope 3) (u : E 3)
    (hP : P.IsFullDim) (hu : IsAdmissible P u) :
    (∀ e : Set (E 3), IsPolyEdge P e →
      ((proj u) '' e ∈ sides P u ↔ HasOppositeIncidentFacets P u e)) ∧
      Set.BijOn (fun e : Set (E 3) => (proj u) '' e)
        {e | IsPolyEdge P e ∧ HasOppositeIncidentFacets P u e} (sides P u) := by
  have forward (e : Set (E 3)) (he : IsPolyEdge P e) (hs : proj u '' e ∈ sides P u) :
      HasOppositeIncidentFacets P u e := by
    obtain ⟨l, hl, hE, hut, -, huniq⟩ := lift_side hP hu hs
    rw [huniq e he rfl]
    exact opposite_of_support hP hu hl hE hut
  refine ⟨fun e he => ⟨forward e he, side_of_opposite hP hu he⟩,
    fun e he => side_of_opposite hP hu he.1 he.2, ?_, ?_⟩
  · intro e he f hf heq
    obtain ⟨_, _, _, _, _, huniq⟩ := lift_side hP hu (side_of_opposite hP hu hf.1 hf.2)
    exact (huniq e he.1 heq).trans (huniq f hf.1 rfl).symm
  · intro s hs
    obtain ⟨l, hl, he, hut, him, -⟩ := lift_side hP hu hs
    exact ⟨l.toExposed P.toSet, ⟨he, opposite_of_support hP hu hl he hut⟩, him⟩

end MathlibExt.Geometry.SilhouetteEdgesWanted
