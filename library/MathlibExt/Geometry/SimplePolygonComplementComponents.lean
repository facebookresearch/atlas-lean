/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Geometry.PolygonComplementComponents
public import MathlibExt.Geometry.SegmentVisibilitySharedDefs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import MathlibExt.Topology.Geometric.JordanCurve

/-!
# The complement of a simple polygon

Linear interpolation over each unit interval parametrizes the edges in cyclic order. On a
half-open period the edge intersection hypotheses give injectivity, so Jordan separation
applies to the resulting map from the circle.

## References

* [J. Erickson, *Simple Polygons* (§1.2, Lemma ≤2, p. 3)][erickson2023simplepolygons]
-/

namespace EuclideanGeometry

open MathlibExt.Geometry.SegmentVisibilityShared
open Set AffineMap
open scoped Fin.NatCast

variable {n : ℕ}

-- At integer times the parametrization is at a vertex; the indices wrap modulo `n`.
private noncomputable def polygonParam [NeZero n] (v : Fin n → ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let i : Fin n := ⌊x⌋₊
  lineMap (v i) (v (finRotate n i)) (x - ⌊x⌋₊)

private theorem polygonParam_natCast [NeZero n] (v : Fin n → ℝ × ℝ) (k : ℕ) :
    polygonParam v k = v k := by
  simp [polygonParam]

-- Each closed interval agrees with a single affine map, including its right endpoint.
private theorem polygonParam_eq_lineMap [NeZero n] (v : Fin n → ℝ × ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (k : ℝ) (k + 1)) :
    polygonParam v x = lineMap (v k) (v (finRotate n (k : Fin n))) (x - k) := by
  rcases hx.2.lt_or_eq with h | rfl
  · have hk := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hx.1)).2 ⟨hx.1, h⟩
    simp [polygonParam, hk]
  · rw [← Nat.cast_succ, polygonParam_natCast]
    simp [finRotate_apply]

private theorem polygonParam_continuousOn [NeZero n] (v : Fin n → ℝ × ℝ) (k : ℕ) :
    ContinuousOn (polygonParam v) (Icc 0 (k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc (Nat.cast_nonneg k)
      (le_add_of_nonneg_right zero_le_one),
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨ih, ContinuousOn.congr ?_ (fun x hx ↦ polygonParam_eq_lineMap v k hx)⟩
    simp only [lineMap_apply_module']
    fun_prop

-- Omitting the terminal endpoint gives each boundary point a unique oriented edge and time.
private theorem halfOpenEdge_inj {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v)
    {i j : Fin n} {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (h : lineMap (v i) (v (finRotate n i)) s = lineMap (v j) (v (finRotate n j)) t) :
    i = j ∧ s = t := by
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, lineMap_injective ℝ (hsimple.2.1 i) h⟩
  exfalso
  let p := lineMap (v i) (v (finRotate n i)) s
  have hp : p ∈ edge v i ∩ edge v j := by
    refine ⟨lineMap_mem_segment ℝ _ _ (Ico_subset_Icc_self hs), ?_⟩
    rw [show p = _ from h]
    exact lineMap_mem_segment ℝ _ _ (Ico_subset_Icc_self ht)
  obtain ⟨hnext, hprev, hdisj⟩ := hsimple.2.2 i j hij
  by_cases hj : j = finRotate n i
  · rw [hnext hj, mem_singleton_iff, hj] at hp
    exact hs.2.ne (lineMap_injective ℝ (hsimple.2.1 i) (hp.trans (lineMap_apply_one ..).symm))
  by_cases hi : i = finRotate n j
  · rw [hprev hi, mem_singleton_iff, hi] at hp
    exact ht.2.ne (lineMap_injective ℝ (hsimple.2.1 j)
      (h.symm.trans (hp.trans (lineMap_apply_one ..).symm)))
  exact disjoint_left.mp (hdisj hj hi) hp.1 hp.2

private theorem polygonParam_injOn [NeZero n] {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    InjOn (polygonParam v) (Ico 0 (n : ℝ)) := by
  intro x hx y hy h
  have htime (z : ℝ) (hz : 0 ≤ z) : z - ⌊z⌋₊ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hz), Nat.self_sub_floor_lt_one z⟩
  obtain ⟨hi, ht⟩ := halfOpenEdge_inj hsimple (htime x hx.1) (htime y hy.1) h
  have hfloor := congrArg Fin.val hi
  rw [Fin.val_cast_of_lt ((Nat.floor_lt hx.1).2 hx.2),
    Fin.val_cast_of_lt ((Nat.floor_lt hy.1).2 hy.2)] at hfloor
  simpa only [hfloor, sub_left_inj] using ht

private theorem polygonParam_image [NeZero n] (v : Fin n → ℝ × ℝ) :
    polygonParam v '' Ico 0 (n : ℝ) = ⋃ i, edge v i := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨(⌊x⌋₊ : Fin n), lineMap_mem_segment ℝ _ _
      ⟨sub_nonneg.mpr (Nat.floor_le hx.1), (Nat.self_sub_floor_lt_one x).le⟩⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rw [edge, segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    rcases ht.2.lt_or_eq with h | rfl
    · have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      refine ⟨i.val + t, ⟨add_nonneg (Nat.cast_nonneg _) ht.1,
        (add_lt_add_right h _).trans_le hi⟩, ?_⟩
      have hcell : (i.val : ℝ) + t ∈ Icc (i.val : ℝ) (i.val + 1) :=
        ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 _⟩
      simp [polygonParam_eq_lineMap v i.val hcell]
    · let j := finRotate n i
      refine ⟨j.val, ⟨Nat.cast_nonneg _, by exact_mod_cast j.isLt⟩, ?_⟩
      simp [polygonParam_natCast, j]

-- Identify the ends of the parameter interval, then change from the additive to the unit circle.
private theorem exists_polygon_curve {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    ∃ f : Circle → ℝ × ℝ, Continuous f ∧ Function.Injective f ∧ range f = ⋃ i, edge v i := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 3) hsimple.1
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have : Fact (0 < (n : ℝ)) := ⟨hn'⟩
  let e := (AddCircle.homeomorphCircle hn'.ne').symm
  let g := AddCircle.liftIco (n : ℝ) 0 (polygonParam v)
  have hends : polygonParam v 0 = polygonParam v n := by simp [polygonParam]
  have hg : Continuous g := AddCircle.liftIco_zero_continuous hends (polygonParam_continuousOn v n)
  have hinj : InjOn (polygonParam v) (Ico 0 (0 + (n : ℝ))) := by
    simpa only [zero_add] using polygonParam_injOn hsimple
  refine ⟨g ∘ e, hg.comp e.continuous,
    (hinj.injective.comp (AddCircle.equivIco (n : ℝ) 0).injective).comp e.injective, ?_⟩
  rw [e.surjective.range_comp]
  simp only [g, AddCircle.liftIco, EquivLike.range_comp, range_domRestrict, zero_add,
    polygonParam_image]

/-- **The complement of a simple polygon has at most two connected components.** Let
$v_0,\ldots,v_{n-1}$ be vertices in $\mathbb R^2$, indexed modulo $n$, and write
$E_i=[v_i,v_{i+1}]$ for the closed edge to the next vertex. Suppose $n\ge3$ and
$v_i\ne v_{i+1}$ for every $i$. For distinct $i,j$, suppose that $E_i\cap E_j=\{v_j\}$
if $j=i+1$, that $E_i\cap E_j=\{v_i\}$ if $i=j+1$, and that $E_i\cap E_j=\varnothing$
otherwise. Then the subspace $\mathbb R^2\setminus\bigcup_{i=0}^{n-1}E_i$ has at most two
connected components.

Source: J. Erickson, *Simple Polygons* (2023), §1.2, Lemma ≤2, p. 3. -/
public theorem simplePolygon_complement_components_le_two {n : ℕ}
    {v : Fin n → ℝ × ℝ} (hsimple : IsSimplePolygon v) :
    ENat.card (ConnectedComponents ↥(⋃ i, edge v i)ᶜ) ≤ 2 := by
  obtain ⟨f, hf, hinj, hrange⟩ := exists_polygon_curve hsimple
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨U, V, _, _, hU, hV, _, _, _, hcover, _⟩ :=
    MathlibExt.Topology.Geometric.JordanSchoenfliesWanted.jordan_curve_separation
      (e ∘ f) (e.continuous.comp hf) (e.injective.comp hinj)
  change U ∪ V = (range (e ∘ f))ᶜ at hcover
  have h := congrArg (preimage e) hcover
  rw [preimage_union, preimage_compl, range_comp, e.preimage_image, hrange] at h
  rw [← h]
  exact connectedComponents_union_le_two (e.isConnected_preimage.mpr hU).isPreconnected
    (e.isConnected_preimage.mpr hV).isPreconnected

end EuclideanGeometry
