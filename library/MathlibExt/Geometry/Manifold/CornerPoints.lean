/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Corner points of manifolds with corners

This file studies the quadrant model `𝓡c n`, whose model space `EuclideanQuadrant n` is the set of
points of `EuclideanSpace ℝ (Fin n)` with nonnegative coordinates.

* The frontier of the quadrant is the union of its coordinate faces
  `{y ∈ range (𝓡c n) | y i = 0}`
  (`EuclideanQuadrant.frontier_range_eq_iUnion`).
* A point of the quadrant is a *corner* (`EuclideanQuadrant.IsCorner`) if at least two of its
  coordinates vanish, and a point of a manifold `M` modelled on `𝓡c n` is a *corner point*
  (`EuclideanQuadrant.IsCornerPoint`) if its image in its preferred extended chart is a corner.
  For a `Cᵏ` manifold with `k ≠ 0` this does not depend on the chart: a point in the source of
  any chart `e` of the maximal atlas is a corner point exactly when `e x` is a corner
  (`EuclideanQuadrant.isCornerPoint_iff_of_mem_maximalAtlas`). For the proof, suppose that a
  transition map `T` sends `y` to a corner while every coordinate of `y` except possibly the
  `l`-th is positive. Then all the points `y + t • w` with `w l = 0` and `t` small, of either
  sign, lie in the quadrant, so each coordinate of `T` vanishing at `T y` has a local minimum
  along these lines and its derivative kills every such `w`. An invertible linear map cannot
  send the hyperplane `{w | w l = 0}` into the intersection of two coordinate hyperplanes, and
  the derivative of a transition map is invertible.
  Corner points are boundary points (`EuclideanQuadrant.IsCornerPoint.isBoundaryPoint`).
* For `n ≠ 0`, the closed quadrant is homeomorphic to the closed half-space
  (`EuclideanQuadrant.homeomorphHalfSpace`), through
  `x ↦ (minⱼ x j, x 1 - x 0, …, x (n - 1) - x 0)`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 16.20 and Exercise 16.18.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Function
open scoped Topology Manifold ContDiff

noncomputable section

namespace EuclideanQuadrant

variable {n : ℕ}

/-- The frontier in `EuclideanSpace ℝ (Fin n)` of the closed quadrant `range (𝓡c n)` is the union
over `i` of its faces `{y ∈ range (𝓡c n) | y i = 0}`. -/
theorem frontier_range_eq_iUnion :
    frontier (range (𝓡c n)) = ⋃ i, {y ∈ range (𝓡c n) | y i = 0} := by
  rw [frontier_range_modelWithCornersEuclideanQuadrant, range_modelWithCornersEuclideanQuadrant]
  ext y
  simp only [mem_iUnion]
  exact ⟨fun ⟨hy, i, hi⟩ ↦ ⟨i, hy, hi.symm⟩, fun ⟨i, hy, hi⟩ ↦ ⟨hy, i, hi.symm⟩⟩

/-- A point of the quadrant `EuclideanQuadrant n` is a corner if at least two of its coordinates
vanish. -/
def IsCorner (x : EuclideanQuadrant n) : Prop :=
  ∃ i j, i ≠ j ∧ x.1 i = 0 ∧ x.1 j = 0

/-- If an invertible linear map `L` sends every vector `w` with `w k = 0` to a vector with
vanishing coordinates `a` and `b`, then `a = b`. -/
private theorem eq_of_isInvertible {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : L.IsInvertible) {k a b : Fin n}
    (h : ∀ w : EuclideanSpace ℝ (Fin n), w k = 0 → L w a = 0 ∧ L w b = 0) : a = b := by
  by_contra hab
  obtain ⟨A, rfl⟩ := hL
  set u := A.symm (EuclideanSpace.single a (1 : ℝ))
  set v := A.symm (EuclideanSpace.single b (1 : ℝ))
  have hAu : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] _) u = EuclideanSpace.single a (1 : ℝ) :=
    A.apply_symm_apply _
  have hAv : (A : EuclideanSpace ℝ (Fin n) →L[ℝ] _) v = EuclideanSpace.single b (1 : ℝ) :=
    A.apply_symm_apply _
  have hw := h (u k • v - v k • u) (by simp [mul_comm])
  rw [map_sub, map_smul, map_smul, hAu, hAv] at hw
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, hab,
    Ne.symm hab, ite_true, ite_false, mul_zero, mul_one, zero_sub, sub_zero, neg_eq_zero] at hw
  have := (h u hw.2).1
  rw [hAu] at this
  simp at this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

omit [ChartedSpace (EuclideanQuadrant n) M] in
/-- Let `T` be the coordinate change, extended to the model space, from a chart `e'` to a chart
`e` with values in the quadrant, and let `y` be a point of its source at which `T` is
differentiable within its source and whose coordinates other than the `l`-th are positive. If the
`j`-th coordinate of `T y` vanishes, then the derivative of `T` at `y` kills the `j`-th coordinate
of every direction `w` with `w l = 0`. -/
private theorem fderivWithin_extendCoordChange_apply_eq_zero
    {e e' : OpenPartialHomeomorph M (EuclideanQuadrant n)}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ((𝓡c n).extendCoordChange e' e).source)
    (hT : DifferentiableWithinAt ℝ ((𝓡c n).extendCoordChange e' e)
      ((𝓡c n).extendCoordChange e' e).source y)
    {l : Fin n} (hpos : ∀ i, i ≠ l → 0 < y i) {j : Fin n}
    (hj : (𝓡c n).extendCoordChange e' e y j = 0) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w l = 0) :
    fderivWithin ℝ ((𝓡c n).extendCoordChange e' e) ((𝓡c n).extendCoordChange e' e).source y
      w j = 0 := by
  set T := (𝓡c n).extendCoordChange e' e
  set c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y + t • w
  have hc : HasDerivAt c w 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hc0 : c 0 = y := by simp [c]
  have hcy : Tendsto c (𝓝 0) (𝓝 y) := hc0 ▸ hc.continuousAt.tendsto
  have hyR : y ∈ range (𝓡c n) := by
    rw [(𝓡c n).extendCoordChange_source] at hy
    exact image_subset_range _ _ hy
  have hrange : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ range (𝓡c n) := by
    rw [range_modelWithCornersEuclideanQuadrant] at hyR ⊢
    simp only [Set.mem_ofPred_eq] at hyR ⊢
    rw [eventually_all]
    intro i
    by_cases hi : i = l
    · subst hi
      exact Eventually.of_forall fun t ↦ by simpa [c, hw] using hyR i
    · have hci : Tendsto (fun t ↦ c t i) (𝓝 0) (𝓝 (y i)) :=
        ((PiLp.continuous_apply 2 _ i).tendsto y).comp hcy
      exact (hci.eventually (Ioi_mem_nhds (hpos i hi))).mono fun t ht ↦ le_of_lt ht
  have hsource : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ T.source :=
    (tendsto_nhdsWithin_iff.mpr ⟨hcy, hrange⟩).eventually
      ((𝓡c n).extendCoordChange_source_mem_nhdsWithin hy)
  have hderiv : HasDerivAt (fun t ↦ T (c t) j) (fderivWithin ℝ T T.source y w j) 0 := by
    have h := HasFDerivWithinAt.comp_hasDerivAt_of_eq 0 hT.hasFDerivWithinAt hc hsource hc0.symm
    exact (PiLp.hasFDerivAt_apply 2 _ j).comp_hasDerivAt 0 h
  have hmin : IsLocalMin (fun t ↦ T (c t) j) 0 := by
    filter_upwards [hsource] with t ht
    have htarget : T (c t) ∈ range (𝓡c n) := by
      have h := T.map_source ht
      rw [(𝓡c n).extendCoordChange_target] at h
      exact image_subset_range _ _ h
    rw [range_modelWithCornersEuclideanQuadrant] at htarget
    simpa [hc0, hj] using htarget j
  exact hmin.hasDerivAt_eq_zero hderiv

/-- In a `Cᵏ` manifold modelled on `𝓡c n` with `k ≠ 0`, if a point `x` in the sources of two
charts `e` and `e'` of the maximal atlas is sent by `e` to a corner of the quadrant, then it is
sent by `e'` to a corner too. -/
theorem IsCorner.of_mem_maximalAtlas {k : ℕ∞ω} [IsManifold (𝓡c n) k M] (hk : k ≠ 0)
    {e e' : OpenPartialHomeomorph M (EuclideanQuadrant n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡c n) k M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡c n) k M) {x : M} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (h : (e x).IsCorner) : (e' x).IsCorner := by
  classical
  obtain ⟨a, b, hab, ha, hb⟩ := h
  by_contra hnot
  -- At most one coordinate of `e' x` vanishes; call its index `l`.
  obtain ⟨l, hl⟩ : ∃ l, ∀ i, i ≠ l → (e' x).1 i ≠ 0 := by
    by_cases hz : ∃ i, (e' x).1 i = 0
    · obtain ⟨l, hl⟩ := hz
      exact ⟨l, fun i hi hi0 ↦ hnot ⟨i, l, hi, hi0, hl⟩⟩
    · exact ⟨a, fun i _ hi0 ↦ hz ⟨i, hi0⟩⟩
  have hpos : ∀ i, i ≠ l → 0 < (e' x).1 i := fun i hi ↦ ((e' x).2 i).lt_of_ne' (hl i hi)
  set T := (𝓡c n).extendCoordChange e' e
  set y : EuclideanSpace ℝ (Fin n) := e'.extend (𝓡c n) x
  have hy : y ∈ T.source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hx', hx⟩
  have hTy : T y = (e x).1 := by
    change e.extend (𝓡c n) ((e'.extend (𝓡c n)).symm (e'.extend (𝓡c n) x)) = _
    rw [(e'.extend (𝓡c n)).left_inv (by rwa [OpenPartialHomeomorph.extend_source])]
    rfl
  have hT : DifferentiableWithinAt ℝ T T.source y :=
    ((𝓡c n).contDiffOn_extendCoordChange he' he y hy).differentiableWithinAt hk
  have hL := (𝓡c n).isInvertible_fderivWithin_extendCoordChange hk he' he hy
  refine hab (eq_of_isInvertible hL (k := l) fun w hw ↦ ⟨?_, ?_⟩)
  · exact fderivWithin_extendCoordChange_apply_eq_zero hy hT hpos (by rw [hTy]; exact ha) hw
  · exact fderivWithin_extendCoordChange_apply_eq_zero hy hT hpos (by rw [hTy]; exact hb) hw

/-- In a `Cᵏ` manifold modelled on `𝓡c n` with `k ≠ 0`, two charts `e` and `e'` of the maximal
atlas whose sources contain `x` agree on whether `x` is sent to a corner of the quadrant. -/
theorem isCorner_iff_of_mem_maximalAtlas {k : ℕ∞ω} [IsManifold (𝓡c n) k M] (hk : k ≠ 0)
    {e e' : OpenPartialHomeomorph M (EuclideanQuadrant n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡c n) k M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡c n) k M) {x : M} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : (e x).IsCorner ↔ (e' x).IsCorner :=
  ⟨IsCorner.of_mem_maximalAtlas hk he he' hx hx',
    IsCorner.of_mem_maximalAtlas hk he' he hx' hx⟩

variable (n) in
/-- A point `x` of a manifold modelled on the quadrant model `𝓡c n` is a corner point if its
preferred chart sends it to a corner of the quadrant, that is, if at least two coordinates of
`chartAt (EuclideanQuadrant n) x x` vanish. -/
def IsCornerPoint (x : M) : Prop :=
  (chartAt (EuclideanQuadrant n) x x).IsCorner

/-- A point is a corner point exactly when its preferred chart sends it to a corner of the
quadrant. -/
theorem isCornerPoint_iff_isCorner_chartAt {x : M} :
    IsCornerPoint n x ↔ (chartAt (EuclideanQuadrant n) x x).IsCorner :=
  Iff.rfl

/-- **Invariance of corner points.** In a `Cᵏ` manifold modelled on `𝓡c n` with `k ≠ 0`, a point
`x` in the source of a chart `e` of the maximal atlas is a corner point if and only if `e` sends
it to a corner of the quadrant. -/
theorem isCornerPoint_iff_of_mem_maximalAtlas {k : ℕ∞ω} [IsManifold (𝓡c n) k M] (hk : k ≠ 0)
    {e : OpenPartialHomeomorph M (EuclideanQuadrant n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡c n) k M) {x : M} (hx : x ∈ e.source) :
    IsCornerPoint n x ↔ (e x).IsCorner :=
  isCorner_iff_of_mem_maximalAtlas hk
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (EuclideanQuadrant n) x)) he
    (mem_chart_source (EuclideanQuadrant n) x) hx

/-- Corner points of a manifold modelled on `𝓡c n` are boundary points. -/
theorem IsCornerPoint.isBoundaryPoint {x : M} (h : IsCornerPoint n x) :
    (𝓡c n).IsBoundaryPoint x := by
  obtain ⟨i, -, -, hi, -⟩ := h
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanQuadrant]
  exact ⟨(chartAt (EuclideanQuadrant n) x x).2, i, hi.symm⟩

variable [NeZero n]

/-- The map of `EuclideanSpace ℝ (Fin n)` to itself given by

`toHalfSpaceFun x = (minⱼ x j, x 1 - x 0, …, x (n - 1) - x 0)`.

It is bijective with inverse `ofHalfSpaceFun`, and restricts to `homeomorphHalfSpace`. -/
def toHalfSpaceFun (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i = 0 then Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ x j) else x i - x 0

/-- The inverse of `toHalfSpaceFun`, given by

`ofHalfSpaceFun y i = y 0 - μ + z i`, where `z = (0, y 1, …, y (n - 1))` and `μ = minⱼ z j`. -/
def ofHalfSpaceFun (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    y 0 - Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ if j = 0 then 0 else y j) +
      if i = 0 then 0 else y i

/-- The first coordinate of `toHalfSpaceFun x` is the smallest coordinate of `x`. -/
theorem toHalfSpaceFun_apply_zero (x : EuclideanSpace ℝ (Fin n)) :
    toHalfSpaceFun x 0 = Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ x j) := by
  simp [toHalfSpaceFun]

/-- For `i ≠ 0`, the `i`-th coordinate of `toHalfSpaceFun x` is `x i - x 0`. -/
theorem toHalfSpaceFun_apply_of_ne_zero (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ≠ 0) :
    toHalfSpaceFun x i = x i - x 0 := by
  simp [toHalfSpaceFun, hi]

private theorem inf'_sub_const (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ x j - c) =
      Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ x j) - c :=
  (Finset.apply_inf'_eq_inf'_comp _ (· - c) fun a b ↦ (min_sub_sub_right a b c).symm).symm

private theorem inf'_add_const (z : Fin n → ℝ) (c : ℝ) :
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ c + z j) =
      c + Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ z :=
  (Finset.apply_inf'_eq_inf'_comp _ (c + ·) fun a b ↦ (min_add_add_left c a b).symm).symm

/-- `ofHalfSpaceFun` is a left inverse of `toHalfSpaceFun`. -/
theorem ofHalfSpaceFun_toHalfSpaceFun (x : EuclideanSpace ℝ (Fin n)) :
    ofHalfSpaceFun (toHalfSpaceFun x) = x := by
  have hz : ∀ j : Fin n, (if j = 0 then (0 : ℝ) else toHalfSpaceFun x j) = x j - x 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, toHalfSpaceFun_apply_of_ne_zero x hj]
  ext i
  simp only [ofHalfSpaceFun, PiLp.toLp_apply, hz, inf'_sub_const, toHalfSpaceFun_apply_zero]
  ring

/-- `ofHalfSpaceFun` is a right inverse of `toHalfSpaceFun`. -/
theorem toHalfSpaceFun_ofHalfSpaceFun (y : EuclideanSpace ℝ (Fin n)) :
    toHalfSpaceFun (ofHalfSpaceFun y) = y := by
  set z : Fin n → ℝ := fun j ↦ if j = 0 then 0 else y j
  have hx : ∀ j, ofHalfSpaceFun y j =
      (y 0 - Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ z) + z j := fun j ↦ rfl
  ext i
  by_cases hi : i = 0
  · subst hi
    rw [toHalfSpaceFun_apply_zero]
    simp only [hx, inf'_add_const]
    ring
  · rw [toHalfSpaceFun_apply_of_ne_zero _ hi, hx, hx]
    simp [z, hi]

theorem continuous_toHalfSpaceFun : Continuous (toHalfSpaceFun (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  split_ifs
  · exact Continuous.finset_inf'_apply _ fun j _ ↦ PiLp.continuous_apply 2 _ j
  · exact (PiLp.continuous_apply 2 _ i).sub (PiLp.continuous_apply 2 _ 0)

theorem continuous_ofHalfSpaceFun : Continuous (ofHalfSpaceFun (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hz : ∀ j : Fin n, Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      if j = 0 then (0 : ℝ) else y j := fun j ↦ by
    split_ifs
    · exact continuous_const
    · exact PiLp.continuous_apply 2 _ j
  exact ((PiLp.continuous_apply 2 _ 0).sub
    (Continuous.finset_inf'_apply _ fun j _ ↦ hz j)).add (hz i)

/-- `toHalfSpaceFun` sends a point with nonnegative coordinates to a point with nonnegative first
coordinate. -/
theorem toHalfSpaceFun_apply_zero_nonneg {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ toHalfSpaceFun x 0 := by
  rw [toHalfSpaceFun_apply_zero]
  exact Finset.le_inf' _ _ fun j _ ↦ hx j

/-- `ofHalfSpaceFun` sends a point with nonnegative first coordinate to a point with
nonnegative coordinates. -/
theorem ofHalfSpaceFun_nonneg {y : EuclideanSpace ℝ (Fin n)} (hy : 0 ≤ y 0) (i : Fin n) :
    0 ≤ ofHalfSpaceFun y i := by
  change 0 ≤ y 0 - Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (fun j ↦ if j = 0 then 0 else y j) +
    if i = 0 then 0 else y i
  have := Finset.inf'_le (fun j ↦ if j = (0 : Fin n) then (0 : ℝ) else y j) (Finset.mem_univ i)
  linarith

variable (n) in
/-- For `n ≠ 0`, the closed quadrant `EuclideanQuadrant n` is homeomorphic to the closed
half-space `EuclideanHalfSpace n`, through the restriction of `toHalfSpaceFun` (see its displayed
formula), with inverse the restriction of `ofHalfSpaceFun`. -/
def homeomorphHalfSpace : EuclideanQuadrant n ≃ₜ EuclideanHalfSpace n where
  toFun x := ⟨toHalfSpaceFun x.1, toHalfSpaceFun_apply_zero_nonneg x.2⟩
  invFun y := ⟨ofHalfSpaceFun y.1, ofHalfSpaceFun_nonneg y.2⟩
  left_inv x := EuclideanQuadrant.ext _ _ (ofHalfSpaceFun_toHalfSpaceFun x.1)
  right_inv y := EuclideanHalfSpace.ext _ _ (toHalfSpaceFun_ofHalfSpaceFun y.1)
  continuous_toFun := (continuous_toHalfSpaceFun.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_ofHalfSpaceFun.comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism from the quadrant to the half-space acts by `toHalfSpaceFun`. -/
@[simp]
theorem coe_homeomorphHalfSpace_apply (x : EuclideanQuadrant n) :
    (homeomorphHalfSpace n x).1 = toHalfSpaceFun x.1 :=
  rfl

/-- The inverse homeomorphism from the half-space to the quadrant acts by `ofHalfSpaceFun`. -/
@[simp]
theorem coe_homeomorphHalfSpace_symm_apply (y : EuclideanHalfSpace n) :
    ((homeomorphHalfSpace n).symm y).1 = ofHalfSpaceFun y.1 :=
  rfl

end EuclideanQuadrant
