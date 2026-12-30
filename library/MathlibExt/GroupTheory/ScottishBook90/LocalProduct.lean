/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The local product in the identity chart

Translate the preferred chart at the identity so its origin represents the identity.
For a real analytic Lie group `G` modeled on a real normed space `E`, let `v` be a tangent
vector at the identity. At each `x : E` sufficiently near zero, the left invariant vector
field determined by `v` has coordinates `rightPartial G (x, 0) v` in this centered chart.
-/

noncomputable section

open Filter Set Topology VectorField
open scoped Manifold ContDiff

namespace LieGroup.IdentityChart

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "c" => extChartAt 𝓘(ℝ, E) (1 : G)

variable (E) in
/-- Coordinates in the identity chart, translated to send `1` to `0`. -/
@[expose] public def coord (g : G) : E := c g - c 1

variable (G) in
/-- The group element represented by `x` near the origin. -/
@[expose] public def point (x : E) : G := (c).symm (x + c 1)

variable (G) in
/-- Local multiplication in centered coordinates. -/
@[expose] public def product (p : E × E) : E := coord E (point G p.1 * point G p.2)

variable (G) in
/-- Local right division in centered coordinates. -/
@[expose] public def quotient (p : E × E) : E := coord E (point G p.1 * (point G p.2)⁻¹)

variable (E G)

/-- In the centered chart at the identity, the identity has coordinate zero. -/
@[simp] public lemma coord_one : coord E (1 : G) = 0 := sub_self _

/-- The inverse centered chart sends zero to the group identity. -/
@[simp] public lemma point_zero : point G (0 : E) = 1 := by
  simp only [point, zero_add, extChartAt_to_inv]

/-- For every group element sufficiently near the identity, applying the inverse centered
chart to its coordinates recovers the element. -/
public lemma point_coord : ∀ᶠ g : G in 𝓝 1, point G (coord E g) = g := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)] with g hg
  simpa only [point, coord, sub_add_cancel] using (c).left_inv hg

private lemma near_target : ∀ᶠ x : E in 𝓝 0, x + c 1 ∈ (c).target := by
  have h : Tendsto (fun x : E => x + c 1) (𝓝 0) (𝓝 (c 1)) := by
    simpa using (tendsto_id (α := E) (x := 𝓝 0)).add_const (c 1)
  exact h (extChartAt_target_mem_nhds _)

/-- For every vector sufficiently near zero, taking the centered coordinates of its image
under the inverse chart recovers the vector. -/
public lemma coord_point : ∀ᶠ x : E in 𝓝 0, coord E (point G x) = x := by
  filter_upwards [near_target E G] with x hx
  simp only [coord, point, (c).right_inv hx, add_sub_cancel_right]

/-- The centered coordinates tend to zero as the group element tends to the identity. -/
public lemma tendsto_coord : Tendsto (coord E) (𝓝 (1 : G)) (𝓝 0) := by
  unfold coord
  simpa only [sub_self] using
    (continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).tendsto.sub_const (c 1)

private lemma smooth_symm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤ (c).symm (c 1) := by
  have h := contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓘(ℝ, E)) (n := ⊤) (1 : G)
  rwa [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] at h

/-- For a group charted over a real normed space, the inverse centered identity chart is
of class `C^ω` at zero in manifold coordinates. -/
public lemma smooth_point : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤ (point G) (0 : E) := by
  have h : ContDiffAt ℝ ⊤ (fun x : E => x + c 1) 0 := contDiffAt_id.add contDiffAt_const
  exact (smooth_symm E G).comp_of_eq h.contMDiffAt (zero_add _)

/-- The inverse centered chart tends to the group identity as its argument tends to zero. -/
public lemma tendsto_point : Tendsto (point G) (𝓝 (0 : E)) (𝓝 1) := by
  simpa using (smooth_point E G).continuousAt.tendsto

private lemma smooth_coord {f : E × E → G}
    (hf : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ⊤ f 0)
    (h : f 0 = 1) : ContDiffAt ℝ ⊤ (fun p => coord E (f p)) 0 := by
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ⊤ c 1 := contMDiffAt_extChartAt
  exact (hc.comp_of_eq hf h).contDiffAt.sub contDiffAt_const

variable [LieGroup 𝓘(ℝ, E) ⊤ G]

/-- In a real analytic Lie group, multiplication in the centered identity chart is
real analytic at `(0, 0)`. -/
public lemma smooth_product : ContDiffAt ℝ ⊤ (product G : E × E → E) 0 := by
  have h := smooth_point E G
  apply smooth_coord E G (f := fun p => point G p.1 * point G p.2)
  · exact (h.comp (0 : E × E) contDiffAt_fst.contMDiffAt).mul
      (h.comp (0 : E × E) contDiffAt_snd.contMDiffAt)
  · simp

/-- In a real analytic Lie group, right division in the centered identity chart is
real analytic at `(0, 0)`. -/
public lemma smooth_quotient : ContDiffAt ℝ ⊤ (quotient G : E × E → E) 0 := by
  have h := smooth_point E G
  apply smooth_coord E G (f := fun p => point G p.1 * (point G p.2)⁻¹)
  · exact (h.comp (0 : E × E) contDiffAt_fst.contMDiffAt).mul
      (h.comp (0 : E × E) contDiffAt_snd.contMDiffAt).inv
  · simp

/-- For two vectors sufficiently near zero in the centered chart of a real analytic Lie group,
the point represented by their chart product is the product of the represented points. -/
public lemma point_product : ∀ᶠ p : E × E in 𝓝 0,
    point G (product G p) = point G p.1 * point G p.2 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ⊤
  have h := tendsto_point E G
  have ht : Tendsto (fun p : E × E => point G p.1 * point G p.2) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (h.comp (continuousAt_fst (p := (0 : E × E))).tendsto).mul
      (h.comp (continuousAt_snd (p := (0 : E × E))).tendsto)
  exact ht.eventually (point_coord E G)

/-- For two vectors sufficiently near zero in the centered chart of a real analytic Lie group,
their chart quotient represents the first point times the inverse of the second. -/
public lemma point_quotient : ∀ᶠ p : E × E in 𝓝 0,
    point G (quotient G p) = point G p.1 * (point G p.2)⁻¹ := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ⊤
  have h := tendsto_point E G
  have ht : Tendsto (fun p : E × E => point G p.1 * (point G p.2)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (h.comp (continuousAt_fst (p := (0 : E × E))).tendsto).mul
      (h.comp (continuousAt_snd (p := (0 : E × E))).tendsto).inv
  exact ht.eventually (point_coord E G)

variable {E G}

private def invariantField (v : GroupLieAlgebra 𝓘(ℝ, E) G) (z : E) : E :=
  mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (c).symm (mulInvariantVectorField v)
    (range 𝓘(ℝ, E)) z

private lemma invariantField_eq (v : GroupLieAlgebra 𝓘(ℝ, E) G) {z : E}
    (hz : z ∈ (c).target) : invariantField v z =
      fderiv ℝ (fun t => c ((c).symm z * (c).symm t)) (c 1) v := by
  let g := (c).symm z
  have hg : g ∈ (chartAt E (1 : G)).source := by
    simpa only [extChartAt_source] using (c).map_target hz
  have h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (g * 1) := by
    rw [mul_one]
    exact mdifferentiableAt_extChartAt hg
  have h₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun a => g * a) (1 : G) :=
    mdifferentiableAt_mul_left
  have h₃ := (smooth_symm E G).mdifferentiableAt (by simp)
  have he := mfderiv_comp_of_eq (h₁.comp _ h₂) h₃ (extChartAt_to_inv _)
  rw [mfderiv_eq_fderiv, extChartAt_to_inv, mfderiv_comp _ h₁ h₂] at he
  have hi := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, E)) (x := (1 : G))
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  rw [hi, mul_one] at he
  have hv := DFunLike.congr_fun he v
  unfold invariantField
  rw [mpullbackWithin_apply, ContinuousLinearMap.inverse_eq
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz)
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hz)]
  exact hv.symm

variable (G) in
/-- The derivative in the second argument of chart multiplication, at both arguments. -/
@[expose] public def rightPartial (p : E × E) : E →L[ℝ] E :=
  fderiv ℝ (fun y => product G (p.1, y)) p.2

private lemma translated_field (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    (fun x => invariantField v (x + c 1)) =ᶠ[𝓝 0] fun x => rightPartial G (x, 0) v := by
  filter_upwards [near_target E G] with x hx
  rw [invariantField_eq v hx]
  change _ = fderiv ℝ (fun y => c (point G x * (c).symm (y + c 1)) - c 1) 0 v
  rw [fderiv_sub_const, fderiv_comp_add_right (f := fun t => c (point G x * (c).symm t)),
    zero_add]
  rfl

variable (E G)

omit [LieGroup 𝓘(ℝ, E) ⊤ G] in
/-- For a group charted over a real normed space, the derivative of centered chart
multiplication in its second argument at `(0, 0)` is the identity linear map. -/
public lemma rightPartial_zero : rightPartial G (0 : E × E) = ContinuousLinearMap.id ℝ E := by
  have h : (fun y : E => product G (0, y)) =ᶠ[𝓝 0] id := by
    filter_upwards [coord_point E G] with y hy
    simp only [product, point_zero, one_mul, hy, id_eq]
  exact (h.fderiv_eq (𝕜 := ℝ)).trans (fderiv_id ..)

/-- In the centered chart of a real analytic Lie group, the derivative of multiplication
in the second argument is continuously differentiable in both arguments at `(0, 0)`. -/
public lemma smooth_rightPartial : ContDiffAt ℝ 1 (rightPartial G : E × E → E →L[ℝ] E) 0 := by
  have h := smooth_product E G
  have hp := (h.fderiv_right (m := 1) le_top).clm_comp
    (show ContDiffAt ℝ 1 (fun _ : E × E => ContinuousLinearMap.inr ℝ E E) 0 from
      contDiffAt_const)
  apply hp.congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with p hp'
  exact ((hp'.differentiableAt (by simp)).hasFDerivAt.comp (f := fun y : E => (p.1, y)) p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

variable {E} in
/-- The mixed term of multiplication, with the left input differentiated last. -/
@[expose] public def mixed : E →L[ℝ] E →L[ℝ] E :=
  (fderiv ℝ (rightPartial G) 0).comp (ContinuousLinearMap.inl ℝ E E)

variable {E G}

private lemma invariantField_deriv (v : GroupLieAlgebra 𝓘(ℝ, E) G) (x : E) :
    fderiv ℝ (invariantField v) (c 1) x = mixed G x v := by
  have h := (translated_field v).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, zero_add] at h
  have d := ((smooth_rightPartial E G).differentiableAt (by simp)).hasFDerivAt
  have hd := (d.comp (f := fun x : E => (x, (0 : E))) 0
    (hasFDerivAt_prodMk_left (0 : E) (0 : E))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (show E from v) (0 : E))
  refine (DFunLike.congr_fun (h.trans hd.fderiv) x).trans ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add]
  rfl

private lemma invariantField_center (v : GroupLieAlgebra 𝓘(ℝ, E) G) :
    invariantField v (c 1) = v := by
  have h := (translated_field v).eq_of_nhds
  rw [zero_add, show ((0, 0) : E × E) = 0 from rfl, rightPartial_zero] at h
  exact h

/-- Let `G` be a real analytic Lie group modeled on a real normed space `E`. For tangent
vectors `v` and `w` at the identity, the Lie bracket `⁅v, w⁆` in the preferred chart equals
`mixed G v w - mixed G w v` in `E`. -/
public theorem bracket_eq_mixed (v w : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ⁅v, w⁆ = (mixed (E := E) G v w - mixed (E := E) G w v : E) := by
  erw [GroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id, preimage_univ, univ_inter]
  have hr : range 𝓘(ℝ, E) = univ := ModelWithCorners.range_eq_univ _
  change lieBracketWithin ℝ (invariantField v) (invariantField w) (range 𝓘(ℝ, E)) (c 1) = _
  erw [hr, lieBracketWithin_univ, lieBracket, invariantField_center, invariantField_center,
    invariantField_deriv, invariantField_deriv]

end LieGroup.IdentityChart
