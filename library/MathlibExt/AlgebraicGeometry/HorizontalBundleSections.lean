/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HorizontalConnectionCharts
public import MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
import MathlibExt.AlgebraicGeometry.FlatBundleMonodromyNativeFlatHorizontalLocallyConstant

/-!
# Horizontal sections of the native bundle

For a smooth connection with section calculus on a smooth real manifold
modeled on complex coordinate space, horizontal sections with the same value
at a point agree near it. If the connection is flat, every fibre vector extends
to a local horizontal section. The inverse trivialization lifts a solution in
one frame and the transition law gives the equation in every other frame.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalSections

open HorizontalCharts HarmonicHorizontalSheaves KahlerClassGeometry SmoothHarmonicBundleGeometry
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {B : SmoothComplexBundle n M r} (A : SmoothConnection B) (i : Fin B.count)

local notation "X" => Coordinates n
local notation "𝕀" => 𝓘(ℝ, X)
local notation "χ" => extChartAt 𝕀
local notation "F" => FiberCoordinates r
local notation "𝔽" => 𝓘(ℝ, F)
local notation "𝕄" => 𝓘(ℝ, Matrices r)

private theorem transition_cancel (j : Fin B.count) (x : M)
    (hx : x ∈ B.core.baseSet i ∩ B.core.baseSet j) (e : F) :
    transitionMatrix B i j x *ᵥ transitionMatrix B j i x *ᵥ e = e := by
  rw [transitionMatrix_mulVec, transitionMatrix_mulVec, B.core.coordChange_comp i j i x ⟨hx, hx.1⟩,
    B.core.coordChange_self i x hx.1]

private theorem transition_inverse (j : Fin B.count) (x : M)
    (hx : x ∈ B.core.baseSet i ∩ B.core.baseSet j) :
    (transitionMatrix B i j x)⁻¹ = transitionMatrix B j i x := by
  apply Matrix.inv_eq_right_inv
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, transition_cancel i j x hx, Matrix.one_mulVec]

private theorem in_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} {x : M} (hf : ContMDiffAt 𝕀 𝓘(ℝ, E) ∞ f x) :
    HasFDerivAt (f ∘ (χ x).symm)
      (show X →L[ℝ] E from mfderiv 𝕀 𝓘(ℝ, E) f x) (χ x x) := by
  have hd := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.2
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at hd
  exact hd

private theorem product_rule {G : M → Matrices r} {f g : M → F} {x : M}
    (hG : ContMDiffAt 𝕀 𝕄 ∞ G x) (hf : ContMDiffAt 𝕀 𝔽 ∞ f x)
    (hg : ContMDiffAt 𝕀 𝔽 ∞ g x) (he : ∀ᶠ y in 𝓝 x, f y = G y *ᵥ g y) (u : X) :
    (show F from mfderiv 𝕀 𝔽 f x u) =
      G x *ᵥ (show F from mfderiv 𝕀 𝔽 g x u) +
        (show Matrices r from mfderiv 𝕀 𝕄 G x u) *ᵥ g x := by
  have hd := ((matrixMulVec r).hasFDerivAt.comp (f := G ∘ (χ x).symm) (χ x x)
    (in_chart hG)).clm_apply (in_chart hg)
  have hc := (continuousOn_extChartAt_symm (I := 𝕀) x).continuousAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have ht : Tendsto (χ x).symm (𝓝 (χ x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using hc.tendsto
  have hh := (in_chart hf).unique (hd.congr_of_eventuallyEq (ht.eventually he))
  have hv := DFunLike.congr_fun hh u
  simp only [Function.comp_apply, extChartAt_to_inv] at hv
  exact hv

/-- For a smooth connection, the coordinates in a second frame are smooth and
horizontal at a point of overlap if the first coordinates are, provided the
second coordinates agree locally with the change of frame applied to the first. -/
theorem change_frame (j : Fin B.count) {x : M}
    (hx : x ∈ B.core.baseSet i ∩ B.core.baseSet j) {f g : M → F}
    (hf : HorizontalAt A i f x)
    (he : ∀ᶠ y in 𝓝 x, g y = transitionMatrix B j i y *ᵥ f y) :
    HorizontalAt A j g x := by
  have ho := (B.core.isOpen_baseSet i).inter (B.core.isOpen_baseSet j)
  have hj := (contMDiffOn_transitionMatrix B j i).contMDiffAt
    (((B.core.isOpen_baseSet j).inter (B.core.isOpen_baseSet i)).mem_nhds ⟨hx.2, hx.1⟩)
  have hg : ContMDiffAt 𝕀 𝔽 ∞ g x :=
    (((matrixMulVec r).contMDiff.contMDiffAt.comp x hj).clm_apply hf.1).congr_of_eventuallyEq he
  refine ⟨hg, fun u => ?_⟩
  have he' : ∀ᶠ y in 𝓝 x, f y = transitionMatrix B i j y *ᵥ g y := by
    filter_upwards [ho.mem_nhds hx, he] with y hy h
    rw [h, transition_cancel i j y hy]
  have hi := (contMDiffOn_transitionMatrix B i j).contMDiffAt (ho.mem_nhds hx)
  have hd := product_rule hi hf.1 hg he' u
  have hh := hf.2 u
  rw [hd, he'.self_of_nhds] at hh
  have h := congrArg (fun e : F => transitionMatrix B j i x *ᵥ e) hh
  simp only [Matrix.mulVec_add, Matrix.mulVec_zero, transition_cancel j i x ⟨hx.2, hx.1⟩] at h
  rw [A.transition i j x hx, mfderivWithin_of_isOpen ho hx, transition_inverse i j x hx,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, add_comm (_ *ᵥ _), ← add_assoc]
  exact h

variable [SectionCalculus B A.value]

private theorem horizontal_iff {U : Opens M} (s : RoughSection B U) :
    s ∈ horizontalModule B A.value U ↔
      ∀ j (y : M), y ∈ (U : Set M) ∩ B.core.baseSet j →
        HorizontalAt A j (coordinateSection B j U s) y := by
  have ho (j) := U.isOpen.inter (B.core.isOpen_baseSet j)
  constructor
  · intro hs j y hy
    refine ⟨(hs.1 j).contMDiffAt ((ho j).mem_nhds hy), fun u => ?_⟩
    have hh := hs.2 j ⟨y, hy.1⟩ hy.2 u
    rw [connectionValue, mfderivWithin_of_isOpen (ho j) hy] at hh
    exact hh
  · intro hs
    refine ⟨fun j y hy => (hs j y hy).1.contMDiffWithinAt, fun j y hy u => ?_⟩
    rw [connectionValue, mfderivWithin_of_isOpen (ho j) ⟨y.property, hy⟩]
    exact (hs j y.val ⟨y.property, hy⟩).2 u

private theorem coordinate_change (j : Fin B.count) {U : Opens M} (s : RoughSection B U)
    {x : M} (hx : x ∈ U) (hi : x ∈ B.core.baseSet i) (hj : x ∈ B.core.baseSet j) :
    coordinateSection B j U s x = transitionMatrix B j i x *ᵥ coordinateSection B i U s x := by
  rw [transitionMatrix_mulVec, coordinateSection, coordinateSection,
    dite_eq_left hx, dite_eq_left hx]
  exact (B.core.coordChange_comp (B.core.indexAt x) i j x
    ⟨⟨B.core.mem_baseSet_at x, hi⟩, hj⟩ (s ⟨x, hx⟩)).symm

private theorem preferred_eq {U : Opens M} (s : RoughSection B U) (x : M) (hx : x ∈ U) :
    coordinateSection B (B.core.indexAt x) U s x = s ⟨x, hx⟩ := by
  rw [coordinateSection, dite_eq_left hx]
  exact B.core.coordChange_self _ _ (B.core.mem_baseSet_at x) _

/-- Two horizontal sections of a smooth connection with section calculus
on a smooth real manifold with complex coordinate model that
agree at a point agree on an open neighborhood inside both domains, without
assuming flatness. -/
theorem section_unique [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] {U V : Opens M}
    (x : M) (hx : x ∈ U) (hx' : x ∈ V)
    (s : horizontalModule B A.value U) (t : horizontalModule B A.value V)
    (he : s.val ⟨x, hx⟩ = t.val ⟨x, hx'⟩) :
    ∃ (W : Opens M) (h : W ≤ U) (h' : W ≤ V), x ∈ W ∧
      horizontalRestriction B A.value h s = horizontalRestriction B A.value h' t := by
  let j := B.core.indexAt x
  have hj := B.core.mem_baseSet_at x
  have hs : ∀ᶠ y in 𝓝 x, HorizontalAt A j (coordinateSection B j U s.val) y := by
    filter_upwards [U.isOpen.mem_nhds hx, (B.core.isOpen_baseSet j).mem_nhds hj] with y hy hy'
    exact (horizontal_iff A _).mp s.property j y ⟨hy, hy'⟩
  have ht : ∀ᶠ y in 𝓝 x, HorizontalAt A j (coordinateSection B j V t.val) y := by
    filter_upwards [V.isOpen.mem_nhds hx', (B.core.isOpen_baseSet j).mem_nhds hj] with y hy hy'
    exact (horizontal_iff A _).mp t.property j y ⟨hy, hy'⟩
  have he' := frame_unique A j x hj hs ht
    ((preferred_eq s.val x hx).trans (he.trans (preferred_eq t.val x hx').symm))
  obtain ⟨W, hw, ho, hW⟩ := mem_nhds_iff.mp
    (inter_mem ((U.isOpen.inter V.isOpen).mem_nhds (show x ∈ (U : Set M) ∩ V from ⟨hx, hx'⟩))
      (inter_mem ((B.core.isOpen_baseSet j).mem_nhds hj) he'))
  refine ⟨⟨W, ho⟩, fun _ hy => (hw hy).1.1, fun _ hy => (hw hy).1.2, hW, Subtype.ext ?_⟩
  funext y
  obtain ⟨⟨hu, hv⟩, hi, heq⟩ := hw y.property
  change s.val ⟨y.val, hu⟩ = t.val ⟨y.val, hv⟩
  rw [← preferred_eq s.val y.val hu, ← preferred_eq t.val y.val hv,
    coordinate_change j _ _ hu hi (B.core.mem_baseSet_at y.val),
    coordinate_change j _ _ hv hi (B.core.mem_baseSet_at y.val), heq]

/-- Every fibre element of a flat smooth connection with section calculus
on a smooth real manifold with complex coordinate model is the value of a
horizontal section on an open neighborhood. -/
theorem section_exists [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] (hA : IsFlat B A)
    (x : M) (e : B.core.Fiber x) :
    ∃ (U : Opens M) (hx : x ∈ U) (s : horizontalModule B A.value U), s.val ⟨x, hx⟩ = e := by
  let j := B.core.indexAt x
  have hj := B.core.mem_baseSet_at x
  obtain ⟨f, hf, hd⟩ := frame_exists A j hA x hj e
  obtain ⟨W, hw, ho, hx⟩ := mem_nhds_iff.mp
    (inter_mem ((B.core.isOpen_baseSet j).mem_nhds hj) hd)
  let U : Opens M := ⟨W, ho⟩
  let s : RoughSection B U := fun y => (B.core.localTriv j).symm y.val (f y.val)
  have he (y : M) (hy : y ∈ U) (k : Fin B.count) (hk : y ∈ B.core.baseSet k) :
      coordinateSection B k U s y = transitionMatrix B k j y *ᵥ f y := by
    rw [coordinateSection, dite_eq_left hy, transitionMatrix_mulVec]
    change B.core.coordChange (B.core.indexAt y) k y ((B.core.localTriv j).symm y (f y)) = _
    rw [B.core.localTriv_symm_apply j (b := y) (hw hy).1]
    exact B.core.coordChange_comp j _ k y ⟨⟨(hw hy).1, B.core.mem_baseSet_at y⟩, hk⟩ _
  have hs : s ∈ horizontalModule B A.value U := by
    apply (horizontal_iff A s).mpr
    intro k y hy
    apply change_frame A j k ⟨(hw hy.1).1, hy.2⟩ (hw hy.1).2
    filter_upwards [U.isOpen.mem_nhds hy.1, (B.core.isOpen_baseSet k).mem_nhds hy.2]
      with z hz hk using he z hz k hk
  refine ⟨U, hx, ⟨s, hs⟩, ?_⟩
  change (B.core.localTriv j).symm x (f x) = e
  rw [B.core.localTriv_symm_apply j (b := x) hj, hf]
  exact B.core.coordChange_self j x hj e

end MathlibExt.AlgebraicGeometry.HorizontalSections
