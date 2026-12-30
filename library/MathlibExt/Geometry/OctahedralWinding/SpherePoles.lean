/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.TangentField
public import MathlibExt.Geometry.OctahedralWinding.PoleIndex
public import MathlibExt.Geometry.OctahedralWinding.SixEvaluations
import MathlibExt.Geometry.OctahedralWinding.SphereTube
import MathlibExt.Geometry.OctahedralWinding.GlobalDefining
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Two poles on an embedded sphere

Pull the change in radius and the field of radial derivatives across
the inverse of the thickening. Extend them globally and check that the
differential of the defining function cuts out the image tangent plane.
This gives the two-pole data needed for the signed count.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding

open scoped Manifold
open InscribedRegularOctahedronWanted

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

variable {f : Sphere2 → Space3} {φ : Coord 3 → ℝ} {T : Coord 3 → Coord 3}

private lemma paired_positive {x v : Coord 3} (h : fderiv ℝ φ x v ≠ 0) :
    0 < fderiv ℝ φ x (components φ x) := by
  have he (w : Coord 3) : fderiv ℝ φ x w = w ⬝ᵥ components φ x := by
    have hw := (Pi.basisFun ℝ (Fin 3)).sum_repr w
    simpa [dotProduct, components, Pi.basisFun_apply] using
      (congrArg (fderiv ℝ φ x) hw).symm
  rw [he] at h ⊢
  have hn : components φ x ≠ 0 := fun e => by simp [e] at h
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hn))

private lemma pole_data (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hT : ContDiff ℝ ∞ T)
    (hz : ∀ x, φ x = 0 ↔ x ∈ range (coords ∘ f))
    (ht : ∀ s : Sphere2, T (coords (f s)) = fderiv ℝ (radial f) s north)
    (hd : ∀ s : Sphere2, ∃ c : ℝ, c ≠ 0 ∧ ∀ v : Space3,
      fderiv ℝ φ (coords (f s)) (fderiv ℝ (tube f) s v) = c * fderiv ℝ norm (s : Space3) v) :
    Poles φ (components φ) T (coords (f north)) (coords (f (-north))) := by
  refine ⟨hφ, ?_, hT, ?_, ?_, ?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    exact (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  · intro x hx
    obtain ⟨s, rfl⟩ := (hz x).mp hx
    obtain ⟨c, hc, h⟩ := hd s
    apply paired_positive (v := fderiv ℝ (tube f) s s)
    simpa only [Function.comp_apply, h, norm_radial, mul_one] using hc
  · intro x hx
    obtain ⟨s, rfl⟩ := (hz x).mp hx
    have he : φ ∘ radial f = 0 := funext fun y => (hz _).mpr ⟨direction y, rfl⟩
    have h := fderiv_comp (s : Space3) (hφ.differentiable (by simp) _)
      ((radial_smooth hf (ne_zero_of_mem_unit_sphere s)).differentiableAt (by simp))
    have hr : radial f s = coords (f s) := by simp [radial]
    rw [he, fderiv_zero, hr] at h
    rw [Function.comp_apply, ht]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L north) h.symm
  · intro he
    have h := hf.isEmbedding.injective (coords.injective he)
    have h0 := congrArg (fun s : Sphere2 => (s : Space3) 0) h
    norm_num [north] at h0
  · intro x
    rw [hz]
    constructor
    · rintro ⟨⟨s, rfl⟩, he⟩
      rw [Function.comp_apply, ht, tangent_zero hf] at he
      rcases he with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨north, rfl⟩, (ht north).trans (radial_self hf north)⟩
      · exact ⟨⟨-north, rfl⟩, (ht _).trans ((tangent_zero hf _).mpr (.inr rfl))⟩
  · intro x hx h0
    obtain ⟨s, rfl⟩ := (hz x).mp hx
    rw [Function.comp_apply, ht, tangent_zero hf] at h0
    obtain ⟨k, hk, he⟩ : ∃ k : ℝ, k ≠ 0 ∧ (north : Space3) = k • (s : Space3) := by
      rcases h0 with rfl | rfl
      · exact ⟨1, one_ne_zero, by simp⟩
      · exact ⟨-1, by norm_num, by simp⟩
    refine ⟨-k, neg_ne_zero.mpr hk, ?_⟩
    intro v hv
    obtain ⟨u, rfl⟩ := (tube_invertible hf s).surjective v
    obtain ⟨c, hc, h⟩ := hd s
    rw [Function.comp_apply, h] at hv
    have hu := (mul_eq_zero.mp hv).resolve_left hc
    rw [tube_derivative hf, add_apply, ContinuousLinearMap.smulRight_apply,
      hu, zero_smul, add_zero]
    exact tangent_derivative hf hT ht s he u

/-- For every smooth embedding of the two-sphere, its image in
coordinates is the exact zero set of a smooth function with two-pole
data at the images of north and south. The function is at least
`-1/2` everywhere and equals one outside an open sup-norm ball of positive radius. -/
public theorem sphere_poles (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ (φ : Coord 3 → ℝ) (T : Coord 3 → Coord 3) (R : ℝ),
      Poles φ (components φ) T (coords (f north)) (coords (f (-north))) ∧
      (∀ x, φ x = 0 ↔ x ∈ range (coords ∘ f)) ∧ 0 < R ∧
      (∀ x, -(1 / 2) ≤ φ x) ∧ ∀ x, R ≤ ‖x‖ → φ x = 1 := by
  obtain ⟨U, g, ho, hs, hn, hv, hi, hg⟩ := tube_inverse hf
  let S := range (coords ∘ f)
  have hc : IsCompact S := isCompact_range (coords.continuous.comp hf.isEmbedding.continuous)
  have hu : S ⊆ tube f '' U := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s, hs s.property, tube_unit f s⟩
  let d := fun x => ‖g x‖ - 1
  let V := fun x => fderiv ℝ (radial f) (g x) north
  have hd (x) (hx : x ∈ tube f '' U) : ContDiffAt ℝ ∞ d x := by
    obtain ⟨u, h, rfl⟩ := hx
    exact ((hg u h).norm ℝ (by rw [hi h]; exact hn h)).sub contDiffAt_const
  have hV (x) (hx : x ∈ tube f '' U) : ContDiffAt ℝ ∞ V x := by
    obtain ⟨u, h, rfl⟩ := hx
    have h' : g (tube f u) ≠ 0 := by rw [hi h]; exact hn h
    exact (((radial_smooth hf h').fderiv_right (by simp)).comp _ (hg u h)).clm_apply
      contDiffAt_const
  have he (s : Sphere2) : g (coords (f s)) = s := by rw [← tube_unit, hi (hs s.property)]
  have hz (x) (hx : x ∈ tube f '' U) : d x = 0 ↔ x ∈ S := by
    constructor
    · obtain ⟨u, h, rfl⟩ := hx
      intro h0
      rw [show d (tube f u) = ‖u‖ - 1 by simp [d, hi h], sub_eq_zero] at h0
      let s : Sphere2 := ⟨u, by simpa using h0⟩
      exact ⟨s, (tube_unit f s).symm⟩
    · rintro ⟨s, rfl⟩
      simp [d, he, norm_eq_of_mem_sphere]
  obtain ⟨φ, T, R, hφ, hT, ht, h0, hder, hR, hl, hfar⟩ :=
    global_defining hc hv hu hd hz hV
  refine ⟨φ, T, R, pole_data hf hφ hT h0 ?_ ?_, h0, hR, hl, hfar⟩
  · intro s
    rw [ht (show coords (f s) ∈ S from ⟨s, rfl⟩)]
    simp [V, he]
  · intro s
    obtain ⟨c, hcn, h⟩ := hder (coords (f s)) ⟨s, rfl⟩
    refine ⟨c, hcn, fun v => ?_⟩
    have h' : d ∘ tube f =ᶠ[𝓝 (s : Space3)] (fun x => ‖x‖ - 1) := by
      filter_upwards [ho.mem_nhds (hs s.property)] with x hx
      simp [d, hi hx]
    have hh := h'.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ ((hd _ (mem_image_of_mem _ (hs s.property))).differentiableAt (by simp))
      ((tube_smooth hf (ne_zero_of_mem_unit_sphere s)).differentiableAt (by simp)),
      fderiv_sub_const (f := norm), tube_unit] at hh
    rw [h, smul_apply, smul_eq_mul, ← hh, ContinuousLinearMap.comp_apply]

end MathlibExt.Geometry.OctahedralWinding
