/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Poincaré lemma for 1-forms on star-convex open sets

As in Mathlib, a `1`-form is a map `ω : E → E →L[𝕜] F`, and it is closed when its derivative is
symmetric, `fderiv ℝ ω a x y = fderiv ℝ ω a y x`. Mathlib proves that if `F` is complete and `ω`
is real-differentiable with symmetric derivative on an open convex set, then `ω` is exact there
(`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`). Here we extend this to open sets that
are star-convex about a point `c`.

For the radial construction and for exactness, let `F` be complete and let `ω` be
real-differentiable on `s` with symmetric derivative there; then its segment integral from `c`,
`b ↦ ∫ᶜ x in Path.segment c b, ω x`, that is, `b ↦ ∫ t in 0..1, ω (c + t • (b - c)) (b - c)`,
is a potential on `s`. Neither hypothesis follows from the symmetry of `fderiv ℝ ω`: Mathlib's
integral into an incomplete space is zero, and `fderiv` is zero where `ω` is not differentiable.

To differentiate the radial potential at `b`, note that the segment from `c` to `b` is a compact
subset of the open set `s`, so some `δ`-thickening of it lies in `s`; for `b'` within `δ` of `b`,
the triangle with vertices `c`, `b`, `b'` is then a convex subset of `s`, and Mathlib's
additivity of segment integrals of closed forms on convex sets applies to it.

## Main results

In the existence results below, `F` is complete and `ω` is real-differentiable on the open set
(of class `Cⁿ`, `n ≥ 1`, or `C¹` where stated); the uniqueness results need neither assumption.

* `StarConvex.hasFDerivAt_curveIntegral_segment_of_fderiv_symmetric`,
  `StarConvex.hasFDerivAt_integral_lineMap_of_fderiv_symmetric`: the radial potential has
  derivative `ω`.
* `StarConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric`: a real-differentiable closed
  `1`-form with values in a complete space on an open star-convex set is exact.
* `StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`: a `Cⁿ` closed real
  `1`-form, `n ≥ 1`, has a `Cⁿ⁺¹` potential.
* `StarConvex.exists_forall_hasFDerivAt_iff_fderiv_symmetric`: for a `C¹` real `1`-form on an
  open star-convex set, exact and closed are equivalent.
* `IsOpen.exists_eqOn_add_of_hasFDerivAt`, `StarConvex.exists_eqOn_add_of_hasFDerivAt`: two
  potentials differ by a constant on a preconnected open set, in particular on an open
  star-convex set.
* `IsOpen.exists_mem_nhds_forall_hasFDerivAt_of_fderiv_symmetric`: a real-differentiable closed
  `1`-form on an open set is exact near every point.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem 11.49 and
  Corollary 11.50, and Proposition 11.44 for the converse direction (the case of covector
  fields on open subsets of a vector space).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace StarConvex

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {c b : E} {s : Set E} {ω : E → E →L[𝕜] F}

/-- Near a point `b` of an open set `s` that is star-convex about `c`, the segment integrals of a
closed `1`-form from `c` are additive: `∫ᶜ [c, b] ω + ∫ᶜ [b, b'] ω = ∫ᶜ [c, b'] ω` for `b'`
close to `b`. -/
private theorem eventually_curveIntegral_segment_add_eq (hs : StarConvex ℝ c s) (hso : IsOpen s)
    (hω : DifferentiableOn ℝ ω s) (hdω : ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x)
    (hb : b ∈ s) :
    ∀ᶠ b' in 𝓝 b, (∫ᶜ x in .segment c b, ω x) + ∫ᶜ x in .segment b b', ω x =
      ∫ᶜ x in .segment c b', ω x := by
  have hcomp : IsCompact (segment ℝ c b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  obtain ⟨δ, hδ, hδs⟩ := hcomp.exists_thickening_subset_open hso (hs.segment_subset hb)
  filter_upwards [ball_mem_nhds b hδ] with b' hb'
  set T : Set E := convexHull ℝ {c, b, b'}
  have hTs : T ⊆ s := by
    refine (convexHull_min ?_ ((convex_segment c b).thickening δ)).trans hδs
    rintro x (rfl | rfl | rfl)
    · exact self_subset_thickening hδ _ (left_mem_segment ℝ x b)
    · exact self_subset_thickening hδ _ (right_mem_segment ℝ c x)
    · exact mem_thickening_iff.mpr ⟨b, right_mem_segment ℝ c b, hb'⟩
  have hmem : ∀ x ∈ ({c, b, b'} : Set E), x ∈ T := fun x hx ↦ subset_convexHull ℝ _ hx
  exact (convex_convexHull ℝ _).curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    (dω := fderiv ℝ ω)
    (fun x hx ↦ ((hω x (hTs hx)).differentiableAt (hso.mem_nhds (hTs hx))).hasFDerivAt
      |>.hasFDerivWithinAt)
    (fun a ha x _ y _ ↦ hdω a (hTs ha) x y) (hmem c (by simp)) (hmem b (by simp))
    (hmem b' (by simp))

variable [CompleteSpace F]

/-- **The radial potential of a closed `1`-form.** Let `s` be an open set, star-convex about
`c`, and let `ω : E → E →L[𝕜] F` (with `F` complete) be differentiable on `s` with symmetric
derivative, `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Then at every `b ∈ s` the map
`z ↦ ∫ᶜ x in Path.segment c z, ω x` has derivative `ω b`. -/
theorem hasFDerivAt_curveIntegral_segment_of_fderiv_symmetric (hs : StarConvex ℝ c s)
    (hso : IsOpen s) (hω : DifferentiableOn ℝ ω s)
    (hdω : ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) (hb : b ∈ s) :
    HasFDerivAt (∫ᶜ x in .segment c ·, ω x) (ω b) b := by
  have hcont : ∀ᶠ z in 𝓝 b, ContinuousAt ω z := by
    filter_upwards [hso.mem_nhds hb] with z hz
    exact (hω.differentiableAt (hso.mem_nhds hz)).continuousAt
  exact ((HasFDerivAt.curveIntegral_segment_source' hcont).const_add
    (∫ᶜ x in .segment c b, ω x)).congr_of_eventuallyEq
    ((eventually_curveIntegral_segment_add_eq hs hso hω hdω hb).mono fun _ h ↦ h.symm)

/-- **The radial potential of a closed `1`-form, integral form.** Let `s` be an open set,
star-convex about `c`, and let `ω : E → E →L[𝕜] F` (with `F` complete) be differentiable on `s`
with symmetric derivative, `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Then at every
`b ∈ s` the map `z ↦ ∫ t in 0..1, ω (AffineMap.lineMap c z t) (z - c)` has derivative `ω b`. -/
theorem hasFDerivAt_integral_lineMap_of_fderiv_symmetric (hs : StarConvex ℝ c s)
    (hso : IsOpen s) (hω : DifferentiableOn ℝ ω s)
    (hdω : ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) (hb : b ∈ s) :
    HasFDerivAt (fun z ↦ ∫ t in (0 : ℝ)..1, ω (AffineMap.lineMap c z t) (z - c)) (ω b) b := by
  have h := hs.hasFDerivAt_curveIntegral_segment_of_fderiv_symmetric hso hω hdω hb
  simp only [curveIntegral_segment] at h
  exact h

/-- **Poincaré lemma for `1`-forms on star-convex open sets.** Let `s` be an open set,
star-convex about some point, and let `ω : E → E →L[𝕜] F` (with `F` complete) be differentiable
on `s` with symmetric derivative, `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Then there is
`f : E → F` with derivative `ω a` at every `a ∈ s`. -/
theorem exists_forall_hasFDerivAt_of_fderiv_symmetric (hs : StarConvex ℝ c s) (hso : IsOpen s)
    (hω : DifferentiableOn ℝ ω s) (hdω : ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : E → F, ∀ a ∈ s, HasFDerivAt f (ω a) a :=
  ⟨_, fun _ ha ↦ hs.hasFDerivAt_curveIntegral_segment_of_fderiv_symmetric hso hω hdω ha⟩

end StarConvex

/-- **Uniqueness of potentials.** On a preconnected open set `s`, two maps `f g : E → F` with the
same derivative `ω a` at every `a ∈ s` differ by a constant on `s`. -/
theorem IsOpen.exists_eqOn_add_of_hasFDerivAt [NormedSpace ℝ E] {s : Set E} {ω : E → E →L[𝕜] F}
    (hso : IsOpen s) (hs : IsPreconnected s) {f g : E → F} (hf : ∀ a ∈ s, HasFDerivAt f (ω a) a)
    (hg : ∀ a ∈ s, HasFDerivAt g (ω a) a) : ∃ C : F, s.EqOn f (g · + C) := by
  refine hso.exists_eq_add_of_fderiv_eq hs
    (fun a ha ↦ (hf a ha).differentiableAt.differentiableWithinAt)
    (fun a ha ↦ (hg a ha).differentiableAt.differentiableWithinAt) fun a ha ↦ ?_
  rw [(hf a ha).fderiv, (hg a ha).fderiv]

/-- **Uniqueness of potentials on star-convex sets.** On an open set `s` that is star-convex about
some point, two maps `f g : E → F` with the same derivative `ω a` at every `a ∈ s` differ by a
constant on `s`. -/
theorem StarConvex.exists_eqOn_add_of_hasFDerivAt [NormedSpace ℝ E] {c : E} {s : Set E}
    {ω : E → E →L[𝕜] F} (hs : StarConvex ℝ c s) (hso : IsOpen s) {f g : E → F}
    (hf : ∀ a ∈ s, HasFDerivAt f (ω a) a) (hg : ∀ a ∈ s, HasFDerivAt g (ω a) a) :
    ∃ C : F, s.EqOn f (g · + C) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h ↦ h.elim⟩
  exact hso.exists_eqOn_add_of_hasFDerivAt
    (hs.isPathConnected (hs.mem hne)).isConnected.isPreconnected hf hg

/-- **Local exactness of closed `1`-forms.** Let `s` be open and let `ω : E → E →L[𝕜] F` (with
`F` complete) be differentiable on `s` with symmetric derivative,
`fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Then every `x ∈ s` has a neighbourhood
`t ⊆ s` on which `ω` has a potential: some `f : E → F` has derivative `ω a` at every `a ∈ t`. -/
theorem IsOpen.exists_mem_nhds_forall_hasFDerivAt_of_fderiv_symmetric [NormedSpace ℝ E]
    [NormedSpace ℝ F] [CompleteSpace F] {s : Set E} {ω : E → E →L[𝕜] F} (hso : IsOpen s)
    (hω : DifferentiableOn ℝ ω s) (hdω : ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x)
    {x : E} (hx : x ∈ s) :
    ∃ t ∈ 𝓝 x, t ⊆ s ∧ ∃ f : E → F, ∀ a ∈ t, HasFDerivAt f (ω a) a := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hso x hx
  obtain ⟨f, hf⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (hω.mono hrs) fun a ha ↦ hdω a (hrs ha)
  exact ⟨ball x r, ball_mem_nhds x hr, hrs, f, hf⟩

section Real

namespace StarConvex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {c : E} {s : Set E} {ω : E → E →L[ℝ] F}

/-- **Smooth potentials.** Let `s` be an open set, star-convex about some point, and let
`ω : E → E →L[ℝ] F` (with `F` complete) be `Cⁿ` on `s` for some `n ≥ 1`, `n ∈ ℕ∞`, with
symmetric derivative, `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Then there is a
`Cⁿ⁺¹` map `f : E → F` on `s` with derivative `ω a` at every `a ∈ s`. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric (hs : StarConvex ℝ c s)
    (hso : IsOpen s) {n : ℕ∞} (hn : 1 ≤ n) (hω : ContDiffOn ℝ n ω s)
    (hdω : ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : E → F, ContDiffOn ℝ (n + 1) f s ∧ ∀ a ∈ s, HasFDerivAt f (ω a) a := by
  obtain ⟨f, hf⟩ := hs.exists_forall_hasFDerivAt_of_fderiv_symmetric hso
    (hω.differentiableOn (by exact_mod_cast Order.one_le_iff_ne_zero.mp hn)) hdω
  refine ⟨f, ?_, hf⟩
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hso]
  refine ⟨fun a ha ↦ (hf a ha).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hω.congr fun a ha ↦ (hf a ha).fderiv

/-- **Closed and exact `1`-forms.** Let `s` be an open set, star-convex about some point, and let
`ω : E → E →L[ℝ] F` (with `F` complete) be `C¹` on `s`. Then some `f : E → F` has derivative
`ω a` at every `a ∈ s` if and only if `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for all `a ∈ s` and
all `x y : E`. -/
theorem exists_forall_hasFDerivAt_iff_fderiv_symmetric (hs : StarConvex ℝ c s) (hso : IsOpen s)
    (hω : ContDiffOn ℝ 1 ω s) :
    (∃ f : E → F, ∀ a ∈ s, HasFDerivAt f (ω a) a) ↔
      ∀ a ∈ s, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x := by
  refine ⟨fun ⟨f, hf⟩ a ha x y ↦ ?_, fun hdω ↦
    hs.exists_forall_hasFDerivAt_of_fderiv_symmetric hso (hω.differentiableOn one_ne_zero) hdω⟩
  have hf2 : ContDiffOn ℝ 2 f s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hso]
    exact ⟨fun a ha ↦ (hf a ha).differentiableAt.differentiableWithinAt, by simp,
      hω.congr fun a ha ↦ (hf a ha).fderiv⟩
  have hsymm := (hf2.contDiffAt (hso.mem_nhds ha)).isSymmSndFDerivAt (by simp) x y
  have heq : fderiv ℝ f =ᶠ[𝓝 a] ω := by
    filter_upwards [hso.mem_nhds ha] with z hz
    exact (hf z hz).fderiv
  rwa [heq.fderiv_eq] at hsymm

end StarConvex

end Real
