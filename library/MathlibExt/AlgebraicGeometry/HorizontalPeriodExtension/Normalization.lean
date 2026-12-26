/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Descent
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Pivot
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Frames normalized by a nonzero minor

A fixed tuple of functionals with nonzero determinant selects a frame
on which its matrix is the identity. Every other sample determinant on
this frame is a ratio of determinants on the original frame.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "P₀" => nhdsWithin (0 : ℂ) {0}ᶜ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {k : ℕ} {U : Submodule ℂ F} {s u : Fin k → F} {l : Fin k → F →L[ℂ] ℂ}

/-- In finite dimension, a sample determinant nonzero on one frame is nonzero on every frame
for the same space of the same size. -/
theorem IsFrame.det_ne (hs : IsFrame U s) (hu : IsFrame U u)
    (h : (samples s l).det ≠ 0) : (samples u l).det ≠ 0 := by
  obtain ⟨A, ha, rfl⟩ := hs.transition hu
  rw [samples_combine, Matrix.det_mul]
  exact mul_ne_zero ha h

/-- In finite dimension the ratio of two sample determinants is independent of the frame for
a given space, including the convention of division by zero in the field. -/
theorem IsFrame.det_ratio (hs : IsFrame U s) (hu : IsFrame U u)
    (m l : Fin k → F →L[ℂ] ℂ) :
    (samples s m).det / (samples s l).det = (samples u m).det / (samples u l).det := by
  obtain ⟨A, ha, rfl⟩ := hs.transition hu
  rw [samples_combine, samples_combine, Matrix.det_mul, Matrix.det_mul, mul_div_mul_left _ _ ha]

/-- In finite dimension a frame with nonzero sample determinant can be normalized so that the
sampling functionals are dual, by `Matrix.nonsing_inv_mul`. -/
theorem IsFrame.normalize (hs : IsFrame U s) (h : (samples s l).det ≠ 0) :
    ∃ v : Fin k → F, IsFrame U v ∧ IsDual v l := by
  let A := (samples s l)⁻¹
  have hv : IsDual (combine A s) l := by
    rw [isDual_iff_samples, samples_combine]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
  refine ⟨_, ⟨hv.independent, Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩, hv⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact U.sum_mem fun i _ => U.smul_mem (A j i) (hs.mem i)
  rw [finrank_span_eq_card hv.independent, hs.finrank]

variable {ι : Type*}

omit [FiniteDimensional ℂ F] in
/-- On a frame normalized by a tuple of functionals, replacing just the
`i`th functional gives its new value on the `i`th vector as determinant,
by `Matrix.cramer_one`. -/
theorem IsDual.replacement {d : ι → F →L[ℂ] ℂ} {a : Fin k → ι} (h : IsDual s (d ∘ a))
    (i : Fin k) (j : ι) :
    (samples s (d ∘ Function.update a i j)).det = d j (s i) := by
  have he : samples s (d ∘ Function.update a i j) =
      (1 : Matrix (Fin k) (Fin k) ℂ).updateCol i (fun u => d j (s u)) := by
    ext u v
    rw [Matrix.updateCol_apply, ← isDual_iff_samples.mp h]
    by_cases hv : v = i
    · simp [samples, hv]
    simp [samples, hv]
  rw [he, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

/-- In finite dimension, ratios of sample determinants on an arbitrary local choice of frames
are complex differentiable at points admitting an analytic frame with nonvanishing
denominator. Apply `DifferentiableAt.matrix_det` in that frame. -/
theorem sample_ratio_differentiable {V : ℂ → Submodule ℂ F} {z : ℂ}
    (hv : FramedAt k V z) {v : ℂ → Fin k → F}
    (hs : ∀ᶠ t in nhds z, IsFrame (V t) (v t))
    (hn : (samples (v z) l).det ≠ 0) (m : Fin k → F →L[ℂ] ℂ) :
    DifferentiableAt ℂ (fun t => (samples (v t) m).det / (samples (v t) l).det) z := by
  obtain ⟨s, ds, he⟩ := hv
  have d (a : Fin k → F →L[ℂ] ℂ) :
      DifferentiableAt ℂ (fun t => (samples (fun i => s i t) a).det) z :=
    DifferentiableAt.matrix_det (A := fun t => samples (fun i => s i t) a)
      fun i j => (a j).differentiableAt.comp z (ds i).differentiableAt
  have dn := hs.self_of_nhds.det_ne he.self_of_nhds hn
  apply ((d m).div (d l) dn).congr_of_eventuallyEq
  filter_upwards [hs, he] with t ht ht' using ht.det_ratio ht' _ _

/-- In finite dimension suppose an analytic frame exists locally near every point of a
punctured neighborhood. Assume there is a pivot tuple such that at each such point some frame
has nonzero pivot minor and all ratios of sample determinants to this minor are bounded by a
common inverse power of the parameter norm. Then some possibly different pivot gives
normalized frames whose sample determinants have simultaneous analytic extensions at zero.
-/
theorem pivot_frame {V : ℂ → Submodule ℂ F} (hv : ∀ᶠ t in P₀, FramedAt k V t)
    (d : ι → F →L[ℂ] ℂ) {a : Fin k → ι} {m : ℕ}
    (hb : ∀ᶠ t in P₀, ∃ v : Fin k → F, IsFrame (V t) v ∧ (samples v (d ∘ a)).det ≠ 0 ∧
      ∀ b : Fin k → ι, ‖t ^ m * (samples v (d ∘ b)).det‖ ≤ ‖(samples v (d ∘ a)).det‖) :
    ∃ (b : Fin k → ι) (g : (Fin k → ι) → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) 0) ∧
      ∀ᶠ t in P₀, ∃ u : Fin k → F, IsFrame (V t) u ∧ IsDual u (d ∘ b) ∧
        ∀ i, (samples u (d ∘ i)).det = g i t := by
  let v t := Classical.epsilon (IsFrame (V t) : (Fin k → F) → Prop)
  have hs : ∀ᶠ t in P₀, IsFrame (V t) (v t) := by
    filter_upwards [hb] with t ht
    obtain ⟨u, hu, _⟩ := ht
    exact Classical.epsilon_spec ⟨u, hu⟩
  let f (i : Fin k → ι) (t : ℂ) := (samples (v t) (d ∘ i)).det / (samples (v t) (d ∘ a)).det
  have hn : ∀ᶠ t in P₀, (samples (v t) (d ∘ a)).det ≠ 0 := by
    filter_upwards [hs, hb] with t ht h
    obtain ⟨u, hu, hn, _⟩ := h
    exact hu.det_ne ht hn
  have ha : ∀ᶠ t in P₀, f a t = 1 := hn.mono fun _ ht => div_self ht
  have df (i) : ∀ᶠ t in P₀, DifferentiableAt ℂ (f i) t := by
    filter_upwards [hv, hn, eventually_eventually_nhdsWithin.mpr hs, self_mem_nhdsWithin]
      with t hvt hnt hst ht
    rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds ht)] at hst
    exact sample_ratio_differentiable hvt hst hnt _
  have hle : ∀ᶠ t in P₀, ∀ i, ‖t ^ m * f i t‖ ≤ 1 := by
    filter_upwards [hs, hb] with t ht h
    obtain ⟨s, h₁, h₂, h₃⟩ := h
    intro i
    rw [show f i t = _ from ht.det_ratio h₁ (d ∘ i) (d ∘ a), ← mul_div_assoc, norm_div,
      div_le_one (norm_pos_iff.mpr h₂)]
    exact h₃ i
  obtain ⟨b, g, dg, he⟩ := analytic_pivot ha df hle
  refine ⟨b, g, dg, ?_⟩
  filter_upwards [hs, he, hn] with t ht ht' hnt
  have hne : (samples (v t) (d ∘ b)).det ≠ 0 := fun h =>
    ht'.1 (by simp [f, h])
  obtain ⟨u, hu, hdual⟩ := ht.normalize hne
  refine ⟨u, hu, hdual, fun i => ?_⟩
  have heq := hu.det_ratio ht (d ∘ i) (d ∘ b)
  rw [isDual_iff_samples.mp hdual, Matrix.det_one, div_one] at heq
  rw [heq, ht'.2]
  exact (div_div_div_cancel_right₀ hnt _ _).symm

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
