/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Relativity.TimelikeRaychaudhuri
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Within-interval derivatives and the sharp timelike focusing deadline -/

open Bundle Set WantedExt.Physics
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- Translating the parameter of a geodesic gives its velocity as a Jacobi field: the
-- covariant acceleration vanishes and the curvature term has two equal arguments.
example (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) {s : Set ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c s) (hg : S.IsGeodesicVelocityCurveOn c s) :
    timelikeJacobiFieldOn S c (fun t ↦ (c t).snd) (fun _ ↦ 0) s := by
  refine ⟨hc, ?_, ?_⟩
  · exact (contMDiff_zeroSection ℝ (TangentSpace I)).comp_contMDiffOn
      ((contMDiff_proj (TangentSpace I)).comp_contMDiffOn hc)
  · intro t ht W hW
    refine ⟨?_, ?_⟩
    · simpa using hg.hasDerivWithinAt_g t ht W hW
    · simpa [CovariantDerivative.extendCurvature] using hasDerivWithinAt_const t s (0 : ℝ)

-- A zero displacement along a constant base curve cannot have a nonzero initial velocity,
-- even at the left endpoint where the definition takes only a right derivative.
example (S : Lorentzian.Spacetime I M) (x : M) (w : TangentSpace I x)
    (h : timelikeJacobiFieldOn S (fun _ ↦ (⟨x, 0⟩ : TangentBundle I M))
      (fun _ ↦ 0) (fun _ ↦ w) (Icc 0 1)) : w = 0 := by
  apply S.toLorentzianMetric.nondegenerate x w
  intro v
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hp := (h.2.2 0 h0 (FiberBundle.extend E v) (FiberBundle.mdifferentiableAt_extend I E v)).1
  have hd : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (S.g x w v) (Icc 0 1) 0 := by
    simpa using hp
  have hu := uniqueDiffOn_Icc zero_lt_one _ h0
  exact (hd.derivWithin hu).symm.trans ((hasDerivWithinAt_const 0 (Icc 0 1) (0 : ℝ)).derivWithin hu)

-- The regular congruence cannot include the deadline, even if Ricci nonnegativity is
-- known only along this integral curve, not for all timelike vectors in the spacetime.
example (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4)
    (U : Set M) (hU : IsOpen U) (u : (x : M) → TangentSpace I x)
    (hu : CMDiff[U] ∞ (T% u)) (hn : ∀ x ∈ U, S.g x (u x) (u x) = -1)
    (hf : ∀ x ∈ U, S.IsFutureTimelike x (u x)) (hg : ∀ x ∈ U, S.connection u x (u x) = 0)
    (hs : ∀ x ∈ U, ∀ v w, S.g x (S.connection u x v) w = S.g x (S.connection u x w) v)
    (e : (x : M) → Fin 3 → TangentSpace I x)
    (he : ∀ x ∈ U, (∀ i, S.g x (u x) (e x i) = 0) ∧
      ∀ i j, S.g x (e x i) (e x j) = if i = j then 1 else 0)
    (γ : ℝ → M) (s : Set ℝ) (ho : IsOpen s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (hm : ∀ t ∈ s, γ t ∈ U) (hv : ∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      (ContinuousLinearMap.toSpanSingleton ℝ (u (γ t))))
    (hR : ∀ t ∈ s, 0 ≤ S.ricci (γ t) (u (γ t)) (u (γ t))) (a : ℝ) :
    let θ₀ := LinearMap.trace ℝ _ (S.connection u (γ a)).toLinearMap
    θ₀ < 0 → ¬Icc a (a + 3 / |θ₀|) ⊆ s := by
  intro θ₀ hneg hinc
  have H := timelike_raychaudhuri_and_focusing S hdim U hU u hu hn hf hg hs e he
  have bound := (((H.2.1 γ s ho hγ hm hv).2 (Or.inr hR)).2 a (a + 3 / |θ₀|) hinc hneg)
  change a + 3 / |θ₀| - a < 3 / |θ₀| at bound
  rw [add_sub_cancel_left] at bound
  exact (lt_irrefl _) bound
