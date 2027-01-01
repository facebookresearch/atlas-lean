/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BourgainSpace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Bourgain spaces: a nonzero element, and restrictions to intervals of time -/

open MeasureTheory MathlibExt.Analysis.BourgainSpaceWanted
open scoped FourierTransform

-- In the Euclidean component, the norm of the restriction of `v` to a nonempty open or closed
-- interval `I` is at most the norm of `v`, by the infimum formula of the specification.
example (d : ℕ) (s b : ℝ) (hE : Spatial d → ℝ) (hEc : Continuous hE) (hT : (Fin d → ℤ) → ℝ)
    (hTc : Continuous hT) (I : Set ℝ) (hI : I.Nonempty) (hc : I.OrdConnected)
    (ho : IsOpen I ∨ IsClosed I) (v : (bourgainSpace d s b hE hEc hT hTc).1.1.globalSpace) :
    ‖(Submodule.Quotient.mk v : (bourgainSpace d s b hE hEc hT hTc).1.1.globalSpace ⧸
        ((bourgainSpace d s b hE hEc hT hTc).1.1.vanishing I).toSubmodule)‖ ≤ ‖v‖ := by
  rw [((bourgainSpace d s b hE hEc hT hTc).1.2.2.2.2 I hI hc ho).2]
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨w, -, rfl⟩
    exact norm_nonneg w
  · exact ⟨v, rfl, rfl⟩

-- In the torus component, a core function that vanishes at every time of `I` has zero
-- restriction to `I`.
example (d : ℕ) (s b : ℝ) (hE : Spatial d → ℝ) (hEc : Continuous hE) (hT : (Fin d → ℤ) → ℝ)
    (hTc : Continuous hT) (I : Set ℝ) (hI : I.Nonempty) (hc : I.OrdConnected)
    (ho : IsOpen I ∨ IsClosed I) (u : Core d)
    (hu : MemLp (weightedFourier s b hT
      (fun ξ => ‖(WithLp.toLp 2 (fun i => (ξ i : ℝ)) : Spatial d)‖) (torusFourier d u)) 2
      ((volume : Measure ℝ).prod Measure.count))
    (v : (bourgainSpace d s b hE hEc hT hTc).2.1.globalSpace)
    (hv : (v : Lp ℂ 2 ((volume : Measure ℝ).prod Measure.count)) = hu.toLp _)
    (hvan : ∀ t ∈ I, ∀ x, torusCore d u t x = 0) :
    (Submodule.Quotient.mk v : (bourgainSpace d s b hE hEc hT hTc).2.1.globalSpace ⧸
        ((bourgainSpace d s b hE hEc hT hTc).2.1.vanishing I).toSubmodule) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, ((bourgainSpace d s b hE hEc hT hTc).2.2.2.2.2 I hI hc ho).1]
  exact subset_closure (Submodule.subset_span ⟨u, hu, hv, hvan⟩)

-- Time and space together, as a linear equivalence `ℝ × ℝ^d ≃ ℝ^(d+1)`.
private noncomputable def spacetimeEquiv (d : ℕ) : (ℝ × Spatial d) ≃L[ℝ] Spatial (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => spacetimePoint d z.1 z.2
      invFun := fun y => (y 0, WithLp.toLp 2 (fun i => y i.succ))
      map_add' := fun z z' => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [spacetimePoint]
      map_smul' := fun c z => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [spacetimePoint]
      left_inv := fun z => by
        obtain ⟨t, x⟩ := z
        simp [spacetimePoint]
      right_inv := fun y => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [spacetimePoint] }

-- A nonzero Schwartz function of time and space: a smooth bump with value `1` at the origin.
private theorem exists_core_ne_zero (d : ℕ) : ∃ u : Core d, u ≠ 0 := by
  obtain ⟨φ, -, hc, hφ, -, h0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : Spatial (d + 1))) Filter.univ_mem
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  refine ⟨hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ), fun h => ?_⟩
  have := congrArg (fun f : Core d => f 0) h
  simp [h0] at this

-- Non-vacuity: for `s = b = 0` the Euclidean global space has a nonzero element.
example (d : ℕ) (hE : Spatial d → ℝ) (hEc : Continuous hE) (hT : (Fin d → ℤ) → ℝ)
    (hTc : Continuous hT) :
    ∃ v ∈ (bourgainSpace d 0 0 hE hEc hT hTc).1.1.globalSpace, v ≠ 0 := by
  obtain ⟨u, hu0⟩ := exists_core_ne_zero d
  have hFu : 𝓕 u ≠ 0 := fun h => hu0 (by
    simpa [h] using (FourierPair.fourierInv_fourier_eq (F := Core d) u).symm)
  set ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spacetimeEquiv d) (𝓕 u)
  have hψ : weightedFourier 0 0 hE (fun ξ => ‖ξ‖) (euclideanFourier d u) = ψ := by
    funext z
    simp [weightedFourier, ψ, euclideanFourier, spacetimeEquiv]
  have hmem : MemLp (weightedFourier 0 0 hE (fun ξ => ‖ξ‖) (euclideanFourier d u)) 2
      ((volume : Measure ℝ).prod (volume : Measure (Spatial d))) := by
    rw [hψ]
    exact ψ.memLp 2 _
  refine ⟨hmem.toLp _, ?_, fun h => hFu ?_⟩
  · rw [(bourgainSpace d 0 0 hE hEc hT hTc).1.2.1]
    exact subset_closure (Submodule.subset_span ⟨u, hmem, rfl⟩)
  · rw [Lp.eq_zero_iff_ae_eq_zero] at h
    have hae := (hmem.coeFn_toLp).symm.trans h
    rw [hψ, Continuous.ae_eq_iff_eq _ ψ.continuous continuous_zero] at hae
    ext y
    have := congrFun hae ((spacetimeEquiv d).symm y)
    simpa [ψ] using this
