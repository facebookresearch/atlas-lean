/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import MathlibExt.Analysis.SpectralRadiusSummable

/-!
# Scaled powers on a generalized eigenspace

A strict modulus gap makes every component in a subdominant generalized eigenspace decay.
No diagonalizability assumption is needed, even on that eigenspace.
-/

public section

open Filter
open scoped Topology NNReal

namespace Module.End

/-- For an endomorphism `f` of a finite-dimensional complex normed space, and scalars `ν`, `τ`
with `‖ν‖ < ‖τ‖`, scaling `f ^ k` by `τ⁻¹ ^ k` gives convergence to zero on every vector in the
maximal generalized eigenspace at `ν`.

Sources: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM,
2011, §5.1, proof of Theorem 5.1 after (5.3); the single generalized eigenspace form follows
by restricting the operator. -/
theorem tendsto_scaled_pow_of_mem_maxGenEigenspace {E : Type*} [instNorm : NormedAddCommGroup E]
    [instSpace : NormedSpace ℂ E] [instFinite : FiniteDimensional ℂ E] (f : Module.End ℂ E)
    {ν τ : ℂ} (hlt : ‖ν‖ < ‖τ‖) {x : E} (hx : x ∈ f.maxGenEigenspace ν) :
    Tendsto (fun k : ℕ ↦ (τ⁻¹ ^ k) • (f ^ k) x) atTop (𝓝 0) := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  let S := f.maxGenEigenspace ν
  let y : S := ⟨x, hx⟩
  have hy : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  let instNontrivial : Nontrivial S := ⟨⟨y, 0, hy⟩⟩
  have hτ : τ ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
  have hinv : ∀ v ∈ S, f v ∈ S := mapsTo_maxGenEigenspace_of_comm (Commute.refl f) ν
  let g : Module.End ℂ S := τ⁻¹ • f.restrict hinv
  let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) S
  have hspec : ∀ z ∈ spectrum ℂ (e g), ‖z‖₊ < (1 : ℝ≥0) := by
    intro z hz
    rw [AlgEquiv.spectrum_eq] at hz
    obtain ⟨w, hw⟩ := (HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
    have hne : (w : E) ≠ 0 := fun he ↦ hw.2 (Subtype.ext he)
    have hzw : (τ⁻¹ : ℂ) • f (w : E) = z • (w : E) := congrArg Subtype.val hw.apply_eq_smul
    have hfw : f (w : E) = (τ * z) • (w : E) := by
      simpa [smul_smul, hτ] using congrArg (τ • ·) hzw
    have heq : τ * z = ν := by
      by_contra h
      have hmem := eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr hfw)
      have hb := (f.disjoint_genEigenspace h ⊤ ⊤).le_bot
        (show (w : E) ∈ f.maxGenEigenspace (τ * z) ⊓ f.maxGenEigenspace ν from ⟨hmem, w.property⟩)
      exact hne hb
    rw [← heq, norm_mul] at hlt
    change ‖z‖ < 1
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hτ)).mp (by simpa only [mul_one] using hlt)
  have hρ : spectralRadius ℂ (e g) < 1 :=
    spectrum.spectralRadius_lt_of_forall_lt _ fun z hz => by
      rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
      exact hspec z hz
  have hp := (summable_of_spectralRadius_lt_one (e g) hρ).tendsto_atTop_zero
  have happ : Continuous (fun L : S →L[ℂ] S ↦ ((L y : S) : E)) := by fun_prop
  have hlim := (happ.tendsto 0).comp hp
  change Tendsto (fun k : ℕ ↦ (((e g ^ k) y : S) : E)) atTop (𝓝 0) at hlim
  refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
  rw [← map_pow]
  change ((((τ⁻¹ • f.restrict hinv) ^ k) y : S) : E) = _
  rw [smul_pow]
  change (((τ⁻¹ ^ k • ((f.restrict hinv) ^ k) y : S)) : E) = _
  rw [Module.End.pow_restrict]
  rfl

end Module.End
