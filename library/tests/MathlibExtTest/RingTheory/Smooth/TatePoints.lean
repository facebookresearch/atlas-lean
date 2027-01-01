/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Smooth.TatePoints
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Tests for points of smooth algebras in complete Tate rings
-/

open MvPolynomial Topology

namespace MathlibExtTest.RingTheory.Smooth.TatePoints

/-- The affine line over `ℚ` in the Tate ring `ℚ_[p] × ℚ_[p]`: a point that agrees with the origin
modulo the kernel of the second projection, but differs from it. -/
example (p : ℕ) [Fact p.Prime] :
    ∃ φ : MvPolynomial Unit ℚ →ₐ[ℚ] ℚ_[p] × ℚ_[p], (φ (X ())).1 ≠ 0 ∧ (φ (X ())).2 = 0 := by
  let B₀ : Subring (ℚ_[p] × ℚ_[p]) := (PadicInt.subring p).prod (PadicInt.subring p)
  have hB₀ (b : ℚ_[p] × ℚ_[p]) : b ∈ B₀ ↔ ‖b‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    rfl
  have ho : IsOpen (B₀ : Set (ℚ_[p] × ℚ_[p])) := by
    have h : IsOpen (PadicInt.subring p : Set ℚ_[p]) := by
      convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
      ext x
      rw [mem_closedBall_zero_iff]
      rfl
    exact h.prod h
  have hb (U : Set (ℚ_[p] × ℚ_[p])) (hU : U ∈ 𝓝 0) :
      ∃ V ∈ 𝓝 (0 : ℚ_[p] × ℚ_[p]), ∀ v ∈ V, ∀ b ∈ B₀, v * b ∈ U := by
    obtain ⟨r, hr, hU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, fun v hv b hb ↦ hU ?_⟩
    rw [mem_ball_zero_iff] at hv ⊢
    calc ‖v * b‖ ≤ ‖v‖ * ‖b‖ := norm_mul_le v b
      _ ≤ ‖v‖ := mul_le_of_le_one_right (norm_nonneg v) ((hB₀ b).1 hb)
      _ < r := hv
  have hp : (p : ℚ_[p]) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have hunit : IsUnit ((p, p) : ℚ_[p] × ℚ_[p]) := Prod.isUnit_iff.2 ⟨hp.isUnit, hp.isUnit⟩
  have hnil : IsTopologicallyNilpotent ((p, p) : ℚ_[p] × ℚ_[p]) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [Prod.norm_def, max_self]
      exact Padic.norm_p_lt_one)
  have hε : RingHom.ker (aeval 0 : MvPolynomial Unit ℚ →ₐ[ℚ] ℚ) ≠ ⊥ := fun h ↦ by
    have : (X () : MvPolynomial Unit ℚ) ∈ RingHom.ker (aeval 0 : MvPolynomial Unit ℚ →ₐ[ℚ] ℚ) :=
      aeval_X _ _
    rw [h, Ideal.mem_bot] at this
    exact X_ne_zero () this
  have hK : RingHom.ker (RingHom.snd ℚ_[p] ℚ_[p]) ≠ ⊥ := fun h ↦ by
    have : ((1, 0) : ℚ_[p] × ℚ_[p]) ∈ RingHom.ker (RingHom.snd ℚ_[p] ℚ_[p]) := rfl
    rw [h, Ideal.mem_bot, Prod.mk_eq_zero] at this
    exact one_ne_zero this.1
  have : Algebra.Smooth ℚ (MvPolynomial Unit ℚ) := {}
  obtain ⟨φ, hφ, h⟩ := Algebra.Smooth.exists_algHom_ne_of_ideal_ne_bot ho hb hunit hnil _ hε _ hK
  have h₂ : (φ (X ())).2 = 0 := by simpa using h (X ())
  refine ⟨φ, fun h₁ ↦ hφ (algHom_ext fun _ ↦ Prod.ext ?_ ?_), h₂⟩
  · simpa using h₁
  · simpa using h₂

/-- A rational point with zero kernel has no such neighbours: a field has only one point in each of
its algebras. -/
example {E B : Type*} [Field E] [CommRing B] [Algebra E B] (φ : E →ₐ[E] B) :
    φ = (Algebra.ofId E B).comp (AlgHom.id E E) :=
  Subsingleton.elim _ _

end MathlibExtTest.RingTheory.Smooth.TatePoints
