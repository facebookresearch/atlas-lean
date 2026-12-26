/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.NormNum

/-!
# A quotient with removable boundary singularities

Cancel the polynomial greatest common divisor before forming the quotient.
The inequality in the disk extends to its closure, so the reduced denominator
cannot vanish there. Equality on the circle persists by continuity at the finitely
many cancelled roots.
-/

public section

noncomputable section

open Set Filter Metric Polynomial
open scoped Topology

namespace MathlibExt.Analysis.RealRootedTrigPolynomialIntegral

/-- The parametrization of the unit circle has unit norm for every real angle. -/
lemma norm_circle (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by
  rw [norm_circleMap_zero, abs_one]

private lemma cancel_on_circle {A B G U V : ℂ[X]} (hg : G ≠ 0)
    (hA : G * U = A) (hB : G * V = B)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ = ‖B.eval z‖) (θ : ℝ) :
    ‖U.eval (circleMap 0 1 θ)‖ = ‖V.eval (circleMap 0 1 θ)‖ := by
  have hd : circleMap 0 1 θ * Complex.I ≠ 0 :=
    mul_ne_zero (norm_pos_iff.mp (by rw [norm_circle]; exact zero_lt_one)) Complex.I_ne_zero
  have ht := (hasDerivAt_circleMap 0 1 θ).tendsto_nhdsNE hd
  have hne : ∀ᶠ t in 𝓝[≠] θ, G.eval (circleMap 0 1 t) ≠ 0 :=
    ht.eventually ((eventually_eval_ne_zero_cofinite hg).filter_mono (nhdsNE_le_cofinite _))
  have he : (fun t => ‖U.eval (circleMap 0 1 t)‖) =ᶠ[𝓝[≠] θ]
      fun t => ‖V.eval (circleMap 0 1 t)‖ := by
    filter_upwards [hne] with t ht'
    have he' := hb _ (norm_circle t)
    rw [← hA, ← hB, eval_mul, eval_mul, norm_mul, norm_mul] at he'
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr ht') he'
  exact tendsto_nhds_unique_of_eventuallyEq
    ((U.continuous.comp (continuous_circleMap 0 1)).norm.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    ((V.continuous.comp (continuous_circleMap 0 1)).norm.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) he

/-- Suppose two polynomials have equal modulus on the circle, the first is
strictly smaller in the open disk and vanishes at zero. Cancelling their common
factors gives a quotient differentiable on the closed disk, including at common
boundary roots. The quotient fixes zero, has unit modulus on the circle and
recovers the first polynomial after multiplication by the second throughout
the closed disk. Derived here by continuity and coprimality. -/
theorem disk_quotient {A B : ℂ[X]} (ha : A.eval 0 = 0)
    (hi : ∀ z : ℂ, ‖z‖ < 1 → ‖A.eval z‖ < ‖B.eval z‖)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ = ‖B.eval z‖) :
    ∃ w : ℂ → ℂ, (∀ z, ‖z‖ ≤ 1 → DifferentiableAt ℂ w z) ∧ w 0 = 0 ∧
      (∀ θ, ‖w (circleMap 0 1 θ)‖ = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → A.eval z = B.eval z * w z := by
  have hb0 : B.eval 0 ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hi 0 (by simp)))
  have hb' : B ≠ 0 := fun h => hb0 (by rw [h, eval_zero])
  let G := GCDMonoid.gcd A B
  let U := A / G
  let V := B / G
  have hg : G ≠ 0 := gcd_ne_zero_of_right hb'
  have hA : G * U = A := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left A B)
  have hB : G * V = B := EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right A B)
  have hc : IsCoprime U V := isCoprime_div_gcd_div_gcd hb'
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖U.eval z‖ ≤ ‖V.eval z‖ := by
    intro z hz
    have h := hi z (by simpa [mem_ball] using hz)
    rw [← hA, ← hB, eval_mul, eval_mul, norm_mul, norm_mul] at h
    exact (lt_of_mul_lt_mul_left h (norm_nonneg _)).le
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : V.eval z ≠ 0 := by
    intro he
    have hz' : z ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      simpa [mem_closedBall] using hz
    have hle := le_on_closure hlt U.continuous.norm.continuousOn
      V.continuous.norm.continuousOn hz'
    rw [he, norm_zero] at hle
    have hu := norm_le_zero_iff.mp hle
    obtain ⟨p, q, h⟩ := hc
    have h' := congrArg (Polynomial.eval z) h
    simp [hu, he] at h'
  let w := fun z => U.eval z / V.eval z
  have hf (z : ℂ) (hz : ‖z‖ ≤ 1) : A.eval z = B.eval z * w z := by
    unfold w
    rw [← hA, ← hB, eval_mul, eval_mul, mul_assoc, mul_comm (V.eval z),
      div_mul_cancel₀ _ (hn z hz)]
  refine ⟨w, fun z hz => U.differentiableAt.div V.differentiableAt (hn z hz), ?_, ?_, hf⟩
  · exact (mul_eq_zero.mp ((hf 0 (by simp)).symm.trans ha)).resolve_left hb0
  · intro θ
    unfold w
    rw [norm_div, cancel_on_circle hg hA hB hb, div_self
      (norm_ne_zero_iff.mpr (hn _ (norm_circle θ).le))]

end MathlibExt.Analysis.RealRootedTrigPolynomialIntegral
