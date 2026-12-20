/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import MathlibExt.Quantum.BellCorrelation
import Mathlib.Tactic.NormNum

/-!
# Bell's three-setting inequality

The correlations in Bell's 1964 inequality are expectations of products of local responses to a
shared hidden variable. The singlet correlation is taken to be the negative real inner product;
no derivation of the singlet law from quantum mechanics is needed for the contradiction.

## References

* J. S. Bell, *On the Einstein Podolsky Rosen paradox*, Physics Physique Fizika 1 (1964),
  195–200, https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195, §§II, IV, equations (2), (3),
  and (15) (not read; unverified).
-/

open MeasureTheory InnerProductGeometry

namespace Bell1964

/-- Spin-measurement settings: the unit sphere in real three-dimensional Euclidean space. -/
public abbrev Direction := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- For unit spin directions `a` and `b`, the singlet correlation is the negative of their
real inner product. In particular, coincident directions have correlation `-1`. -/
@[expose] public noncomputable def singlet (a b : Direction) : ℝ := -inner ℝ a.val b.val

private theorem norm_direction (a : Direction) : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.prop

private theorem singlet_values {a b c : Direction} (hab : angle a.val b.val = Real.pi / 3)
    (hbc : angle b.val c.val = Real.pi / 3) (hac : angle a.val c.val = 2 * Real.pi / 3) :
    |singlet a b - singlet a c| = 1 ∧ 1 + singlet b c = 1 / 2 := by
  have dot (x y : Direction) :=
    inner_eq_cos_angle_of_norm_eq_one (norm_direction x) (norm_direction y)
  simp only [singlet, dot, hab, hbc, hac, Real.cos_pi_div_three]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private noncomputable def planar (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ, Real.sin θ, 0]

private theorem planar_inner (θ φ : ℝ) : inner ℝ (planar θ) (planar φ) = Real.cos (θ - φ) := by
  simp [planar, PiLp.inner_apply, Fin.sum_univ_succ, Real.cos_sub, mul_comm]

private theorem norm_planar (θ : ℝ) : ‖planar θ‖ = 1 := by
  have h := planar_inner θ θ
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  nlinarith [norm_nonneg (planar θ)]

private theorem angle_planar {θ φ : ℝ} (h₀ : 0 ≤ θ - φ) (hπ : θ - φ ≤ Real.pi) :
    angle (planar θ) (planar φ) = θ - φ := by
  simp [angle, planar_inner, norm_planar, Real.arccos_cos h₀ hπ]

private theorem planar_witness : ∃ a b c : Direction,
    a.val 2 = 0 ∧ b.val 2 = 0 ∧ c.val 2 = 0 ∧ angle a.val b.val = Real.pi / 3 ∧
    angle b.val c.val = Real.pi / 3 ∧ angle a.val c.val = 2 * Real.pi / 3 ∧
    1 + singlet b c < |singlet a b - singlet a c| := by
  let dir (θ : ℝ) : Direction := ⟨planar θ, mem_sphere_zero_iff_norm.mpr (norm_planar θ)⟩
  have hp := Real.pi_pos
  have hab : angle (dir (2 * Real.pi / 3)).val (dir (Real.pi / 3)).val = Real.pi / 3 := by
    rw [angle_planar (by linarith) (by linarith)]
    ring
  have hbc : angle (dir (Real.pi / 3)).val (dir 0).val = Real.pi / 3 := by
    rw [angle_planar (by linarith) (by linarith), sub_zero]
  have hac : angle (dir (2 * Real.pi / 3)).val (dir 0).val = 2 * Real.pi / 3 := by
    rw [angle_planar (by linarith) (by linarith), sub_zero]
  refine ⟨_, _, _, rfl, rfl, rfl, hab, hbc, hac, ?_⟩
  obtain ⟨hl, hr⟩ := singlet_values hab hbc hac
  rw [hl, hr]
  norm_num

universe u

/-- Bell's 1964 inequality and its singlet violation. For measurable local sign responses on a
probability space, let `P = correlation μ A B`. If the responses are opposite almost surely at
`b` and at `c`, then `|P(a,b) − P(a,c)| ≤ 1 + P(b,c)`. The singlet law gives `1` on the left and
`1/2` on the right at angles `π/3, π/3, 2π/3`. Such directions exist in the equatorial plane. -/
public theorem bell_1964 :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A B : Direction → Ω → ℝ), (∀ s, Measurable (A s)) → (∀ s, Measurable (B s)) →
      (∀ s ω, |A s ω| = 1) → (∀ s ω, |B s ω| = 1) → ∀ a b c,
      (∀ᵐ ω ∂μ, B b ω = -A b ω) → (∀ᵐ ω ∂μ, B c ω = -A c ω) →
      |correlation μ A B a b - correlation μ A B a c| ≤ 1 + correlation μ A B b c) ∧
    (∀ a b c : Direction, angle a.val b.val = Real.pi / 3 → angle b.val c.val = Real.pi / 3 →
      angle a.val c.val = 2 * Real.pi / 3 → |singlet a b - singlet a c| = 1 ∧
      1 + singlet b c = 1 / 2) ∧
    ∃ a b c : Direction, a.val 2 = 0 ∧ b.val 2 = 0 ∧ c.val 2 = 0 ∧
      angle a.val b.val = Real.pi / 3 ∧ angle b.val c.val = Real.pi / 3 ∧
      angle a.val c.val = 2 * Real.pi / 3 ∧ 1 + singlet b c < |singlet a b - singlet a c| :=
  ⟨fun μ _ A B hA hB hA₁ hB₁ a b c hb _ ↦
      abs_correlation_sub_le μ A B hA hB hA₁ hB₁ a b c hb,
   fun _ _ _ ↦ singlet_values, planar_witness⟩

end Bell1964
