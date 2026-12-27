/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Midpoint collisions on the unit sphere

The post-collision position is deterministic except at antipodal pairs. Both branches give the
same exact contraction toward each parent, measured in great-circle distance rather than chord
length. This yields a global bound on the microscopic change in the pair energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductGeometry Metric
open scoped NNReal RealInnerProductSpace

namespace MidpointAlignment

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : V) 1
local notation "dₛ" => fun x y : S ↦ angle (x : V) (y : V)

/-- **Midpoint collision rule on the unit two-sphere.**
For a measurable kernel `K` on pairs of directions, if `x + y ≠ 0`, its law is the Dirac mass
at `(x + y) / ‖x + y‖`. If `x + y = 0`, its support lies in the equator perpendicular to `x`.
Normalization of the laws is supplied separately by `IsMarkovKernel`.
Sources: Degond, Frouvelle & Raoul, arXiv:1403.5233v2, Assumption 3.1. -/
def IsMidpointKernel (K : Kernel (S × S) S) : Prop :=
  (∀ (x y : S) (h : (x : V) + y ≠ 0),
    K (x, y) = Measure.dirac (⟨NormedSpace.normalize ((x : V) + y), by
      simp [NormedSpace.norm_normalize h]⟩ : S)) ∧
  ∀ (x y : S), (x : V) + y = 0 →
    (K (x, y)).support ⊆ {z : S | ⟪(x : V), (z : V)⟫ = 0}

private theorem angle_sum_halves (x y : S) (h : (x : V) + y ≠ 0) :
    angle (x : V) ((x : V) + y) = dₛ x y / 2 ∧
      angle (y : V) ((x : V) + y) = dₛ x y / 2 := by
  have hsum := angle_eq_angle_add_add_angle_add_of_mem_span (x := (x : V)) (z := (y : V)) h
    (Submodule.mem_span_pair.mpr ⟨1, 1, by simp⟩)
  have heq : angle (x : V) ((x : V) + y) = angle (y : V) ((x : V) + y) := by
    simp only [angle, inner_add_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
      one_pow, one_mul, real_inner_comm (y : V) (x : V), add_comm]
  rw [angle_comm ((x : V) + y) (y : V)] at hsum
  constructor <;> dsimp only <;> linarith

/-- **Each parent is half a great-circle distance from the collision outcome.**
For a sphere kernel satisfying the midpoint rule, for any input directions `x,y`, almost every
outcome `z` has both `d(x,z)` and `d(y,z)` equal to `d(x,y)/2`, including at antipodal inputs.
Here `d` is the central angle on the unit sphere.
Sources: Degond, Frouvelle & Raoul, arXiv:1403.5233v2, Assumption 3.1 and proof of Lemma 3.5. -/
theorem IsMidpointKernel.ae_angle_half {K : Kernel (S × S) S} (hK : IsMidpointKernel K)
    (x y : S) : ∀ᵐ z ∂K (x, y), dₛ x z = dₛ x y / 2 ∧ dₛ y z = dₛ x y / 2 := by
  by_cases h : (x : V) + y = 0
  · have hy : (y : V) = -(x : V) := by
      calc (y : V) = -(x : V) + ((x : V) + y) := by abel
           _ = -(x : V) := by rw [h, add_zero]
    filter_upwards [(K (x, y)).support_mem_ae] with z hz
    have hxz := (inner_eq_zero_iff_angle_eq_pi_div_two (x : V) (z : V)).mp (hK.2 x y h hz)
    change angle (x : V) (z : V) = angle (x : V) (y : V) / 2 ∧
      angle (y : V) (z : V) = angle (x : V) (y : V) / 2
    rw [hy, angle_self_neg_of_ne_zero (ne_zero_of_mem_unit_sphere x), angle_neg_left, hxz]
    constructor <;> ring
  · rw [hK.1 x y h, ae_dirac_eq]
    simpa only [Filter.eventually_pure, angle_normalize_right] using angle_sum_halves x y h

/-- **Exact squared angular displacement per collision.**
For a Markov midpoint kernel on the sphere and any incoming pair `x,y`, the expected squared
central angle from `x` to the outcome is `d(x,y)²/4`.
Sources: Degond, Frouvelle & Raoul, arXiv:1403.5233v2, proof of Lemma 3.5 and Example 5.7. -/
theorem IsMidpointKernel.integral_angle_sq {K : Kernel (S × S) S} [IsMarkovKernel K]
    (hK : IsMidpointKernel K) (x y : S) :
    ∫ z, (dₛ x z) ^ 2 ∂K (x, y) = (dₛ x y) ^ 2 / 4 := by
  calc
    _ = ∫ _ : S, (dₛ x y / 2) ^ 2 ∂K (x, y) := integral_congr_ae <|
      (hK.ae_angle_half x y).mono fun _ hz ↦ congrArg (· ^ 2) hz.1
    _ = _ := by simp; ring

private theorem collision_sq_bound {m a b c : ℝ} (hm : 0 ≤ m)
    (hm' : m ≤ a + c / 2) (hc' : c ≤ a + b) (ha' : a ≤ c + b) :
    m ^ 2 ≤ -(c ^ 2) / 4 + 2 * c * a + (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [mul_nonneg (show 0 ≤ a + c / 2 - m by linarith) (show 0 ≤ a + c / 2 + m by linarith),
    mul_nonneg (show 0 ≤ b - (c - a) by linarith) (show 0 ≤ b + (c - a) by linarith)]

/-- **Global bound on the microscopic change in pair energy.**
For a Markov midpoint kernel on the unit sphere, incoming directions `x,y` and a reference `p`,
the expected squared central angle of the output from `p`, minus the average of the two input
squared angles from `p`, is at most `-d(x,y)²/4 + 2 d(x,y) min(d(x,p),d(y,p))`.
Sources: Degond, Frouvelle & Raoul, arXiv:1403.5233v2, (16) and Lemma 3.5, (17). -/
theorem IsMidpointKernel.collision_energy_change_le {K : Kernel (S × S) S} [IsMarkovKernel K]
    (hK : IsMidpointKernel K) (x y p : S) :
    (∫ z, (dₛ z p) ^ 2 ∂K (x, y)) - ((dₛ x p) ^ 2 + (dₛ y p) ^ 2) / 2 ≤
      -((dₛ x y) ^ 2) / 4 + 2 * dₛ x y * min (dₛ x p) (dₛ y p) := by
  apply sub_le_iff_le_add.mpr
  let bound := -((dₛ x y) ^ 2) / 4 + 2 * dₛ x y * min (dₛ x p) (dₛ y p) +
    ((dₛ x p) ^ 2 + (dₛ y p) ^ 2) / 2
  change _ ≤ bound
  calc
    _ ≤ ∫ _ : S, bound ∂K (x, y) := by
      apply integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
      filter_upwards [hK.ae_angle_half x y] with z hz
      obtain ⟨hxz, hyz⟩ := hz
      have hzx := angle_le_angle_add_angle (z : V) (x : V) (p : V)
      have hzy := angle_le_angle_add_angle (z : V) (y : V) (p : V)
      have hxy := angle_le_angle_add_angle (x : V) (p : V) (y : V)
      have hxp := angle_le_angle_add_angle (x : V) (y : V) (p : V)
      have hyp := angle_le_angle_add_angle (y : V) (x : V) (p : V)
      rw [angle_comm (z : V) (x : V), hxz] at hzx
      rw [angle_comm (z : V) (y : V), hyz] at hzy
      rw [angle_comm (p : V) (y : V)] at hxy
      rw [angle_comm (y : V) (x : V)] at hyp
      dsimp only [bound]
      rcases le_total (dₛ x p) (dₛ y p) with h | h
      · rw [min_eq_left h]
        apply collision_sq_bound (angle_nonneg ..) _ hxy hxp
        linarith
      · rw [min_eq_right h, add_comm ((dₛ x p) ^ 2) ((dₛ y p) ^ 2)]
        apply collision_sq_bound (angle_nonneg ..) _ _ hyp <;> linarith
    _ = bound := by simp

/-- **Weak integral form of the unit-rate homogeneous collision equation.**
For a kernel `K` on pairs of directions and a weakly continuous probability curve `ρ` on `t ≥ 0`,
every continuous real test `φ` must have time-integrable drift on `[0,t]`; its expectation at
`t` equals its initial expectation plus the integral of the drift. The drift is the expectation
under `ρ` subtracted from `∫ φ d(K ∘ (ρ ⊗ ρ))`; this gain integral is an expectation for Markov `K`.
Sources: Degond, Frouvelle & Raoul, arXiv:1403.5233v2, equations (1)–(3). -/
def IsSolution (K : Kernel (S × S) S) (ρ : C(ℝ≥0, ProbabilityMeasure S)) : Prop :=
  ∀ (φ : C(S, ℝ)) (t : ℝ≥0),
    let drift := fun s : ℝ ↦
      let μ := (ρ s.toNNReal : Measure S)
      (∫ z, φ z ∂(K ∘ₘ μ.prod μ)) - ∫ z, φ z ∂μ
    IntervalIntegrable drift volume 0 (t : ℝ) ∧
      (∫ z, φ z ∂(ρ t : Measure S)) = (∫ z, φ z ∂(ρ 0 : Measure S)) + ∫ s in 0..(t : ℝ), drift s

/-- **Perfect alignment is stationary.**
For any kernel satisfying the midpoint rule and any direction `x` on the unit sphere, the
constant probability curve `t ↦ δₓ` solves the weak collision equation. Only the kernel on
`(x,x)` is used, so no normalization assumption at antipodal pairs is needed for this identity.
Sources: Degond, Frouvelle & Raoul, arXiv:1403.5233v2, equations (1)–(3) and Assumption 3.1. -/
theorem IsMidpointKernel.isSolution_dirac {K : Kernel (S × S) S} (hK : IsMidpointKernel K)
    (x : S) : IsSolution K (ContinuousMap.const _ ⟨Measure.dirac x, inferInstance⟩) := by
  have hn : (x : V) + x ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) (ne_zero_of_mem_unit_sphere x)
  have hdiag : K (x, x) = Measure.dirac x := by
    rw [hK.1 x x hn]
    congr 1
    apply Subtype.ext
    change NormedSpace.normalize ((x : V) + x) = (x : V)
    rw [← two_smul ℝ, NormedSpace.normalize_smul_of_pos (by norm_num : (0 : ℝ) < 2),
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)]
  have hgain : K ∘ₘ (Measure.dirac x).prod (Measure.dirac x) = Measure.dirac x := by
    rw [Measure.dirac_prod_dirac, Measure.dirac_bind K.measurable, hdiag]
  intro φ t
  let e := ∫ z, φ z ∂Measure.dirac x
  let g := ∫ z, φ z ∂(K ∘ₘ (Measure.dirac x).prod (Measure.dirac x))
  change IntervalIntegrable (fun _ : ℝ ↦ g - e) volume 0 (t : ℝ) ∧
    e = e + ∫ _ in 0..(t : ℝ), (g - e)
  have hg : g = e := by simp only [g, e, hgain]
  simp [hg]

end MidpointAlignment
