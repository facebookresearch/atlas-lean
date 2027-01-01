/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SobolevMorrey
import MathlibExt.MeasureTheory.ConvolutionIntegrableBoundedUniform
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# No integrable identity for Euclidean convolution

For `n ≥ 1`, no class `φ` in `L¹(ℝⁿ)` satisfies `φ * f = f` almost everywhere for every `f` in
`L¹(ℝⁿ)`: the convolution algebra of integrable functions on Euclidean space has no unit.

## Main results

* `MathlibExt.MeasureTheory.not_exists_integrable_convolution_identity`.

## References

* [J. Kinnunen, *Real Analysis* (§3.1, p. 57; §3.2, pp. 62–63)
  (not read; unverified)][kinnunen2026real]
-/

public section

open MeasureTheory
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.MeasureTheory

/-- **No integrable identity for Euclidean convolution.** Let $n \ge 1$ and let $L^1(\mathbb{R}^n)$
be the space of real Lebesgue-integrable functions on $\mathbb{R}^n$, up to equality almost
everywhere. There is no $\varphi \in L^1(\mathbb{R}^n)$ such that for every
$f \in L^1(\mathbb{R}^n)$

$$(\varphi * f)(x) = \int_{\mathbb{R}^n} \varphi(x - y)\, f(y)\, dy = f(x)$$

for Lebesgue-almost every $x \in \mathbb{R}^n$, the integral being the Bochner integral, taken to be
$0$ at any point where $y \mapsto \varphi(x - y) f(y)$ is not integrable. Equality here is equality
almost everywhere, that is, in $L^1(\mathbb{R}^n)$. The hypothesis $n \ge 1$ is needed: on
$\mathbb{R}^0$, a single point of measure $1$, the constant $1$ is an identity.

Source: [J. Kinnunen, *Real Analysis* (§3.2, pp. 62–63)
(not read; unverified)][kinnunen2026real]. -/
theorem not_exists_integrable_convolution_identity (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ φ : Lp ℝ 1 (volume : Measure (E n)),
      ∀ f : Lp ℝ 1 (volume : Measure (E n)),
        (fun x => ∫ y, φ (x - y) * f y) =ᵐ[volume] f := by
  rintro ⟨φ, hφ⟩
  -- The test function: the indicator `g` of the open unit ball, and its class `f`.
  set B : Set (E n) := Metric.ball 0 1 with hB
  set g : E n → ℝ := B.indicator (fun _ => (1 : ℝ)) with hg
  have hBm : MeasurableSet B := measurableSet_ball
  have hg_memLp : MemLp g 1 volume :=
    memLp_indicator_const 1 hBm.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
  set f : Lp ℝ 1 (volume : Measure (E n)) := hg_memLp.toLp g
  have hf : (f : E n → ℝ) =ᵐ[volume] g := hg_memLp.coeFn_toLp
  -- The convolution of `φ` with `g`, defined at every point.
  set F : E n → ℝ := fun x => ∫ y, φ (x - y) * g y with hFdef
  have hFeq : (fun x => ∫ y, φ (x - y) * f y) = F := by
    funext x
    apply integral_congr_ae
    filter_upwards [hf] with y hy
    rw [hy]
  have hFg : F =ᵐ[volume] g := by
    rw [← hFeq]
    exact (hφ f).trans hf
  -- `F` is continuous: transport main's uniform continuity on `Fin n → ℝ` through `ofLp`.
  let e : E n ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hes : MeasurePreserving e.symm volume volume := he.symm e
  set φ' : (Fin n → ℝ) → ℝ := fun z => φ (e.symm z) with hφ'def
  set g' : (Fin n → ℝ) → ℝ := fun z => g (e.symm z) with hg'def
  have hφ' : Integrable φ' := hes.integrable_comp_of_integrable (L1.integrable_coeFn φ)
  have hg'm : Measurable g' := (measurable_const.indicator hBm).comp e.symm.measurable
  have hg'b : Bornology.IsBounded (Set.range g') := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨z, rfl⟩
    simp only [hg'def, hg, Set.indicator]
    split_ifs <;> simp
  have hUC :=
    ConvolutionIntegrableBoundedUniformWanted.uniformContinuous_convolution_integrable_bounded
      n φ' g' hφ' hg'm hg'b
  have hFe : F = (fun x => ∫ y, φ' (x - y) * g' y) ∘ e := by
    funext x
    simp only [Function.comp, hFdef, hφ'def, hg'def]
    rw [← hes.integral_comp' (fun y => φ (x - y) * g y)]
    congr 1
  have hFc : Continuous F := by
    rw [hFe]
    exact hUC.continuous.comp (PiLp.continuous_ofLp 2 _)
  -- Every nonempty open set contains a point where `F` agrees with `g`.
  have hnull : volume {x | F x ≠ g x} = 0 := hFg
  have hmeet : ∀ U : Set (E n), IsOpen U → U.Nonempty → ∃ x ∈ U, F x = g x := by
    intro U hU hne
    by_contra h
    push Not at h
    exact (hU.measure_pos volume hne).ne' (measure_mono_null (fun x hx => h x hx) hnull)
  -- Continuity at a point `x₀` of the unit sphere, with tolerance `1 / 2`.
  set x₀ : E n := EuclideanSpace.single ⟨0, hn⟩ 1 with hx₀def
  have hx₀ : ‖x₀‖ = 1 := by simp [hx₀def]
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuous_iff.mp hFc x₀ (1 / 2) (by norm_num)
  set t : ℝ := min (δ / 2) 1 with htdef
  have ht0 : 0 < t := lt_min (by positivity) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- A point near `x₀` inside the ball, where `F = 1` ...
  obtain ⟨x₁, ⟨hx₁δ, hx₁B⟩, hx₁⟩ := hmeet (Metric.ball x₀ δ ∩ B)
    (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨(1 - t) • x₀, by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • x₀ - x₀ = (-t) • x₀ by module, norm_smul,
          hx₀, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
        exact htδ
      · rw [hB, mem_ball_zero_iff, norm_smul, hx₀, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        linarith⟩
  -- ... and a point near `x₀` outside the closed ball, where `F = 0`.
  obtain ⟨x₂, ⟨hx₂δ, hx₂B⟩, hx₂⟩ := hmeet (Metric.ball x₀ δ ∩ (Metric.closedBall 0 1)ᶜ)
    (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl) ⟨(1 + t) • x₀, by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show (1 + t) • x₀ - x₀ = t • x₀ by module, norm_smul,
          hx₀, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
        exact htδ
      · rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul, hx₀, mul_one,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith⟩
  have hg₁ : g x₁ = 1 := by simp [hg, hx₁B]
  have hg₂ : g x₂ = 0 := by
    have : x₂ ∉ B := fun h => hx₂B (Metric.ball_subset_closedBall h)
    simp [hg, this]
  have h₁ := hδF x₁ hx₁δ
  have h₂ := hδF x₂ hx₂δ
  rw [hx₁, hg₁] at h₁
  rw [hx₂, hg₂] at h₂
  have := dist_triangle_right (1 : ℝ) 0 (F x₀)
  rw [Real.dist_eq, Real.dist_eq] at *
  norm_num at this h₁ h₂ ⊢
  linarith [abs_sub_comm (F x₀) 1, abs_nonneg (F x₀)]

end MathlibExt.MeasureTheory
