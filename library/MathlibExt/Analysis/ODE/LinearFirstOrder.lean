/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear first order differential equations on an interval

The integrating factor $e^{P}$, with $P$ a primitive of the coefficient, turns the equation
$y'+p(x)y=q(x)$ into $(e^{P}y)'=e^{P}q$. Its primitive gives a solution on the whole interval,
and the same factor shows that the difference of two solutions with the same initial value has
constant zero product with $e^{P}$. Derivatives are taken within the interval, so they are
one-sided at endpoints that belong to it.
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral

namespace Real

variable {I : Set ℝ} {x₀ : ℝ}

/-- Interval primitives of a function continuous on an interval are differentiable within the
interval, with one-sided derivatives at its endpoints. -/
private theorem hasDerivWithinAt_integral_of_continuousOn (hI : I.OrdConnected) {g : ℝ → ℝ}
    (hg : ContinuousOn g I) (hx₀ : x₀ ∈ I) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (fun u ↦ ∫ t in x₀..u, g t) (g x) I x := by
  have hint : ∀ y ∈ I, IntervalIntegrable g volume x₀ y := fun y hy ↦
    (hg.mono (hI.uIcc_subset hx₀ hy)).intervalIntegrable
  have hsing : ¬ AccPt x (𝓟 ({x} : Set ℝ)) := by
    rw [accPt_principal_iff_nhdsWithin]; simp
  rw [show I = (I ∩ Iic x) ∪ (I ∩ Ici x) by
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases hy : ∃ y ∈ I, y < x
    · obtain ⟨y, hyI, hyx⟩ := hy
      have : Fact (x ∈ Icc y x) := ⟨⟨hyx.le, le_rfl⟩⟩
      have hsub : Icc y x ⊆ I := hI.out hyI hx
      have h := integral_hasDerivWithinAt_right (hint x hx) (s := Icc y x) (t := Icc y x)
        ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
        ((hg x hx).mono hsub)
      refine h.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hyx)] with z hz hz'
      exact ⟨le_of_lt hz', hz.2⟩
    · push Not at hy
      refine (HasFDerivWithinAt.of_not_accPt hsing).mono ?_
      intro z hz
      exact le_antisymm hz.2 (hy z hz.1)
  · by_cases hy : ∃ y ∈ I, x < y
    · obtain ⟨y, hyI, hxy⟩ := hy
      have : Fact (x ∈ Icc x y) := ⟨⟨le_rfl, hxy.le⟩⟩
      have hsub : Icc x y ⊆ I := hI.out hx hyI
      have h := integral_hasDerivWithinAt_right (hint x hx) (s := Icc x y) (t := Icc x y)
        ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
        ((hg x hx).mono hsub)
      refine h.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxy)] with z hz hz'
      exact ⟨hz.2, hz'.le⟩
    · push Not at hy
      refine (HasFDerivWithinAt.of_not_accPt hsing).mono ?_
      intro z hz
      exact le_antisymm (hy z hz.1) hz.2

/-- **The integrating factor formula solves a linear first order equation.** Let $I$ be an
interval, $x_0\in I$, $y_0\in\mathbb R$, and let $p,q$ be continuous on $I$. Put
$P(x)=\int_{x_0}^x p(s)\,ds$ and
$f(x)=e^{-P(x)}\bigl(\int_{x_0}^x e^{P(t)}q(t)\,dt+y_0\bigr)$. Then $f(x_0)=y_0$ and
$f'(x)+p(x)f(x)=q(x)$ for every $x\in I$, the derivative being taken within $I$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.6, p. 252, https://www.jirka.org/ra/; the formula is the hint of the exercise. -/
theorem hasDerivWithinAt_integrating_factor_solution (hI : I.OrdConnected) (hx₀ : x₀ ∈ I)
    (y₀ : ℝ) {p q : ℝ → ℝ} (hp : ContinuousOn p I) (hq : ContinuousOn q I) :
    (fun x ↦ exp (-∫ s in x₀..x, p s) *
        ((∫ t in x₀..x, exp (∫ s in x₀..t, p s) * q t) + y₀)) x₀ = y₀ ∧
    ∀ x ∈ I, HasDerivWithinAt (fun x ↦ exp (-∫ s in x₀..x, p s) *
        ((∫ t in x₀..x, exp (∫ s in x₀..t, p s) * q t) + y₀))
      (q x - p x * (exp (-∫ s in x₀..x, p s) *
        ((∫ t in x₀..x, exp (∫ s in x₀..t, p s) * q t) + y₀))) I x := by
  set P : ℝ → ℝ := fun x ↦ ∫ s in x₀..x, p s with hPdef
  have hP : ∀ x ∈ I, HasDerivWithinAt P (p x) I x := fun x hx ↦
    hasDerivWithinAt_integral_of_continuousOn hI hp hx₀ hx
  have hPc : ContinuousOn P I := fun x hx ↦ (hP x hx).continuousWithinAt
  have hEc : ContinuousOn (fun t ↦ exp (P t) * q t) I :=
    (continuous_exp.comp_continuousOn hPc).mul hq
  have hF : ∀ x ∈ I, HasDerivWithinAt (fun x ↦ ∫ t in x₀..x, exp (P t) * q t)
      (exp (P x) * q x) I x := fun x hx ↦
    hasDerivWithinAt_integral_of_continuousOn hI hEc hx₀ hx
  refine ⟨by simp, fun x hx ↦ ?_⟩
  have h1 : HasDerivWithinAt (fun x ↦ exp (-P x)) (exp (-P x) * -p x) I x :=
    ((hP x hx).neg).exp
  have h2 := h1.mul ((hF x hx).add_const y₀)
  convert h2 using 1
  rw [show exp (-P x) * (exp (P x) * q x) = q x by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]]
  ring

/-- **Existence and uniqueness for linear first order equations on an interval.** Let $I$ be an
interval, $x_0\in I$, $y_0\in\mathbb R$, and let $p,q$ be continuous on $I$. There is a function
$f$, differentiable within $I$ at every point of $I$, with $f'(x)+p(x)f(x)=q(x)$ for $x\in I$ and
$f(x_0)=y_0$; any other such function agrees with $f$ on $I$.

Source: The problem is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, Exercise
6.3.6, p. 252, https://www.jirka.org/ra/; derivatives at endpoints of $I$ that belong to $I$ are
one-sided. -/
theorem existsUnique_linear_ode (hI : I.OrdConnected) (hx₀ : x₀ ∈ I) (y₀ : ℝ) {p q : ℝ → ℝ}
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) :
    ∃ f : ℝ → ℝ, f x₀ = y₀ ∧ (∀ x ∈ I, HasDerivWithinAt f (q x - p x * f x) I x) ∧
      ∀ g : ℝ → ℝ, g x₀ = y₀ → (∀ x ∈ I, HasDerivWithinAt g (q x - p x * g x) I x) →
        EqOn g f I := by
  obtain ⟨h0, hd⟩ := hasDerivWithinAt_integrating_factor_solution hI hx₀ y₀ hp hq
  refine ⟨_, h0, hd, fun g hg0 hgd ↦ ?_⟩
  set f := fun x ↦ exp (-∫ s in x₀..x, p s) *
    ((∫ t in x₀..x, exp (∫ s in x₀..t, p s) * q t) + y₀)
  set P : ℝ → ℝ := fun x ↦ ∫ s in x₀..x, p s
  have hP : ∀ x ∈ I, HasDerivWithinAt P (p x) I x := fun x hx ↦
    hasDerivWithinAt_integral_of_continuousOn hI hp hx₀ hx
  -- `exp P * (g - f)` has zero derivative within `I`
  have hz : ∀ x ∈ I, HasDerivWithinAt (fun x ↦ exp (P x) * (g x - f x)) 0 I x := by
    intro x hx
    have h := ((hP x hx).exp).mul ((hgd x hx).sub (hd x hx))
    convert h using 1
    simp only [Pi.sub_apply, f]
    ring
  intro x hx
  have hc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hz (fun _ _ ↦ le_of_eq norm_zero)
    hI.convex hx₀ hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hc
  have hP0 : P x₀ = 0 := by simp [P]
  rw [hP0, hg0, h0, sub_self, mul_zero] at hc
  have := mul_eq_zero.mp hc
  rcases this with h | h
  · exact absurd h (exp_pos _).ne'
  · exact sub_eq_zero.mp h

end Real
