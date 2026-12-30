/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWeakSolutionBoundedHolder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Separable
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import MathlibExt.Probability.Distributions.GaussianL2Limit

/-!
# Global maximal regularity of a non-local tumour growth model without chemotaxis

Existence of maximal regular solutions on the whole time interval for the non-local Cahn–Hilliard
tumour model of `Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy` with `χ = 0`.

## Main results

The theorem
`WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.maximal_regular_solution_global`
states the following. Let `N ∈ {2, 3}`, let `Ω` be a bounded connected `C²` domain, let `T > 0` and
`χ = 0`, and assume `Model.StandingHypotheses`, `Model.B1`, `Model.B2`, `Model.B34` and `Model.B7`.
Let `p > N + 2`, `s = 2 - 2/p`, let the controls lie in `L^∞(Q_T)` and let the initial data be
compatible in `W^{s,p}` (`Model.IsCompatibleWsp`). Then there is a maximal regular solution on
`[0, T)` with weight exponent `ρ = 1` (`Model.IsMaxRegSolution`).

All other declarations are private.

## Proof outline

* *Function class.* Solutions are limits of functions with continuous and bounded derivatives in `Ω`
  that are `C¹` up to the boundary with zero normal derivative: values and gradients converge
  uniformly, time derivatives and Hessians in `Lᵖ`. Averages over inward cones bound the gradient
  uniformly and in `W^{1-2/p,p}(Ω)`, continuously in time.
* *Linear problem.* The Hessian of a heat potential on `ℝ × ℝᴺ` is bounded on `Lᵖ` by the
  Calderón–Zygmund theorem on the parabolic doubling space, proved by extrapolation from `L²`.
  Near a boundary point, coordinates that straighten the boundary and send its normals to multiples
  of a fixed vector turn even functions into functions with zero normal derivative. Even heat
  potentials in these coordinates solve `∂ₜy - b(x) Δy = g` up to errors that are small on short
  time intervals, and an iteration removes the errors. An energy identity gives uniqueness.
* *Initial data.* A compatible function in `W^{2-2/p,p}(Ω)` is the initial value of a sum of heat
  flows in these coordinates. A fractional Hardy inequality for the normal derivative shows that
  the even extension keeps the seminorm.
* *Kernel.* For Lipschitz `f` the field `∇(J ∗ f) - f ∇(J ∗ 1)` is Lipschitz, both for
  `J ∈ W^{2,1}_loc` and for admissible `J`. So the phase inherits the regularity of the potential.
* *Local existence.* A contraction in `Lᵖ` with the weight `A F''(φ) + B a` frozen at the initial
  time.
* *Global existence.* Energy estimates show that a solution on `[0, τ)` is a weak solution up to the
  time `τ`, and
  `WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.weak_solution_bounded_holder`
  bounds it and makes the phase uniformly continuous. The linear estimate then extends it to
  `[0, τ]`, and local existence continues it. A maximal solution lives up to the time `T`.

## References

* M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour
  growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Theorem 4.7.
-/

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Doubling with arbitrarily large balls, uniformly in the centre. -/
private structure Dbl (μ : Measure X) (D : ℝ≥0) : Prop where
  one : 1 ≤ D
  pos : ∀ x r, 0 < r → μ (closedBall x r) ≠ 0
  fin : ∀ x r, μ (closedBall x r) ≠ ∞
  dbl : ∀ x r, 0 < r → μ (closedBall x (2 * r)) ≤ D * μ (closedBall x r)
  big : ∀ K : ℝ≥0∞, K ≠ ∞ → ∃ R : ℝ, ∀ x r, R ≤ r → K < μ (closedBall x r)

/-- Average over a closed ball. -/
private noncomputable def avg (μ : Measure X) (h : X → ℝ≥0∞) (x : X) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in closedBall x r, h y ∂μ) / μ (closedBall x r)

/-- Centred maximal function. -/
private noncomputable def MF (μ : Measure X) (h : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), avg μ h x r

variable {μ : Measure X} {D : ℝ≥0}

private theorem lt_MF {h : X → ℝ≥0∞} {x : X} {l : ℝ≥0∞} : l < MF μ h x ↔
    ∃ r, 0 < r ∧ l < avg μ h x r := by
  simp [MF, lt_iSup_iff]

private theorem avg_le_MF (h : X → ℝ≥0∞) (x : X) {r : ℝ} (hr : 0 < r) : avg μ h x r ≤ MF μ h x :=
  le_iSup₂_of_le r hr le_rfl

private theorem Dbl.pow (hD : Dbl μ D) (n : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x (2 ^ n * r)) ≤ (D : ℝ≥0∞) ^ n * μ (closedBall x r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc μ (closedBall x (2 ^ (n + 1) * r)) = μ (closedBall x (2 * (2 ^ n * r))) := by
          congr 2; ring
      _ ≤ D * μ (closedBall x (2 ^ n * r)) := hD.dbl _ _ (by positivity)
      _ ≤ D * ((D : ℝ≥0∞) ^ n * μ (closedBall x r)) := by gcongr
      _ = _ := by ring

private theorem lt_avg_iff (hD : Dbl μ D) {h : X → ℝ≥0∞} {x : X} {r : ℝ} (hr : 0 < r) {l : ℝ≥0∞} :
    l < avg μ h x r ↔ l * μ (closedBall x r) < ∫⁻ y in closedBall x r, h y ∂μ := by
  unfold avg
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hD.pos x r hr)) (Or.inl (hD.fin x r))]

private theorem avg_le_iff (hD : Dbl μ D) {h : X → ℝ≥0∞} {x : X} {r : ℝ} (hr : 0 < r) {l : ℝ≥0∞} :
    avg μ h x r ≤ l ↔ ∫⁻ y in closedBall x r, h y ∂μ ≤ l * μ (closedBall x r) := by
  rw [← not_lt, lt_avg_iff hD hr, not_lt]

variable [BorelSpace X] [SecondCountableTopology X]

/-- Vitali covering in the form used twice below. -/
private theorem cover (ν : Measure X) {E A : Set X} (hEA : E ⊆ A) (r : X → ℝ) (R : ℝ)
    (hr0 : ∀ x ∈ A, 0 < r x) (hrR : ∀ x ∈ A, r x ≤ R) (c : ℝ≥0∞)
    (h : ∀ x ∈ A, μ (E ∩ closedBall x (5 * r x)) ≤ c * ν (closedBall x (r x))) :
    μ E ≤ c * ν (⋃ x ∈ A, closedBall x (r x)) := by
  obtain ⟨u, huA, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    A id r R hrR 5 (by norm_num)
  replace hdisj : u.PairwiseDisjoint fun b => closedBall b (r b) := hdisj
  have hcount : u.Countable := by
    refine hdisj.countable_of_nonempty_interior fun i hi => ?_
    exact ⟨i, ball_subset_interior_closedBall (mem_ball_self (hr0 i (huA hi)))⟩
  have hsub : E ⊆ ⋃ b ∈ u, (E ∩ closedBall b (5 * r b)) := by
    intro x hx
    obtain ⟨b, hb, hsb⟩ := hcov x (hEA hx)
    exact mem_iUnion₂.2 ⟨b, hb, hx, hsb (mem_closedBall_self (hr0 x (hEA hx)).le)⟩
  have := hcount.to_subtype
  calc μ E ≤ μ (⋃ b ∈ u, (E ∩ closedBall b (5 * r b))) := measure_mono hsub
    _ ≤ ∑' b : u, μ (E ∩ closedBall (b : X) (5 * r b)) := measure_biUnion_le _ hcount _
    _ ≤ ∑' b : u, c * ν (closedBall (b : X) (r b)) :=
        tsum_le_tsum fun b => h _ (huA b.2)
    _ = c * ν (⋃ b ∈ u, closedBall b (r b)) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion hcount hdisj
          (fun b _ => measurableSet_closedBall)]
    _ ≤ _ := by gcongr c * ν ?_; exact biUnion_subset_biUnion_left huA

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem Dbl.five (hD : Dbl μ D) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x (5 * r)) ≤ (D : ℝ≥0∞) ^ 3 * μ (closedBall x r) :=
  (measure_mono (closedBall_subset_closedBall (by nlinarith))).trans (hD.pow 3 x hr)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Radii of balls with large average are bounded. -/
private theorem radius_bdd (hD : Dbl μ D) {h : X → ℝ≥0∞} (hh : ∫⁻ y, h y ∂μ ≠ ∞) {l : ℝ≥0∞}
    (hl : l ≠ 0) :
    ∃ R : ℝ, ∀ x r, 0 < r → l < avg μ h x r → r ≤ R := by
  obtain ⟨R, hR⟩ := hD.big ((∫⁻ y, h y ∂μ) / l) (ENNReal.div_ne_top hh hl)
  refine ⟨R, fun x r hr hlt => ?_⟩
  by_contra hcon
  have h1 := hR x r (not_le.1 hcon).le
  have h2 := (lt_avg_iff hD hr).1 hlt
  have h3 : l * μ (closedBall x r) < ∫⁻ y, h y ∂μ := h2.trans_le (setLIntegral_le_lintegral _ _)
  have hlt' : l ≠ ∞ := ne_top_of_lt hlt
  rw [ENNReal.div_lt_iff (Or.inl hl) (Or.inl hlt'), mul_comm] at h1
  exact absurd h1 (not_lt.2 h3.le)

/-- Weak type (1,1). -/
private theorem weak (hD : Dbl μ D) {h : X → ℝ≥0∞} (hh : ∫⁻ y, h y ∂μ ≠ ∞)
    {l : ℝ≥0∞} (hl : l ≠ 0) (hl' : l ≠ ∞) :
    μ {x | l < MF μ h x} ≤ (D : ℝ≥0∞) ^ 3 / l * ∫⁻ y, h y ∂μ := by
  classical
  obtain ⟨R, hR⟩ := radius_bdd hD hh hl
  have hch : ∀ x, ∃ r : ℝ, l < MF μ h x → 0 < r ∧ l < avg μ h x r := by
    intro x
    by_cases hx : l < MF μ h x
    · obtain ⟨r, hr⟩ := lt_MF.1 hx; exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using hch
  refine (cover (μ := μ) (μ.withDensity h) (subset_refl _) r R (fun x hx => (hr x hx).1)
    (fun x hx => hR x _ (hr x hx).1 (hr x hx).2) ((D : ℝ≥0∞) ^ 3 / l) ?_).trans ?_
  · intro x hx
    obtain ⟨h0, h1⟩ := hr x hx
    rw [withDensity_apply _ measurableSet_closedBall]
    have h2 := ((lt_avg_iff hD h0).1 h1).le
    calc _ ≤ μ (closedBall x (5 * r x)) := measure_mono inter_subset_right
      _ ≤ (D : ℝ≥0∞) ^ 3 * μ (closedBall x (r x)) := hD.five x h0
      _ = (D : ℝ≥0∞) ^ 3 / l * (l * μ (closedBall x (r x))) := by
          rw [← mul_assoc, ENNReal.div_mul_cancel hl hl']
      _ ≤ _ := by gcongr
  · gcongr
    refine (measure_mono (subset_univ _)).trans ?_
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- The localisation hypothesis: on each ball `h` splits into a part controlled in `L¹` by `k`
on the double ball and a constant controlled by large averages of `h` and the maximal function
of `k` at the centre. -/
private def Loc (μ : Measure X) (C₀ C₁ : ℝ≥0) (h k : X → ℝ≥0∞) : Prop :=
  ∀ x r, 0 < r → ∃ (a : X → ℝ≥0∞) (b : ℝ≥0∞), Measurable a ∧
    (∀ᵐ y ∂μ, y ∈ closedBall x r → h y ≤ a y + b) ∧
    ∫⁻ y in closedBall x r, a y ∂μ ≤ C₀ * ∫⁻ y in closedBall x (2 * r), k y ∂μ ∧
    b ≤ C₁ * ((⨆ (s : ℝ) (_ : r ≤ s), avg μ h x s) + MF μ k x)

private theorem good (hD : Dbl μ D) {C₀ C₁ : ℝ≥0} {h k : X → ℝ≥0∞} (hh : ∫⁻ y, h y ∂μ ≠ ∞)
    (hloc : Loc μ C₀ C₁ h k) {A g : ℝ≥0} (hA1 : 1 ≤ A) (hA2 : D ^ 4 ≤ A) (hA3 : 4 * C₁ ≤ A)
    (hg : g ≤ 1) {l : ℝ≥0∞} (hl : l ≠ 0) (hl' : l ≠ ∞) :
    μ {x | A * l < MF μ h x ∧ MF μ k x ≤ g * l} ≤
      (2 * D ^ 7 * C₀ * g : ℝ≥0) * μ {x | l / (D : ℝ≥0∞) ^ 2 < MF μ h x} := by
  classical
  obtain ⟨R, hR⟩ := radius_bdd hD hh hl
  have hA1' : (1 : ℝ≥0∞) ≤ A := by exact_mod_cast hA1
  have hD1 : (D : ℝ≥0∞) ^ 2 ≠ 0 := by
    have := hD.one
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      ENNReal.coe_eq_zero]
    rintro rfl
    simp at this
  have hD1' : (D : ℝ≥0∞) ^ 2 ≠ ∞ := by simp
  set E := {x | A * l < MF μ h x ∧ MF μ k x ≤ g * l} with hE
  have hch : ∀ x, ∃ r : ℝ, x ∈ E → 0 < r ∧ l < avg μ h x r ∧ ∀ s, 2 * r ≤ s → avg μ h x s ≤ l := by
    intro x
    by_cases hx : x ∈ E
    · have hx1 : l < MF μ h x := lt_of_le_of_lt (le_mul_of_one_le_left' hA1') hx.1
      obtain ⟨r₀, hr₀, hr₀'⟩ := lt_MF.1 hx1
      set S := {s : ℝ | 0 < s ∧ l < avg μ h x s} with hS
      have hbdd : BddAbove S := ⟨R, fun s hs => hR x s hs.1 hs.2⟩
      have hle : r₀ ≤ sSup S := le_csSup hbdd ⟨hr₀, hr₀'⟩
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup (s := S) ⟨r₀, hr₀, hr₀'⟩
        (show sSup S / 2 < sSup S by linarith)
      refine ⟨r, fun _ => ⟨hrS.1, hrS.2, fun s hs => ?_⟩⟩
      by_contra hcon
      have h1 : s ≤ sSup S := le_csSup hbdd ⟨by linarith [hrS.1], not_le.1 hcon⟩
      linarith
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using hch
  refine (cover (μ := μ) μ (subset_refl E) r R (fun x hx => (hr x hx).1)
    (fun x hx => hR x _ (hr x hx).1 (hr x hx).2.1) ((2 * D ^ 7 * C₀ * g : ℝ≥0) : ℝ≥0∞) ?_).trans ?_
  · intro x hx
    obtain ⟨h0, h1, h2⟩ := hr x hx
    obtain ⟨a, b, ham, hab, haI, hb⟩ := hloc x (6 * r x) (by positivity)
    have hbl : b ≤ C₁ * (2 * l) := by
      refine hb.trans ?_
      gcongr
      rw [two_mul]
      gcongr
      · exact iSup₂_le fun s hs => h2 s (by linarith)
      · refine hx.2.trans ?_
        calc (g : ℝ≥0∞) * l ≤ 1 * l := by gcongr; exact_mod_cast hg
          _ = l := one_mul _
    set a' : X → ℝ≥0∞ := (closedBall x (6 * r x)).indicator a with ha'
    have haI' : ∫⁻ y, a' y ∂μ ≤ C₀ * ((D : ℝ≥0∞) ^ 4 * (g * l) * μ (closedBall x (r x))) := by
      rw [ha', lintegral_indicator measurableSet_closedBall]
      refine haI.trans ?_
      gcongr
      have h3 : avg μ k x (2 * (6 * r x)) ≤ g * l := (avg_le_MF k x (by positivity)).trans hx.2
      rw [avg_le_iff hD (by positivity)] at h3
      refine h3.trans ?_
      calc g * l * μ (closedBall x (2 * (6 * r x))) ≤
          g * l * μ (closedBall x (2 ^ 4 * r x)) := by
            refine mul_le_mul_right (measure_mono (closedBall_subset_closedBall ?_)) _
            nlinarith
        _ ≤ g * l * ((D : ℝ≥0∞) ^ 4 * μ (closedBall x (r x))) := by gcongr; exact hD.pow 4 x h0
        _ = _ := by ring
    have hAl : (A * l / 2 : ℝ≥0∞) ≠ 0 := by
      simp only [ne_eq, ENNReal.div_eq_zero_iff, mul_eq_zero, ENNReal.coe_eq_zero, hl, or_false]
      rintro (h | h)
      · rw [h] at hA1; simp at hA1
      · simp at h
    have hAl' : (A * l / 2 : ℝ≥0∞) ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hl') (by simp)
    have hsub : E ∩ closedBall x (5 * r x) ⊆ {y | A * l / 2 < MF μ a' y} := by
      rintro y ⟨hyE, hy⟩
      obtain ⟨s, hs0, hs⟩ := lt_MF.1 hyE.1
      rw [mem_closedBall] at hy
      have hsr : s < r x := by
        by_contra hcon
        push Not at hcon
        have h3 := h2 (6 * s) (by linarith)
        rw [avg_le_iff hD (by positivity)] at h3
        have h4 := (lt_avg_iff hD hs0).1 hs
        have h5 : ∫⁻ z in closedBall y s, h z ∂μ ≤ l * μ (closedBall x (6 * s)) := by
          refine (lintegral_mono_set ?_).trans h3
          exact closedBall_subset_closedBall' (by linarith)
        have h6 : μ (closedBall x (6 * s)) ≤ (D : ℝ≥0∞) ^ 4 * μ (closedBall y s) := by
          refine (measure_mono (closedBall_subset_closedBall' ?_)).trans (hD.pow 4 y hs0)
          rw [dist_comm]; linarith
        have h7 : (D : ℝ≥0∞) ^ 4 ≤ A := by exact_mod_cast hA2
        have : A * l * μ (closedBall y s) < A * l * μ (closedBall y s) := by
          calc _ < _ := h4
            _ ≤ l * ((D : ℝ≥0∞) ^ 4 * μ (closedBall y s)) := h5.trans (by gcongr)
            _ ≤ l * (A * μ (closedBall y s)) := by gcongr
            _ = _ := by ring
        exact lt_irrefl _ this
      refine lt_MF.2 ⟨s, hs0, (lt_avg_iff hD hs0).2 ?_⟩
      have h4 := (lt_avg_iff hD hs0).1 hs
      have hin : closedBall y s ⊆ closedBall x (6 * r x) :=
        closedBall_subset_closedBall' (by linarith)
      have h5 : ∫⁻ z in closedBall y s, h z ∂μ ≤
          ∫⁻ z in closedBall y s, a' z ∂μ + b * μ (closedBall y s) := by
        rw [← setLIntegral_const, ← lintegral_add_right _ measurable_const]
        refine setLIntegral_mono_ae' measurableSet_closedBall ?_
        filter_upwards [hab] with z hz hzs
        rw [ha', indicator_of_mem (hin hzs)]
        exact hz (hin hzs)
      have h6 : b ≤ A * l / 2 := by
        refine hbl.trans ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
        calc (C₁ : ℝ≥0∞) * (2 * l) * 2 = (4 * C₁ : ℝ≥0) * l := by push_cast; ring
          _ ≤ A * l := by gcongr
      have hm := hD.fin y s
      by_contra hcon
      push Not at hcon
      have : A * l * μ (closedBall y s) < A * l * μ (closedBall y s) := by
        calc _ < _ := h4
          _ ≤ _ := h5
          _ ≤ A * l / 2 * μ (closedBall y s) + A * l / 2 * μ (closedBall y s) := by gcongr
          _ = _ := by rw [← add_mul, ENNReal.add_halves]
      exact lt_irrefl _ this
    refine (measure_mono hsub).trans ((weak hD ?_ hAl hAl').trans ?_)
    · refine ne_top_of_le_ne_top ?_ haI'
      have := hD.fin x (r x)
      finiteness
    · calc (D : ℝ≥0∞) ^ 3 / (A * l / 2) * ∫⁻ y, a' y ∂μ
          ≤ (D : ℝ≥0∞) ^ 3 / (l / 2) *
            (C₀ * ((D : ℝ≥0∞) ^ 4 * (g * l) * μ (closedBall x (r x)))) := by
            gcongr
            exact le_mul_of_one_le_left' hA1'
        _ = (2 * D ^ 7 * C₀ * g : ℝ≥0) * μ (closedBall x (r x)) * (l * l⁻¹) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.inv_div (by simp) (by simp),
              ENNReal.div_eq_inv_mul]
            push_cast; ring
        _ = _ := by rw [ENNReal.mul_inv_cancel hl hl', mul_one]
  · gcongr
    refine iUnion₂_subset fun x hx y hy => ?_
    obtain ⟨h0, h1, h2⟩ := hr x hx
    rw [mem_closedBall] at hy
    refine lt_MF.2 ⟨2 * r x, by positivity, (lt_avg_iff hD (by positivity)).2 ?_⟩
    calc l / (D : ℝ≥0∞) ^ 2 * μ (closedBall y (2 * r x)) ≤
        l / (D : ℝ≥0∞) ^ 2 * ((D : ℝ≥0∞) ^ 2 * μ (closedBall x (r x))) := by
          gcongr
          exact (measure_mono (closedBall_subset_closedBall' (by linarith))).trans (hD.pow 2 x h0)
      _ = l * μ (closedBall x (r x)) := by rw [← mul_assoc, ENNReal.div_mul_cancel hD1 hD1']
      _ < _ := (lt_avg_iff hD h0).1 h1
      _ ≤ _ := lintegral_mono_set (closedBall_subset_closedBall' (by rw [dist_comm]; linarith))

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

end

section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

/-- Scaling of the truncated layer-cake integral. -/
private theorem scale {f : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) (q n : ℝ) :
    ∫⁻ t in Ioc 0 n, f (a * t) * ENNReal.ofReal (t ^ (q - 1)) =
      ENNReal.ofReal (a ^ (-q)) * ∫⁻ t in Ioc 0 (a * n), f t * ENNReal.ofReal (t ^ (q - 1)) := by
  have hemb : MeasurableEmbedding fun x : ℝ => a * x :=
    (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding
  have key := hemb.lintegral_map (μ := volume)
    ((Ioc 0 (a * n)).indicator fun t => f t * ENNReal.ofReal (t ^ (q - 1)))
  rw [Real.map_volume_mul_left ha.ne', lintegral_smul_measure,
    lintegral_indicator measurableSet_Ioc] at key
  have h2 : ∀ x : ℝ, (Ioc 0 (a * n)).indicator (fun t => f t * ENNReal.ofReal (t ^ (q - 1))) (a * x)
      = ENNReal.ofReal (a ^ (q - 1)) *
        (Ioc 0 n).indicator (fun t => f (a * t) * ENNReal.ofReal (t ^ (q - 1))) x := by
    intro x
    by_cases hx : x ∈ Ioc 0 n
    · have hx' : a * x ∈ Ioc 0 (a * n) :=
        ⟨mul_pos ha hx.1, mul_le_mul_of_nonneg_left hx.2 ha.le⟩
      rw [indicator_of_mem hx, indicator_of_mem hx', Real.mul_rpow ha.le hx.1.le,
        ENNReal.ofReal_mul (by positivity)]
      ring
    · have hx' : a * x ∉ Ioc 0 (a * n) := fun h =>
        hx ⟨(mul_pos_iff_of_pos_left ha).1 h.1, le_of_mul_le_mul_left h.2 ha⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hx', mul_zero]
  simp_rw [h2] at key
  rw [lintegral_const_mul' _ _ (by simp), lintegral_indicator measurableSet_Ioc] at key
  have h3 : ENNReal.ofReal (a ^ (-q)) =
      (ENNReal.ofReal (a ^ (q - 1)))⁻¹ * ENNReal.ofReal |a⁻¹| := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      abs_of_pos (by positivity), ← Real.rpow_neg ha.le, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
    congr 2; ring
  rw [h3, mul_assoc, ← smul_eq_mul (ENNReal.ofReal |a⁻¹|), key, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
      (by simp), one_mul]

/-- The absorption step of a good-λ argument. -/
private theorem absorb {φ ψ : ℝ → ℝ≥0∞} {q A c g : ℝ} (hq : 1 < q) (hA : 1 ≤ A) (hc : 0 < c)
    (hc1 : c ≤ 1)
    (hg : 0 < g) {e W : ℝ≥0∞} (hW : W ≠ ∞) (hφm : Measurable φ)
    (hφ : ∀ t, 0 < t → φ t ≤ W / ENNReal.ofReal t)
    (hgood : ∀ t, 0 < t → φ (A * t) ≤ e * φ (c * t) + ψ (g * t))
    (he : ENNReal.ofReal (A ^ q) * e * ENNReal.ofReal (c ^ (-q)) ≤ 1 / 2) :
    ∫⁻ t in Ioi 0, φ t * ENNReal.ofReal (t ^ (q - 1)) ≤
      2 * (ENNReal.ofReal (A ^ q) * ENNReal.ofReal (g ^ (-q))) *
        ∫⁻ t in Ioi 0, ψ t * ENNReal.ofReal (t ^ (q - 1)) := by
  have hA0 : 0 < A := by linarith
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (q - 1)) with hw
  have hwm : Measurable w := by fun_prop
  set J := ∫⁻ t in Ioi 0, ψ t * w t with hJ
  set I : ℝ → ℝ≥0∞ := fun n => ∫⁻ t in Ioc 0 n, φ t * w t with hI
  have hfin : ∀ n, 0 < n → I n ≠ ∞ := by
    intro n hn
    have h1 : I n ≤ ∫⁻ t in Ioc 0 n, W * ENNReal.ofReal (t ^ (q - 2)) := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
      calc φ t * w t ≤ W / ENNReal.ofReal t * w t := by gcongr; exact hφ t ht.1
        _ = W * ENNReal.ofReal (t ^ (q - 2)) := by
          rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos ht.1, mul_comm _ W, mul_assoc,
            hw, ← ENNReal.ofReal_mul (by have := ht.1; positivity), ← Real.rpow_neg_one t,
            ← Real.rpow_add ht.1]
          congr 3; ring
    refine ne_top_of_le_ne_top ?_ h1
    rw [lintegral_const_mul' _ _ hW]
    refine ENNReal.mul_ne_top hW ?_
    have hint : IntegrableOn (fun t : ℝ => t ^ (q - 2)) (Ioc 0 n) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hn.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact hint.lintegral_lt_top.ne
  have hmono : ∀ {m n}, m ≤ n → I m ≤ I n := fun h =>
    lintegral_mono_set (Ioc_subset_Ioc_right h)
  have hstep : ∀ n, 0 < n → I (A * n) ≤
      2 * (ENNReal.ofReal (A ^ q) * ENNReal.ofReal (g ^ (-q))) * J := by
    intro n hn
    have h1 := scale (f := φ) hA0 q n
    have h2 : ∫⁻ t in Ioc 0 n, φ (A * t) * w t ≤
        e * (ENNReal.ofReal (c ^ (-q)) * I (A * n)) + ENNReal.ofReal (g ^ (-q)) * J := by
      calc ∫⁻ t in Ioc 0 n, φ (A * t) * w t
          ≤ ∫⁻ t in Ioc 0 n, (e * (φ (c * t) * w t) + ψ (g * t) * w t) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            calc _ ≤ (e * φ (c * t) + ψ (g * t)) * w t := by gcongr; exact hgood t ht.1
              _ = _ := by ring
        _ = e * (∫⁻ t in Ioc 0 n, φ (c * t) * w t) + ∫⁻ t in Ioc 0 n, ψ (g * t) * w t := by
            have hm : Measurable fun t => φ (c * t) * w t :=
              (hφm.comp (measurable_const_mul c)).mul hwm
            rw [lintegral_add_left (hm.const_mul e)]
            congr 1
            exact lintegral_const_mul _ hm
        _ ≤ _ := by
            have s1 : ∫⁻ t in Ioc 0 n, φ (c * t) * w t =
              ENNReal.ofReal (c ^ (-q)) * I (c * n) := scale hc q n
            have s2 : ∫⁻ t in Ioc 0 n, ψ (g * t) * w t =
              ENNReal.ofReal (g ^ (-q)) * ∫⁻ t in Ioc 0 (g * n), ψ t * w t := scale hg q n
            rw [s1, s2]
            gcongr e * (_ * ?_) + _ * ?_
            · exact hmono (by nlinarith)
            · exact lintegral_mono_set Ioc_subset_Ioi_self
    have h3 : I (A * n) = ENNReal.ofReal (A ^ q) * ∫⁻ t in Ioc 0 n, φ (A * t) * w t := by
      rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hA0]
      simp [hI, hw]
    have h4 : I (A * n) ≤ 1 / 2 * I (A * n) +
        ENNReal.ofReal (A ^ q) * ENNReal.ofReal (g ^ (-q)) * J := by
      calc I (A * n) = _ := h3
        _ ≤ ENNReal.ofReal (A ^ q) * (e * (ENNReal.ofReal (c ^ (-q)) * I (A * n)) +
              ENNReal.ofReal (g ^ (-q)) * J) := by gcongr
        _ = ENNReal.ofReal (A ^ q) * e * ENNReal.ofReal (c ^ (-q)) * I (A * n) +
              ENNReal.ofReal (A ^ q) * ENNReal.ofReal (g ^ (-q)) * J := by ring
        _ ≤ _ := by gcongr
    have hf := hfin (A * n) (by positivity)
    set Y := ENNReal.ofReal (A ^ q) * ENNReal.ofReal (g ^ (-q)) * J with hY
    rcases eq_or_ne Y ∞ with hYt | hYt
    · have : 2 * (ENNReal.ofReal (A ^ q) * ENNReal.ofReal (g ^ (-q))) * J = 2 * Y := by
        rw [hY]; ring
      rw [this, hYt]; simp
    · have : 2 * (ENNReal.ofReal (A ^ q) * ENNReal.ofReal (g ^ (-q))) * J = 2 * Y := by
        rw [hY]; ring
      rw [this]
      lift I (A * n) to ℝ≥0 using hf with i hi
      lift Y to ℝ≥0 using hYt with y hy
      have h5 : (i : ℝ≥0∞) ≤ ((1 / 2 * i + y : ℝ≥0) : ℝ≥0∞) := by
        refine h4.trans (le_of_eq ?_); push_cast; simp
      have h6 : i ≤ 1 / 2 * i + y := by exact_mod_cast h5
      have h7 : i ≤ 2 * y := by
        have h6' : (i : ℝ) ≤ 1 / 2 * i + y := by exact_mod_cast h6
        have : (i : ℝ) ≤ 2 * y := by linarith
        exact_mod_cast this
      exact_mod_cast h7
  have hU : (Ioi (0 : ℝ)) = ⋃ n : ℕ, Ioc 0 (A * (n + 1)) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioc, exists_and_left, iff_self_and]
    intro ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, by nlinarith⟩
  have hdir : Monotone fun n : ℕ => Ioc 0 (A * ((n : ℝ) + 1)) := by
    intro m n hmn
    refine Ioc_subset_Ioc_right ?_
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  rw [hU, setLIntegral_iUnion_of_directed _ hdir.directed_le]
  exact iSup_le fun n => hstep _ (by positivity)

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

end

section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} {D : ℝ≥0}

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem Dbl.locallyFinite (hD : Dbl μ D) : IsLocallyFiniteMeasure μ :=
  ⟨fun x => ⟨closedBall x 1, closedBall_mem_nhds x one_pos, (hD.fin x 1).lt_top⟩⟩

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem Dbl.unif (hD : Dbl μ D) : IsUnifLocDoublingMeasure μ :=
  ⟨⟨D, eventually_mem_nhdsWithin.mono fun ε hε x => hD.dbl x ε hε⟩⟩

private theorem ae_le_MF (hD : Dbl μ D) {h : X → ℝ≥0∞} (hm : AEMeasurable h μ)
    (hh : ∫⁻ y, h y ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, h x ≤ MF μ h x := by
  have := hD.locallyFinite
  have := hD.unif
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily μ 1).ae_tendsto_lintegral_div hm hh]
    with x hx
  have ht : Tendsto (fun r : ℝ => closedBall x r) (𝓝[>] 0)
      ((IsUnifLocDoublingMeasure.vitaliFamily μ 1).filterAt x) :=
    IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt μ (fun _ => x) id tendsto_id
      (eventually_mem_nhdsWithin.mono fun r hr => mem_closedBall_self (by
        simpa using (mem_Ioi.1 hr).le))
  refine le_of_tendsto (hx.comp ht) (eventually_mem_nhdsWithin.mono fun r hr => ?_)
  exact avg_le_MF h x hr

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem MF_trunc (hD : Dbl μ D) (k : X → ℝ≥0∞) (_hk : Measurable k) (l : ℝ≥0∞) (x : X) :
    MF μ k x ≤ MF μ ({y | l < k y}.indicator k) x + l := by
  refine iSup₂_le fun r hr => ?_
  rw [avg_le_iff hD hr, add_mul]
  calc ∫⁻ y in closedBall x r, k y ∂μ
      ≤ ∫⁻ y in closedBall x r, ({y | l < k y}.indicator k y + l) ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : l < k y
        · simp [indicator, hy]
        · simpa [indicator, hy] using not_lt.1 hy
    _ = ∫⁻ y in closedBall x r, {y | l < k y}.indicator k y ∂μ + l * μ (closedBall x r) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ _ := by
        gcongr
        exact (avg_le_iff hD hr).1 (avg_le_MF _ x hr)

/-- Strong type bound for the maximal function in layer-cake form. -/
private theorem strong (hD : Dbl μ D) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ k : X → ℝ≥0∞, Measurable k →
      ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < MF μ k x} * ENNReal.ofReal (t ^ (q - 1)) ≤
        C * ∫⁻ y, k y ^ q ∂μ := by
  have := hD.locallyFinite
  have hD0 : (D : ℝ≥0∞) ≠ 0 := by
    have := hD.one
    simp only [ne_eq, ENNReal.coe_eq_zero]
    rintro rfl
    simp at this
  refine ⟨2 * D ^ 3 * (2 ^ (q - 1) / (q - 1)).toNNReal, fun k hk => ?_⟩
  have hpt : ∀ t ∈ Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < MF μ k x} * ENNReal.ofReal (t ^ (q - 1))
      ≤ ∫⁻ y, 2 * (D : ℝ≥0∞) ^ 3 * ({y | ENNReal.ofReal (t / 2) < k y}.indicator k y *
        ENNReal.ofReal (t ^ (q - 2))) ∂μ := by
    intro t ht
    have ht : 0 < t := ht
    set l := ENNReal.ofReal (t / 2) with hl
    have hl0 : l ≠ 0 := by simp [hl, ht]
    have hl1 : l ≠ ∞ := by simp [hl]
    have h2l : ENNReal.ofReal t = l + l := by
      rw [hl, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    set kt := {y | l < k y}.indicator k with hkt
    have hktm : Measurable kt := hk.indicator (measurableSet_lt measurable_const hk)
    have h1 : μ {x | ENNReal.ofReal t < MF μ k x} ≤ (D : ℝ≥0∞) ^ 3 / l * ∫⁻ y, kt y ∂μ := by
      rcases eq_or_ne (∫⁻ y, kt y ∂μ) ∞ with h | h
      · rw [h, ENNReal.mul_top]
        · exact le_top
        · simp only [ne_eq, ENNReal.div_eq_zero_iff, hl1, or_false]
          exact pow_ne_zero _ hD0
      · refine (measure_mono fun x hx => ?_).trans (weak hD h hl0 hl1)
        have h3 := MF_trunc hD k hk l x
        have h4 : l + l < MF μ kt x + l := by
          rw [← h2l]; exact lt_of_lt_of_le hx h3
        exact lt_of_add_lt_add_right h4
    rw [lintegral_const_mul _ (hktm.mul_const _), lintegral_mul_const _ hktm]
    calc _ ≤ (D : ℝ≥0∞) ^ 3 / l * (∫⁻ y, kt y ∂μ) * ENNReal.ofReal (t ^ (q - 1)) := by gcongr
      _ = _ := by
        have h5 : ENNReal.ofReal (t ^ (q - 1)) = l * (2 * ENNReal.ofReal (t ^ (q - 2))) := by
          rw [hl, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add ht, Real.rpow_one]; ring
        rw [h5]
        calc _ = (D : ℝ≥0∞) ^ 3 / l * l *
              (2 * ((∫⁻ y, kt y ∂μ) * ENNReal.ofReal (t ^ (q - 2)))) := by
              ring
          _ = _ := by rw [ENNReal.div_mul_cancel hl0 hl1]; ring
  refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
  have hmeas : Measurable (uncurry fun (t : ℝ) (y : X) =>
      2 * (D : ℝ≥0∞) ^ 3 * ({y | ENNReal.ofReal (t / 2) < k y}.indicator k y *
        ENNReal.ofReal (t ^ (q - 2)))) := by
    refine Measurable.const_mul (Measurable.mul ?_ (by fun_prop)) _
    have : (fun a : ℝ × X => {y | ENNReal.ofReal (a.1 / 2) < k y}.indicator k a.2) =
        {a : ℝ × X | ENNReal.ofReal (a.1 / 2) < k a.2}.indicator (fun a => k a.2) := by
      ext a; simp [indicator]
    rw [this]
    exact (hk.comp measurable_snd).indicator
      (measurableSet_lt (by fun_prop) (hk.comp measurable_snd))
  rw [lintegral_lintegral_swap hmeas.aemeasurable, ← lintegral_const_mul _ (hk.pow_const q)]
  refine lintegral_mono fun y => ?_
  rcases eq_or_ne (k y) ∞ with hy | hy
  · rw [hy, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top]
    · exact le_top
    · have : 0 < 2 ^ (q - 1) / (q - 1) := div_pos (by positivity) (by linarith)
      have h2 := hD.one
      simp only [ne_eq, ENNReal.coe_eq_zero, mul_eq_zero, Real.toNNReal_eq_zero, not_or, not_le]
      refine ⟨⟨by simp, pow_ne_zero _ ?_⟩, this⟩
      rintro rfl; simp at h2
  · lift k y to ℝ≥0 using hy with κ hκ
    have h6 : ∀ t ∈ Ioi (0 : ℝ), 2 * (D : ℝ≥0∞) ^ 3 *
        ({y | ENNReal.ofReal (t / 2) < k y}.indicator k y * ENNReal.ofReal (t ^ (q - 2))) ≤
        (Ioc (0 : ℝ) (2 * κ)).indicator
          (fun t => 2 * (D : ℝ≥0∞) ^ 3 * κ * ENNReal.ofReal (t ^ (q - 2))) t := by
      intro t ht
      have ht : 0 < t := ht
      by_cases h : ENNReal.ofReal (t / 2) < k y
      · have : t ∈ Ioc (0 : ℝ) (2 * κ) := by
          rw [← hκ, ENNReal.ofReal_lt_coe_iff (by positivity)] at h
          exact ⟨ht, by linarith⟩
        rw [indicator_of_mem this, indicator_of_mem (by exact h), ← hκ, mul_assoc _ (κ : ℝ≥0∞)]
      · rw [indicator_of_notMem (by exact h)]; simp
    refine (setLIntegral_mono' measurableSet_Ioi h6).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ (by finiteness)]
    have h2κ : (0 : ℝ) ≤ 2 * κ := by positivity
    have hint : IntegrableOn (fun t : ℝ => t ^ (q - 2)) (Ioc 0 (2 * κ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h2κ]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => by
        have := ht.1; positivity)),
      ← intervalIntegral.integral_of_le h2κ, integral_rpow (Or.inl (by linarith))]
    refine le_of_eq ?_
    have h7 : ENNReal.ofReal (((2 * κ : ℝ) ^ (q - 2 + 1) - 0 ^ (q - 2 + 1)) / (q - 2 + 1)) =
        ((2 ^ (q - 1) / (q - 1)).toNNReal : ℝ≥0∞) * (κ : ℝ≥0∞) ^ (q - 1) := by
      rw [show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith), sub_zero,
        Real.mul_rpow (by norm_num) κ.coe_nonneg, ← ENNReal.ofReal_coe_nnreal (p := κ),
        ENNReal.ofReal_rpow_of_nonneg κ.coe_nonneg (by linarith),
        show ((2 ^ (q - 1) / (q - 1)).toNNReal : ℝ≥0∞) = ENNReal.ofReal (2 ^ (q - 1) / (q - 1))
          from rfl, ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by linarith))]
      congr 1; ring
    rw [h7, show (κ : ℝ≥0∞) ^ q = κ * (κ : ℝ≥0∞) ^ (q - 1) by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]]
    push_cast; ring

/-- **Real-variable `Lᵖ` extrapolation on a doubling space.** With `h = |T f|²` and `k = |f|²`,
an `L²` bound on balls plus a local sup bound (`Loc`) give the `L^{2q}` bound for every `q > 1`. -/
private theorem extrapolation (hD : Dbl μ D) (C₀ C₁ : ℝ≥0) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ h k : X → ℝ≥0∞, Measurable h → Measurable k → ∫⁻ y, h y ∂μ ≠ ∞ →
      Loc μ C₀ C₁ h k → ∫⁻ y, h y ^ q ∂μ ≤ C * ∫⁻ y, k y ^ q ∂μ := by
  obtain ⟨Cs, hCs⟩ := strong hD hq
  have hq0 : 0 < q := by linarith
  set A : ℝ≥0 := 1 + D ^ 4 + 4 * C₁ with hA
  have hA1 : 1 ≤ A := by rw [hA, add_assoc]; exact le_self_add
  have hA2 : D ^ 4 ≤ A := by rw [hA, add_comm 1, add_assoc]; exact le_self_add
  have hA3 : 4 * C₁ ≤ A := by rw [hA]; exact le_add_self
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le one_pos (by exact_mod_cast hD.one)
  set c : ℝ := ((D : ℝ) ^ 2)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hD.one))
  set B : ℝ := (A : ℝ) ^ q * (2 * D ^ 7 * C₀) * c ^ (-q) with hB
  have hB0 : 0 ≤ B := by positivity
  set g : ℝ≥0 := (1 / (2 * B + 1)).toNNReal with hg
  have hgr : (g : ℝ) = 1 / (2 * B + 1) := Real.coe_toNNReal _ (by positivity)
  have hg0 : (0 : ℝ) < g := by rw [hgr]; positivity
  have hg1 : g ≤ 1 := by
    rw [← NNReal.coe_le_coe, hgr, NNReal.coe_one, div_le_one (by positivity)]; linarith
  refine ⟨q.toNNReal * (2 * (((A : ℝ) ^ q).toNNReal * ((g : ℝ) ^ (-q)).toNNReal) * Cs),
    fun h k hh hk hfin hloc => ?_⟩
  set φ : ℝ → ℝ≥0∞ := fun t => μ {x | ENNReal.ofReal t < MF μ h x} with hφ
  set ψ : ℝ → ℝ≥0∞ := fun t => μ {x | ENNReal.ofReal t < MF μ k x} with hψ
  have hanti : Antitone φ := fun s t hst => measure_mono fun x hx =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hx
  have key := absorb (φ := φ) (ψ := ψ) (q := q) (A := A) (c := c) (g := g)
    (e := ((2 * D ^ 7 * C₀ * g : ℝ≥0) : ℝ≥0∞))
    (W := (D : ℝ≥0∞) ^ 3 * ∫⁻ y, h y ∂μ) hq (by exact_mod_cast hA1) hc0 hc1 hg0
    (by finiteness) hanti.measurable ?_ ?_ ?_
  · have hfinae : ∀ᵐ y ∂μ, h y < ∞ := ae_lt_top hh hfin
    calc ∫⁻ y, h y ^ q ∂μ = ∫⁻ y, ENNReal.ofReal ((h y).toReal ^ q) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hfinae] with y hy
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le,
            ENNReal.ofReal_toReal hy.ne]
      _ = ENNReal.ofReal q * ∫⁻ t in Ioi 0, μ {y | t < (h y).toReal} *
            ENNReal.ofReal (t ^ (q - 1)) :=
          lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun y => ENNReal.toReal_nonneg)
            hh.ennreal_toReal.aemeasurable hq0
      _ ≤ ENNReal.ofReal q * ∫⁻ t in Ioi 0, φ t * ENNReal.ofReal (t ^ (q - 1)) := by
          gcongr _ * ?_
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          gcongr ?_ * _
          refine measure_mono_ae ?_
          filter_upwards [hfinae, ae_le_MF hD hh.aemeasurable hfin] with y hy hy' hty
          have : ENNReal.ofReal t < h y := by
            rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy.ne]; exact hty
          exact lt_of_lt_of_le this hy'
      _ ≤ ENNReal.ofReal q * (2 * (ENNReal.ofReal ((A : ℝ) ^ q) * ENNReal.ofReal ((g : ℝ) ^ (-q))) *
            (Cs * ∫⁻ y, k y ^ q ∂μ)) := by
          gcongr
          exact key.trans (by gcongr; exact hCs k hk)
      _ = _ := by simp only [ENNReal.ofReal]; push_cast; ring
  · intro t ht
    refine (weak hD hfin (by simpa using ht) (by simp)).trans (le_of_eq ?_)
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
  · intro t ht
    have hl0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
    have h1 := good hD hfin hloc hA1 hA2 hA3 hg1 hl0 (by simp)
    have hAt : ENNReal.ofReal ((A : ℝ) * t) = A * ENNReal.ofReal t := by
      rw [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have hgt : ENNReal.ofReal ((g : ℝ) * t) = g * ENNReal.ofReal t := by
      rw [ENNReal.ofReal_mul g.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have hct : ENNReal.ofReal (c * t) = ENNReal.ofReal t / (D : ℝ≥0∞) ^ 2 := by
      rw [ENNReal.ofReal_mul hc0.le, hc, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.div_eq_inv_mul, ENNReal.ofReal_pow D.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    simp only [hφ, hψ, hAt, hgt, hct]
    refine le_trans ?_ (add_le_add_left h1 _)
    refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
    by_cases hx2 : MF μ k x ≤ g * ENNReal.ofReal t
    · exact Or.inl ⟨hx, hx2⟩
    · exact Or.inr (not_le.1 hx2)
  · rw [← ENNReal.ofReal_coe_nnreal (p := 2 * D ^ 7 * C₀ * g), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (A : ℝ) ^ q * ((2 * D ^ 7 * C₀ * g : ℝ≥0) : ℝ) * c ^ (-q) = B * g := by
      rw [hB]; push_cast; ring
    rw [this, hgr, mul_one_div, div_le_iff₀ (by positivity)]; linarith

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

end

section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} {D : ℝ≥0}

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem avg_congr {h h' : X → ℝ≥0∞} (hh : h =ᵐ[μ] h') : avg μ h = avg μ h' := by
  funext x r
  unfold avg
  rw [lintegral_congr_ae (ae_restrict_of_ae hh)]

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem MF_congr {h h' : X → ℝ≥0∞} (hh : h =ᵐ[μ] h') : MF μ h = MF μ h' := by
  funext x; unfold MF; rw [avg_congr hh]

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem Loc.congr {C₀ C₁ : ℝ≥0} {h h' k k' : X → ℝ≥0∞} (hh : h =ᵐ[μ] h') (hk : k =ᵐ[μ] k')
    (hl : Loc μ C₀ C₁ h k) : Loc μ C₀ C₁ h' k' := by
  intro x r hr
  obtain ⟨a, b, h1, h2, h3, h4⟩ := hl x r hr
  refine ⟨a, b, h1, ?_, ?_, ?_⟩
  · filter_upwards [h2, hh] with y hy hy' using hy' ▸ hy
  · rwa [← lintegral_congr_ae (ae_restrict_of_ae hk)]
  · rwa [← avg_congr hh, ← MF_congr hk]

/-- `extrapolation` for a.e. measurable functions. -/
private theorem extrapolation' (hD : Dbl μ D) (C₀ C₁ : ℝ≥0) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ≥0, ∀ h k : X → ℝ≥0∞, AEMeasurable h μ → AEMeasurable k μ → ∫⁻ y, h y ∂μ ≠ ∞ →
      Loc μ C₀ C₁ h k → ∫⁻ y, h y ^ q ∂μ ≤ C * ∫⁻ y, k y ^ q ∂μ := by
  obtain ⟨C, hC⟩ := extrapolation hD C₀ C₁ hq
  refine ⟨C, fun h k hh hk hfin hl => ?_⟩
  have h1 := hC _ _ hh.measurable_mk hk.measurable_mk
    (by rwa [← lintegral_congr_ae hh.ae_eq_mk]) (hl.congr hh.ae_eq_mk hk.ae_eq_mk)
  have e1 : ∫⁻ y, h y ^ q ∂μ = ∫⁻ y, hh.mk h y ^ q ∂μ :=
    lintegral_congr_ae (hh.ae_eq_mk.mono fun y hy => congrArg (· ^ q) hy)
  have e2 : ∫⁻ y, k y ^ q ∂μ = ∫⁻ y, hk.mk k y ^ q ∂μ :=
    lintegral_congr_ae (hk.ae_eq_mk.mono fun y hy => congrArg (· ^ q) hy)
  rw [e1, e2]; exact h1

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Cauchy–Schwarz for averages. -/
private theorem avg_sq (hD : Dbl μ D) {h : X → ℝ≥0∞} (hh : AEMeasurable h μ) (x : X) {r : ℝ}
    (hr : 0 < r) :
    avg μ h x r ^ 2 ≤ avg μ (fun y => h y ^ 2) x r := by
  have h0 := hD.pos x r hr
  have h1 := hD.fin x r
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (closedBall x r))
    (Real.HolderConjugate.two_two) hh.restrict (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at h2
  have h3 : (∫⁻ y in closedBall x r, h y ∂μ) ^ 2 ≤
      (∫⁻ y in closedBall x r, h y ^ 2 ∂μ) * μ (closedBall x r) := by
    calc _ ≤ ((∫⁻ y in closedBall x r, h y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          μ (closedBall x r) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
  unfold avg
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl h1)]
  calc ((∫⁻ y in closedBall x r, h y ∂μ) / μ (closedBall x r)) ^ 2 * μ (closedBall x r)
      = (∫⁻ y in closedBall x r, h y ∂μ) ^ 2 * (μ (closedBall x r))⁻¹ *
          ((μ (closedBall x r))⁻¹ * μ (closedBall x r)) := by rw [ENNReal.div_eq_inv_mul]; ring
    _ ≤ (∫⁻ y in closedBall x r, h y ^ 2 ∂μ) * μ (closedBall x r) * (μ (closedBall x r))⁻¹ *
          ((μ (closedBall x r))⁻¹ * μ (closedBall x r)) := by gcongr
    _ = _ := by
        rw [ENNReal.inv_mul_cancel h0 h1, mul_one, mul_assoc, ENNReal.mul_inv_cancel h0 h1, mul_one]

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem MF_sq (hD : Dbl μ D) {h : X → ℝ≥0∞} (hh : AEMeasurable h μ) (x : X) :
    MF μ h x ^ 2 ≤ MF μ (fun y => h y ^ 2) x := by
  have h1 : MF μ h x ≤ MF μ (fun y => h y ^ 2) x ^ (1 / 2 : ℝ) := by
    refine iSup₂_le fun r hr => ?_
    have := (avg_sq hD hh x hr).trans (avg_le_MF _ x hr)
    calc avg μ h x r = (avg μ h x r ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := by gcongr
  calc _ ≤ (MF μ (fun y => h y ^ 2) x ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Dyadic decay of a kernel `κ y z w` (a bound for `|K y w - K z w|`) away from the ball
containing `y` and `z`. -/
private def DyadicDecay (μ : Measure X) (Cκ : ℝ≥0) (θ : ℝ≥0) (κ : X → X → X → ℝ≥0∞) : Prop :=
  ∀ x r, 0 < r → ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, ∀ j : ℕ, 1 ≤ j →
    ∀ w ∈ closedBall x (2 ^ (j + 1) * r) \ closedBall x (2 ^ j * r),
      κ y z w ≤ Cκ * θ ^ j / μ (closedBall x (2 ^ (j + 1) * r))

omit [SecondCountableTopology X] in
private theorem tail_bound (hD : Dbl μ D) {Cκ θ : ℝ≥0} (hθ : θ < 1) {κ : X → X → X → ℝ≥0∞}
    (hκ : DyadicDecay μ Cκ θ κ) {f : X → ℝ≥0∞} {x : X} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w ∈ closedBall x (2 * r), f w = 0) {y z : X} (hy : y ∈ closedBall x r)
    (hz : z ∈ closedBall x r) :
    ∫⁻ w, κ y z w * f w ∂μ ≤ (Cκ * (1 - θ)⁻¹ : ℝ≥0) * MF μ f x := by
  set A : ℕ → Set X := fun j => closedBall x (2 ^ (j + 2) * r) \ closedBall x (2 ^ (j + 1) * r)
    with hA
  have hAm : ∀ j, MeasurableSet (A j) := fun j => measurableSet_closedBall.diff
    measurableSet_closedBall
  have hcov : ∀ w, κ y z w * f w ≤ ∑' j, (A j).indicator (fun w => κ y z w * f w) w := by
    intro w
    by_cases hw : w ∈ closedBall x (2 * r)
    · simp [hf w hw]
    · have hex : ∃ n : ℕ, dist w x ≤ 2 ^ (n + 2) * r := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist w x / r) (one_lt_two : (1 : ℝ) < 2)
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ hr] at hn
        refine hn.le.trans ?_
        gcongr
        · norm_num
        · omega
      classical
      have hj := Nat.find_spec hex
      have hwA : w ∈ A (Nat.find hex) := by
        refine ⟨hj, fun hcon => ?_⟩
        rw [mem_closedBall] at hcon
        rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0] at hcon; exact hw (by simpa using hcon)
        · refine Nat.find_min hex (Nat.sub_lt h0 one_pos) ?_
          have : Nat.find hex - 1 + 2 = Nat.find hex + 1 := by omega
          rw [this]; exact hcon
      have h1 : κ y z w * f w = (A (Nat.find hex)).indicator (fun w => κ y z w * f w) w := by
        rw [indicator_of_mem hwA]
      rw [h1]
      exact le_tsum (f := fun j => (A j).indicator (fun w => κ y z w * f w) w) _
  have hterm : ∀ j, ∫⁻ w, (A j).indicator (fun w => κ y z w * f w) w ∂μ ≤
      (Cκ * θ ^ (j + 1) : ℝ≥0) * MF μ f x := by
    intro j
    have hpos : 0 < 2 ^ (j + 2) * r := by positivity
    rw [lintegral_indicator (hAm j)]
    calc ∫⁻ w in A j, κ y z w * f w ∂μ
        ≤ ∫⁻ w in A j, Cκ * θ ^ (j + 1) / μ (closedBall x (2 ^ (j + 2) * r)) * f w ∂μ := by
          refine setLIntegral_mono' (hAm j) fun w hw => ?_
          gcongr
          exact hκ x r hr y hy z hz (j + 1) (by omega) w hw
      _ = Cκ * θ ^ (j + 1) / μ (closedBall x (2 ^ (j + 2) * r)) * ∫⁻ w in A j, f w ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.div_ne_top (by finiteness) (hD.pos _ _ hpos))
      _ ≤ Cκ * θ ^ (j + 1) / μ (closedBall x (2 ^ (j + 2) * r)) *
            ∫⁻ w in closedBall x (2 ^ (j + 2) * r), f w ∂μ := by
          gcongr
          exact sdiff_subset
      _ = (Cκ * θ ^ (j + 1) : ℝ≥0) * avg μ f x (2 ^ (j + 2) * r) := by
          unfold avg
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; push_cast; ring
      _ ≤ _ := by gcongr; exact avg_le_MF f x hpos
  have hone : (1 - (θ : ℝ≥0∞))⁻¹ = ((1 - θ)⁻¹ : ℝ≥0) := by
    rw [ENNReal.coe_inv (by simpa [tsub_eq_zero_iff_le] using hθ)]; simp
  by_cases hmeas : (∑' j, ∫⁻ w, (A j).indicator (fun w => κ y z w * f w) w ∂μ) = ∞ ∨ True
  · calc ∫⁻ w, κ y z w * f w ∂μ = ∫⁻ w in ⋃ j, A j, κ y z w * f w ∂μ := by
          rw [setLIntegral_eq_of_support_subset]
          intro w hw
          have hw' : w ∉ closedBall x (2 * r) := fun h => hw (by simp [hf w h])
          by_contra hcon
          have h1 := hcov w
          have h2 : ∑' j, (A j).indicator (fun w => κ y z w * f w) w = 0 :=
            tsum_eq_zero_iff.2 fun j => indicator_of_notMem
              (fun h => hcon (mem_iUnion.2 ⟨j, h⟩)) _
          rw [h2] at h1
          exact hw (le_antisymm h1 zero_le)
      _ ≤ ∑' j, ∫⁻ w in A j, κ y z w * f w ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' j : ℕ, (Cκ * θ ^ (j + 1) : ℝ≥0) * MF μ f x := by
          refine tsum_le_tsum fun j => ?_
          rw [← lintegral_indicator (hAm j)]; exact hterm j
      _ = (∑' j : ℕ, (Cκ * θ ^ (j + 1) : ℝ≥0) : ℝ≥0∞) * MF μ f x := ENNReal.tsum_mul_right
      _ ≤ _ := by
          gcongr
          calc (∑' j : ℕ, ((Cκ * θ ^ (j + 1) : ℝ≥0) : ℝ≥0∞))
              ≤ ∑' j : ℕ, (Cκ : ℝ≥0∞) * (θ : ℝ≥0∞) ^ j := by
                refine tsum_le_tsum fun j => ?_
                push_cast
                exact mul_le_mul' le_rfl
                  (pow_le_pow_of_le_one zero_le (by exact_mod_cast hθ.le) (Nat.le_succ j))
            _ = _ := by
                rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hone]; push_cast; rfl
  · simp at hmeas

/-- **Calderón–Zygmund `Lᵖ` estimate for `p > 2` on a doubling space.** An additive operator
bounded on `L²` whose off-diagonal differences are controlled by a kernel with dyadic decay
satisfies an `Lᵖ` bound on `L²` inputs (`MemLp f 2 μ`), with a constant depending only on the
data. -/
private theorem calderon_zygmund {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (hD : Dbl μ D) (C₂ Cκ θ : ℝ≥0) (hθ : θ < 1) {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ (T : (X → E) → X → F) (κ : X → X → X → ℝ≥0∞),
      (∀ f, MemLp f 2 μ → AEStronglyMeasurable (T f) μ) →
      (∀ f g, MemLp f 2 μ → MemLp g 2 μ → T (f + g) =ᵐ[μ] T f + T g) →
      (∀ f, MemLp f 2 μ → ∫⁻ y, ‖T f y‖ₑ ^ 2 ∂μ ≤ C₂ * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) →
      DyadicDecay μ Cκ θ κ →
      (∀ f, MemLp f 2 μ → ∀ x r, 0 < r → (∀ w ∈ closedBall x (2 * r), f w = 0) →
        ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, y ∈ closedBall x r → z ∈ closedBall x r →
          ‖T f y - T f z‖ₑ ≤ ∫⁻ w, κ y z w * ‖f w‖ₑ ∂μ) →
      ∀ f, MemLp f 2 μ → ∫⁻ y, ‖T f y‖ₑ ^ p ∂μ ≤ C * ∫⁻ y, ‖f y‖ₑ ^ p ∂μ := by
  set S : ℝ≥0 := Cκ * (1 - θ)⁻¹ with hS
  obtain ⟨C, hC⟩ := extrapolation' hD (2 * C₂) (8 + 8 * C₂ * D + 4 * S ^ 2)
    (q := p / 2) (by linarith)
  refine ⟨C, fun T κ hTm hadd hT2 hκ hker f hf => ?_⟩
  have hpow : ∀ a : ℝ≥0∞, a ^ p = (a ^ 2) ^ (p / 2) := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hf2 : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≠ ∞ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hf.aestronglyMeasurable).1 hf
    simpa using this.ne
  refine hC _ _ ((hTm f hf).eNorm.pow_const 2) (hf.aestronglyMeasurable.eNorm.pow_const 2)
    (ne_top_of_le_ne_top (by finiteness) (hT2 f hf)) ?_
  intro x r hr
  set f₁ := (closedBall x (2 * r)).indicator f with hf₁
  set f₂ := (closedBall x (2 * r))ᶜ.indicator f with hf₂
  have hBm : MeasurableSet (closedBall x (2 * r)) := measurableSet_closedBall
  have hm₁ : MemLp f₁ 2 μ := hf.indicator hBm.nullMeasurableSet
  have hm₂ : MemLp f₂ 2 μ := hf.indicator hBm.compl.nullMeasurableSet
  have hsum : f₁ + f₂ = f := indicator_self_add_compl _ _
  have hTsum : T f =ᵐ[μ] T f₁ + T f₂ := by rw [← hsum]; exact hadd _ _ hm₁ hm₂
  have hsq : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b
    rcases eq_or_ne a ∞ with rfl | ha
    · simp
    rcases eq_or_ne b ∞ with rfl | hb
    · simp
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    have : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
    exact_mod_cast this
  set m := μ (closedBall x r) with hm
  have hm0 : m ≠ 0 := hD.pos x r hr
  have hm1 : m ≠ ∞ := hD.fin x r
  set k : X → ℝ≥0∞ := fun y => ‖f y‖ₑ ^ 2 with hk
  have hk₁ : ∫⁻ y, ‖f₁ y‖ₑ ^ 2 ∂μ = ∫⁻ y in closedBall x (2 * r), k y ∂μ := by
    rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ closedBall x (2 * r) <;> simp [hf₁, hk, hy, indicator]
  have hT₁ : ∫⁻ y, ‖T f₁ y‖ₑ ^ 2 ∂μ ≤ C₂ * ∫⁻ y in closedBall x (2 * r), k y ∂μ :=
    hk₁ ▸ hT2 f₁ hm₁
  set Mk := MF μ k x with hMk
  have hkavg : ∫⁻ y in closedBall x (2 * r), k y ∂μ ≤ D * Mk * m := by
    have h1 := (avg_le_iff hD (by positivity)).1
      (avg_le_MF (μ := μ) k x (r := 2 * r) (by positivity))
    calc _ ≤ _ := h1
      _ ≤ Mk * (D * m) := by gcongr; exact hD.dbl x r hr
      _ = _ := by ring
  have hMf : MF μ (fun w => ‖f₂ w‖ₑ) x ^ 2 ≤ Mk := by
    refine (MF_sq hD hm₂.aestronglyMeasurable.eNorm x).trans (iSup₂_mono fun s hs => ?_)
    unfold avg
    gcongr with y
    change ‖f₂ y‖ₑ ^ 2 ≤ ‖f y‖ₑ ^ 2
    gcongr
    exact eNorm_indicator_le_eNorm_self _ _
  have hker₂ := hker f₂ hm₂ x r hr fun w hw => by simp [hf₂, hw]
  -- pointwise bound for the far part
  have hfar : ∀ᵐ y ∂μ, y ∈ closedBall x r →
      ‖T f₂ y‖ₑ ^ 2 ≤ 2 * avg μ (fun z => ‖T f₂ z‖ₑ ^ 2) x r + 2 * (S ^ 2 * Mk) := by
    filter_upwards [hker₂] with y hy hyB
    have h1 : ∀ᵐ z ∂μ, z ∈ closedBall x r →
        ‖T f₂ y‖ₑ ^ 2 ≤ 2 * ‖T f₂ z‖ₑ ^ 2 + 2 * (S ^ 2 * Mk) := by
      filter_upwards [hy] with z hz hzB
      have h2 : ‖T f₂ y - T f₂ z‖ₑ ≤ S * MF μ (fun w => ‖f₂ w‖ₑ) x :=
        (hz hyB hzB).trans (tail_bound hD hθ hκ hr (fun w hw => by simp [hf₂, hw]) hyB hzB)
      calc ‖T f₂ y‖ₑ ^ 2 = ‖T f₂ z + (T f₂ y - T f₂ z)‖ₑ ^ 2 := by congr 2; abel
        _ ≤ (‖T f₂ z‖ₑ + ‖T f₂ y - T f₂ z‖ₑ) ^ 2 := by gcongr; exact eNorm_add_le _ _
        _ ≤ 2 * ‖T f₂ z‖ₑ ^ 2 + 2 * ‖T f₂ y - T f₂ z‖ₑ ^ 2 := hsq _ _
        _ ≤ 2 * ‖T f₂ z‖ₑ ^ 2 + 2 * (S * MF μ (fun w => ‖f₂ w‖ₑ) x) ^ 2 := by gcongr
        _ ≤ _ := by rw [mul_pow]; gcongr
    have h3 := setLIntegral_mono_ae' (μ := μ) measurableSet_closedBall h1
    rw [setLIntegral_const, lintegral_add_right _ measurable_const, setLIntegral_const,
      lintegral_const_mul'' _ ((hTm f₂ hm₂).eNorm.pow_const 2).restrict] at h3
    have h4 : (∫⁻ z in closedBall x r, ‖T f₂ z‖ₑ ^ 2 ∂μ) =
        avg μ (fun z => ‖T f₂ z‖ₑ ^ 2) x r * m := by
      unfold avg; rw [ENNReal.div_mul_cancel hm0 hm1]
    rw [h4, ← mul_assoc, ← add_mul] at h3
    exact (ENNReal.mul_le_mul_iff_left hm0 hm1).1 h3
  have hT₂ : avg μ (fun z => ‖T f₂ z‖ₑ ^ 2) x r ≤
      2 * avg μ (fun z => ‖T f z‖ₑ ^ 2) x r + 2 * (C₂ * D * Mk) := by
    rw [avg_le_iff hD hr]
    have h1 : ∀ᵐ y ∂μ, ‖T f₂ y‖ₑ ^ 2 ≤ 2 * ‖T f y‖ₑ ^ 2 + 2 * ‖T f₁ y‖ₑ ^ 2 := by
      filter_upwards [hTsum] with y hy
      have : T f₂ y = T f y + -T f₁ y := by rw [hy, Pi.add_apply]; abel
      calc _ ≤ (‖T f y‖ₑ + ‖T f₁ y‖ₑ) ^ 2 := by
            rw [this]; gcongr; exact (eNorm_add_le _ _).trans (by rw [eNorm_neg])
        _ ≤ _ := hsq _ _
    calc ∫⁻ y in closedBall x r, ‖T f₂ y‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ y in closedBall x r, (2 * ‖T f y‖ₑ ^ 2 + 2 * ‖T f₁ y‖ₑ ^ 2) ∂μ :=
          lintegral_mono_ae (ae_restrict_of_ae h1)
      _ = 2 * ∫⁻ y in closedBall x r, ‖T f y‖ₑ ^ 2 ∂μ +
            2 * ∫⁻ y in closedBall x r, ‖T f₁ y‖ₑ ^ 2 ∂μ := by
          rw [lintegral_add_left' (((hTm f hf).eNorm.pow_const 2).const_mul 2).restrict,
            lintegral_const_mul'' _ ((hTm f hf).eNorm.pow_const 2).restrict,
            lintegral_const_mul'' _ ((hTm f₁ hm₁).eNorm.pow_const 2).restrict]
      _ ≤ 2 * (avg μ (fun z => ‖T f z‖ₑ ^ 2) x r * m) + 2 * (C₂ * (D * Mk * m)) := by
          gcongr
          · unfold avg; rw [ENNReal.div_mul_cancel hm0 hm1]
          · exact (setLIntegral_le_lintegral _ _).trans (hT₁.trans (by gcongr))
      _ = _ := by ring
  have hae₁ : AEMeasurable (fun y => 2 * ‖T f₁ y‖ₑ ^ 2) μ :=
    ((hTm f₁ hm₁).eNorm.pow_const 2).const_mul 2
  refine ⟨hae₁.mk _, 2 * (2 * avg μ (fun z => ‖T f₂ z‖ₑ ^ 2) x r + 2 * (S ^ 2 * Mk)),
    hae₁.measurable_mk, ?_, ?_, ?_⟩
  · filter_upwards [hfar, hTsum, hae₁.ae_eq_mk] with y h1 h2 h3 hyB
    rw [← h3]
    calc ‖T f y‖ₑ ^ 2 ≤ (‖T f₁ y‖ₑ + ‖T f₂ y‖ₑ) ^ 2 := by
          rw [h2, Pi.add_apply]; gcongr; exact eNorm_add_le _ _
      _ ≤ _ := hsq _ _
      _ ≤ _ := by gcongr; exact h1 hyB
  · rw [← lintegral_congr_ae (ae_restrict_of_ae hae₁.ae_eq_mk),
      lintegral_const_mul'' _ ((hTm f₁ hm₁).eNorm.pow_const 2).restrict]
    push_cast
    rw [mul_assoc]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans hT₁
  · have h1 : avg μ (fun z => ‖T f z‖ₑ ^ 2) x r ≤
        ⨆ (s : ℝ) (_ : r ≤ s), avg μ (fun z => ‖T f z‖ₑ ^ 2) x s :=
      le_iSup₂_of_le r le_rfl le_rfl
    set H := ⨆ (s : ℝ) (_ : r ≤ s), avg μ (fun z => ‖T f z‖ₑ ^ 2) x s
    calc 2 * (2 * avg μ (fun z => ‖T f₂ z‖ₑ ^ 2) x r + 2 * (S ^ 2 * Mk))
        ≤ 2 * (2 * (2 * H + 2 * (C₂ * D * Mk)) + 2 * (S ^ 2 * Mk)) := by
          gcongr; exact hT₂.trans (by gcongr)
      _ = 8 * H + (8 * C₂ * D + 4 * S ^ 2) * Mk := by ring
      _ ≤ (8 + 8 * C₂ * D + 4 * S ^ 2) * H + (8 + 8 * C₂ * D + 4 * S ^ 2) * Mk := by
          gcongr
          · rw [add_assoc]; exact le_self_add
          · exact le_add_self
      _ = _ := by push_cast; ring

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

end

section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

section conv

variable {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {μ : Measure G} [μ.IsAddLeftInvariant] {D : ℝ≥0}

omit [SecondCountableTopology G] in
private theorem measure_closedBall_eq (x : G) (r : ℝ) : μ (closedBall x r) = μ
    (closedBall 0 r) := by
  have : closedBall x r = (fun h => -x + h) ⁻¹' closedBall 0 r := by
    ext y; simp [dist_eq_norm, sub_eq_neg_add]
  rw [this, measure_preimage_add]

/-- Convolution with a scalar kernel. -/
private noncomputable def cv (μ : Measure G) (K f : G → ℝ) (y : G) : ℝ := ∫ w, K (y - w) * f w ∂μ

/-- Smoothness of a Calderón–Zygmund convolution kernel away from the origin. -/
private def KerSmooth (μ : Measure G) (B : ℝ≥0) (K : G → ℝ) : Prop :=
  ∀ x h : G, 0 < ‖x‖ → 2 * ‖h‖ ≤ ‖x‖ →
    ‖K (x + h) - K x‖ₑ ≤ B * ENNReal.ofReal (‖h‖ / ‖x‖) / μ (closedBall 0 ‖x‖)

omit [SecondCountableTopology G] in
private theorem dyadic_of_smooth (hD : Dbl μ D) {B : ℝ≥0} {K : G → ℝ} (hK : KerSmooth μ B K) :
    DyadicDecay μ (2 * B * D) (1 / 2) fun y z w => ‖K (y - w) - K (z - w)‖ₑ := by
  intro x r hr y hy z hz j hj w hw
  have hwx : 2 ^ j * r < ‖x - w‖ := by
    have := hw.2; rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at this; exact this
  have h2j : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hpos : 0 < ‖x - w‖ := lt_trans (by positivity) hwx
  have key : ∀ y ∈ closedBall x r, ‖K (y - w) - K (x - w)‖ₑ ≤
      B * D * (1 / 2 : ℝ≥0) ^ j / μ (closedBall x (2 ^ (j + 1) * r)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 := hK (x - w) (y - x) hpos (by nlinarith)
    rw [show x - w + (y - x) = y - w by abel] at h1
    refine h1.trans ?_
    have h2 : ENNReal.ofReal (‖y - x‖ / ‖x - w‖) ≤ (1 / 2 : ℝ≥0) ^ j := by
      have : ‖y - x‖ / ‖x - w‖ ≤ (1 / 2) ^ j := by
        rw [div_le_iff₀ hpos]
        calc ‖y - x‖ ≤ r := hy
          _ = (1 / 2) ^ j * (2 ^ j * r) := by
              rw [← mul_assoc, ← mul_pow]; norm_num
          _ ≤ _ := by gcongr
      refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_coe_nnreal]; norm_num
    have h3 : μ (closedBall x (2 ^ (j + 1) * r)) ≤ D * μ (closedBall 0 ‖x - w‖) := by
      calc _ = μ (closedBall x (2 * (2 ^ j * r))) := by congr 2; ring
        _ ≤ D * μ (closedBall x (2 ^ j * r)) := hD.dbl x _ (by positivity)
        _ ≤ D * μ (closedBall x ‖x - w‖) := by gcongr
        _ = _ := by rw [measure_closedBall_eq]
    have hm0 := hD.pos x (2 ^ (j + 1) * r) (by positivity)
    have hm1 := hD.fin x (2 ^ (j + 1) * r)
    have hv0 := hD.pos 0 ‖x - w‖ hpos
    have hv1 := hD.fin 0 ‖x - w‖
    rw [ENNReal.div_le_iff hv0 hv1]
    calc (B : ℝ≥0∞) * ENNReal.ofReal (‖y - x‖ / ‖x - w‖)
        ≤ B * (1 / 2 : ℝ≥0) ^ j := by gcongr
      _ = B * (1 / 2 : ℝ≥0) ^ j * ((μ (closedBall x (2 ^ (j + 1) * r)))⁻¹ *
            μ (closedBall x (2 ^ (j + 1) * r))) := by rw [ENNReal.inv_mul_cancel hm0 hm1, mul_one]
      _ ≤ B * (1 / 2 : ℝ≥0) ^ j * ((μ (closedBall x (2 ^ (j + 1) * r)))⁻¹ *
            (D * μ (closedBall 0 ‖x - w‖))) := by gcongr
      _ = _ := by rw [ENNReal.div_eq_inv_mul]; ring
  calc ‖K (y - w) - K (z - w)‖ₑ = ‖(K (y - w) - K (x - w)) + -(K (z - w) - K (x - w))‖ₑ := by
        congr 1; ring
    _ ≤ ‖K (y - w) - K (x - w)‖ₑ + ‖K (z - w) - K (x - w)‖ₑ :=
        (eNorm_add_le _ _).trans (by rw [eNorm_neg])
    _ ≤ _ := add_le_add (key y hy) (key z hz)
    _ = _ := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; push_cast; ring

/-- **Calderón–Zygmund for convolution kernels, `p > 2`.** The constant depends only on the
doubling constant, the `L²` bound, the smoothness constant and `p`, not on the kernel. -/
private theorem conv_cz [SFinite μ] [μ.IsNegInvariant] (hD : Dbl μ D) (C₂ B : ℝ≥0) {p : ℝ}
    (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ K : G → ℝ, MemLp K 2 μ → KerSmooth μ B K →
      (∀ f, MemLp f 2 μ → ∫⁻ y, ‖cv μ K f y‖ₑ ^ 2 ∂μ ≤ C₂ * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) →
      ∀ f, MemLp f 2 μ → ∫⁻ y, ‖cv μ K f y‖ₑ ^ p ∂μ ≤ C * ∫⁻ y, ‖f y‖ₑ ^ p ∂μ := by
  obtain ⟨C, hC⟩ := calderon_zygmund (μ := μ) (E := ℝ) (F := ℝ) hD C₂ (2 * B * D) (1 / 2)
    (by rw [← NNReal.coe_lt_coe]; norm_num) hp
  refine ⟨C, fun K hK hs h2 => ?_⟩
  have hint : ∀ f, MemLp f 2 μ → ∀ y, Integrable (fun w => K (y - w) * f w) μ := by
    intro f hf y
    have h1 : MemLp (fun w => K (y - w)) 2 μ :=
      hK.comp_measurePreserving (Measure.measurePreserving_sub_left μ y)
    exact h1.integrable_mul hf
  refine hC (cv μ K) (fun y z w => ‖K (y - w) - K (z - w)‖ₑ) ?_ ?_ h2 (dyadic_of_smooth hD hs) ?_
  · intro f hf
    have h1 : AEStronglyMeasurable (fun q : G × G => K (q.1 - q.2) * f q.2) (μ.prod μ) :=
      (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant μ μ)).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact h1.integral_prod_right'
  · intro f g hf hg
    refine ae_of_all _ fun y => ?_
    simp only [cv, Pi.add_apply]
    rw [← integral_add (hint f hf y) (hint g hg y)]
    simp_rw [mul_add]
  · intro f hf x r hr hz
    refine ae_of_all _ fun y => ae_of_all _ fun z _ _ => ?_
    simp only [cv]
    rw [← integral_sub (hint f hf y) (hint f hf z)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
    rw [← sub_mul, eNorm_mul]

end conv

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

end

section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

/-- Space-time `ℝ × E` with the parabolic metric `max (√|t|) ‖x‖`. -/
private def Para (E : Type*) : Type _ := ℝ × E

namespace Para

variable {E : Type*} [NormedAddCommGroup E]

private instance : AddCommGroup (Para E) := inferInstanceAs (AddCommGroup (ℝ × E))

/-- The parabolic size. -/
private noncomputable def pn (z : ℝ × E) : ℝ := max (√|z.1|) ‖z.2‖

private theorem pn_add (z w : ℝ × E) : pn (z + w) ≤ pn z + pn w := by
  refine max_le ?_ ?_
  · calc √|(z + w).1| ≤ √(|z.1| + |w.1|) := Real.sqrt_le_sqrt (abs_add_le _ _)
      _ ≤ √|z.1| + √|w.1| := by
          have h1 := Real.sq_sqrt (abs_nonneg z.1)
          have h2 := Real.sq_sqrt (abs_nonneg w.1)
          have h3 := mul_nonneg (Real.sqrt_nonneg |z.1|) (Real.sqrt_nonneg |w.1|)
          exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc ‖(z + w).2‖ ≤ ‖z.2‖ + ‖w.2‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

private noncomputable instance : SeminormedAddCommGroup (Para E) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun z => pn z
      map_zero' := by
        change max (√|(0 : ℝ)|) ‖(0 : E)‖ = 0
        simp
      add_le' := pn_add
      neg' := fun z => by
        change max (√|-(z.1)|) ‖-(z.2)‖ = max (√|z.1|) ‖z.2‖
        rw [abs_neg, norm_neg] }

private theorem norm_def (z : Para E) : ‖z‖ = max (√|z.1|) ‖z.2‖ := rfl

/-- The underlying identity equivalence from the product to parabolic space (bundled with
continuity in both directions by `homeo` below). -/
private def equiv : ℝ × E ≃ Para E := Equiv.refl _

private theorem continuous_equiv : Continuous (equiv : ℝ × E → Para E) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : ∀ w : ℝ × E, dist (equiv w) (equiv z) = max (√|w.1 - z.1|) ‖w.2 - z.2‖ := fun w => by
    rw [dist_eq_norm]; rfl
  simp_rw [h]
  have : Continuous fun w : ℝ × E => max (√|w.1 - z.1|) ‖w.2 - z.2‖ := by fun_prop
  simpa using this.tendsto z

private theorem continuous_equiv_symm : Continuous (equiv.symm : Para E → ℝ × E) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine Tendsto.prodMk_nhds ?_ ?_
  · change Tendsto (fun w : Para E => w.1) (𝓝 z) (𝓝 z.1)
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun w : Para E => dist w z ^ 2) (𝓝 z) (𝓝 0) := by
      have := ((continuous_id.dist continuous_const).tendsto (x := z) (f := fun w : Para E =>
        dist w z)).pow 2
      simpa using this
    refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) h0
    rw [Real.dist_eq, dist_eq_norm, norm_def]
    calc |w.1 - z.1| = √|w.1 - z.1| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  · change Tendsto (fun w : Para E => w.2) (𝓝 z) (𝓝 z.2)
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun w : Para E => dist w z) (𝓝 z) (𝓝 0) := by
      have := (continuous_id.dist continuous_const).tendsto (x := z) (f := fun w : Para E =>
        dist w z)
      simpa using this
    refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) h0
    rw [dist_eq_norm, dist_eq_norm, norm_def]
    exact le_max_right _ _

/-- The parabolic topology is the product topology. -/
private def homeo : ℝ × E ≃ₜ Para E where
  toEquiv := equiv
  continuous_toFun := continuous_equiv
  continuous_invFun := continuous_equiv_symm

variable [MeasurableSpace E]

private instance : MeasurableSpace (Para E) := inferInstanceAs (MeasurableSpace (ℝ × E))

variable [BorelSpace E] [SecondCountableTopology E]

private instance : SecondCountableTopology
    (Para E) := homeo.symm.isEmbedding.secondCountableTopology

private instance : BorelSpace (Para E) := by
  have h := congrArg (@borel (Para E)) (homeo (E := E)).symm.isInducing.eq_induced
  refine ⟨Eq.trans ?_ h.symm⟩
  rw [borel_comap, ← BorelSpace.measurable_eq (α := ℝ × E)]
  exact MeasurableSpace.comap_id.symm

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lebesgue measure on parabolic space-time. -/
private noncomputable def vol (ν : Measure E) : Measure (Para E) :=
  ((volume : Measure ℝ).prod ν : Measure (ℝ × E))

variable (ν : Measure E) [ν.IsAddHaarMeasure]

private instance : SFinite (vol ν) := inferInstanceAs (SFinite ((volume : Measure ℝ).prod ν))

private instance : (vol ν).IsAddLeftInvariant :=
  inferInstanceAs (((volume : Measure ℝ).prod ν).IsAddLeftInvariant)

private instance : (vol ν).IsNegInvariant :=
  inferInstanceAs (((volume : Measure ℝ).prod ν).IsNegInvariant)

private theorem vol_closedBall {r : ℝ} (hr : 0 ≤ r) : vol ν (closedBall 0 r) =
    ENNReal.ofReal (2 * r ^ 2) * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * ν (ball 0 1)) := by
  have h1 : (closedBall (0 : Para E) r) = (Icc (-(r ^ 2)) (r ^ 2) ×ˢ closedBall (0 : E) r) := by
    ext z
    rw [mem_closedBall, dist_zero_right, norm_def, max_le_iff, Real.sqrt_le_left hr, abs_le]
    exact ⟨fun h => ⟨h.1, mem_closedBall_zero_iff.2 h.2⟩,
      fun h => ⟨h.1, mem_closedBall_zero_iff.1 h.2⟩⟩
  rw [h1]
  change ((volume : Measure ℝ).prod ν) _ = _
  rw [Measure.prod_prod, Real.volume_Icc, Measure.addHaar_closedBall ν 0 hr]
  congr 2; ring

/-- Parabolic space-time is doubling. -/
private theorem dbl : Dbl (vol ν) (2 ^ (Module.finrank ℝ E + 2)) := by
  have hb : ν (ball (0 : E) 1) ≠ 0 := (measure_ball_pos ν 0 one_pos).ne'
  have hb' : ν (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨one_le_pow₀ (by norm_num), fun x r hr => ?_, fun x r => ?_, fun x r hr => ?_,
    fun K hK => ?_⟩
  · rw [measure_closedBall_eq, vol_closedBall ν hr.le]
    have h1 : ∀ a : ℝ, 0 < a → ENNReal.ofReal a ≠ 0 := fun a ha => by simpa using ha
    exact mul_ne_zero (h1 _ (by positivity)) (mul_ne_zero (h1 _ (by positivity)) hb)
  · rw [measure_closedBall_eq]
    rcases le_or_gt 0 r with hr | hr
    · rw [vol_closedBall ν hr]; finiteness
    · rw [closedBall_eq_empty.2 hr]; simp
  · rw [measure_closedBall_eq, measure_closedBall_eq x r, vol_closedBall ν (by positivity),
      vol_closedBall ν hr.le, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (le_of_eq ?_) le_rfl
    congr 1
    push_cast; ring
  · have hKb : K / ν (ball (0 : E) 1) ≠ ∞ := ENNReal.div_ne_top hK hb
    refine ⟨(K / ν (ball (0 : E) 1)).toReal + 1, fun x r hr => ?_⟩
    have h0 : 0 ≤ (K / ν (ball (0 : E) 1)).toReal := ENNReal.toReal_nonneg
    have hr1 : 1 ≤ r := by linarith
    rw [measure_closedBall_eq, vol_closedBall ν (by linarith), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.div_lt_iff (Or.inl hb) (Or.inl hb'),
      ENNReal.lt_ofReal_iff_toReal_lt hKb]
    have h1 : 1 ≤ r ^ Module.finrank ℝ E := one_le_pow₀ hr1
    calc _ < r := by linarith
      _ ≤ 2 * r ^ 2 := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1

end Para

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted.LpExtrap

end

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted

local notation "ℝ^" N:max => EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

/-! Definitions for the `Lᵖ` theory. -/

/-- A function of `(t, x)` with fields for its time derivative, spatial gradient and spatial
Hessian. -/
private structure Fd (N : ℕ) where
  /-- the function -/
  val : ℝ → (ℝ^N) → ℝ
  /-- the time derivative -/
  dt : ℝ → (ℝ^N) → ℝ
  /-- the gradient -/
  grad : ℝ → (ℝ^N) → ℝ^N
  /-- the derivative of the gradient -/
  hess : ℝ → (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N

/-- fieldwise linear combination `a • f + b • g` -/
private def Fd.lin (a : ℝ) (f : Fd N) (b : ℝ) (g : Fd N) : Fd N :=
  ⟨fun t x => a * f.val t x + b * g.val t x, fun t x => a * f.dt t x + b * g.dt t x,
    fun t x => a • f.grad t x + b • g.grad t x, fun t x => a • f.hess t x + b • g.hess t x⟩

/-- fieldwise sum -/
private def Fd.add (f g : Fd N) : Fd N := Fd.lin 1 f 1 g

/-- fieldwise difference -/
private def Fd.dif (f g : Fd N) : Fd N := Fd.lin 1 f (-1) g

/-- the time shift `t ↦ f (a + t)` -/
private def Fd.shift (a : ℝ) (f : Fd N) : Fd N :=
  ⟨fun t => f.val (a + t), fun t => f.dt (a + t), fun t => f.grad (a + t), fun t => f.hess (a + t)⟩

/-- the `C¹` extension `t ↦ 3 f (T - t) - 2 f (T - 2 t)` of `f` beyond `T`, in the time after `T` -/
private def Fd.ext (T : ℝ) (f : Fd N) : Fd N :=
  ⟨fun t x => 3 * f.val (T - t) x - 2 * f.val (T - 2 * t) x,
    fun t x => 4 * f.dt (T - 2 * t) x - 3 * f.dt (T - t) x,
    fun t x => (3 : ℝ) • f.grad (T - t) x - (2 : ℝ) • f.grad (T - 2 * t) x,
    fun t x => (3 : ℝ) • f.hess (T - t) x - (2 : ℝ) • f.hess (T - 2 * t) x⟩

/-- `f` before the time `T`, and `g` (in the time after `T`) from `T` on -/
private noncomputable def Fd.glue (T : ℝ) (f g : Fd N) : Fd N :=
  ⟨fun t => if t < T then f.val t else g.val (t - T),
    fun t => if t < T then f.dt t else g.dt (t - T),
    fun t => if t < T then f.grad t else g.grad (t - T),
    fun t => if t < T then f.hess t else g.hess (t - T)⟩

/-- trace of an endomorphism -/
private noncomputable def tr (A : (ℝ^N) →L[ℝ] ℝ^N) : ℝ :=
  ∑ i, ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫

/-- Functions with continuous and bounded derivatives on `[0, T] × Ω` that are `C¹` up to the
boundary in space, with vanishing normal derivative. `g'` is the gradient of the time
derivative. -/
private structure Nice (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (T : ℝ) (y : Fd N) (g' : ℝ → (ℝ^N) → ℝ^N) :
    Prop where
  cval : ContinuousOn (uncurry y.val) (Icc 0 T ×ˢ closure Ω)
  cgrad : ContinuousOn (uncurry y.grad) (Icc 0 T ×ˢ closure Ω)
  cdt : ContinuousOn (uncurry y.dt) (Icc 0 T ×ˢ Ω)
  cg' : ContinuousOn (uncurry g') (Icc 0 T ×ˢ Ω)
  chess : ContinuousOn (uncurry y.hess) (Icc 0 T ×ˢ Ω)
  bdd : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, |y.dt t x| ≤ C ∧ ‖g' t x‖ ≤ C ∧ ‖y.hess t x‖ ≤ C
  dval : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasFDerivAt (y.val t) (innerSL ℝ (y.grad t x)) x
  dgrad : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasFDerivAt (y.grad t) (y.hess t x) x
  tval : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasDerivAt (fun s => y.val s x) (y.dt t x) t
  tgrad : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasDerivAt (fun s => y.grad s x) (g' t x) t
  ddt : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasFDerivAt (y.dt t) (innerSL ℝ (g' t x)) x
  neu : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, fderiv ℝ ρ x (y.grad t x) = 0

/-- all fields vanish up to a positive time -/
private def Van (y : Fd N) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ≤ δ, ∀ x, y.val t x = 0 ∧ y.dt t x = 0 ∧ y.grad t x = 0 ∧ y.hess t x = 0

/-- `Lᵖ(Q_T)` size of the time derivative and the Hessian -/
private noncomputable def Nm (p : ℝ) (Ω : Set (ℝ^N)) (T : ℝ) (y : Fd N) : ℝ≥0∞ :=
  eLpNorm (uncurry y.dt) (ENNReal.ofReal p) (cylinder Ω T) +
    eLpNorm (uncurry y.hess) (ENNReal.ofReal p) (cylinder Ω T)

/-- Limits of nice functions: values and gradients converge uniformly on `[0, T] × Ω̄`, time
derivatives and Hessians in `Lᵖ(Q_T)`; the approximations satisfy `P`. -/
private def E1P (P : Fd N → Prop) (p : ℝ) (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (T : ℝ) (y : Fd N) :
    Prop :=
  AEStronglyMeasurable (uncurry y.dt) (cylinder Ω T) ∧
  AEStronglyMeasurable (uncurry y.hess) (cylinder Ω T) ∧
  ∃ a : ℕ → Fd N, (∀ k, P (a k) ∧ ∃ g', Nice Ω ρ T (a k) g') ∧
    TendstoUniformlyOn (fun k => uncurry (a k).val) (uncurry y.val) atTop (Icc 0 T ×ˢ closure Ω) ∧
    TendstoUniformlyOn (fun k => uncurry (a k).grad) (uncurry y.grad) atTop
      (Icc 0 T ×ˢ closure Ω) ∧
    Tendsto (fun k => Nm p Ω T ((a k).dif y)) atTop (𝓝 0)

/-- The maximal regularity class with zero Neumann data. -/
private def E1 (p : ℝ) (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (T : ℝ) (y : Fd N) : Prop :=
  E1P (fun _ => True) p Ω ρ T y

/-- The functions in `E1` with zero initial value. -/
private def E10 (p : ℝ) (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (T : ℝ) (y : Fd N) :
    Prop := E1P Van p Ω ρ T y

/-- The reflection at the hyperplane through `0` with unit normal `e`. -/
private noncomputable def rfl' (e y : ℝ^N) : ℝ^N := y - (2 * ⟪y, e⟫) • e

/-- the heat kernel, zero for `t ≤ 0` -/
private noncomputable def hk (t : ℝ) (x : ℝ^N) : ℝ :=
  if 0 < t then (4 * Real.pi * t) ^ (-(N : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) else 0

/-- the heat potential of `f` -/
private noncomputable def hp (f : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) : ℝ :=
  ∫ w : ℝ × ℝ^N, hk w.1 w.2 * f (z - w)

/-- spatial gradient -/
private noncomputable def gx (v : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) : ℝ^N := gradient
    (fun x => v (z.1, x)) z.2

/-- spatial Hessian -/
private noncomputable def hx (v : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) : (ℝ^N) →L[ℝ] ℝ^N :=
  fderiv ℝ (fun x => gx v (z.1, x)) z.2

/-- time derivative -/
private noncomputable def dx (v : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) : ℝ := deriv
    (fun t => v (t, z.2)) z.1

/-- Coordinates near a point `x₀` of `Ω̄` that map `Ω` into the half-space `{⟪y, e⟫ > 0}`, are
close to `lam • (x - x₀)` and turn normals of `∂Ω` into multiples of `e`; `θ` and `χ` are cutoffs
in the new coordinates. -/
private structure Ch (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (x₀ : ℝ^N) (lam δ : ℝ) where
  /-- the radius -/
  r : ℝ
  /-- the coordinates -/
  Ψ : (ℝ^N) → ℝ^N
  /-- their derivative -/
  D : (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N
  /-- their second derivative -/
  H : (ℝ^N) → (ℝ^N) →L[ℝ] (ℝ^N) →L[ℝ] ℝ^N
  /-- a bound of the second derivative -/
  K : ℝ
  /-- the inner normal in the new coordinates -/
  e : ℝ^N
  /-- the outer cutoff -/
  θ : (ℝ^N) → ℝ
  /-- the inner cutoff -/
  χ : (ℝ^N) → ℝ
  hr : 0 < r
  he : ‖e‖ = 1
  cΨ : ContinuousOn Ψ (closure Ω ∩ Metric.ball x₀ r)
  cD : ContinuousOn D (closure Ω ∩ Metric.ball x₀ r)
  cH : ContinuousOn H (Ω ∩ Metric.ball x₀ r)
  dΨ : ∀ x ∈ Ω ∩ Metric.ball x₀ r, HasFDerivAt Ψ (D x) x
  dD : ∀ x ∈ Ω ∩ Metric.ball x₀ r, HasFDerivAt D (H x) x
  bH : ∀ x ∈ Ω ∩ Metric.ball x₀ r, ‖H x‖ ≤ K
  bD : ∀ x ∈ closure Ω ∩ Metric.ball x₀ r,
    ‖D x - lam • ContinuousLinearMap.id ℝ (ℝ^N)‖ ≤ δ * lam
  inj : ∀ x ∈ closure Ω ∩ Metric.ball x₀ r, ∀ y ∈ closure Ω ∩ Metric.ball x₀ r,
    ‖Ψ x - Ψ y - lam • (x - y)‖ ≤ δ * lam * ‖x - y‖
  pos : ∀ x ∈ Ω ∩ Metric.ball x₀ r, 0 < ⟪Ψ x, e⟫
  bdry : ∀ x ∈ frontier Ω ∩ Metric.ball x₀ r, ⟪Ψ x, e⟫ = 0 ∧ ∃ c : ℝ, D x (gradient ρ x) = c • e
  sθ : ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ ∀ y, 0 ≤ θ y ∧ θ y ≤ 1
  sχ : ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ y, 0 ≤ χ y ∧ χ y ≤ 1
  evθ : frontier Ω ∩ Metric.ball x₀ r = ∅ ∨
    ∀ y, θ (rfl' e y) = θ y ∧ χ (rfl' e y) = χ y
  oneθ : ∀ y ∈ tsupport χ, θ y = 1
  oneχ : ∀ x ∈ closure Ω ∩ Metric.ball x₀ (r / 8), χ (Ψ x) = 1
  supp : ∀ x ∈ closure Ω ∩ Metric.ball x₀ r, Ψ x ∈ tsupport θ → x ∈ Metric.ball x₀ (r / 2)
  surj : ∀ y ∈ tsupport θ, 0 ≤ ⟪y, e⟫ → ∃ x ∈ closure Ω ∩ Metric.ball x₀ (r / 2), Ψ x = y ∧
    (0 < ⟪y, e⟫ → x ∈ Ω)

/-- The pull-back `θ(Ψ x) v(t, Ψ x)` of a function on the half-space. -/
private noncomputable def Ch.pb {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {x₀ : ℝ^N} {lam δ : ℝ}
    (c : Ch Ω ρ x₀ lam δ) (v : ℝ × (ℝ^N) → ℝ) : Fd N :=
  let w : ℝ × (ℝ^N) → ℝ := fun z => c.θ z.2 * v z
  let B := Metric.ball x₀ c.r
  ⟨fun t => B.indicator fun x => w (t, c.Ψ x), fun t => B.indicator fun x => dx w (t, c.Ψ x),
    fun t => B.indicator fun x => (c.D x).adjoint (gx w (t, c.Ψ x)),
    fun t => B.indicator fun x =>
      (c.D x).adjoint ∘L hx w (t, c.Ψ x) ∘L c.D x +
        ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℝ^N)
          (F := ℝ^N)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          c.H x).flip (gx w (t, c.Ψ x))⟩

/-- standing assumptions on the model, collected -/
private structure Std (M : Model N) (ρΩ : (ℝ^N) → ℝ) : Prop where
  hN : N = 2 ∨ N = 3
  hΩ : IsC2Domain M.Ω ρΩ
  hT : 0 < M.T
  hM : M.StandingHypotheses
  hB1 : M.B1
  hB2 : M.B2
  hB34 : M.B34
  hB7 : M.B7
  hχ : M.χ = 0

/-- the chemical potential for `χ = 0` -/
private noncomputable def pot (M : Model N) (f : (ℝ^N) → ℝ) (x : ℝ^N) : ℝ :=
  M.A * deriv M.F (f x) + M.B * M.kernelMass x * f x - M.B * M.convolve f x

/-- the weight `A F''(f) + B a` -/
private noncomputable def wt (M : Model N) (f : (ℝ^N) → ℝ) (x : ℝ^N) : ℝ :=
  M.A * iteratedDeriv 2 M.F (f x) + M.B * M.kernelMass x

/-- the gradient of `J ∗ f` -/
private noncomputable def dc (M : Model N) (j : (ℝ^N) → ℝ^N) (f : (ℝ^N) → ℝ) (x : ℝ^N) : ℝ^N :=
  ∫ y in M.Ω, f y • j (x - y)

/-- `(j ∗ G)(x) = ∫_Ω ⟪j (x - y), G y⟫ dy`, which is `J ∗ div G` for fields without normal
component on the boundary -/
private noncomputable def jd (M : Model N) (j G : (ℝ^N) → ℝ^N) (x : ℝ^N) : ℝ :=
  ∫ y in M.Ω, ⟪j (x - y), G y⟫

/-- Bounds for the interaction kernel `J` with gradient `j`. -/
private structure Kr (M : Model N) (j : (ℝ^N) → ℝ^N) (C : ℝ) : Prop where
  C0 : 0 ≤ C
  loc : LocallyIntegrable j
  locJ : LocallyIntegrable M.J
  der : ∀ (f : (ℝ^N) → ℝ) (K : ℝ), AEStronglyMeasurable f (volume.restrict M.Ω) →
    (∀ᵐ x ∂volume.restrict M.Ω, |f x| ≤ K) →
    (∀ x, HasFDerivAt (M.convolve f) (innerSL ℝ (dc M j f x)) x) ∧ Continuous (dc M j f) ∧
      ∀ x ∈ closure M.Ω, |M.convolve f x| ≤ C * K ∧ ‖dc M j f x‖ ≤ C * K
  lip : ∀ (f : (ℝ^N) → ℝ) (K L : ℝ), (∀ x ∈ M.Ω, |f x| ≤ K) →
    (∀ x ∈ M.Ω, ∀ y ∈ M.Ω, |f x - f y| ≤ L * ‖x - y‖) → ∀ x ∈ M.Ω, ∀ y ∈ M.Ω,
      ‖(dc M j f x - f x • dc M j (fun _ => 1) x) - (dc M j f y - f y • dc M j (fun _ => 1) y)‖ ≤
        C * (K + L) * ‖x - y‖
  yJ : ∀ (q T : ℝ) (g : ℝ → (ℝ^N) → ℝ), 1 ≤ q →
    MemLp (uncurry g) (ENNReal.ofReal q) (cylinder M.Ω T) →
    MemLp (fun z : ℝ × ℝ^N => M.convolve (g z.1) z.2) (ENNReal.ofReal q) (cylinder M.Ω T) ∧
      eLpNorm (fun z : ℝ × ℝ^N => M.convolve (g z.1) z.2) (ENNReal.ofReal q) (cylinder M.Ω T) ≤
        ENNReal.ofReal C * eLpNorm (uncurry g) (ENNReal.ofReal q) (cylinder M.Ω T)
  yj : ∀ (q T : ℝ) (G : ℝ → (ℝ^N) → ℝ^N), 1 ≤ q →
    MemLp (uncurry G) (ENNReal.ofReal q) (cylinder M.Ω T) →
    MemLp (fun z : ℝ × ℝ^N => jd M j (G z.1) z.2) (ENNReal.ofReal q) (cylinder M.Ω T) ∧
      eLpNorm (fun z : ℝ × ℝ^N => jd M j (G z.1) z.2) (ENNReal.ofReal q) (cylinder M.Ω T) ≤
        ENNReal.ofReal C * eLpNorm (uncurry G) (ENNReal.ofReal q) (cylinder M.Ω T)
  green : ∀ (p T : ℝ) (ρ : (ℝ^N) → ℝ) (y : Fd N), IsC2Domain M.Ω ρ → 1 ≤ p → 0 < T →
    E1 p M.Ω ρ T y → ∀ᵐ z ∂cylinder M.Ω T,
      M.convolve (fun w => tr (y.hess z.1 w)) z.2 = jd M j (y.grad z.1) z.2

/-- the source `P(φ)(σ - μ) - h(φ) u` -/
private noncomputable def src (M : Model N) (u φ : ℝ → (ℝ^N) → ℝ) (m s : Fd N) (t : ℝ) (x : ℝ^N) :
    ℝ :=
  M.P (φ t x) * (s.val t x - m.val t x) - M.h (φ t x) * u t x

/-- A solution of the state system on `[0, T]` with `χ = 0`: the phase `φ` with time derivative
`φt`, the potential `m` and the nutrient `s`. -/
private structure Sl (p : ℝ) (M : Model N) (ρΩ : (ℝ^N) → ℝ) (T : ℝ) (u v φ φt : ℝ → (ℝ^N) → ℝ)
    (m s : Fd N) : Prop where
  em : E1 p M.Ω ρΩ T m
  es : E1 p M.Ω ρΩ T s
  cφ : ContinuousOn (uncurry φ) (Icc 0 T ×ˢ closure M.Ω)
  pot : ∀ t ∈ Icc 0 T, ∀ x ∈ closure M.Ω, m.val t x = pot M (φ t) x
  incr : ∀ᵐ x ∂volume.restrict M.Ω, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    IntervalIntegrable (fun r => φt r x) volume a b ∧ φ b x - φ a x = ∫ r in a..b, φt r x
  mt : MemLp (uncurry φt) (ENNReal.ofReal p) (cylinder M.Ω T)
  eqφ : ∀ᵐ z ∂cylinder M.Ω T, φt z.1 z.2 = tr (m.hess z.1 z.2) + src M u φ m s z.1 z.2
  eqσ : ∀ᵐ z ∂cylinder M.Ω T, s.dt z.1 z.2 = tr (s.hess z.1 z.2) -
    M.P (φ z.1 z.2) * (s.val z.1 z.2 - m.val z.1 z.2) + v z.1 z.2

/-! ### The domain and the cylinder -/

private theorem om_open {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} (h : IsC2Domain Ω ρ) : IsOpen Ω := by
  rw [h.2.2.2.1]
  exact isOpen_lt h.2.2.1.continuous continuous_const

private theorem cyl_eq (Ω : Set (ℝ^N)) (T : ℝ) :
    cylinder Ω T = volume.restrict (Ioo 0 T ×ˢ Ω) := Measure.prod_restrict _ _

private theorem cyl_eq' {Ω : Set (ℝ^N)} (T : ℝ) :
    cylinder Ω T = volume.restrict (Ioo 0 T ×ˢ Ω) := cyl_eq Ω T

private theorem cyl_mono (Ω : Set (ℝ^N)) {S T : ℝ} (h : S ≤ T) : cylinder Ω S ≤ cylinder Ω T :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right h) le_rfl) le_rfl

private theorem cyl_fin {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} (h : IsC2Domain Ω ρ) (T : ℝ) :
    IsFiniteMeasure (cylinder Ω T) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 h.2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  rw [Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.cylinder]
  infer_instance

/-! ### Traces -/

private theorem tr_le (A : (ℝ^N) →L[ℝ] ℝ^N) : |tr A| ≤ N * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ‖A‖ fun i _ => ?_).trans (by simp))
  refine (abs_real_inner_le_norm _ _).trans ?_
  simpa using A.le_opNorm (EuclideanSpace.single i 1)

private theorem tr_lin (a b : ℝ) (A B : (ℝ^N) →L[ℝ] ℝ^N) :
    tr (a • A + b • B) = a * tr A + b * tr B := by
  simp [tr, inner_add_left, inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]

private theorem hk_nonneg (t : ℝ) (x : ℝ^N) : 0 ≤ hk t x := by
  unfold hk
  split_ifs <;> positivity

private theorem we_tr : ∃ T : ((ℝ^N) →L[ℝ] ℝ^N) →L[ℝ] ℝ, (∀ A, T A = tr A) ∧
    ∀ (L : (ℝ^N) →L[ℝ] ℝ) g, T (L.smulRight g) = L g := by
  have h : ∀ A, (∑ i, innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) ∘L
      ContinuousLinearMap.apply ℝ (ℝ^N) (EuclideanSpace.single i (1 : ℝ))) A = tr A := fun A => by
    simp [tr, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  refine ⟨_, h, fun L g => ?_⟩
  rw [h]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr g]
  simp [tr, inner_smul_left, mul_comm, EuclideanSpace.inner_single_right]

section

/-! Weak derivatives and integration by parts for fields that are continuous up to the boundary. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ} {V : Type*} [NormedAddCommGroup V]

private theorem wz_fin (hΩ : IsC2Domain Ω ρ) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩

private theorem wz_prod (Ω : Set (ℝ^N)) (τ : ℝ) :
    cylinder Ω τ = (volume.restrict (Ioo 0 τ)).prod (volume.restrict Ω) := rfl

/-- slices converge uniformly in time -/
private theorem wz_sup (hΩ : IsC2Domain Ω ρ) {T : ℝ} {F : ℝ → (ℝ^N) → V}
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ closure Ω)) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => ⨆ x ∈ closure Ω, ‖F t x - F t₀ x‖ₑ) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  have h := (isCompact_Icc.prod hΩ.2.1.isCompact_closure).uniformContinuousOn_of_continuous hF
  rw [EMetric.uniformContinuousOn_iff] at h
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.eball_mem_nhds t₀ hδ)]
    with t h2 h3
  refine iSup₂_le fun x hx => ?_
  rw [← eDist_eq_eNorm_sub]
  exact (h1 (a := (t, x)) ⟨h2, hx⟩ (b := (t₀, x)) ⟨ht, hx⟩ (by simpa [Prod.edist_eq] using h3)).le

/-- functions continuous up to the boundary are in every `L^q` of the cylinder -/
private theorem wz_cyl (hΩ : IsC2Domain Ω ρ) {T τ : ℝ} (hτT : τ ≤ T) {F : ℝ × (ℝ^N) → V}
    (hF : ContinuousOn F (Icc 0 T ×ˢ closure Ω)) (q : ℝ≥0∞) : MemLp F q (cylinder Ω τ) := by
  have := cyl_fin hΩ τ
  have hs : Ioo 0 τ ×ˢ Ω ⊆ Icc 0 T ×ˢ closure Ω :=
    prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hτT)) subset_closure
  have hm : MeasurableSet (Ioo 0 τ ×ˢ Ω) := measurableSet_Ioo.prod (om_open hΩ).measurableSet
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩ.2.1.isCompact_closure).exists_bound_of_continuousOn hF
  have e : cylinder Ω τ = volume.restrict (Ioo 0 τ ×ˢ Ω) := Measure.prod_restrict _ _
  rw [e] at this ⊢
  exact MemLp.of_bound ((hF.mono hs).aestronglyMeasurable hm) C
    ((ae_restrict_mem hm).mono fun z hz => hC z (hs hz))

/-- functions continuous up to the boundary are in every `L^q` -/
private theorem wz_slice (hΩ : IsC2Domain Ω ρ) {F : (ℝ^N) → V} (hF : ContinuousOn F (closure Ω))
    (q : ℝ≥0∞) : MemLp F q (volume.restrict Ω) := by
  have := wz_fin hΩ
  have hm := (om_open hΩ).measurableSet
  obtain ⟨C, hC⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hF
  exact MemLp.of_bound ((hF.mono subset_closure).aestronglyMeasurable hm) C
    ((ae_restrict_mem hm).mono fun x hx => hC x (subset_closure hx))

/-- classical gradients are weak gradients -/
private theorem wz_wg (hΩ : IsOpen Ω) {f : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}
    (hd : ∀ x ∈ Ω, HasFDerivAt f (innerSL ℝ (G x)) x) (hG : ContinuousOn G Ω) :
    IsWeakGradientOn Ω f G := by
  have hf : ContinuousOn f Ω := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨hf.locallyIntegrableOn hΩ.measurableSet, hG.locallyIntegrableOn hΩ.measurableSet,
    fun ψ hψ hs v => ?_⟩
  have key {a b : (ℝ^N) → ℝ} (ha : ContinuousOn a Ω) (hb : Continuous b)
      (h : support b ⊆ tsupport ψ) : Integrable fun x => a x * b x :=
    (integrableOn_iff_integrable_of_support_subset fun x hx => h (right_ne_zero_of_mul hx)).1
      (((ha.mono hs).mul hb.continuousOn).integrableOn_compact hψ.2)
  have h1 : support (fun x => fderiv ℝ ψ x v) ⊆ tsupport ψ := fun x hx =>
    support_fderiv_subset ℝ fun h => hx (by simp [h])
  have h2 := hψ.1.continuous
  have h3 : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have e : ∀ x, ⟪G x, v⟫ * ψ x = fderiv ℝ f x v * ψ x := fun x => by
    by_cases hx : x ∈ Ω
    · rw [(hd x hx).fderiv]; rfl
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero, mul_zero]
  have h4 := key (hG.inner continuousOn_const) h2 subset_closure (a := fun x => ⟪G x, v⟫)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => mul_eq_zero_of_right _
      (by_contra fun h => hx (hs (h1 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport fun h => hx (hs h))]
  simp only [e] at h4 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h4 (key hf h3 h1)
    (key hf h2 subset_closure) (fun x hx => (hd x (hs hx)).differentiableAt)
    fun x _ => hψ.1.differentiable (by simp) x

/-- integration by parts in time for a primitive -/
private theorem wz_ibp {τ : ℝ} (hτ : 0 < τ) {f g θ : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 τ)
    (hf : ∀ b ∈ Icc 0 τ, f b = f 0 + ∫ r in 0..b, g r) (hθ : IsTimeTest τ θ) (c : ℝ) :
    ∫ t in Ioo 0 τ, f t * c * deriv θ t = -∫ t in Ioo 0 τ, g t * c * θ t := by
  have h1 := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have h2 : AbsolutelyContinuousOnInterval θ 0 τ :=
    (hθ.1.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have z (t : ℝ) (ht : t ∉ Ioo 0 τ) : θ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hθ.2.2 h)
  have z0 := z 0 (by simp)
  have z1 := z τ (by simp)
  have h3 := h1.integral_mul_deriv_eq_deriv_mul h2
  have h4 := h2.integral_deriv_eq_sub
  rw [z0, z1] at h3 h4
  have h5 : ∫ t in 0..τ, deriv (fun x => ∫ v in 0..x, g v) t * θ t = ∫ t in 0..τ, g t * θ t :=
    intervalIntegral.integral_congr_ae (hi.ae_hasDerivAt_integral.mono fun t h ht => by
      rw [(h (uIoc_subset_uIcc ht) 0 left_mem_uIcc).deriv])
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hτ.le, ← intervalIntegral.integral_of_le hτ.le]
  have h6 : ∫ t in 0..τ, f t * c * deriv θ t = ∫ t in 0..τ,
      (c * f 0 * deriv θ t + c * ((∫ v in 0..t, g v) * deriv θ t)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hτ.le] at ht
      simp only [hf t ht]
      ring
  have h7 := h2.intervalIntegrable_deriv
  rw [h6, intervalIntegral.integral_add (h7.const_mul _)
    ((h7.continuousOn_mul h1.continuousOn).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h3, h4, h5]
  simp only [mul_right_comm _ c, intervalIntegral.integral_mul_const]
  ring

/-- integration by parts in time on the cylinder -/
private theorem wz_dt (hΩ : IsC2Domain Ω ρ) (hp : 1 ≤ p) {T τ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    {f g : ℝ → (ℝ^N) → ℝ} (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ closure Ω))
    (hg : MemLp (uncurry g) (ENNReal.ofReal p) (cylinder Ω τ))
    (hi : ∀ᵐ x ∂volume.restrict Ω, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun r => g r x) volume a b ∧ f b x - f a x = ∫ r in a..b, g r x)
    {θ : ℝ → ℝ} (hθ : IsTimeTest τ θ) {ζ : (ℝ^N) → ℝ} (hζ : IsTestFunction ζ) :
    Integrable (fun z : ℝ × ℝ^N => f z.1 z.2 * ζ z.2 * deriv θ z.1) (cylinder Ω τ) ∧
      Integrable (fun z : ℝ × ℝ^N => g z.1 z.2 * ζ z.2 * θ z.1) (cylinder Ω τ) ∧
      ∫ z, f z.1 z.2 * ζ z.2 * deriv θ z.1 ∂(cylinder Ω τ) =
        -∫ z, g z.1 z.2 * ζ z.2 * θ z.1 ∂(cylinder Ω τ) := by
  have := wz_fin hΩ
  have := cyl_fin hΩ τ
  have c1 : Continuous fun z : ℝ × ℝ^N => ζ z.2 := hζ.1.continuous.comp continuous_snd
  have c2 : Continuous fun z : ℝ × ℝ^N => θ z.1 := hθ.1.continuous.comp continuous_fst
  have c3 : Continuous fun z : ℝ × ℝ^N => deriv θ z.1 :=
    (hθ.1.continuous_deriv (by simp)).comp continuous_fst
  have i1 : Integrable (fun z : ℝ × ℝ^N => f z.1 z.2 * ζ z.2 * deriv θ z.1) (cylinder Ω τ) :=
    memLp_one_iff_integrable.1 (wz_cyl hΩ hτT ((hf.mul c1.continuousOn).mul c3.continuousOn) 1)
  have i2 : Integrable (fun z : ℝ × ℝ^N => g z.1 z.2 * ζ z.2 * θ z.1) (cylinder Ω τ) := by
    simp only [mul_assoc]
    exact (hg.integrable (ENNReal.one_le_ofReal.2 hp)).mul_of_top_left
      (wz_cyl hΩ hτT (c1.mul c2).continuousOn ⊤)
  refine ⟨i1, i2, ?_⟩
  rw [wz_prod] at i1 i2 ⊢
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
  refine integral_congr_ae (hi.mono fun x h => ?_)
  exact wz_ibp hτ (h 0 τ le_rfl hτ.le hτT).1 (fun b hb => by
    rw [← (h 0 b le_rfl hb.1 (hb.2.trans hτT)).2]; ring) hθ (ζ x)

end

section

/-! Inward directions, Lipschitz bounds and Green's formula on a `C²` domain. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ}

private theorem we_dom (hΩ : IsC2Domain Ω ρ) : IsOpen Ω ∧ IsCompact (closure Ω) ∧
    (∀ x, x ∈ Ω ↔ ρ x < 0) ∧ (∀ x ∈ closure Ω, ρ x ≤ 0) ∧ ∀ x ∈ frontier Ω, ρ x = 0 := by
  obtain ⟨-, hb, hρ, he, -⟩ := hΩ
  have hi : ∀ x, x ∈ Ω ↔ ρ x < 0 := fun x => by rw [he]; rfl
  have ho : IsOpen Ω := he ▸ isOpen_lt hρ.continuous continuous_const
  have hc : ∀ x ∈ closure Ω, ρ x ≤ 0 := fun x hx =>
    le_on_closure (fun y hy => ((hi y).1 hy).le) hρ.continuous.continuousOn continuousOn_const hx
  refine ⟨ho, hb.isCompact_closure, hi, hc, fun x hx => ?_⟩
  rw [ho.frontier_eq] at hx
  exact (hc x hx.1).antisymm (not_lt.1 fun h => hx.2 ((hi x).2 h))

private theorem we_ball {x₀ y x z e : ℝ^N} {r δ s : ℝ} (h1 : 3 * r + dist y x₀ < δ) (h2 : 3 * r < 1)
    (he : ‖e‖ = 1) (hx : x ∈ Metric.ball y r) (hz : ‖z - e‖ ≤ r)
    (hs : s ∈ Icc 0 r) :
    x + s • z ∈ Metric.ball x₀ δ := by
  have h3 : ‖s • z‖ ≤ r * (4 / 3) := by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_mul hs.2 (by linarith [norm_le_norm_add_norm_sub' z e]) (norm_nonneg _)
      (hs.1.trans hs.2)
  have h4 := dist_triangle (x + s • z) x x₀
  rw [dist_self_add_left] at h4
  exact Metric.mem_ball.2 (by linarith [Metric.mem_ball.1 hx, dist_triangle x y x₀, hs.1, hs.2])

private theorem we_uni (hΩ : IsC2Domain Ω ρ) : ∃ r > 0, ∀ x₀ ∈ closure Ω, ρ x₀ ≤ -(r * r) ∨
    ∃ e : ℝ^N, ‖e‖ = 1 ∧ ∀ x ∈ Metric.ball x₀ r, ∀ z, ‖z - e‖ ≤ r → ∀ t ∈ Icc 0 r,
      ρ (x + t • z) ≤ ρ x - r * t := by
  obtain ⟨-, hK, -, hc, -⟩ := we_dom hΩ
  have hρ := hΩ.2.2.1
  have hρ' := hρ.continuous
  refine (((hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun r x => 0 < r → _) fun x₀ hx₀ => ?_).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp fun r h =>
        ⟨h.2, fun x hx => h.1 x hx h.2⟩
  rcases (hc x₀ hx₀).lt_or_eq with h | h
  · filter_upwards [(by fun_prop : Continuous fun q : ℝ × (ℝ^N) =>
      ρ q.2 + q.1 * q.1).continuousAt.eventually_lt_const (by simpa using h)] with q hq _
    exact .inl (by linarith)
  obtain ⟨e, he, hm⟩ : ∃ e : ℝ^N, ‖e‖ = 1 ∧ fderiv ℝ ρ x₀ e < 0 := by
    have hg : (InnerProductSpace.toDual ℝ (ℝ^N)).symm (fderiv ℝ ρ x₀) ≠ 0 := by
      simpa using hΩ.2.2.2.2 x₀ h
    refine ⟨-(‖_‖⁻¹ • _), by rw [norm_neg]; exact norm_smul_inv_norm (𝕜 := ℝ) hg, ?_⟩
    rw [map_neg, map_smul, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 hg
    exact neg_neg_of_pos (smul_pos (inv_pos.2 this) (pow_pos this 2))
  obtain ⟨m, hm, hm'⟩ := exists_between hm
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.1
    ((((hρ.continuous_fderiv two_ne_zero).comp continuous_fst).clm_apply
      continuous_snd).continuousAt (x := (x₀, e)) |>.eventually_lt_const hm)
  filter_upwards [((by fun_prop : Continuous fun q : ℝ × (ℝ^N) => 3 * q.1 + dist q.2 x₀).tendsto'
    (0, x₀) 0 (by simp)).eventually_lt_const (lt_min hδ (lt_min one_pos (neg_pos.2 hm')))]
    with ⟨r, y⟩ hr0 hr
  simp only [lt_min_iff] at hr0 hr
  have h0 := dist_nonneg (x := y) (y := x₀)
  refine .inr ⟨e, he, fun x hx z hz t ht => ?_⟩
  have hf : ∀ s : ℝ, HasDerivAt (fun s => ρ (x + s • z)) (fderiv ℝ ρ (x + s • z) z) s := fun s =>
    (hρ.differentiable two_ne_zero _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const z).const_add x)
  have h4 := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt) (C := m) (fun s hs => by
      have hs' := interior_subset hs
      rw [(hf s).deriv]
      refine (hd (_, z) ?_).le
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (we_ball hr0.1 (by linarith) he hx hz ⟨hs'.1, hs'.2.trans ht.2⟩)
        ((dist_eq_norm z e).trans_lt (by linarith))) 0 ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩ ht.1
  simp only [zero_smul, add_zero, sub_zero] at h4
  linarith [mul_le_mul_of_nonneg_right (by linarith : r ≤ -m) ht.1]

/-- Uniform interior cones: directions that point into `Ω` from every nearby point of `Ω̄`. -/
private theorem inward_dir (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) :
    ∃ r₀ c : ℝ, 0 < r₀ ∧ 0 < c ∧ c ≤ 1 / 2 ∧
    ∀ x₀ ∈ closure Ω, ∃ e : ℝ^N, ‖e‖ = 1 ∧ ∀ x ∈ closure Ω ∩ Metric.ball x₀ r₀, ∀ z,
      ‖z - e‖ ≤ c → ∀ t ∈ Ioc 0 r₀, x + t • z ∈ Ω := by
  obtain ⟨ho, hK, hi, hc, -⟩ := we_dom hΩ
  obtain ⟨s, hs, H⟩ := we_uni hΩ
  obtain ⟨δ, hδ, hd⟩ := (hK.inter_right (isClosed_le hΩ.2.2.1.continuous
    (continuous_const (y := -(s * s))))).exists_thickening_subset_open ho fun x hx =>
      (hi x).2 (lt_of_le_of_lt hx.2 (neg_neg_of_pos (mul_pos hs hs)))
  have h0 : 0 < min δ (min 1 s) := by positivity
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, 3 * r < min δ (min 1 s) :=
    ⟨min δ (min 1 s) / 4, by positivity, by linarith⟩
  obtain ⟨h1, h2, h3⟩ := by simpa only [lt_min_iff] using h1
  replace h3 : r ≤ s := by linarith
  refine ⟨r, r, hr, hr, by linarith, fun x₀ hx₀ => ?_⟩
  rcases H x₀ hx₀ with h | ⟨e, he, h⟩
  · have he : ‖EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)‖ = 1 := by simp
    exact ⟨_, he, fun x hx z hz t ht => hd (Metric.mem_thickening_iff.2
      ⟨x₀, ⟨hx₀, h⟩, we_ball (by simpa using h1) h2 he hx.2 hz ⟨ht.1.le, ht.2⟩⟩)⟩
  · exact ⟨e, he, fun x hx z hz t ht => (hi _).2 (by
      linarith [h x (Metric.ball_subset_ball h3 hx.2) z (hz.trans h3) t ⟨ht.1.le, ht.2.trans h3⟩,
        hc x hx.1, mul_pos hs ht.1])⟩

private theorem we_lip (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (ℝ^N) → ℝ)
    (f' : (ℝ^N) → (ℝ^N) →L[ℝ] ℝ) (K : ℝ), (∀ x ∈ Ω, HasFDerivAt f (f' x) x) →
    (∀ x ∈ Ω, |f x| ≤ K ∧ ‖f' x‖ ≤ K) → ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ C * K * ‖x - y‖ := by
  obtain ⟨r, c, hr, hc, hc1, H⟩ := inward_dir hN hΩ
  refine ⟨3 / c + 2 / (c * r), by positivity, fun f f' K hd hb x hx y hy => ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb x hx).1
  set s := ‖x - y‖ / c with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : (3 / c + 2 / (c * r)) * K * ‖x - y‖ = 3 * K * s + 2 * K * (s / r) := by
    rw [hs]; field_simp
  have h2 : 0 ≤ 3 * K * s := by positivity
  have h3 : 0 ≤ 2 * K * (s / r) := by positivity
  rw [h1]
  rcases le_or_gt r s with h | h
  · linarith [mul_le_mul_of_nonneg_left ((one_le_div hr).2 h) hK, abs_sub (f x) (f y),
      (hb x hx).1, (hb y hy).1]
  rcases hs0.eq_or_lt with h4 | h4
  · obtain rfl : x = y := by simpa [hs, hc.ne', sub_eq_zero] using h4.symm
    rw [sub_self, abs_zero]; positivity
  obtain ⟨e, he, He⟩ := H x (subset_closure hx)
  have key : ∀ w ∈ Ω, w ∈ Metric.ball x r → ∀ z, ‖z - e‖ ≤ c →
      |f (w + s • z) - f w| ≤ K * (3 / 2) * s := by
    intro w hw hwx z hz
    have h5 : ∀ t ∈ Icc 0 s, w + t • z ∈ Ω := fun t ht => ht.1.eq_or_lt.elim
      (fun h => by simpa [← h] using hw)
      fun h' => He w ⟨subset_closure hw, hwx⟩ z hz t ⟨h', ht.2.trans h.le⟩
    simpa using norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => f (w + t • z))
      (fun t ht => ((hd _ (h5 t ht)).comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const z).const_add w)).hasDerivWithinAt)
      (fun t ht => ((f' _).le_opNorm z).trans (mul_le_mul (hb _ (h5 t ⟨ht.1, ht.2.le⟩)).2
        (by linarith [norm_le_norm_add_norm_sub' z e]) (norm_nonneg _) hK)) s ⟨h4.le, le_rfl⟩
  have h7 := key x hx (Metric.mem_ball_self hr) e (by simpa using hc.le)
  have h8 := key y hy (by
    rw [mem_ball_iff_norm, norm_sub_rev]
    nlinarith [(div_lt_iff₀ hc).1 h]) (e + s⁻¹ • (x - y)) (by
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hs0]
    exact (inv_mul_le_iff₀ h4).2 (div_mul_cancel₀ _ hc.ne').ge)
  rw [smul_add, smul_inv_smul₀ h4.ne', show y + (s • e + (x - y)) = x + s • e by abel] at h8
  rw [abs_le] at h7 h8 ⊢
  constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]

/-- `C¹` functions with bounded values and gradient are Lipschitz on `Ω`. -/
private theorem lip_of_grad (hΩ : IsC2Domain Ω ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N)
    (K : ℝ), (∀ x ∈ Ω, HasFDerivAt f (innerSL ℝ (G x)) x) → (∀ x ∈ Ω, |f x| ≤ K ∧ ‖G x‖ ≤ K) →
    ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ C * K * ‖x - y‖ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨0, le_rfl, fun f G K _ _ x _ y _ => by simp [Subsingleton.elim x y]⟩
  obtain ⟨C, hC, H⟩ := we_lip hN hΩ
  exact ⟨C, hC, fun f G K hd hb => H f _ K hd fun x hx => by simpa using hb x hx⟩

private theorem we_bd (hΩ : IsC2Domain Ω ρ) {u : (ℝ^N) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ContinuousOn u (closure Ω)) (h0 : ∀ x ∈ frontier Ω, u x = 0)
    (hl : ∀ x ∈ Ω, ∀ y ∈ Ω, |u x - u y| ≤ L * ‖x - y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, |u x| ≤ C * -ρ x := by
  obtain ⟨ho, hK, hi, hc, -⟩ := we_dom hΩ
  have hρ := hΩ.2.2.1.continuous
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hu
  obtain ⟨r, hr, H⟩ := we_uni hΩ
  refine ⟨|A| / (r * r) + L / r, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < -ρ x := neg_pos.2 ((hi x).1 hx)
  have e1 : 0 ≤ |A| / (r * r) * -ρ x := mul_nonneg (by positivity) hx0.le
  have e2 : 0 ≤ L / r * -ρ x := mul_nonneg (by positivity) hx0.le
  rw [add_mul]
  rcases le_or_gt (r * r) (-ρ x) with h | h
  · have : |A| ≤ |A| / (r * r) * -ρ x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg A)
    linarith [(hA x (subset_closure hx)).trans (le_abs_self A), Real.norm_eq_abs (u x)]
  obtain ⟨e, he, H⟩ := (H x (subset_closure hx)).resolve_left (by linarith)
  have hs1 := (div_lt_iff₀ hr).2 h
  have hb : ∀ s ∈ Icc 0 (-ρ x / r), x - s • e ∈ Metric.ball x r := fun s hs => by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
      Real.norm_of_nonneg hs.1]
    exact hs.2.trans_lt hs1
  have hs0 : 0 ≤ -ρ x / r := div_nonneg hx0.le hr.le
  have he0 : ‖e - e‖ ≤ r := by simpa using hr.le
  have h1 := H _ (hb _ ⟨hs0, le_rfl⟩) e he0 _ ⟨hs0, hs1.le⟩
  rw [sub_add_cancel, mul_div_cancel₀ _ hr.ne'] at h1
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hs0 (f := fun s => ρ (x - s • e))
    (by fun_prop) ⟨by simpa using hx0.le, by linarith⟩
  have hy : x - s • e ∈ closure Ω := by
    have ht : Tendsto (fun t : ℝ => x - s • e + t • e) (𝓝[>] 0) (𝓝 (x - s • e)) :=
      ((by fun_prop : Continuous fun t : ℝ => x - s • e + t • e).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with t ht
    exact (hi _).2 (by linarith [H _ (hb s hs) e he0 t ⟨ht.1.le, ht.2⟩, mul_pos hr ht.1])
  have h2 := le_on_closure (hl x hx) (by fun_prop) (by fun_prop) hy
  rw [h0 (x - s • e) (ho.frontier_eq ▸ ⟨hy, fun h => ((hi _).1 h).ne hs'⟩), sub_zero,
    sub_sub_cancel, norm_smul, he, mul_one, Real.norm_of_nonneg hs.1] at h2
  linarith [mul_le_mul_of_nonneg_left hs.2 hL, (by ring : L * (-ρ x / r) = L / r * -ρ x)]

private theorem we_div {F : (ℝ^N) → ℝ^N} {F' : (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N}
    (hF : ∀ x, HasFDerivAt F (F' x) x) (hc : HasCompactSupport F) {K : ℝ} (hK : ∀ x, ‖F' x‖ ≤ K) :
    Integrable F' ∧ ∫ x, F' x = 0 := by
  obtain rfl : F' = fderiv ℝ F := funext fun x => (hF x).fderiv.symm
  have hi : Integrable (fderiv ℝ F) := IntegrableOn.integrable_of_forall_notMem_eq_zero
    (Measure.integrableOn_of_bounded (M := K) (hc.fderiv ℝ).measure_lt_top.ne
      (measurable_fderiv ℝ F).aestronglyMeasurable (ae_of_all _ hK))
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  refine ⟨hi, ContinuousLinearMap.ext fun v => ?_⟩
  rw [ContinuousLinearMap.integral_apply hi, zero_apply]
  simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := F) (v := v) (by simp)
    (by simpa using hi.apply_continuousLinearMap v)
    (by simpa using hFc.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) fun x _ => (hF x).differentiableAt

private theorem we_st : ∃ (φ φ' : ℝ → ℝ) (B : ℝ), (∀ t, HasDerivAt φ (φ' t) t ∧ |φ t| ≤ 1 ∧
    |φ' t| * (1 + |t|) ≤ B) ∧ (∀ t < 0, φ t = 0 ∧ φ' t = 0) ∧ ∀ t > 1, φ t = 1 ∧ φ' t = 0 := by
  obtain ⟨φ, hc, h0, h1, h2⟩ : ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ t < 0, φ t = 0) ∧
      (∀ t > 1, φ t = 1) ∧ ∀ t, |φ t| ≤ 1 :=
    ⟨_, Real.smoothTransition.contDiff, fun t h => Real.smoothTransition.zero_of_nonpos h.le,
      fun t h => Real.smoothTransition.one_of_one_le h.le, fun t =>
      (abs_of_nonneg (Real.smoothTransition.nonneg t)).trans_le (Real.smoothTransition.le_one t)⟩
  have h0' : ∀ t < 0, deriv φ t = 0 := fun t h => by
    rw [EventuallyEq.deriv_eq ((eventually_lt_nhds h).mono h0), deriv_const]
  have h1' : ∀ t > 1, deriv φ t = 0 := fun t h => by
    rw [EventuallyEq.deriv_eq ((eventually_gt_nhds h).mono h1), deriv_const]
  obtain ⟨B, hB⟩ := ((hc.continuous_deriv le_rfl).abs.mul
    (continuous_const.add continuous_abs)).bounded_above_of_compact_support
    (.intro (isCompact_Icc (a := 0) (b := 1)) fun t ht => by
      rcases not_and_or.1 ht with h | h
      · simp [h0' t (not_le.1 h)]
      · simp [h1' t (not_le.1 h)])
  exact ⟨φ, _, B, fun t => ⟨(hc.differentiable one_ne_zero t).hasDerivAt, h2 t,
    (le_abs_self _).trans (hB t)⟩, fun t h => ⟨h0 t h, h0' t h⟩, fun t h => ⟨h1 t h, h1' t h⟩⟩

/-- Green's formula for vector fields without normal component on the boundary. -/
private theorem green_zero (hΩ : IsC2Domain Ω ρ) {G : (ℝ^N) → ℝ^N} {D : (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N}
    (hc : ContinuousOn G (closure Ω)) (hd : ∀ x ∈ Ω, HasFDerivAt G (D x) x)
    (hD : ContinuousOn D Ω) {C : ℝ} (hb : ∀ x ∈ Ω, ‖D x‖ ≤ C)
    (h0 : ∀ x ∈ frontier Ω, fderiv ℝ ρ x (G x) = 0) : ∫ x in Ω, tr (D x) = 0 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [tr]
  obtain ⟨ho, hK, hi, -, -⟩ := we_dom hΩ
  have hρ := hΩ.2.2.1
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => ‖G x‖ + ‖fderiv ℝ ρ x‖ + ‖fderiv ℝ (fderiv ℝ ρ) x‖)
    ((hc.norm.add hρ1.continuous.norm.continuousOn).add
      (hρ1.continuous_fderiv one_ne_zero).norm.continuousOn)
  replace hM : ∀ x ∈ Ω, ‖G x‖ ≤ M ∧ ‖fderiv ℝ ρ x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ M :=
    fun x hx => by
      have := (le_abs_self _).trans (hM x (subset_closure hx))
      refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg (G x), norm_nonneg (fderiv ℝ ρ x),
        norm_nonneg (fderiv ℝ (fderiv ℝ ρ) x)]
  obtain ⟨x₁, hx₁⟩ := hΩ.1.nonempty
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb x₁ hx₁)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₁ hx₁).1
  obtain ⟨C₁, hC₁, hl⟩ := we_lip hN hΩ
  obtain ⟨C₂, hC₂, hu⟩ := we_bd hΩ (u := fun x => fderiv ℝ ρ x (G x))
    (L := C₁ * (M * C + M * M)) (by positivity) (hρ1.continuous.continuousOn.clm_apply hc) h0
    (hl _ _ _ (fun x hx =>
      (hρ1.differentiable one_ne_zero x).hasFDerivAt.clm_apply (hd x hx)) fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hM x hx
      have h4 := hb x hx
      have h5 : 0 ≤ M * C := by positivity
      refine ⟨(((fderiv ℝ ρ x).le_opNorm _).trans
        (by gcongr : _ ≤ M * M)).trans (by linarith),
        (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by gcongr)) ((ContinuousLinearMap.le_opNorm _ _).trans ?_))⟩
      rw [ContinuousLinearMap.opNorm_flip]
      gcongr)
  obtain ⟨φ, φ', B, hφ, hφ0, hφ1⟩ := we_st
  obtain ⟨T, hT, hT'⟩ := we_tr (N := N)
  have := FiniteDimensional.completeSpace ℝ ((ℝ^N) →L[ℝ] ℝ^N)
  simp only [← hT]
  have hB : 0 ≤ B := le_trans (by positivity) (hφ 0).2.2
  let s : ℕ → (ℝ^N) → ℝ := fun n x => -(n : ℝ) * ρ x - 1
  let L : ℕ → (ℝ^N) → (ℝ^N) →L[ℝ] ℝ := fun n x => φ' (s n x) • (-(n : ℝ)) • fderiv ℝ ρ x
  let F' : ℕ → (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N := fun n x => φ (s n x) • D x + (L n x).smulRight (G x)
  have hs0 : ∀ n, ∀ x ∉ Ω, s n x < 0 := fun n x hx => by
    have : 0 ≤ ρ x := not_lt.1 fun h => hx ((hi x).2 h)
    change -(n : ℝ) * ρ x - 1 < 0
    nlinarith [n.cast_nonneg (α := ℝ)]
  have hF'0 : ∀ n, ∀ x ∉ Ω, F' n x = 0 := fun n x hx => ContinuousLinearMap.ext fun v => by
    change φ (s n x) • D x v + (φ' (s n x) * (-(n : ℝ) * fderiv ℝ ρ x v)) • G x = 0
    rw [(hφ0 _ (hs0 n x hx)).1, (hφ0 _ (hs0 n x hx)).2, zero_mul, zero_smul, zero_smul,
      add_zero]
  have hF : ∀ n x, HasFDerivAt (fun x => φ (s n x) • G x) (F' n x) x := by
    intro n x
    by_cases hx : x ∈ Ω
    · exact ((hφ _).1.comp_hasFDerivAt x (((hρ.differentiable two_ne_zero x).hasFDerivAt.const_mul
        (-(n : ℝ))).sub_const 1)).smul (hd x hx)
    · rw [hF'0 n x hx]
      refine (hasFDerivAt_const (0 : ℝ^N) x).congr_of_eventuallyEq ?_
      have : Continuous (s n) := by have := hρ.continuous; fun_prop
      filter_upwards [this.continuousAt.eventually_lt_const (hs0 n x hx)] with y hy
      rw [(hφ0 _ hy).1, zero_smul]
  have key : ∀ n, Integrable (F' n) ∧ ∫ x, F' n x = 0 := fun n => by
    refine we_div (hF n) (.intro hK fun x hx => ?_) (K := 1 * C + B * (n * M) * M) fun x => ?_
    · rw [(hφ0 _ (hs0 n x fun h => hx (subset_closure h))).1, zero_smul]
    by_cases hx : x ∈ Ω
    · obtain ⟨h1, h2, -⟩ := hM x hx
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul (hφ _).2.1 (hb x hx) (norm_nonneg _) one_pos.le
      · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, norm_neg,
          Real.norm_natCast]
        have h3 : ‖φ' (s n x)‖ ≤ B :=
          (le_mul_of_one_le_right (abs_nonneg _) (by simp)).trans (hφ (s n x)).2.2
        gcongr
    · rw [hF'0 n x hx, norm_zero]; positivity
  have hTF : ∀ n x, T (F' n x) = φ (s n x) * T (D x) + L n x (G x) := fun n x => by
    simp only [F', map_add, map_smul, hT', smul_eq_mul]
  have hlim : Tendsto (fun n => ∫ x in Ω, T (F' n x)) atTop (𝓝 (∫ x in Ω, T (D x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 * (‖T‖ * C) + B * C₂)
      (fun n => (T.integrable_comp (key n).1).aestronglyMeasurable.restrict)
      (integrableOn_const (hK.measure_lt_top.trans_le' (measure_mono subset_closure)).ne)
      (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      rw [Real.norm_eq_abs, hTF]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (hφ _).2.1 ((T.le_opNorm _).trans (by gcongr; exact hb x hx))
          (abs_nonneg _) one_pos.le
      have h1 : n * |fderiv ℝ ρ x (G x)| ≤ (1 + |s n x|) * C₂ := by
        have h2 := mul_le_mul_of_nonneg_left (hu x hx) n.cast_nonneg
        have h3 : n * (C₂ * -ρ x) = (1 + s n x) * C₂ := by simp only [s]; ring
        exact (h2.trans_eq h3).trans (by gcongr; exact le_abs_self _)
      calc |L n x (G x)| = |φ' (s n x)| * (n * |fderiv ℝ ρ x (G x)|) := by simp [L, abs_mul]
        _ ≤ |φ' (s n x)| * ((1 + |s n x|) * C₂) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ B * C₂ := by rw [← mul_assoc]; gcongr; exact (hφ _).2.2
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have hx' := (hi x).1 hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ⌈2 / -ρ x⌉₊] with n hn
      have h1 : 1 < s n x := by
        have := (div_lt_iff₀ (by linarith)).1 (Nat.lt_of_ceil_lt hn)
        change 1 < -(n : ℝ) * ρ x - 1
        linarith
      simp [hTF, L, hφ1 _ h1]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hF'0 n x hx, map_zero],
    T.integral_comp_comm (key n).1, (key n).2, map_zero]

end

section

/-! Basic properties, linear combinations, time changes and gluing in the class `E1`. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p T S : ℝ}

private theorem wf_sq {f g : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0)) (hc : c ≠ ⊤)
    (h : ∀ k, f k ≤ c * g k) : Tendsto f atTop (𝓝 0) := by
  have h0 := ENNReal.Tendsto.const_mul hg (.inr hc)
  rw [mul_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) h

/-- the time change `t ↦ f (c t + d)` -/
private def wf_rep (c d : ℝ) (f : Fd N) : Fd N :=
  ⟨fun t => f.val (c * t + d), fun t x => c * f.dt (c * t + d) x, fun t => f.grad (c * t + d),
    fun t => f.hess (c * t + d)⟩

private theorem wf_nice_rep {y : Fd N} {g' : ℝ → (ℝ^N) → ℝ^N} (h : Nice Ω ρ T y g') {c d : ℝ}
    (hc : ∀ t ∈ Icc 0 S, c * t + d ∈ Icc 0 T) :
    Nice Ω ρ S (wf_rep c d y) fun t x => c • g' (c * t + d) x := by
  have hd (t : ℝ) : HasDerivAt (fun s => c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  have hk {F : Type} [TopologicalSpace F] {K : Set (ℝ^N)} {f : ℝ × (ℝ^N) → F}
      (hf : ContinuousOn f (Icc 0 T ×ˢ K)) :
      ContinuousOn (fun z : ℝ × ℝ^N => f (c * z.1 + d, z.2)) (Icc 0 S ×ˢ K) :=
    hf.comp (by fun_prop) fun z hz => ⟨hc _ hz.1, hz.2⟩
  obtain ⟨C, hC⟩ := h.bdd
  have hb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : F} (hv : ‖v‖ ≤ C) :
      ‖c • v‖ ≤ max C (‖c‖ * C) := by
    rw [norm_smul]
    exact le_max_of_le_right (by gcongr)
  refine ⟨hk h.cval, hk h.cgrad, (hk h.cdt).const_smul c, (hk h.cg').const_smul c, hk h.chess,
    ⟨max C (‖c‖ * C), fun t ht x hx => ?_⟩, fun t ht => h.dval _ (hc t ht),
    fun t ht => h.dgrad _ (hc t ht),
    fun t ht x hx => HasDerivAt.scomp (h := fun s => c * s + d) t (h.tval _ (hc t ht) x hx) (hd t),
    fun t ht x hx => HasDerivAt.scomp (h := fun s => c * s + d) t (h.tgrad _ (hc t ht) x hx) (hd t),
    fun t ht x hx => ?_, fun t ht => h.neu _ (hc t ht)⟩
  · obtain ⟨h1, h2, h3⟩ := hC _ (hc t ht) x hx
    exact ⟨hb (F := ℝ) h1, hb h2, le_max_of_le_left h3⟩
  · rw [map_smul]
    exact (h.ddt _ (hc t ht) x hx).const_mul c

private theorem wf_nice_lin {y z : Fd N} {g h : ℝ → (ℝ^N) → ℝ^N} (hy : Nice Ω ρ T y g)
    (hz : Nice Ω ρ T z h) (a b : ℝ) :
    Nice Ω ρ T (Fd.lin a y b z) fun t x => a • g t x + b • h t x := by
  obtain ⟨C, hC⟩ := hy.bdd
  obtain ⟨D, hD⟩ := hz.bdd
  have hb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F} (hu : ‖u‖ ≤ C)
      (hv : ‖v‖ ≤ D) : ‖a • u + b • v‖ ≤ ‖a‖ * C + ‖b‖ * D := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    gcongr
  have hk {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set (ℝ × ℝ^N)}
      {f g : ℝ × (ℝ^N) → F} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
      ContinuousOn (fun z => a • f z + b • g z) K := by fun_prop
  refine ⟨hk hy.cval hz.cval, hk hy.cgrad hz.cgrad, hk hy.cdt hz.cdt, hk hy.cg' hz.cg',
    hk hy.chess hz.chess, ⟨‖a‖ * C + ‖b‖ * D, fun t ht x hx => ?_⟩, fun t ht x hx => ?_,
    fun t ht x hx => ((hy.dgrad t ht x hx).const_smul a).add ((hz.dgrad t ht x hx).const_smul b),
    fun t ht x hx => ((hy.tval t ht x hx).const_mul a).add ((hz.tval t ht x hx).const_mul b),
    fun t ht x hx => ((hy.tgrad t ht x hx).const_smul a).add ((hz.tgrad t ht x hx).const_smul b),
    fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hC t ht x hx
    obtain ⟨k1, k2, k3⟩ := hD t ht x hx
    exact ⟨hb (F := ℝ) h1 k1, hb h2 k2, hb h3 k3⟩
  · rw [Fd.lin, map_add, map_smul, map_smul]
    exact ((hy.dval t ht x hx).const_mul a).add ((hz.dval t ht x hx).const_mul b)
  · rw [map_add, map_smul, map_smul]
    exact ((hy.ddt t ht x hx).const_mul a).add ((hz.ddt t ht x hx).const_mul b)
  · simp [Fd.lin, hy.neu t ht x hx, hz.neu t ht x hx]

private theorem wf_cg {F : Type*} [TopologicalSpace F] {K : Set (ℝ^N)} {f g : ℝ → (ℝ^N) → F}
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ K)) (hg : ContinuousOn (uncurry g) (Icc 0 S ×ˢ K))
    (h : ∀ x ∈ K, g 0 x = f T x) :
    ContinuousOn (uncurry fun t => if t < T then f t else g (t - T)) (Icc 0 (T + S) ×ˢ K) := by
  refine ContinuousOn.congr (f := fun z => if z.1 < T then uncurry f z else
    uncurry g (z.1 - T, z.2)) (.if (fun z hz => ?_) (hf.mono fun z hz => ?_)
      (hg.comp (by fun_prop) fun z hz => ?_)) fun z _ => by simp only [uncurry]; split_ifs <;> rfl
  · have h2 : z.1 = T := frontier_lt_subset_eq continuous_fst continuous_const hz.2
    simp [uncurry, h2, h _ hz.1.2]
  · exact ⟨⟨hz.1.1.1, closure_lt_subset_le continuous_fst continuous_const hz.2⟩, hz.1.2⟩
  · have h2 : T ≤ z.1 := closure_minimal (fun w hw => not_lt.1 hw)
      (isClosed_le continuous_const continuous_fst) hz.2
    exact ⟨⟨sub_nonneg.2 h2, by linarith [hz.1.1.2]⟩, hz.1.2⟩

private theorem wf_dg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g f' g' : ℝ → F}
    (hT : 0 < T) (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc 0 S, HasDerivAt g (g' t) t) (h0 : g 0 = f T) (h1 : g' 0 = f' T) :
    ∀ t ∈ Icc 0 (T + S), HasDerivAt (fun s => if s < T then f s else g (s - T))
      (if t < T then f' t else g' (t - T)) t := by
  intro t ht
  have hr : T ≤ t → HasDerivAt (fun s => g (s - T)) (g' (t - T)) t := fun h =>
    (hg _ ⟨sub_nonneg.2 h, by linarith [ht.2]⟩).comp_sub_const t T
  rcases lt_trichotomy t T with h | rfl | h
  · rw [ite_eq_left h]
    exact (hf t ⟨ht.1, h.le⟩).congr_of_eventuallyEq
      (mem_of_superset (Iio_mem_nhds h) fun s hs => ite_eq_left hs)
  · rw [ite_eq_right (lt_irrefl _), ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    refine HasDerivWithinAt.union ?_ ((hr le_rfl).hasDerivWithinAt.congr
      (fun s hs => ite_eq_right (not_lt.2 hs)) (ite_eq_right (lt_irrefl _)))
    rw [sub_self, h1]
    have h2 : ∀ s ∈ Iic t, (if s < t then f s else g (s - t)) = f s := fun s hs => by
      split_ifs with h
      · rfl
      · rw [le_antisymm hs (not_lt.1 h), sub_self, h0]
    exact (hf t ⟨hT.le, le_rfl⟩).hasDerivWithinAt.congr h2 (h2 t (mem_Iic.2 le_rfl))
  · rw [ite_eq_right h.not_gt]
    exact (hr h.le).congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds h) fun s hs => ite_eq_right (not_lt.2 (le_of_lt hs)))

private theorem wf_nice_glue (hT : 0 < T) {y z : Fd N} {g h : ℝ → (ℝ^N) → ℝ^N}
    (hy : Nice Ω ρ T y g) (hz : Nice Ω ρ S z h)
    (h0 : ∀ x ∈ closure Ω, z.val 0 x = y.val T x ∧ z.grad 0 x = y.grad T x)
    (h1 : ∀ x ∈ Ω, z.dt 0 x = y.dt T x ∧ z.hess 0 x = y.hess T x ∧ h 0 x = g T x) :
    Nice Ω ρ (T + S) (Fd.glue T y z) fun t => if t < T then g t else h (t - T) := by
  have hap {F : Type} (f g : ℝ → (ℝ^N) → F) (s : ℝ) (x : ℝ^N) :
      (if s < T then f s else g (s - T)) x = if s < T then f s x else g (s - T) x := by
    split_ifs <;> rfl
  obtain ⟨C, hC⟩ := hy.bdd
  obtain ⟨D, hD⟩ := hz.bdd
  have hs (x) (hx : x ∈ Ω) := h0 x (subset_closure hx)
  refine ⟨wf_cg hy.cval hz.cval fun x hx => (h0 x hx).1,
    wf_cg hy.cgrad hz.cgrad fun x hx => (h0 x hx).2, wf_cg hy.cdt hz.cdt fun x hx => (h1 x hx).1,
    wf_cg hy.cg' hz.cg' fun x hx => (h1 x hx).2.2,
    wf_cg hy.chess hz.chess fun x hx => (h1 x hx).2.1, ⟨max C D, fun t ht x hx => ?_⟩,
    fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht x hx => ?a, fun t ht x hx => ?b,
    fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  case a =>
    simp only [Fd.glue, hap]
    exact wf_dg hT (hy.tval · · x hx) (hz.tval · · x hx) (hs x hx).1 (h1 x hx).1 t ht
  case b =>
    simp only [Fd.glue, hap]
    exact wf_dg hT (hy.tgrad · · x hx) (hz.tgrad · · x hx) (hs x hx).2 (h1 x hx).2.2 t ht
  all_goals
    simp only [Fd.glue]
    have hi (h : ¬t < T) : t - T ∈ Icc 0 S := ⟨sub_nonneg.2 (not_lt.1 h), by linarith [ht.2]⟩
    split_ifs with h
    all_goals first
      | exact hy.dval t ⟨ht.1, h.le⟩ x hx
      | exact hz.dval _ (hi h) x hx
      | exact hy.dgrad t ⟨ht.1, h.le⟩ x hx
      | exact hz.dgrad _ (hi h) x hx
      | exact hy.ddt t ⟨ht.1, h.le⟩ x hx
      | exact hz.ddt _ (hi h) x hx
      | exact hy.neu t ⟨ht.1, h.le⟩ x hx
      | exact hz.neu _ (hi h) x hx
      | exact (hC t ⟨ht.1, h.le⟩ x hx).imp le_max_of_le_left
          (.imp le_max_of_le_left le_max_of_le_left)
      | exact (hD _ (hi h) x hx).imp le_max_of_le_right
          (.imp le_max_of_le_right le_max_of_le_right)

private theorem wf_map {c d : ℝ} (hc : 1 ≤ |c|) {I : Set ℝ} (h : ∀ t ∈ I, c * t + d ∈ Icc 0 T) :
    Measure.map (fun z : ℝ × ℝ^N => (c * z.1 + d, z.2))
      ((volume.restrict I).prod (volume.restrict Ω)) ≤ cylinder Ω T := by
  have h1 : Measure.map (fun t => c * t + d) (volume.restrict I) ≤ volume.restrict (Ioo 0 T) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine Measure.le_iff.2 fun s hs => ?_
    have hm : Measurable fun t : ℝ => c * t + d := by fun_prop
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
    calc volume ((fun t => c * t + d) ⁻¹' s ∩ I)
        ≤ volume ((c * ·) ⁻¹' ((· + d) ⁻¹' (s ∩ Icc 0 T))) :=
          measure_mono fun t ht => ⟨ht.1, h t ht.2⟩
      _ ≤ volume (s ∩ Icc 0 T) := by
        rw [Real.volume_preimage_mul_left (by rintro rfl; norm_num at hc),
          measure_preimage_add_right]
        refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
        rw [abs_inv]
        exact inv_le_one_of_one_le₀ hc
  have h2 := Measure.map_prod_map (volume.restrict I) (volume.restrict Ω)
    (f := fun t => c * t + d) (g := id) (by fun_prop) measurable_id
  rw [Measure.map_id] at h2
  exact h2.symm.trans_le (Measure.prod_mono h1 le_rfl)

private theorem wf_comp {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F]
    {μ : Measure X} {ν : Measure Y} {Φ : X → Y} (hΦ : Measurable Φ) (h : Measure.map Φ μ ≤ ν)
    (f : Y → F) (q : ℝ≥0∞) : eLpNorm (f ∘ Φ) q μ ≤ eLpNorm f q ν := by
  by_cases hf : AEStronglyMeasurable f ν
  · rw [← eLpNorm_map_measure (hf.mono_measure h) hΦ.aemeasurable]
    exact eLpNorm_mono_measure f h
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]

private theorem wf_pw {F : Type*} [NormedAddCommGroup F] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (f g : ℝ × (ℝ^N) → F) :
    let h := fun z : ℝ × ℝ^N => if z.1 < T then f z else g (z.1 - T, z.2)
    (AEStronglyMeasurable f (cylinder Ω T) → AEStronglyMeasurable g (cylinder Ω S) →
      AEStronglyMeasurable h (cylinder Ω (T + S))) ∧
    eLpNorm h q (cylinder Ω (T + S)) ≤ eLpNorm f q (cylinder Ω T) +
      eLpNorm g q (cylinder Ω S) := by
  intro h
  have e {J : Set ℝ} (hJ : MeasurableSet J) : (cylinder Ω (T + S)).restrict (J ×ˢ univ) =
      (volume.restrict (J ∩ Ioo 0 (T + S))).prod (volume.restrict Ω) := by
    have h := Measure.prod_restrict (μ := volume.restrict (Ioo 0 (T + S)))
      (ν := volume.restrict Ω) J univ
    rw [Measure.restrict_univ, Measure.restrict_restrict hJ] at h
    exact h.symm
  have h1 : (cylinder Ω (T + S)).restrict (Iio T ×ˢ univ) ≤ cylinder Ω T := by
    rw [e measurableSet_Iio]
    have h : Iio T ∩ Ioo 0 (T + S) ⊆ Ioo 0 T := fun t ht => ⟨ht.2.1, ht.1⟩
    exact Measure.prod_mono (Measure.restrict_mono h le_rfl) le_rfl
  have h2 : Measure.map (fun z : ℝ × ℝ^N => (1 * z.1 + -T, z.2))
      ((cylinder Ω (T + S)).restrict (Ici T ×ˢ univ)) ≤ cylinder Ω S := by
    rw [e measurableSet_Ici]
    refine wf_map (I := Ici T ∩ Ioo 0 (T + S)) (by simp) fun t ht => ?_
    exact ⟨by linarith [mem_Ici.1 ht.1], by linarith [ht.2.2]⟩
  have hΦ : Measurable fun z : ℝ × ℝ^N => (1 * z.1 + -T, z.2) := by fun_prop
  have s1 : MeasurableSet (Iio T ×ˢ (univ : Set (ℝ^N))) := measurableSet_Iio.prod .univ
  have s2 : MeasurableSet (Ici T ×ˢ (univ : Set (ℝ^N))) := measurableSet_Ici.prod .univ
  have h3 : h = (Iio T ×ˢ univ).indicator f +
      (Ici T ×ˢ univ).indicator (g ∘ fun z : ℝ × ℝ^N => (1 * z.1 + -T, z.2)) := by
    funext z
    by_cases hz : z.1 < T <;> simp [h, hz, indicator, ← not_lt, sub_eq_add_neg]
  rw [h3]
  refine ⟨fun hf hg => ((aestronglyMeasurable_indicator_iff s1).2 (hf.mono_measure h1)).add
    ((aestronglyMeasurable_indicator_iff s2).2 ((hg.mono_measure h2).comp_measurable hΦ)),
    (eLpNorm_add_le hq).trans (add_le_add ?_ ?_)⟩
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict s1.nullMeasurableSet]
    exact eLpNorm_mono_measure f h1
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict s2.nullMeasurableSet]
    exact wf_comp hΦ h2 g q

/-- the convergence in the definition of `E1` -/
private def wf_Cv (p : ℝ) (Ω : Set (ℝ^N)) (T : ℝ) (a : ℕ → Fd N) (y : Fd N) : Prop :=
  AEStronglyMeasurable (uncurry y.dt) (cylinder Ω T) ∧
  AEStronglyMeasurable (uncurry y.hess) (cylinder Ω T) ∧
  TendstoUniformlyOn (fun k => uncurry (a k).val) (uncurry y.val) atTop (Icc 0 T ×ˢ closure Ω) ∧
  TendstoUniformlyOn (fun k => uncurry (a k).grad) (uncurry y.grad) atTop
    (Icc 0 T ×ˢ closure Ω) ∧
  Tendsto (fun k => Nm p Ω T ((a k).dif y)) atTop (𝓝 0)

private theorem wf_Cv.lin (hp1 : 1 ≤ p) {a b : ℕ → Fd N} {y z : Fd N} (hy : wf_Cv p Ω T a y)
    (hz : wf_Cv p Ω T b z) (c d : ℝ) :
    wf_Cv p Ω T (fun k => Fd.lin c (a k) d (b k)) (Fd.lin c y d z) := by
  obtain ⟨m1, m2, u1, u2, l⟩ := hy
  obtain ⟨n1, n2, v1, v2, r⟩ := hz
  have hu {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℕ → ℝ × (ℝ^N) → F}
      {f' g' : ℝ × (ℝ^N) → F} {K : Set (ℝ × ℝ^N)} (h1 : TendstoUniformlyOn f f' atTop K)
      (h2 : TendstoUniformlyOn g g' atTop K) :
      TendstoUniformlyOn (fun k => c • f k + d • g k) (c • f' + d • g') atTop K :=
    ((uniformContinuous_const_smul c).comp_tendstoUniformlyOn h1).add
      ((uniformContinuous_const_smul d).comp_tendstoUniformlyOn h2)
  refine ⟨(m1.const_smul c).add (n1.const_smul d), (m2.const_smul c).add (n2.const_smul d),
    hu u1 v1, hu u2 v2, ?_⟩
  have h0 := (wf_sq l (eNorm_ne_top (x := c)) fun _ => le_rfl).add
    (wf_sq r (eNorm_ne_top (x := d)) fun _ => le_rfl)
  rw [add_zero] at h0
  refine tendsto_nhds_bot_mono' h0 fun k => ?_
  have e : (Fd.lin c (a k) d (b k)).dif (Fd.lin c y d z) =
      Fd.lin c ((a k).dif y) d ((b k).dif z) := by
    simp only [Fd.dif, Fd.lin]
    congr 1 <;> funext t x <;> first | ring1 | module
  have key {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : ℝ × (ℝ^N) → F) :
      eLpNorm (c • f + d • g) (ENNReal.ofReal p) (cylinder Ω T) ≤
        ‖c‖ₑ * eLpNorm f (ENNReal.ofReal p) (cylinder Ω T) +
          ‖d‖ₑ * eLpNorm g (ENNReal.ofReal p) (cylinder Ω T) := by
    refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp1)).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul]
  simp only [e]
  exact (add_le_add (key (uncurry ((a k).dif y).dt) (uncurry ((b k).dif z).dt))
    (key (uncurry ((a k).dif y).hess) (uncurry ((b k).dif z).hess))).trans_eq (by
      simp only [Nm]; ring)

private theorem wf_Cv.rep {a : ℕ → Fd N} {y : Fd N} (hy : wf_Cv p Ω T a y) {c d : ℝ} (hc : 1 ≤ |c|)
    (h : ∀ t ∈ Icc 0 S, c * t + d ∈ Icc 0 T) :
    wf_Cv p Ω S (fun k => wf_rep c d (a k)) (wf_rep c d y) := by
  obtain ⟨m1, m2, u1, u2, l⟩ := hy
  let Φ : ℝ × (ℝ^N) → ℝ × ℝ^N := fun z => (c * z.1 + d, z.2)
  have hΦ : Measurable Φ := by fun_prop
  have hle : Measure.map Φ (cylinder Ω S) ≤ cylinder Ω T :=
    wf_map hc fun t ht => h t (Ioo_subset_Icc_self ht)
  have hs : ∀ z ∈ Icc 0 S ×ˢ closure Ω, Φ z ∈ Icc 0 T ×ˢ closure Ω :=
    fun z hz => ⟨h _ hz.1, hz.2⟩
  refine ⟨((m1.mono_measure hle).comp_measurable hΦ).const_smul c,
    (m2.mono_measure hle).comp_measurable hΦ, (u1.comp Φ).mono hs, (u2.comp Φ).mono hs,
    wf_sq l (ENNReal.add_ne_top.2 ⟨eNorm_ne_top (x := c), ENNReal.one_ne_top⟩) fun k => ?_⟩
  have e : uncurry ((wf_rep c d (a k)).dif (wf_rep c d y)).dt =
      c • (uncurry ((a k).dif y).dt ∘ Φ) := by
    funext z
    simp only [uncurry, Fd.dif, Fd.lin, wf_rep, Pi.smul_apply, comp_apply, smul_eq_mul, Φ]
    ring
  simp only [Nm, e, eLpNorm_const_smul, mul_add, add_mul, one_mul]
  exact add_le_add ((mul_le_mul_right (wf_comp hΦ hle _ _) _).trans le_self_add)
    ((wf_comp hΦ hle (uncurry ((a k).dif y).hess) _).trans le_add_self)

private theorem wf_Cv.glue (hp1 : 1 ≤ p) {a b : ℕ → Fd N} {y z : Fd N} (hy : wf_Cv p Ω T a y)
    (hz : wf_Cv p Ω S b z) :
    wf_Cv p Ω (T + S) (fun k => Fd.glue T (a k) (b k)) (Fd.glue T y z) := by
  obtain ⟨m1, m2, u1, u2, l⟩ := hy
  obtain ⟨n1, n2, v1, v2, r⟩ := hz
  have hq := ENNReal.one_le_ofReal.2 hp1
  have e {F : Type} (f g : ℝ → (ℝ^N) → F) : (uncurry fun t => if t < T then f t else g (t - T)) =
      fun z => if z.1 < T then uncurry f z else uncurry g (z.1 - T, z.2) := by
    funext z
    simp only [uncurry]
    split_ifs <;> rfl
  have key {F : Type} [UniformSpace F] {f g : ℕ → ℝ → (ℝ^N) → F} {f' g' : ℝ → (ℝ^N) → F}
      (h1 : TendstoUniformlyOn (fun k => uncurry (f k)) (uncurry f') atTop (Icc 0 T ×ˢ closure Ω))
      (h2 : TendstoUniformlyOn (fun k => uncurry (g k)) (uncurry g') atTop
        (Icc 0 S ×ˢ closure Ω)) :
      TendstoUniformlyOn (fun k => uncurry fun t => if t < T then f k t else g k (t - T))
        (uncurry fun t => if t < T then f' t else g' (t - T)) atTop
        (Icc 0 (T + S) ×ˢ closure Ω) := by
    intro u hu
    filter_upwards [h1 u hu, h2 u hu] with k h1 h2 z hz
    simp only [e]
    split_ifs with h
    · exact h1 z ⟨⟨hz.1.1, h.le⟩, hz.2⟩
    · exact h2 (z.1 - T, z.2) ⟨⟨sub_nonneg.2 (not_lt.1 h), by linarith [hz.1.2]⟩, hz.2⟩
  refine ⟨?_, ?_, key u1 v1, key u2 v2, ?_⟩
  · simp only [Fd.glue, e]
    exact (wf_pw hq _ _).1 m1 n1
  · simp only [Fd.glue, e]
    exact (wf_pw hq _ _).1 m2 n2
  have h0 := l.add r
  rw [add_zero] at h0
  refine tendsto_nhds_bot_mono' h0 fun k => ?_
  have e' : (Fd.glue T (a k) (b k)).dif (Fd.glue T y z) =
      Fd.glue T ((a k).dif y) ((b k).dif z) := by
    simp only [Fd.dif, Fd.lin, Fd.glue]
    congr 1 <;> funext t x <;> split_ifs <;> rfl
  simp only [e']
  simp only [Nm, Fd.glue, e]
  exact (add_le_add (wf_pw hq _ _).2 (wf_pw hq _ _).2).trans_eq (add_add_add_comm _ _ _ _)

private theorem wf_ext (y : Fd N) : y.ext T = Fd.lin 3 (wf_rep (-1) T y) (-2)
    (wf_rep (-2) T y) := by
  have h (t : ℝ) : -1 * t + T = T - t := by ring
  have h' (t : ℝ) : -2 * t + T = T - 2 * t := by ring
  simp only [Fd.ext, Fd.lin, wf_rep, h, h']
  congr 1 <;> funext t x <;> first | ring1 | module

private theorem wf_E1_rep {P Q : Fd N → Prop} {y : Fd N} (h : E1P P p Ω ρ T y) {c d : ℝ}
    (hc : 1 ≤ |c|)
    (hcd : ∀ t ∈ Icc 0 S, c * t + d ∈ Icc 0 T) (hPQ : ∀ f, P f → Q (wf_rep c d f)) :
    E1P Q p Ω ρ S (wf_rep c d y) := by
  obtain ⟨m1, m2, a, ha, l⟩ := h
  have hl := wf_Cv.rep ⟨m1, m2, l⟩ hc hcd
  refine ⟨hl.1, hl.2.1, _, fun k => ⟨hPQ _ (ha k).1, ?_⟩, hl.2.2⟩
  obtain ⟨g, hg⟩ := (ha k).2
  exact ⟨_, wf_nice_rep hg hcd⟩

private theorem wf_E1_lin (hp1 : 1 ≤ p) {P Q R : Fd N → Prop} {y z : Fd N} (hy : E1P P p Ω ρ T y)
    (hz : E1P Q p Ω ρ T z) (c d : ℝ) (hR : ∀ f g, P f → Q g → R (Fd.lin c f d g)) :
    E1P R p Ω ρ T (Fd.lin c y d z) := by
  obtain ⟨m1, m2, a, ha, l⟩ := hy
  obtain ⟨n1, n2, b, hb, r⟩ := hz
  have hl := wf_Cv.lin hp1 ⟨m1, m2, l⟩ ⟨n1, n2, r⟩ c d
  refine ⟨hl.1, hl.2.1, _, fun k => ⟨hR _ _ (ha k).1 (hb k).1, ?_⟩, hl.2.2⟩
  obtain ⟨g, hg⟩ := (ha k).2
  obtain ⟨g', hg'⟩ := (hb k).2
  exact ⟨_, wf_nice_lin hg hg' c d⟩

private theorem E1.ops (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) {T : ℝ} (hT : 0 < T) {y z : Fd N} :
    (E10 p Ω ρ T y → E1 p Ω ρ T y ∧ ∀ x ∈ closure Ω, y.val 0 x = 0 ∧ y.grad 0 x = 0) ∧
    (E1 p Ω ρ T y → E1 p Ω ρ T z → ∀ a b, E1 p Ω ρ T (Fd.lin a y b z)) ∧
    (E10 p Ω ρ T y → E10 p Ω ρ T z → ∀ a b, E10 p Ω ρ T (Fd.lin a y b z)) ∧
    (E1 p Ω ρ T y → ∀ S, 0 < S → S ≤ T → E1 p Ω ρ S y) ∧
    (E10 p Ω ρ T y → ∀ S, 0 < S → S ≤ T → E10 p Ω ρ S y) ∧
    (E1 p Ω ρ T y → ∀ a S, 0 ≤ a → 0 < S → a + S ≤ T → E1 p Ω ρ S (y.shift a)) ∧
    (E1 p Ω ρ T y → ∀ S, 0 < S → 2 * S ≤ T → E1 p Ω ρ S (y.ext T)) := by
  have _ := hΩ
  have r1 (f : Fd N) : wf_rep 1 0 f = f := by simp [wf_rep]
  have hr {S : ℝ} (h : S ≤ T) : ∀ t ∈ Icc 0 S, 1 * t + 0 ∈ Icc 0 T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun h => ?_, fun h h' a b => wf_E1_lin hp1 h h' a b fun _ _ _ _ => trivial,
    fun h h' a b => wf_E1_lin hp1 h h' a b ?_,
    fun h S _ hS => r1 y ▸ wf_E1_rep h (by simp) (hr hS) fun _ _ => trivial,
    fun h S _ hS => r1 y ▸ wf_E1_rep h (by simp) (hr hS) fun f hf => (r1 f).symm ▸ hf,
    fun h a S ha _ hS => ?_, fun h S _ hS => ?_⟩
  · obtain ⟨m1, m2, a, ha, u1, u2, l⟩ := h
    refine ⟨⟨m1, m2, a, fun k => ⟨trivial, (ha k).2⟩, u1, u2, l⟩, fun x hx => ?_⟩
    have h0 : ((0 : ℝ), x) ∈ Icc 0 T ×ˢ closure Ω := ⟨⟨le_rfl, hT.le⟩, hx⟩
    have hv (k : ℕ) : 0 = (a k).val 0 x ∧ 0 = (a k).grad 0 x := by
      obtain ⟨δ, hδ, h⟩ := (ha k).1
      exact ⟨(h 0 hδ.le x).1.symm, (h 0 hδ.le x).2.2.1.symm⟩
    exact ⟨tendsto_nhds_unique (u1.tendsto_at h0) (tendsto_const_nhds.congr fun k => (hv k).1),
      tendsto_nhds_unique (u2.tendsto_at h0) (tendsto_const_nhds.congr fun k => (hv k).2)⟩
  · rintro f g ⟨δ, hδ, h⟩ ⟨ε, hε, h'⟩
    refine ⟨min δ ε, lt_min hδ hε, fun t ht x => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h t (ht.trans (min_le_left _ _)) x
    obtain ⟨k1, k2, k3, k4⟩ := h' t (ht.trans (min_le_right _ _)) x
    exact ⟨by simp [Fd.lin, h1, k1], by simp [Fd.lin, h2, k2], by simp [Fd.lin, h3, k3],
      by simp only [Fd.lin, h4, k4]; module⟩
  · have e : y.shift a = wf_rep 1 a y := by simp [Fd.shift, wf_rep, add_comm]
    rw [e]
    exact wf_E1_rep h (by simp) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      fun _ _ => trivial
  · rw [wf_ext]
    exact wf_E1_lin hp1 (P := fun _ => True) (Q := fun _ => True)
      (wf_E1_rep h (by simp) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        fun _ _ => trivial)
      (wf_E1_rep h (by norm_num) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        fun _ _ => trivial) _ _ fun _ _ _ _ => trivial

private theorem E1.glue (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) {T S : ℝ} (hT : 0 < T) (hS : 0 < S)
    (hST : 2 * S ≤ T) {y w : Fd N}
    (hy : E1 p Ω ρ T y) (hw : E10 p Ω ρ S w) :
    E1 p Ω ρ (T + S) (Fd.glue T y ((y.ext T).add w)) := by
  have _ := hΩ
  obtain ⟨m1, m2, a, ha, l⟩ := hy
  obtain ⟨n1, n2, b, hb, r⟩ := hw
  have i1 : ∀ t ∈ Icc 0 S, -1 * t + T ∈ Icc 0 T := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have i2 : ∀ t ∈ Icc 0 S, -2 * t + T ∈ Icc 0 T := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have cy : wf_Cv p Ω T a y := ⟨m1, m2, l⟩
  have c1 : wf_Cv p Ω S (fun k => (a k).ext T) (y.ext T) := by
    simp only [wf_ext]
    exact (cy.rep (by simp) i1).lin hp1 (cy.rep (by norm_num) i2) 3 (-2)
  have hl := cy.glue hp1 (c1.lin hp1 ⟨n1, n2, r⟩ 1 1)
  refine ⟨hl.1, hl.2.1, _, fun k => ⟨trivial, ?_⟩, hl.2.2⟩
  obtain ⟨g, hg⟩ := (ha k).2
  obtain ⟨h, hh⟩ := (hb k).2
  obtain ⟨δ, hδ, hv⟩ := (hb k).1
  have h1 := wf_nice_lin (wf_nice_rep hg i1) (wf_nice_rep hg i2) 3 (-2)
  rw [← wf_ext] at h1
  refine ⟨_, wf_nice_glue hT hg (wf_nice_lin h1 hh 1 1) (fun x _ => ?_) fun x hx => ?_⟩
  · obtain ⟨v1, -, v3, -⟩ := hv 0 hδ.le x
    simp only [Fd.lin, Fd.ext, v1, v3, mul_zero, sub_zero, smul_zero]
    exact ⟨by ring, by module⟩
  · obtain ⟨-, v2, -, v4⟩ := hv 0 hδ.le x
    have h2 : h 0 x = 0 := (hh.tgrad 0 ⟨le_rfl, hS.le⟩ x hx).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ^N)).congr_of_eventuallyEq
        (mem_of_superset (Iio_mem_nhds hδ) fun s hs => (hv s (le_of_lt hs) x).2.2.1))
    simp only [Fd.lin, Fd.ext, v2, v4, h2, mul_zero, sub_zero, smul_zero, zero_add]
    exact ⟨by ring, by module, by module⟩

private theorem wf_slice {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NormedAddCommGroup F]
    {f : ℕ → X × Y → F} {g : X × Y → F} {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    (hf : ∀ k, MemLp (f k) q (μ.prod ν)) (hg : AEStronglyMeasurable g (μ.prod ν))
    (h : Tendsto (fun k => eLpNorm (f k - g) q (μ.prod ν)) atTop (𝓝 0)) :
    MemLp g q (μ.prod ν) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, MemLp (fun y => g (x, y)) q ν ∧
        Tendsto (fun k => ∫⁻ y, ‖f (φ k) (x, y) - g (x, y)‖ₑ ∂ν) atTop (𝓝 0) := by
  have hG : MemLp g q (μ.prod ν) := by
    obtain ⟨k, hk⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
    simpa using (hf k).sub (show MemLp (f k - g) q _ from hk)
  have hs (k : ℕ) := (hf k).aestronglyMeasurable.sub hg
  have h' : Tendsto (fun k => eLpNorm (f k - g) 1 (μ.prod ν)) atTop (𝓝 0) := by
    refine wf_sq h (c := (μ.prod ν) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)) ?_ fun k =>
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (hs k)).trans_eq (mul_comm _ _)
    have : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
    exact ENNReal.rpow_ne_top_of_nonneg (by simpa using inv_le_one_of_one_le₀ this)
      (measure_ne_top _ _)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_eventually fun k =>
    h'.eventually_le_const (ENNReal.pow_pos (a := 2⁻¹) (by simp) k)
  have hm (k : ℕ) : AEMeasurable (fun z => ‖f (φ k) z - g z‖ₑ) (μ.prod ν) := (hs _).eNorm
  have h3 : ∫⁻ x, ∑' k, ∫⁻ y, ‖f (φ k) (x, y) - g (x, y)‖ₑ ∂ν ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hm k).lintegral_prod_right']
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) (by
      rw [ENNReal.tsum_geometric]; simp) (tsum_le_tsum fun k => ?_)
    simp only
    rw [← lintegral_prod _ (hm k)]
    exact (eLpNorm_one_eq_lintegral_eNorm (hs _)).symm.trans_le (h2 k)
  have hq0 := (one_pos.trans_le hq).ne'
  refine ⟨hG, φ, hφ, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k => (hm k).lintegral_prod_right') h3,
    ((integrable_norm_rpow_iff hg hq0 hq').2 hG).prod_right_ae, hg.prodMk_left] with x hx h4 h5
  exact ⟨(integrable_norm_rpow_iff h5 hq0 hq').1 h4,
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne⟩

private theorem wf_mem {F : Type*} [NormedAddCommGroup F] (hO : IsOpen Ω)
    [IsFiniteMeasure (cylinder Ω T)] {f : ℝ → (ℝ^N) → F}
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ Ω)) {C : ℝ}
    (hC : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ‖f t x‖ ≤ C) (q : ℝ≥0∞) :
    MemLp (uncurry f) q (cylinder Ω T) := by
  have e : cylinder Ω T = (volume.prod volume).restrict (Ioo 0 T ×ˢ Ω) := Measure.prod_restrict _ _
  have hm : MeasurableSet (Ioo 0 T ×ˢ Ω) := measurableSet_Ioo.prod hO.measurableSet
  have hs : Ioo 0 T ×ˢ Ω ⊆ Icc 0 T ×ˢ Ω := prod_mono_left Ioo_subset_Icc_self
  refine MemLp.of_bound ?_ C ?_ <;> rw [e]
  · exact (hf.mono hs).aestronglyMeasurable hm
  · filter_upwards [ae_restrict_mem hm] with z hz using hC z.1 (hs hz).1 z.2 hz.2

private theorem wf_pair {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure X} {c : X → F →L[ℝ] ℝ} {C : ℝ} (hc : AEStronglyMeasurable c ν)
    (hC : ∀ x, ‖c x‖ ≤ C) {f : ℕ → X → F} {g : X → F} (hf : ∀ k, Integrable (f k) ν)
    (hg : Integrable g ν) (h : Tendsto (fun k => ∫⁻ x, ‖f k x - g x‖ₑ ∂ν) atTop (𝓝 0)) :
    (∀ k, Integrable (fun x => c x (f k x)) ν) ∧
      Tendsto (fun k => ∫ x, c x (f k x) ∂ν) atTop (𝓝 (∫ x, c x (g x) ∂ν)) := by
  have hi {f : X → F} (hf : Integrable f ν) : Integrable (fun x => c x (f x)) ν :=
    (hf.norm.const_mul C).mono'
      ((ContinuousLinearMap.apply ℝ ℝ : F →L[ℝ] _).aestronglyMeasurable_comp₂ hf.1 hc)
      (ae_of_all _ fun x => (c x).le_of_opNorm_le (hC x) _)
  refine ⟨fun k => hi (hf k), tendsto_integral_of_L1 _ (hi hg).1 (.of_forall fun k => hi (hf k))
    (wf_sq h (ENNReal.ofReal_ne_top (r := C)) fun k => ?_)⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← map_sub, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ((norm_nonneg _).trans (hC x))]
  exact ENNReal.ofReal_le_ofReal ((c x).le_of_opNorm_le (hC x) _)

private theorem wf_tr : ∃ L : ((ℝ^N) →L[ℝ] ℝ^N) →L[ℝ] ℝ, (∀ A, L A = tr A) ∧
    ∀ (φ : (ℝ^N) →L[ℝ] ℝ) (v : ℝ^N), tr (φ.smulRight v) = φ v :=
  we_tr.imp fun _ h => ⟨h.1, fun φ v => (h.1 _).symm.trans (h.2 φ v)⟩

private theorem wf_sl {F : Type*} [TopologicalSpace F] {K : Set (ℝ^N)} {f : ℝ → (ℝ^N) → F}
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ K)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (f t) K :=
  hf.comp (f := fun x : ℝ^N => (t, x)) (by fun_prop) fun _ hx => ⟨ht, hx⟩

/-- Green's formula for `ζ • A ∇y` and a limit `y` of nice functions; on symmetric `H`, the trace
of `A ∘ H` is `ℓ H`. -/
private theorem wf_id (hΩ : IsC2Domain Ω ρ) {a : ℕ → Fd N} {g : ℕ → ℝ → (ℝ^N) → ℝ^N}
    (ha : ∀ k, Nice Ω ρ T (a k) (g k)) {y : Fd N} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hu : TendstoUniformlyOn (fun k => (a k).grad t) (y.grad t) atTop (closure Ω))
    (hc : ContinuousOn (y.grad t) (closure Ω)) (hi : IntegrableOn (y.hess t) Ω)
    (hl : Tendsto (fun k => ∫⁻ x in Ω, ‖(a k).hess t x - y.hess t x‖ₑ) atTop (𝓝 0))
    (A : (ℝ^N) →L[ℝ] ℝ^N) (ℓ : ((ℝ^N) →L[ℝ] ℝ^N) →L[ℝ] ℝ)
    (hℓ : ∀ H : (ℝ^N) →L[ℝ] ℝ^N, (∀ v w, ⟪H v, w⟫ = ⟪H w, v⟫) → tr (A ∘L H) = ℓ H)
    {ζ : (ℝ^N) → ℝ} (hζ : IsTestFunction ζ)
    (h0 : ∀ k, ∀ x ∈ frontier Ω, ζ x * fderiv ℝ ρ x (A ((a k).grad t x)) = 0) :
    ∫ x in Ω, ζ x * ℓ (y.hess t x) = -∫ x in Ω, fderiv ℝ ζ x (A (y.grad t x)) := by
  have hO := om_open hΩ
  have hm := ae_restrict_mem (μ := volume) hO.measurableSet
  have hz := hζ.1.continuous
  have hz' : Continuous (fderiv ℝ ζ) := hζ.1.continuous_fderiv (by simp)
  obtain ⟨Z, hZ⟩ := hζ.2.exists_bound_of_continuous hz
  obtain ⟨Z', hZ'⟩ := (hζ.2.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hz'
  have hK := hΩ.2.1.isCompact_closure
  have i0 {G : (ℝ^N) → ℝ^N} (h : ContinuousOn G (closure Ω)) : IntegrableOn G Ω :=
    (h.integrableOn_compact hK).mono_set subset_closure
  have c1 (k : ℕ) := wf_sl (ha k).cgrad ht
  have c2 (k : ℕ) := wf_sl (ha k).chess ht
  have l1 : Tendsto (fun k => ∫⁻ x in Ω, ‖(a k).grad t x - y.grad t x‖ₑ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence' (μ := volume.restrict Ω)
      (l := atTop) (F := fun k x => ‖(a k).grad t x - y.grad t x‖ₑ) (f := fun _ => 0) (fun _ => 1)
      (.of_forall fun k => ((i0 (c1 k)).1.sub (i0 hc).1).eNorm)
      (by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with k hk
        filter_upwards [hm] with x hx
        rw [← ofReal_norm, ← dist_eq_norm, dist_comm]
        exact ENNReal.ofReal_le_one.2 (hk x (subset_closure hx)).le)
      (by simpa using hΩ.2.1.measure_lt_top.ne)
      (by
        filter_upwards [hm] with x hx
        simpa using ((hu.tendsto_at (subset_closure hx)).sub_const (y.grad t x)).eNorm)
  have i2 (k : ℕ) : IntegrableOn ((a k).hess t) Ω := by
    obtain ⟨C, hC⟩ := (ha k).bdd
    refine .of_bound hΩ.2.1.measure_lt_top ((c2 k).aestronglyMeasurable hO.measurableSet) C ?_
    filter_upwards [hm] with x hx using (hC t ht x hx).2.2
  obtain ⟨j1, k1⟩ := wf_pair (ν := volume.restrict Ω) (c := fun x => ζ x • .id ℝ ℝ) (C := Z)
    (hz.smul continuous_const).aestronglyMeasurable
    (fun x => by simpa [norm_smul] using hZ x) (fun k => ℓ.integrable_comp (i2 k))
    (ℓ.integrable_comp hi) (wf_sq hl (eNorm_ne_top (x := ℓ)) fun k => by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      exact lintegral_mono fun x => (map_sub ℓ _ _).symm ▸ ℓ.le_opENorm _)
  obtain ⟨j2, k2⟩ := wf_pair (c := fun x => fderiv ℝ ζ x ∘L A) (C := Z' * ‖A‖)
    (hz'.clm_comp continuous_const).aestronglyMeasurable (fun x =>
      ((fderiv ℝ ζ x).opNorm_comp_le A).trans (by gcongr; exact hZ' x)) (fun k => i0 (c1 k))
    (i0 hc) l1
  refine eq_neg_of_add_eq_zero_left (tendsto_nhds_unique (k1.add k2)
    (tendsto_const_nhds.congr fun k => ?_))
  obtain ⟨K, hK⟩ := hK.exists_bound_of_continuousOn (c1 k)
  obtain ⟨C, hC⟩ := (ha k).bdd
  rw [← integral_add (j1 k) (j2 k)]
  refine (green_zero hΩ (G := fun x => ζ x • A ((a k).grad t x))
    (D := fun x => ζ x • (A ∘L (a k).hess t x) + (fderiv ℝ ζ x).smulRight (A ((a k).grad t x)))
    (C := Z * (‖A‖ * C) + Z' * (‖A‖ * K)) (hz.continuousOn.smul (A.continuous.comp_continuousOn
      (c1 k))) (fun x hx => ((hζ.1.differentiable (by simp)) x).hasFDerivAt.smul
      (A.hasFDerivAt.comp x ((ha k).dgrad t ht x hx))) ?_ (fun x hx => ?_)
    fun x hx => (map_smul _ _ _).trans (h0 k x hx)).symm.trans
      (setIntegral_congr_fun hO.measurableSet fun x hx => ?_)
  · exact (hz.continuousOn.smul (continuousOn_const.clm_comp (c2 k))).add
      (((ContinuousLinearMap.smulRightL ℝ (ℝ^N) (ℝ^N)).continuous.comp_continuousOn
        hz'.continuousOn).clm_apply (A.continuous.comp_continuousOn ((c1 k).mono subset_closure)))
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    have hZ0 := (norm_nonneg _).trans (hZ x)
    have hZ1 := (norm_nonneg _).trans (hZ' x)
    gcongr
    exacts [hZ x, (A.opNorm_comp_le _).trans (by gcongr; exact (hC t ht x hx).2.2), hZ' x,
      (A.le_opNorm _).trans (by gcongr; exact hK x (subset_closure hx))]
  · obtain ⟨L, hL, hR⟩ := wf_tr (N := N)
    let J : (ℝ^N) →L[ℝ] (ℝ^N) →L[ℝ] ℝ := innerSL ℝ
    have h1 := hℓ _ fun v w => second_derivative_symmetric_of_eventually_of_real (f := (a k).val t)
      (f' := fun x => J ((a k).grad t x)) (f'' := J ∘L (a k).hess t x)
      (mem_of_superset (hO.mem_nhds hx) fun z hz => (ha k).dval t ht z hz)
      (J.hasFDerivAt.comp x ((ha k).dgrad t ht x hx)) v w
    simp only
    rw [← hL, map_add, map_smul, hL, hL, hR, h1]
    rfl

private theorem E1.props (hΩ : IsC2Domain Ω ρ) (hp1 : 1 < p) {T : ℝ} (hT : 0 < T) {y : Fd N}
    (h : E1 p Ω ρ T y) :
    ContinuousOn (uncurry y.val) (Icc 0 T ×ˢ closure Ω) ∧
    ContinuousOn (uncurry y.grad) (Icc 0 T ×ˢ closure Ω) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasFDerivAt (y.val t) (innerSL ℝ (y.grad t x)) x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, fderiv ℝ ρ x (y.grad t x) = 0) ∧
    MemLp (uncurry y.dt) (ENNReal.ofReal p) (cylinder Ω T) ∧
    MemLp (uncurry y.hess) (ENNReal.ofReal p) (cylinder Ω T) ∧
    (∀ᵐ x ∂volume.restrict Ω, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun r => y.dt r x) volume a b ∧
        y.val b x - y.val a x = ∫ r in a..b, y.dt r x) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (y.hess t) (ENNReal.ofReal p) (volume.restrict Ω) ∧
      (∀ w, IsWeakGradientOn Ω (fun x => ⟪y.grad t x, w⟫) (fun x => y.hess t x w)) ∧
      ∀ ζ : (ℝ^N) → ℝ, IsTestFunction ζ →
        ∫ x in Ω, tr (y.hess t x) * ζ x = -∫ x in Ω, fderiv ℝ ζ x (y.grad t x)) := by
  have _ := hT
  have hO := om_open hΩ
  have hK := hΩ.2.1.isCompact_closure
  have hm := hO.measurableSet
  obtain ⟨m1, m2, a, ha, u1, u2, l⟩ := h
  choose g hg using fun k => (ha k).2
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.2.1.measure_lt_top⟩
  have : IsFiniteMeasure (cylinder Ω T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (volume.restrict Ω)))
  have hq := ENNReal.one_le_ofReal.2 hp1.le
  have cg := u2.continuousOn (.of_forall fun k => (hg k).cgrad)
  have ut {t : ℝ} (ht : t ∈ Icc 0 T) :
      TendstoUniformlyOn (fun k => (a k).grad t) (y.grad t) atTop (closure Ω) :=
    (u2.comp fun x : ℝ^N => (t, x)).mono fun x hx => ⟨ht, hx⟩
  have e (k : ℕ) : Nm p Ω T ((a k).dif y) = eLpNorm (uncurry (a k).dt - uncurry y.dt)
      (ENNReal.ofReal p) (cylinder Ω T) + eLpNorm (uncurry (a k).hess - uncurry y.hess)
      (ENNReal.ofReal p) (cylinder Ω T) := by
    simp only [Nm, Fd.dif, Fd.lin]
    congr 2 <;> funext z <;> simp only [uncurry, Pi.sub_apply] <;> first | ring1 | module
  simp only [e] at l
  have M1 (k : ℕ) := wf_mem hO (hg k).cdt (fun t ht x hx => ((hg k).bdd.choose_spec t ht x hx).1)
    (ENNReal.ofReal p)
  have M2 (k : ℕ) := wf_mem hO (hg k).chess
    (fun t ht x hx => ((hg k).bdd.choose_spec t ht x hx).2.2) (ENNReal.ofReal p)
  have sw : MeasurePreserving Prod.swap ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T)))
    (cylinder Ω T) := Measure.measurePreserving_swap
  obtain ⟨Y1, φ, hφ, hs⟩ := wf_slice (μ := volume.restrict Ω) (ν := volume.restrict (Ioo 0 T))
    (f := fun k => uncurry (a k).dt ∘ Prod.swap) (g := uncurry y.dt ∘ Prod.swap) hq
    ENNReal.ofReal_ne_top (fun k => (M1 k).comp_measurePreserving sw)
    (m1.comp_measurePreserving sw) (tendsto_nhds_bot_mono' l fun k =>
      (eLpNorm_comp_measurePreserving ((M1 k).aestronglyMeasurable.sub m1) sw).trans_le le_self_add)
  obtain ⟨Y2, ψ, hψ, hs'⟩ := wf_slice (μ := volume.restrict (Ioo 0 T)) hq ENNReal.ofReal_ne_top M2
    m2 (tendsto_nhds_bot_mono' l fun k => le_add_self)
  refine ⟨u1.continuousOn (.of_forall fun k => (hg k).cval), cg, fun t ht => ?_,
    fun t ht x hx => ?_, Y1.comp_measurePreserving Measure.measurePreserving_swap, Y2, ?_, ?_⟩
  · let J : (ℝ^N) →L[ℝ] (ℝ^N) →L[ℝ] ℝ := innerSL ℝ
    exact fun x hx => hasFDerivAt_of_tendstoUniformlyOn hO
      (J.uniformContinuous.comp_tendstoUniformlyOn ((ut ht).mono subset_closure))
      (fun k x hx => (hg k).dval t ht x hx) (fun x hx => u1.tendsto_at (x := (t, x))
        ⟨ht, subset_closure hx⟩) hx
  · exact tendsto_nhds_unique (((fderiv ℝ ρ x).continuous.tendsto _).comp
      (u2.tendsto_at (x := (t, x)) ⟨ht, frontier_subset_closure hx⟩))
      (tendsto_const_nhds.congr fun k => ((hg k).neu t ht x hx).symm)
  · filter_upwards [hs, ae_restrict_mem hm] with x h1 hx α β hα hαβ hβ
    have hsub : Ioo α β ⊆ Ioo 0 T := Ioo_subset_Ioo hα hβ
    have h3 : IntegrableOn (fun r => y.dt r x) (Ioo α β) :=
      IntegrableOn.mono_set (h1.1.integrable hq) hsub
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hαβ).2 h3, ?_⟩
    have hi (k : ℕ) : IntervalIntegrable (fun r => (a k).dt r x) volume α β :=
      ((hg k).cdt.comp (f := fun r : ℝ => (r, x)) (by fun_prop)
        fun r hr => ⟨Icc_subset_Icc hα hβ hr, hx⟩).intervalIntegrable_of_Icc hαβ
    have hv {t : ℝ} (ht : t ∈ Icc α β) := (u1.tendsto_at (x := (t, x))
      ⟨Icc_subset_Icc hα hβ ht, subset_closure hx⟩).comp hφ.tendsto_atTop
    rw [intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo]
    refine tendsto_nhds_unique ((hv (right_mem_Icc.2 hαβ)).sub (hv (left_mem_Icc.2 hαβ)))
      ((tendsto_integral_of_L1 (F := fun k r => (a (φ k)).dt r x) _ h3.1 (.of_forall fun k =>
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hαβ).1 (hi (φ k)))
        (tendsto_nhds_bot_mono' h1.2 fun k => lintegral_mono_set hsub)).congr fun k => ?_)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hαβ]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => (a (φ k)).val r x)
      (fun r hr => ?_) (hi _)
    rw [uIcc_of_le hαβ] at hr
    exact (hg _).tval r (Icc_subset_Icc hα hβ hr) x hx
  · filter_upwards [hs', ae_restrict_mem measurableSet_Ioo] with t ⟨h4, h1⟩ ht
    have ht := Ioo_subset_Icc_self ht
    obtain ⟨L, hL, hR⟩ := wf_tr (N := N)
    have key := wf_id (a := a ∘ ψ) hΩ (fun k => hg (ψ k)) ht
      (fun u hu => hψ.tendsto_atTop.eventually (ut ht u hu)) (wf_sl cg ht) (h4.integrable hq) h1
    refine ⟨h4, fun w => ⟨?_, ?_, fun ζ hζ hsζ v => ?_⟩, fun ζ hζ => ?_⟩
    · exact ((((wf_sl cg ht).inner continuousOn_const).integrableOn_compact hK).mono_set
        subset_closure).locallyIntegrableOn
    · exact IntegrableOn.locallyIntegrableOn
        ((h4.integrable hq).apply_continuousLinearMap w)
    · have h5 := key ((innerSL ℝ w).smulRight v)
        (innerSL ℝ v ∘L ContinuousLinearMap.apply ℝ (ℝ^N) w) (fun H hH => ?_) hζ fun k x hx => ?_
      · rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]
        simpa [real_inner_comm, mul_comm] using h5
      · refine (hR (innerSL ℝ w ∘L H) v).trans ?_
        change ⟪w, H v⟫ = ⟪v, H w⟫
        rw [real_inner_comm, hH v w, real_inner_comm]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hO.interior_eq.symm ▸ hsζ h), zero_mul]
    · refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (key (.id ℝ _) L
        (fun H _ => (hL H).symm) hζ fun k x hx => ?_)
      · exact (mul_comm _ _).trans (congrArg _ (hL _).symm)
      · exact mul_eq_zero_of_right _ ((hg _).neu t ht x hx)

end

section

/-! An internal solution is a maximal regular solution. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ} {V : Type*} [NormedAddCommGroup V]

private theorem wz_sc {T t : ℝ} {F : ℝ → (ℝ^N) → V}
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ closure Ω))
    (ht : t ∈ Icc 0 T) : ContinuousOn (F t) (closure Ω) :=
  hF.comp (Continuous.prodMk_right t).continuousOn fun _ hx => ⟨ht, hx⟩

/-- slices converge in `Lᵖ` -/
private theorem wz_lp (hΩ : IsC2Domain Ω ρ) (hp : 0 < p) {T : ℝ} {F : ℝ → (ℝ^N) → V}
    (hF : ContinuousOn (uncurry F) (Icc 0 T ×ˢ closure Ω)) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => ∫⁻ x in Ω, ENNReal.ofReal (‖F t x - F t₀ x‖ ^ p)) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (b := volume Ω) ((wz_sup hΩ hF ht).ennrpow_const p)
    (.inr hΩ.2.1.measure_lt_top.ne)
  rw [ENNReal.zero_rpow_of_pos hp, zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun t => ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (om_open hΩ).measurableSet fun x hx => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  exact ENNReal.rpow_le_rpow (le_iSup₂ (f := fun x _ => ‖F t x - F t₀ x‖ₑ) x (subset_closure hx))
    hp.le

/-- the initial value is attained in `L²` -/
private theorem wz_ini (hΩ : IsC2Domain Ω ρ) {T : ℝ} (hT : 0 < T) {f : ℝ → (ℝ^N) → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ closure Ω)) {f₀ : (ℝ^N) → ℝ}
    (h0 : f 0 =ᵐ[volume.restrict Ω] f₀) :
    Tendsto (fun t => eLpNorm (f t - f₀) 2 (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (b := volume.restrict Ω univ ^ (2 : ℝ≥0∞).toReal⁻¹)
    (wz_sup hΩ hf ⟨le_rfl, hT.le⟩) (.inr (ENNReal.rpow_ne_top_of_nonneg (by simp)
      (wz_fin hΩ).measure_univ_lt_top.ne))
  rw [zero_mul] at h
  rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)) (.of_forall fun _ => zero_le)
    (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  rw [← eLpNorm_congr_ae (EventuallyEq.rfl.sub h0)]
  refine eLpNorm_le_of_ae_eNorm_bound (((wz_sc hf (Ioo_subset_Icc_self ht)).sub
    (wz_sc hf ⟨le_rfl, hT.le⟩)).mono subset_closure |>.aestronglyMeasurable
      (om_open hΩ).measurableSet) ?_
  filter_upwards [ae_restrict_mem (om_open hΩ).measurableSet] with x hx
  exact le_iSup₂ (f := fun x _ => ‖f t x - f 0 x‖ₑ) x (subset_closure hx)

/-- the trace as a continuous linear map -/
private theorem wz_tr : ∃ L : ((ℝ^N) →L[ℝ] ℝ^N) →L[ℝ] ℝ, ∀ A, L A = tr A := we_tr.imp fun _ h => h.1

/-- the variational form of `g = Δy + R` for the time derivative `g` of `f` -/
private theorem wz_var (hΩ : IsC2Domain Ω ρ) (hp : 1 < p) {T τ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T)
    {f g R : ℝ → (ℝ^N) → ℝ} {y : Fd N} (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ closure Ω))
    (hg : MemLp (uncurry g) (ENNReal.ofReal p) (cylinder Ω T))
    (hi : ∀ᵐ x ∂volume.restrict Ω, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun r => g r x) volume a b ∧ f b x - f a x = ∫ r in a..b, g r x)
    (hy : E1 p Ω ρ T y)
    (he : ∀ᵐ z ∂cylinder Ω T, g z.1 z.2 = tr (y.hess z.1 z.2) + R z.1 z.2)
    {θ : ℝ → ℝ} (hθ : IsTimeTest τ θ) {ζ : (ℝ^N) → ℝ} (hζ : IsTestFunction ζ) :
    Integrable (fun z : ℝ × ℝ^N => -(f z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (y.grad z.1 z.2) - R z.1 z.2 * ζ z.2) * θ z.1) (cylinder Ω τ) ∧
      ∫ z, (-(f z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (y.grad z.1 z.2) - R z.1 z.2 * ζ z.2) * θ z.1) ∂(cylinder Ω τ) = 0 := by
  have := wz_fin hΩ
  have := cyl_fin hΩ τ
  have hle := cyl_mono Ω hτT
  obtain ⟨-, y2, -, -, -, y6, -, y8⟩ := hy.props hΩ hp (hτ.trans_le hτT)
  obtain ⟨a1, a2, a3⟩ := wz_dt hΩ hp.le hτ hτT hf (hg.mono_measure hle) hi hθ hζ
  obtain ⟨L, hL⟩ := wz_tr (N := N)
  have c1 : Continuous fun z : ℝ × ℝ^N => ζ z.2 := hζ.1.continuous.comp continuous_snd
  have c2 : Continuous fun z : ℝ × ℝ^N => θ z.1 := hθ.1.continuous.comp continuous_fst
  have c3 : Continuous fun z : ℝ × ℝ^N => fderiv ℝ ζ z.2 :=
    (hζ.1.continuous_fderiv (by simp)).comp continuous_snd
  have i3 : Integrable (fun z : ℝ × ℝ^N => fderiv ℝ ζ z.2 (y.grad z.1 z.2) * θ z.1)
      (cylinder Ω τ) := memLp_one_iff_integrable.1
    (wz_cyl hΩ hτT ((c3.continuousOn.clm_apply y2).mul c2.continuousOn) 1)
  have i4 : Integrable (fun z : ℝ × ℝ^N => tr (y.hess z.1 z.2) * ζ z.2 * θ z.1)
      (cylinder Ω τ) := by
    simp only [mul_assoc, ← hL]
    exact ((L.comp_memLp' (y6.mono_measure hle)).integrable
      (ENNReal.one_le_ofReal.2 hp.le)).mul_of_top_left (wz_cyl hΩ hτT (c1.mul c2).continuousOn ⊤)
  have e : ∫ z, tr (y.hess z.1 z.2) * ζ z.2 * θ z.1 ∂(cylinder Ω τ) =
      -∫ z, fderiv ℝ ζ z.2 (y.grad z.1 z.2) * θ z.1 ∂(cylinder Ω τ) := by
    rw [wz_prod] at i3 i4 ⊢
    rw [integral_prod _ i3, integral_prod _ i4, ← integral_neg]
    refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right hτT) y8).mono fun t ht => ?_)
    simp only [integral_mul_const, ht.2.2 ζ hζ, neg_mul]
  have e2 : ∀ᵐ z ∂cylinder Ω τ, -(f z.1 z.2 * ζ z.2 * deriv θ z.1) - g z.1 z.2 * ζ z.2 * θ z.1 +
      (fderiv ℝ ζ z.2 (y.grad z.1 z.2) * θ z.1 + tr (y.hess z.1 z.2) * ζ z.2 * θ z.1) =
      -(f z.1 z.2 * ζ z.2 * deriv θ z.1) +
        (fderiv ℝ ζ z.2 (y.grad z.1 z.2) - R z.1 z.2 * ζ z.2) * θ z.1 := by
    filter_upwards [ae_mono hle he] with z hz
    rw [hz]
    ring
  refine ⟨((a1.neg.sub a2).add (i3.add i4)).congr e2, ?_⟩
  rw [← integral_congr_ae e2]
  refine (integral_add (a1.neg.sub a2) (i3.add i4)).trans ?_
  rw [integral_sub' a1.neg a2, integral_neg', integral_add' i3 i4, a3, e]
  ring

end

section

/-! Averages over cones along parabolas; sup bounds for functions with zero initial value. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

section

local notation "X" => EuclideanSpace ℝ (Fin N)

/-- the map `(a, z) ↦ (t + σ a², x + a z)` -/
private def wgP (σ t : ℝ) (x : X) (q : ℝ × X) : ℝ × X := (t + σ * q.1 ^ 2, x + q.1 • q.2)

private theorem wg_sl {W : Type*} [NormedAddCommGroup W] {g : ℝ × X → W} {S : Set ℝ} {K : Set X}
    (hK : IsCompact K) (hg : ContinuousOn g (S ×ˢ K)) {a : ℝ} (ha : a ∈ S) :
    IntegrableOn (fun z => g (a, z)) K :=
  (hg.comp (by fun_prop) fun _ hz => ⟨ha, hz⟩ : ContinuousOn (fun z => g (a, z)) K)
    |>.integrableOn_compact hK

private theorem wg_int {V : Type*} [NormedAddCommGroup V] {G : ℝ × X → V} {K : Set X}
    (hK : IsCompact K) {R : ℝ} (hG : ContinuousOn G (Ioc 0 R ×ˢ K)) {φ : ℝ × X → ℝ}
    (hφ : Continuous φ) (hM : ∀ q ∈ Ioc 0 R ×ˢ K, ‖G q‖ ≤ φ q) :
    Integrable G ((volume.restrict (Ioc 0 R)).prod (volume.restrict K)) := by
  have hm := measurableSet_Ioc.prod hK.measurableSet (s := Ioc 0 R)
  rw [Measure.prod_restrict]
  exact ((hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)).mono_set
    (prod_mono_left Ioc_subset_Icc_self)).mono' (hG.aestronglyMeasurable hm)
    ((ae_restrict_iff' hm).2 (.of_forall hM))

private theorem wg_ibp {η : X → ℝ} (hη : ContDiff ℝ ∞ η) {K : Set X} (hK : IsCompact K)
    (hηK : tsupport η ⊆ K) {A : ℝ} (hA : ∀ z, ‖fderiv ℝ η z‖ ≤ A) {u : X → ℝ}
    {G : X → X} (hu : ∀ z ∈ K, HasFDerivAt u (innerSL ℝ (G z)) z) (hG : ContinuousOn G K) :
    ‖∫ z in K, η z • G z‖ ≤ A * ∫ z in K, |u z| := by
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hcu : ContinuousOn u K := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  have h0 : ∀ z ∉ K, η z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hηK h)
  have h1 : ∀ z ∉ K, fderiv ℝ η z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hηK (tsupport_fderiv_subset ℝ h))
  have hd := hη.continuous_fderiv (by simp)
  have hc := hη.continuous
  rw [← innerSL_apply_norm (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have gl {f : X → ℝ} (hf : ContinuousOn f K) (h : ∀ z ∉ K, f z = 0) : Integrable f :=
    (integrableOn_iff_integrable_of_support_subset fun z hz => by_contra fun hc => hz (h z hc)).1
      (hf.integrableOn_compact hK)
  have e : ∫ z, η z * ⟪G z, w⟫ = -∫ z, fderiv ℝ η z w * u z := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (v := w)
      (B := .mul ℝ ℝ) (gl ?_ ?_) (gl ?_ ?_) (gl ?_ ?_)
      (fun z _ => (hη.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt w)
      (fun z hz => by simpa using (hu z (hηK hz)).hasLineDerivAt w) <;>
    first | (simp only [ContinuousLinearMap.mul_apply']; fun_prop) | simp_all
  rw [innerSL_apply_apply, real_inner_comm, ← integral_inner (f := fun z => η z • G z)
    ((hc.continuousOn.smul hG).integrableOn_compact hK)]
  simp_rw [real_inner_smul_right, real_inner_comm _ w]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [h0 z hz], e, norm_neg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun z hz => by simp [h1 z hz],
    mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hcu.abs.const_mul _).integrableOn_compact hK)
    (.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs (u z)]
  gcongr
  exact ContinuousLinearMap.le_of_opNorm_le _ (hA z) w

private theorem wg_gen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {T M M' C : ℝ}
    {F Ft : ℝ × X → V} {Fx : ℝ × X → X →L[ℝ] V} {d : ℝ × X → ℝ} (hO : IsOpen Ω)
    (cF : ContinuousOn F (Icc 0 T ×ˢ closure Ω)) (cFt : ContinuousOn Ft (Icc 0 T ×ˢ Ω))
    (cFx : ContinuousOn Fx (Icc 0 T ×ˢ Ω)) (cd : ContinuousOn d (Icc 0 T ×ˢ Ω))
    (h : ∀ q ∈ Icc 0 T ×ˢ Ω, HasDerivAt (fun s => F (s, q.2)) (Ft q) q.1 ∧
      HasFDerivAt (fun x => F (q.1, x)) (Fx q) q.2 ∧ |d q| ≤ M ∧ ‖Ft q‖ ≤ M ∧ ‖Fx q‖ ≤ M')
    {η : X → ℝ} (hη : Continuous η) {K : Set X} (hK : IsCompact K)
    (h0 : ∀ z ∉ K, η z = 0) (hC : ∀ z, ‖η z‖ * ‖z‖ ≤ C) {σ t R : ℝ} (hR : 0 < R)
    (ht : ∀ a ∈ Icc 0 R, t + σ * a ^ 2 ∈ Icc 0 T) {x : X} (hx : x ∈ closure Ω)
    (hin : ∀ z ∈ K, ∀ a ∈ Ioc 0 R, x + a • z ∈ Ω)
    (hI : ∀ a ∈ Ioc 0 R, ‖∫ z in K, η z • (2 * σ * a) • Ft (wgP σ t x (a, z))‖ ≤
      C * ∫ z in K, |d (wgP σ t x (a, z))|) :
    ‖(∫ z, η z • F (wgP σ t x (R, z))) - (∫ z, η z) • F (t, x)‖ ≤
      C * ∫ a in 0..R, ∫ z in K, (|d (wgP σ t x (a, z))| + ‖Fx (wgP σ t x (a, z))‖) := by
  have cP : ∀ s, ContinuousOn (wgP σ t x) s := fun s => by unfold wgP; fun_prop
  have hp : MapsTo (wgP σ t x) (Ioc 0 R ×ˢ K) (Icc 0 T ×ˢ Ω) := fun q hq =>
    ⟨ht _ (Ioc_subset_Icc_self hq.1), hin _ hq.2 _ hq.1⟩
  have hp' : MapsTo (wgP σ t x) (Icc 0 R ×ˢ K) (Icc 0 T ×ˢ closure Ω) := fun q hq => by
    refine ⟨ht _ hq.1, ?_⟩
    rcases hq.1.1.eq_or_lt with h | h
    · simpa [wgP, ← h] using hx
    · exact subset_closure (hin _ hq.2 _ ⟨h, hq.1.2⟩)
  have cη : ∀ s, ContinuousOn (fun q : ℝ × X => η q.2) s := fun s => by fun_prop
  let f := fun q : ℝ × X => η q.2 • F (wgP σ t x q)
  let f' := fun q : ℝ × X => η q.2 • (2 * σ * q.1) • Ft (wgP σ t x q) +
    η q.2 • Fx (wgP σ t x q) q.2
  have hf : ContinuousOn f (Icc 0 R ×ˢ K) := (cη _).smul (cF.comp (cP _) hp')
  have c1 : ContinuousOn (fun q : ℝ × X => η q.2 • (2 * σ * q.1) • Ft (wgP σ t x q))
    (Ioc 0 R ×ˢ K) := (cη _).smul ((by fun_prop : Continuous fun q : ℝ × X =>
      2 * σ * q.1).continuousOn.smul (cFt.comp (cP _) hp))
  have c2 : ContinuousOn (fun q => Fx (wgP σ t x q)) (Ioc 0 R ×ˢ K) := cFx.comp (cP _) hp
  have c3 : ContinuousOn (fun q => |d (wgP σ t x q)|) (Ioc 0 R ×ˢ K) := (cd.comp (cP _) hp).abs
  have c4 := (cη _).smul (c2.clm_apply continuousOn_snd)
  have hi := wg_int hK (c1.add c4) (φ := fun q => ‖η q.2‖ * (‖2 * σ * q.1‖ * M) +
    ‖η q.2‖ * (M' * ‖q.2‖)) (by fun_prop) fun q hq => by
      have h1 := (h _ (hp hq)).2.2.2
      refine norm_add_le_of_le ?_ ?_ <;> refine (norm_smul_le _ _).trans ?_ <;> gcongr
      · exact (norm_smul_le _ _).trans (by gcongr; exact h1.1)
      · exact ContinuousLinearMap.le_of_opNorm_le _ h1.2 _
  have hF : ∀ᵐ z ∂volume.restrict K, f (R, z) - f (0, z) = ∫ a in Ioc 0 R, f' (a, z) := by
    filter_upwards [hi.prod_left_ae, ae_restrict_mem hK.measurableSet] with z hz1 hz
    rw [← intervalIntegral.integral_of_le hR.le]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le (hf.comp (f := (·, z))
      (by fun_prop) fun a ha => ⟨ha, hz⟩) (fun a h' => ?_)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 hz1)).symm
    have hq := hp (x := (a, z)) ⟨Ioo_subset_Ioc_self h', hz⟩
    have hl : HasDerivAt (fun a : ℝ => x + a • z) z a := by
      simpa using ((hasDerivAt_id a).smul_const z).const_add x
    refine ((?_ : HasDerivAt (fun a => F (wgP σ t x (a, z))) ((2 * σ * a) • Ft (wgP σ t x (a, z)) +
      Fx (wgP σ t x (a, z)) z) a).const_smul (η z)).congr_deriv (smul_add _ _ _)
    rcases eq_or_ne σ 0 with rfl | hσ
    · simpa [comp_def, wgP] using (h _ hq).2.1.comp_hasDerivAt a hl
    have hn : Icc 0 T ×ˢ Ω ∈ 𝓝 (wgP σ t x (a, z)) := by
      refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) (hO.mem_nhds hq.2) <;>
      · have h0 := ht 0 ⟨le_rfl, hR.le⟩
        have h1 := ht R ⟨hR.le, le_rfl⟩
        have h2 := pow_lt_pow_left₀ h'.2 h'.1.le two_ne_zero
        have h3 := pow_pos h'.1 2
        simp only [mem_Icc] at h0 h1
        rcases hσ.lt_or_gt with hσ | hσ <;> nlinarith
    have h1 : HasDerivAt (fun a : ℝ => t + σ * a ^ 2) (2 * σ * a) a :=
      (((hasDerivAt_pow 2 a).const_mul σ).const_add t).congr_deriv (by simp; ring)
    have := (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (f := curry F) (f₁ := fun s x =>
      .toSpanSingleton ℝ (Ft (s, x))) (f₂ := curry Fx)
      (mem_of_superset hn fun v hv => (h v hv).1.hasFDerivAt)
      (mem_of_superset hn fun v hv => (h v hv).2.1)
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).continuous.continuousAt.comp
        (cFt.continuousAt hn)) (cFx.continuousAt hn)).hasFDerivAt.comp_hasDerivAt a (h1.prodMk hl)
    simpa [comp_def, HasUncurry.uncurry, wgP] using this
  have hf0 : ∫ z, f (0, z) = (∫ z, η z) • F (t, x) := by simp [f, wgP, integral_smul_const]
  have hK' : ∀ a, ∫ z in K, f (a, z) = ∫ z, f (a, z) := fun a =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [f, h0 z hz]
  rw [← hf0, ← hK' 0, ← hK' R, ← integral_sub (wg_sl hK hf ⟨hR.le, le_rfl⟩)
    (wg_sl hK hf ⟨le_rfl, hR.le⟩), integral_congr_ae hF, integral_integral_swap
    (f := fun z a => f' (a, z)) hi.swap, intervalIntegral.integral_of_le hR.le,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((wg_int hK (c3.add c2.norm) (continuous_const (y := M + M'))
    fun q hq => ?_).integral_prod_left.const_mul C)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun a ha => ?_))
  · have h1 := (h _ (hp hq)).2.2
    exact norm_add_le_of_le ((abs_abs _).trans_le h1.1) ((norm_norm _).trans_le h1.2.2)
  · have i4 := wg_sl hK c2.norm ha
    rw [integral_add (wg_sl hK c3 ha) i4, mul_add, ← integral_const_mul C fun z => ‖Fx _‖]
    refine (congrArg norm (integral_add (wg_sl hK c1 ha) (wg_sl hK c4 ha))).trans_le
      (norm_add_le_of_le (hI a ha) (norm_integral_le_of_norm_le (i4.const_mul C)
        (.of_forall fun z => ?_)))
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
      (norm_nonneg _)).trans ?_)
    rw [mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

private theorem wg_cone (hΩ : IsC2Domain Ω ρ) {η : X → ℝ} {K : Set X} (hη : ContDiff ℝ ∞ η)
    (hK : IsCompact K) (hηs : tsupport η ⊆ K) {Λ : ℝ} (hΛ : 0 ≤ Λ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : ℝ) (y : Fd N) (g' : ℝ → X → X), Nice Ω ρ T y g' → ∀ σ t R : ℝ, |σ| ≤ Λ →
      0 < R → (∀ a ∈ Icc 0 R, t + σ * a ^ 2 ∈ Icc 0 T) → ∀ x ∈ closure Ω,
      (∀ z ∈ K, ∀ a ∈ Ioc 0 R, x + a • z ∈ Ω) →
      ‖(∫ z, η z • uncurry y.grad (wgP σ t x (R, z))) - (∫ z, η z) • y.grad t x‖ ≤
        C * (∫ a in 0..R, ∫ z in K,
          (|uncurry y.dt (wgP σ t x (a, z))| + ‖uncurry y.hess (wgP σ t x (a, z))‖)) ∧
      (R ≤ 1 → ‖(∫ z, η z • uncurry y.val (wgP σ t x (R, z))) - (∫ z, η z) • y.val t x‖ ≤
        C * ∫ a in 0..R, ∫ z in K,
          (|uncurry y.dt (wgP σ t x (a, z))| + ‖uncurry y.grad (wgP σ t x (a, z))‖)) := by
  have hs : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport η) hηs
  have hc := hη.continuous
  obtain ⟨A, hA⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hη.continuous_fderiv (by simp))
  obtain ⟨b, hb⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨m, hm⟩ := (hs.norm.mul_right (f' := norm)).exists_bound_of_continuous
    (hc.norm.mul continuous_norm)
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hb0 := (norm_nonneg _).trans (hb 0)
  have hm0 := (norm_nonneg _).trans (hm 0)
  have hηK : ∀ z ∉ K, η z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hηs h)
  have hC : ∀ z, ‖η z‖ * ‖z‖ ≤ 2 * Λ * (A + b) + m := fun z =>
    ((le_abs_self _).trans (hm z)).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨2 * Λ * (A + b) + m, by positivity, fun T y g' hy σ t R hσ hR ht x hx hin => ?_⟩
  obtain ⟨M, hM⟩ := hy.bdd
  obtain ⟨M', hM'⟩ := (isCompact_Icc.prod hΩ.2.1.isCompact_closure).exists_bound_of_continuousOn
    hy.cgrad
  have hp {a : ℝ} (ha : a ∈ Ioc 0 R) : MapsTo (fun z => wgP σ t x (a, z)) K (Icc 0 T ×ˢ Ω) :=
    fun z hz => ⟨ht _ (Ioc_subset_Icc_self ha), hin z hz a ha⟩
  have cP (a : ℝ) : ContinuousOn (fun z => wgP σ t x (a, z)) K := by unfold wgP; fun_prop
  constructor
  · refine wg_gen (F := uncurry y.grad) (Ft := uncurry g') (om_open hΩ) hy.cgrad hy.cg' hy.chess
      hy.cdt (fun q hq => ⟨hy.tgrad _ hq.1 _ hq.2, hy.dgrad _ hq.1 _ hq.2, hM _ hq.1 _ hq.2⟩) hc hK
      hηK hC hR ht hx hin fun a ha => ?_
    refine (wg_ibp hη hK hηs hA (u := fun z => 2 * σ * uncurry y.dt (wgP σ t x (a, z)))
      (fun z hz => ?_) ((hy.cg'.comp (cP a) (hp ha)).const_smul (2 * σ * a))).trans ?_
    · refine (((hy.ddt _ (hp ha hz).1 _ (hp ha hz).2).comp z
        (((hasFDerivAt_id z).const_smul a).const_add x)).const_mul (2 * σ)).congr_fderiv ?_
      ext w
      simp [wgP, mul_assoc]
    · simp_rw [abs_mul, integral_const_mul, ← mul_assoc, abs_two]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hσ hA0, mul_nonneg hΛ hb0]
  · intro hR1
    have := wg_gen (F := uncurry y.val) (Fx := fun q => innerSL ℝ (uncurry y.grad q))
      (om_open hΩ) hy.cval hy.cdt ((innerSL ℝ).continuous.comp_continuousOn
      (hy.cgrad.mono (prod_mono_right subset_closure))) hy.cdt (fun q hq => ⟨hy.tval _ hq.1 _ hq.2,
        hy.dval _ hq.1 _ hq.2, (hM _ hq.1 _ hq.2).1, (hM _ hq.1 _ hq.2).1,
        (innerSL_apply_norm (𝕜 := ℝ) _).trans_le (hM' q ⟨hq.1, subset_closure hq.2⟩)⟩)
      hc hK hηK hC hR ht hx hin
      fun a ha => by
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le (((hy.cdt.comp (cP a) (hp ha)).abs.const_mul
          _).integrableOn_compact hK) (.of_forall fun z => ?_)
        rw [norm_smul, norm_smul, ← mul_assoc, Real.norm_eq_abs (uncurry _ _), norm_mul, norm_mul,
          Real.norm_two, Real.norm_of_nonneg ha.1.le]
        gcongr
        have h1 := mul_le_mul hσ (ha.2.trans hR1) ha.1.le hΛ
        have h2 := mul_le_mul (hb z) h1 (mul_nonneg (abs_nonneg σ) ha.1.le) hb0
        rw [Real.norm_eq_abs σ]
        nlinarith [mul_nonneg hΛ hA0]
    simp only [innerSL_apply_norm] at this
    exact this

private theorem cone_est (hΩ : IsC2Domain Ω ρ) {η : X → ℝ} {e : X} {c r₀ : ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : tsupport η ⊆ Metric.closedBall e c) {S : Set X} (hS : S ⊆ closure Ω)
    (hin : ∀ x ∈ S, ∀ z, ‖z - e‖ ≤ c → ∀ t ∈ Ioc 0 r₀, x + t • z ∈ Ω) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : ℝ) (y : Fd N) (g' : ℝ → X → X), Nice Ω ρ T y g' → ∀ σ t R : ℝ, |σ| ≤ 1 →
      0 < R → R ≤ r₀ → (∀ a ∈ Icc 0 R, t + σ * a ^ 2 ∈ Icc 0 T) → ∀ x ∈ S,
      ‖(∫ z, η z • y.grad (t + σ * R ^ 2) (x + R • z)) - (∫ z, η z) • y.grad t x‖ ≤
        C * ∫ a in 0..R, ∫ z in Metric.closedBall e c,
          (|y.dt (t + σ * a ^ 2) (x + a • z)| + ‖y.hess (t + σ * a ^ 2) (x + a • z)‖) := by
  obtain ⟨C, hC, h⟩ := wg_cone hΩ hη (isCompact_closedBall e c) hηs zero_le_one
  exact ⟨C, hC, fun T y g' hy σ t R hσ hR hRr ht x hx => (h T y g' hy σ t R hσ hR ht x (hS hx)
    fun z hz a ha => hin x hx z (mem_closedBall_iff_norm.1 hz) a ⟨ha.1, ha.2.trans hRr⟩).1⟩

open ENNReal
open ENNReal renaming ofReal → oR

private theorem wg_cyl {T : ℝ} : cylinder Ω T = volume.restrict (Ioo 0 T ×ˢ Ω) :=
  Measure.prod_restrict _ _

private theorem wg_meas {W : Type*} [NormedAddCommGroup W] (hO : IsOpen Ω) {T : ℝ} {f : ℝ × X → W}
    (hf : ContinuousOn f (Icc 0 T ×ˢ Ω)) : AEStronglyMeasurable f (cylinder Ω T) := by
  rw [wg_cyl]
  exact (hf.mono (prod_mono_left Ioo_subset_Icc_self)).aestronglyMeasurable
    (measurableSet_Ioo.prod hO.measurableSet)

private theorem wg_hol (hO : IsOpen Ω) (hp : (N : ℝ) + 2 < p) : ∃ κ : ℝ, 0 < κ ∧ ∀ (K : Set X)
    (m : ℝ),
    IsCompact K → 1 ≤ m → ∃ D : ℝ≥0, ∀ (T : ℝ) (h : ℝ × X → ℝ), 0 < T →
      ContinuousOn h (Icc 0 T ×ˢ Ω) → ∀ R : ℝ, 0 < R → m * R ^ 2 ≤ T → ∀ x,
      (∀ z ∈ K, ∀ a ∈ Ioc 0 R, x + a • z ∈ Ω) →
      oR (∫ a in 0..R, ∫ z in K, h (wgP (-m) (m * R ^ 2) x (a, z))) ≤
        D * oR (T ^ κ) * eLpNorm h (oR p) (cylinder Ω T) := by
  have hN0 := N.cast_nonneg (α := ℝ)
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 1 := by linarith
  let k : ℝ := 1 - (N + 1) / (p - 1)
  have hk : 0 < k := sub_pos.2 ((div_lt_one hp2).2 (by linarith))
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := .conjExponent (by linarith)
  have hq0 := hpq.symm.pos
  refine ⟨k * (1 / q) / 2, by positivity, fun K m hK hm1 => ?_⟩
  have hm := one_pos.trans_le hm1
  let D : ℝ≥0∞ := oR (2 * m)⁻¹ ^ (1 / p) * (oR k⁻¹ * volume K) ^ (1 / q)
  have hD : D ≠ ⊤ := mul_ne_top (rpow_ne_top_of_nonneg (by positivity) ofReal_ne_top)
    (rpow_ne_top_of_nonneg (by positivity) (mul_ne_top ofReal_ne_top hK.measure_lt_top.ne))
  refine ⟨D.toNNReal, fun T h hT hh R hR hRT x hin => ?_⟩
  have hhm := wg_meas hO hh
  rw [coe_toNNReal hD, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0)
    ofReal_ne_top hhm, toReal_ofReal hp0.le]
  let f := fun a : ℝ => m * R ^ 2 + -m * a ^ 2
  have hf : ∀ a ∈ Ioo 0 R, f a ∈ Ioo 0 T := fun a ha => by
    have h1 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha.2 ha.1.le two_ne_zero) hm
    have h2 := mul_pos hm (pow_pos ha.1 2)
    constructor <;> simp only [f] <;> linarith
  let g : ℝ × X → ℝ≥0∞ := fun r => ‖h (wgP (-m) (m * R ^ 2) x r)‖ₑ
  have hs := measurableSet_Ioo.prod hK.measurableSet (s := Ioo 0 R)
  let ν := (volume.restrict (Ioo 0 R)).prod (volume.restrict K)
  have hν : ν = volume.restrict (Ioo 0 R ×ˢ K) := Measure.prod_restrict _ _
  have hg : AEMeasurable g ν := hν ▸ ((hh.comp (s := Ioo 0 R ×ˢ K) (by unfold wgP; fun_prop)
    fun r hr => ⟨Ioo_subset_Icc_self (hf _ hr.1), hin _ hr.2 _ (Ioo_subset_Ioc_self hr.1)⟩
      ).aemeasurable hs).eNorm
  let w := fun (s : ℝ) (r : ℝ × X) => oR (r.1 ^ s)
  have hw : ∀ s, AEMeasurable (w s) ν := fun s => by fun_prop
  let s : ℝ := (N + 1) / p
  have s1 : oR (∫ a in 0..R, ∫ z in K, h (wgP (-m) (m * R ^ 2) x (a, z))) ≤
      ∫⁻ r, (g * w s * w (-s)) r ∂ν := by
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
    refine ((Real.ofReal_le_eNorm _).trans ((eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun a => eNorm_integral_le_lintegral_eNorm _))).trans ?_
    rw [← lintegral_prod _ hg, Measure.prod_restrict, hν]
    refine (setLIntegral_congr_fun hs fun r hr => ?_).le
    have h0 := hr.1.1
    simp only [Pi.mul_apply, w]
    rw [mul_assoc, ← ofReal_mul (by positivity), ← Real.rpow_add h0, add_neg_cancel,
      Real.rpow_zero, ofReal_one, mul_one]
  have s3 : ∫⁻ r, w (-s) r ^ q ∂ν = oR (R ^ k / k) * volume K := by
    rw [lintegral_prod _ ((hw _).pow_const q)]
    simp only [w, lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (by fun_prop), setLIntegral_congr_fun (g := fun a => oR (a ^ (k - 1)))
      measurableSet_Ioo fun a ha => ?_, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun a ha => Real.rpow_nonneg ha.1.le _)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow hk.ne', sub_zero]
    dsimp only
    rw [ofReal_rpow_of_nonneg (Real.rpow_nonneg ha.1.le _) hq0.le, ← Real.rpow_mul ha.1.le]
    congr 2
    simp only [s, q, k]
    field_simp
    ring
  have s4 : ∫⁻ r, (g * w s) r ^ p ∂ν ≤ oR (2 * m)⁻¹ * ∫⁻ r, ‖h r‖ₑ ^ p ∂cylinder Ω T := by
    have hc : cylinder Ω T = (volume.restrict (Ioo 0 T)).prod (volume.restrict Ω) := rfl
    rw [hc] at hhm ⊢
    rw [lintegral_prod _ (hhm.eNorm.pow_const p), lintegral_prod _ ((hg.mul (hw s)).pow_const p)]
    have hj := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 R) (f := f)
      (f' := fun a => -m * (2 * a)) measurableSet_Ioo (fun a _ => ((((hasDerivAt_pow 2 a).const_mul
        (-m)).const_add _).congr_deriv (by simp)).hasDerivWithinAt)
      (fun a ha b hb hab => (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1
        (mul_left_cancel₀ (neg_ne_zero.2 hm.ne') (add_left_cancel hab)))
      (fun s => ∫⁻ w in Ω, ‖h (s, w)‖ₑ ^ p)
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun a ha => ?_)
      ((lintegral_const_mul' _ _ ofReal_ne_top).trans_le (mul_le_mul' le_rfl
        (hj.symm.trans_le (lintegral_mono_set fun s ⟨a, ha, e⟩ => e ▸ hf a ha))))
    have ha0 := ha.1
    have hi := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK.measurableSet
      (f := fun z : X => x + a • z) (f' := fun _ => a • ContinuousLinearMap.id ℝ X)
      (fun z _ => (((hasFDerivAt_id z).const_smul a).const_add x).hasFDerivWithinAt)
      (fun z _ w _ hzw => smul_right_injective _ ha0.ne' (add_left_cancel hzw))
      (fun w => ‖h (f a, w)‖ₑ ^ p)
    have e1 : oR (2 * m)⁻¹ * oR |-m * (2 * a)| = oR a := by
      rw [← ofReal_mul (by positivity), neg_mul, abs_neg, abs_of_pos (by positivity)]
      congr 1
      field_simp
    rw [← mul_assoc, e1]
    refine le_trans (lintegral_congr fun z => ?_).le ((lintegral_const_mul' _ _
      ofReal_ne_top).trans_le (mul_le_mul' le_rfl (hi.symm.trans_le (lintegral_mono_set
        (image_subset_iff.2 fun z hz => hin z hz a (Ioo_subset_Ioc_self ha))))))
    simp only [Pi.mul_apply, w, s]
    rw [mul_rpow_of_nonneg _ _ hp0.le, ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← Real.rpow_mul ha0.le, div_mul_cancel₀ _ hp0.ne', ← mul_assoc, ← ofReal_mul ha0.le, mul_comm]
    congr 2
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [abs_of_pos (by positivity), ← pow_succ']
    exact_mod_cast Real.rpow_natCast a (N + 1)
  have hRk : R ^ k / k ≤ k⁻¹ * √T ^ k := by
    rw [div_eq_inv_mul]
    gcongr
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg R])
  refine (s1.trans (lintegral_mul_le_Lp_mul_Lq _ hpq (hg.mul (hw s)) (hw _))).trans ?_
  rw [s3]
  refine (mul_le_mul' (rpow_le_rpow s4 (by positivity)) (rpow_le_rpow
    (mul_le_mul_left (ofReal_le_ofReal hRk) _) (by positivity))).trans_eq ?_
  rw [Real.rpow_div_two_eq_sqrt _ hT.le, Real.rpow_mul (by positivity), ← ofReal_rpow_of_nonneg
    (by positivity) (by positivity), ofReal_mul (by positivity), mul_right_comm (oR _),
    mul_rpow_of_nonneg _ _ (by positivity), mul_rpow_of_nonneg _ (oR (√T ^ _)) (by positivity)]
  ring

private theorem wg_loc (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p) : ∃ κ : ℝ, 0 < κ ∧
    ∃ C : ℝ≥0, ∀ x ∈ closure Ω, ∀ (T : ℝ) (y : Fd N) (g' : ℝ → X → X), 0 < T → T ≤ 1 →
      Nice Ω ρ T y g' → Van y → ∀ t ∈ Icc 0 T, oR ‖y.grad t x‖ ≤ C * (oR (T ^ κ) * Nm p Ω T y) ∧
      oR |y.val t x| ≤ C * (oR (T ^ κ) * (eLpNorm (uncurry y.dt) (oR p) (cylinder Ω T) +
        eLpNorm (uncurry y.grad) (oR p) (cylinder Ω T))) := by
  obtain ⟨r₀, c, hr₀, hc, -, hdir⟩ := inward_dir hN hΩ
  have hO := om_open hΩ
  obtain ⟨κ, hκ, hol⟩ := wg_hol hO hp
  have mo {C C' : ℝ≥0} (h : C ≤ C') (A : ℝ≥0∞) : (C : ℝ≥0∞) * A ≤ C' * A := by gcongr
  refine ⟨κ, hκ, hΩ.2.1.isCompact_closure.induction_on ⟨0, by simp⟩ (fun s t hst ⟨C, hC⟩ =>
    ⟨C, fun x hx => hC x (hst hx)⟩) (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C + C', fun x hx T y g' h1 h2 h3
      h4 t ht => hx.elim (fun hx => (hC x hx T y g' h1 h2 h3 h4 t ht).imp
        (·.trans (mo le_self_add _)) (·.trans (mo le_self_add _)))
        fun hx => (hC' x hx T y g' h1 h2 h3 h4 t ht).imp
          (·.trans (mo le_add_self _)) (·.trans (mo le_add_self _))⟩) fun x₀ hx₀ => ?_⟩
  obtain ⟨e, -, he⟩ := hdir x₀ hx₀
  let b : ContDiffBump e := ⟨c / 2, c, by positivity, by linarith⟩
  let l := min r₀ 1
  have hl : 0 < l := lt_min hr₀ one_pos
  let m := (l ^ 2)⁻¹
  have hm : 0 < m := by positivity
  have hm1 : 1 ≤ m := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hl.le (min_le_right _ _))
  have hK := isCompact_closedBall e c
  obtain ⟨C, hC, h⟩ := wg_cone hΩ (b.contDiff_normed (μ := volume)) hK
    (b.tsupport_normed_eq (μ := volume)).le hm.le
  obtain ⟨D, hD⟩ := hol _ m hK hm1
  set K := Metric.closedBall e c
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x₀ hr₀), C.toNNReal * D,
    fun x hx T y g' hT hT1 hy ⟨δ, hδ, hv⟩ t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [hv 0 hδ.le]
  obtain ⟨R, hR, hRl, rfl⟩ : ∃ R, 0 < R ∧ R ≤ l ∧ m * R ^ 2 = t :=
    ⟨l * √t, by positivity, mul_le_of_le_one_right hl.le (Real.sqrt_le_one.2 (ht.2.trans hT1)), by
      rw [mul_pow, Real.sq_sqrt ht.1, inv_mul_cancel_left₀ (by positivity)]⟩
  have hin : ∀ z ∈ K, ∀ a ∈ Ioc 0 R, x + a • z ∈ Ω := fun z hz a ha =>
    he x hx z (mem_closedBall_iff_norm.1 hz) a ⟨ha.1, ha.2.trans (hRl.trans (min_le_left _ _))⟩
  have key := h T y g' hy (-m) (m * R ^ 2) R (by rw [abs_neg, abs_of_pos hm]) hR (fun a ha => by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 2) hm.le
    have h2 := mul_nonneg hm.le (sq_nonneg a)
    constructor <;> linarith [ht.2]) x hx.1 hin
  have h0 : ∀ z, wgP (-m) (m * R ^ 2) x (R, z) = (0, x + R • z) := fun z => by simp [wgP]
  simp only [h0, uncurry_apply_pair, hv 0 hδ.le, smul_zero, integral_zero, zero_sub, norm_neg,
    b.integral_normed, one_smul, Real.norm_eq_abs] at key
  have fin {W : Type} [NormedAddCommGroup W] {f : ℝ × X → W} {v : ℝ}
      (hf : ContinuousOn f (Icc 0 T ×ˢ Ω)) (hle : v ≤ C * (∫ a in 0..R,
        ∫ z in K, (|uncurry y.dt (wgP (-m) (m * R ^ 2) x (a, z))| +
          ‖f (wgP (-m) (m * R ^ 2) x (a, z))‖))) :
      oR v ≤ (C.toNNReal * D : ℝ≥0) * (oR (T ^ κ) *
        (eLpNorm (uncurry y.dt) (oR p) (cylinder Ω T) + eLpNorm f (oR p) (cylinder Ω T))) := by
    have h2 := eLpNorm_add_le (f := fun z => ‖uncurry y.dt z‖) (g := fun z => ‖f z‖)
      (μ := cylinder Ω T) (p := oR p) (one_le_ofReal.2 (by linarith [N.cast_nonneg (α := ℝ)]))
    rw [eLpNorm_norm _ (wg_meas hO hy.cdt), eLpNorm_norm _ (wg_meas hO hf)] at h2
    refine (ofReal_le_ofReal hle).trans ?_
    rw [ofReal_mul hC, coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ((hD T _ hT (hy.cdt.abs.add hf.norm) R hR ht.2 x hin).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)
  exact ⟨fin hy.chess key.1, fin (hy.cgrad.mono (prod_mono_right subset_closure))
    (key.2 (hRl.trans (min_le_right _ _)))⟩

private theorem wg_tri {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : ℝ → X → W}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {μ : Measure (ℝ × X)} : eLpNorm (uncurry f) q μ ≤
      eLpNorm (uncurry fun t x => (1 : ℝ) • f t x + (-1 : ℝ) • g t x) q μ +
        eLpNorm (uncurry g) q μ := by
  refine (congrArg (eLpNorm · q μ) ?_).trans_le (eLpNorm_add_le hq)
  ext1 z
  simp [uncurry]

private theorem emb_zero (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p) :
    ∃ (C : ℝ≥0) (κ : ℝ), 0 < κ ∧ ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ y : Fd N, E10 p Ω ρ T y →
      ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, ENNReal.ofReal (|y.val t x| + ‖y.grad t x‖) ≤
        C * ENNReal.ofReal (T ^ κ) * Nm p Ω T y := by
  have hN0 := N.cast_nonneg (α := ℝ)
  have hO := om_open hΩ
  have hp1 : 1 ≤ oR p := one_le_ofReal.2 (by linarith)
  have hi : 0 ≤ p⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨κ, hκ, C, hC⟩ := wg_loc (by omega) hΩ hp
  let V := (volume Ω ^ p⁻¹).toNNReal
  have hV : volume Ω ^ p⁻¹ = V :=
    (coe_toNNReal (rpow_ne_top_of_nonneg hi hΩ.2.1.measure_lt_top.ne)).symm
  refine ⟨C * (1 + C * V) + C, κ, hκ, fun T hT hT1 y ⟨_, _, a, ha, hv, hg, hn⟩ t ht x hx => ?_⟩
  have lim := Tendsto.const_mul (a := (C * (1 + C * V) + C : ℝ≥0) * oR (T ^ κ))
    (hn.add_const (Nm p Ω T y)) (.inr (mul_ne_top coe_ne_top ofReal_ne_top))
  rw [zero_add] at lim
  refine le_of_tendsto_of_tendsto' (tendsto_ofReal
    ((hv.tendsto_at (x := (t, x)) ⟨ht, hx⟩).abs.add (hg.tendsto_at (x := (t, x)) ⟨ht, hx⟩).norm))
    lim fun k => le_trans ?_ (mul_le_mul' le_rfl ((add_le_add (wg_tri hp1) (wg_tri hp1)).trans_eq
      (add_add_add_comm _ _ _ _)))
  change _ ≤ _ * Nm p Ω T (a k)
  obtain ⟨hvan, g', hk⟩ := ha k
  have h1 := fun w hw s hs => hC w hw T (a k) g' hT hT1 hk hvan s hs
  have h2 := eLpNorm_le_of_ae_eNorm_bound (p := oR p) (C := C * (oR (T ^ κ) * Nm p Ω T (a k)))
    (wg_meas hO (hk.cgrad.mono (prod_mono_right subset_closure))) (by
      rw [wg_cyl]
      exact (ae_restrict_iff' (measurableSet_Ioo.prod hO.measurableSet)).2 (.of_forall fun z hz =>
        ofReal_norm (uncurry (a k).grad z) ▸
          (h1 _ (subset_closure hz.2) _ (Ioo_subset_Icc_self hz.1)).1))
  have h3 : cylinder Ω T univ ≤ volume Ω := by
    rw [wg_cyl, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, sub_zero]
    exact mul_le_of_le_one_left' (ofReal_le_one.2 hT1)
  rw [toReal_ofReal (by linarith), smul_eq_mul] at h2
  rw [ofReal_add (abs_nonneg _) (norm_nonneg _), coe_add, add_mul, add_mul, mul_assoc (C : ℝ≥0∞)]
  refine add_le_add ((h1 x hx t ht).2.trans ?_) (h1 x hx t ht).1
  calc _ ≤ C * (oR (T ^ κ) * (Nm p Ω T (a k) + C * (1 * Nm p Ω T (a k)) * V)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add le_self_add (h2.trans ?_)))
        rw [← hV]
        gcongr
        exact ofReal_le_one.2 (Real.rpow_le_one hT.le hT1 hκ.le)
    _ = _ := by push_cast; ring

end

end

section

/-! The trace estimate for `E1`. -/

section
open ENNReal (ofReal)
open Metric (ball closedBall)

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p c r₀ L T t σ : ℝ} {e x₀ : ℝ^N} {y : Fd N}
  {g' : ℝ → (ℝ^N) → ℝ^N}

/-- the area of the unit sphere -/
private noncomputable def wp_ω (N : ℕ) : ℝ≥0∞ := (volume : Measure (ℝ^N)).toSphere univ

private theorem wp_polar (hN : 0 < N) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ^N, f ‖x‖ = wp_ω N * ∫⁻ r in Ioi (0 : ℝ), ofReal (r ^ (N - 1)) * f r := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h := (volume : Measure (ℝ^N)).measurePreserving_homeomorphUnitSphereProd
  have hm : Measurable fun x : Metric.sphere (0 : ℝ^N) 1 × Ioi (0 : ℝ) => f x.2 := by fun_prop
  rw [finrank_euclideanSpace_fin] at h
  calc
    _ = ∫⁻ x : ({(0)}ᶜ : Set (ℝ^N)), f ‖x.1‖ ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x ↦ f ‖x‖,
        restrict_compl_singleton]
    _ = _ := by simpa using h.lintegral_comp hm
    _ = _ := by
      rw [lintegral_prod _ hm.aemeasurable]
      dsimp only
      rw [lintegral_const, mul_comm, Measure.volumeIoiPow,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
        ← lintegral_subtype_comap measurableSet_Ioi]
      rfl

private theorem wp_scale (hN : N = 2 ∨ N = 3) {W : ℝ → ℝ≥0∞} (hW : Measurable W) {s : ℝ}
    (hσ : |σ| = 1) (hs : 0 < s) :
    ofReal s ^ (2 : ℝ) * ∫⁻ v : ℝ^N, (ofReal ‖v‖ ^ p * ofReal (‖v‖ ^ (-(N + p - 2) : ℝ))) *
      W (t + σ * (‖v‖ * s) ^ 2) ≤ wp_ω N * ∫⁻ a, W a := by
  rw [wp_polar (by lia) (f := fun r => (ofReal r ^ p * ofReal (r ^ (-(N + p - 2) : ℝ))) *
    W (t + σ * (r * s) ^ 2)) (by fun_prop), mul_left_comm, ← lintegral_const_mul _ (by fun_prop)]
  refine mul_le_mul_right (le_trans ?_ ((lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioi (0 : ℝ)) (f := fun r => t + σ * (r * s) ^ 2) (f' := fun r => σ * (2 * (r * s) * s))
    measurableSet_Ioi (fun r _ => by
      simpa using ((((hasDerivAt_id r).mul_const s).pow 2).const_mul σ).const_add t
        |>.hasDerivWithinAt)
    (fun a (ha : 0 < a) b (hb : 0 < b) hab => ?_) W).ge.trans
    (setLIntegral_le_lintegral _ W))) _
  · refine setLIntegral_mono (by fun_prop) fun r (hr : 0 < r) => ?_
    have h3 : r ^ (N - 1) * (r ^ p * r ^ (-(N + p - 2) : ℝ)) = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr,
        Nat.cast_pred (by lia : 0 < N)]
      ring_nf
      exact Real.rpow_one r
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hs.le, ENNReal.ofReal_rpow_of_pos hr, ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, h3, abs_mul, hσ,
      abs_of_pos (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    nlinarith [mul_pos hr (pow_pos hs 2)]
  · have h1 : σ ≠ 0 := by rintro rfl; simp at hσ
    exact mul_right_cancel₀ hs.ne' ((sq_eq_sq₀ (by positivity) (by positivity)).1
      (by simpa [h1] using hab : (a * s) ^ 2 = (b * s) ^ 2))

/-- the measure for averages over scales in `(0, L]` and directions near `e` -/
private noncomputable def wp_κ (e : ℝ^N) (c L : ℝ) : Measure (ℝ × ℝ^N) :=
  (volume.restrict (Ioc 0 L)).prod (volume.restrict (closedBall e c))

/-- the average of `h` over the cone at `x` up to the scale `r` -/
private noncomputable def wp_Φ (e : ℝ^N) (c L t σ : ℝ) (h : ℝ × (ℝ^N) → ℝ≥0∞) (x : ℝ^N) (r : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ w, h (t + σ * (r * w.1) ^ 2, x + (r * w.1) • w.2) ∂wp_κ e c L

private theorem wp_key (hN : N = 2 ∨ N = 3) (hp : 3 < p) (e : ℝ^N) (c L : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (t σ : ℝ), |σ| = 1 → ∀ h : ℝ × (ℝ^N) → ℝ≥0∞, Measurable h →
      ∫⁻ x, ∫⁻ x', ofReal ‖x - x'‖ ^ p * ofReal (‖x - x'‖ ^ (-(N + p - 2) : ℝ)) *
        wp_Φ e c L t σ h x ‖x - x'‖ ^ p ≤ C * ∫⁻ z, h z ^ p := by
  have : IsFiniteMeasure (volume.restrict (closedBall e c)) :=
    ⟨by simpa using measure_closedBall_lt_top⟩
  set κ := wp_κ e c L with hκ
  have : IsFiniteMeasure κ := by unfold κ wp_κ; infer_instance
  have h0 : ∀ᵐ w ∂κ, 0 < w.1 := Measure.quasiMeasurePreserving_fst.ae (p := fun s : ℝ => 0 < s)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hs.1)
  have hpq := (Real.HolderConjugate.conjExponent (by linarith : 1 < p)).symm
  set q := p.conjExponent with hq
  have hp0 : 0 < p := by linarith
  let X : ℝ × (ℝ^N) → ℝ≥0∞ := fun w => ofReal w.1
  set A := ∫⁻ w, (X w ^ (-(2 / p))) ^ q ∂κ
  have hA : A ≠ ⊤ := by
    have h1 : IntegrableOn (fun s : ℝ => s ^ (-(2 / p) * q)) (Ioc 0 L) :=
      (intervalIntegral.intervalIntegrable_rpow' (by
        rw [hq, Real.conjExponent, neg_mul, neg_lt_neg_iff, div_mul_div_cancel₀ hp0.ne',
          div_lt_one (by linarith)]
        linarith)).1
    have h2 : A = ∫⁻ w, ofReal (w.1 ^ (-(2 / p) * q)) ∂κ :=
      lintegral_congr_ae (h0.mono fun w hw => by
        dsimp only [X]
        rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hw])
    rw [h2, hκ, wp_κ, lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_ne_top h1.lintegral_lt_top.ne (measure_ne_top _ _)
  refine ⟨A ^ (p / q) * (wp_ω N * κ univ), by
    have := hpq.pos
    unfold wp_ω
    finiteness, fun t σ hσ h hh => ?_⟩
  have hol : ∀ g : ℝ × (ℝ^N) → ℝ≥0∞, Measurable g → (∫⁻ w, g w ∂κ) ^ p ≤
      A ^ (p / q) * ∫⁻ w, X w ^ (2 : ℝ) * g w ^ p ∂κ := fun g hg => by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq κ hpq (f := fun w => X w ^ (-(2 / p)))
      (g := fun w => X w ^ (2 / p) * g w) (by fun_prop) (by fun_prop)
    have h2 : ∫⁻ w, g w ∂κ ≤ ∫⁻ w, ((fun w => X w ^ (-(2 / p))) *
        fun w => X w ^ (2 / p) * g w) w ∂κ := lintegral_mono_ae (h0.mono fun w hw => by
      rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.rpow_add _ _ (by simpa [X] using hw) (by simp [X]),
        neg_add_cancel, ENNReal.rpow_zero, one_mul])
    refine (ENNReal.rpow_le_rpow (h2.trans h1) hp0.le).trans_eq ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, one_div_mul_eq_div,
      div_mul_cancel₀ _ hp0.ne', A]
  let F : (ℝ^N) × (ℝ^N) → ℝ × (ℝ^N) → ℝ≥0∞ := fun z w => X w ^ (2 : ℝ) *
    (ofReal ‖z.2‖ ^ p * ofReal (‖z.2‖ ^ (-(N + p - 2) : ℝ)) *
      h (t + σ * (‖z.2‖ * w.1) ^ 2, z.1 + (‖z.2‖ * w.1) • w.2) ^ p)
  have hF : Measurable (uncurry F) := by fun_prop
  calc
    _ ≤ ∫⁻ x, ∫⁻ v, A ^ (p / q) * ∫⁻ w, F (x, v) w ∂κ := by
      refine lintegral_mono fun x => ?_
      rw [← lintegral_sub_left_eq_self _ x]
      refine lintegral_mono fun v => ?_
      simp only [sub_sub_cancel]
      refine (mul_le_mul_right (hol _ (by fun_prop)) _).trans_eq ?_
      rw [mul_left_comm, ← lintegral_const_mul _ (by fun_prop)]
      simp only [F, mul_left_comm]
    _ = A ^ (p / q) * ∫⁻ w, (∫⁻ z, F z w) ∂κ := by
      refine (lintegral_prod (fun z => A ^ (p / q) * ∫⁻ w, F z w ∂κ)
        (hF.lintegral_prod_right'.const_mul _).aemeasurable).symm.trans ?_
      exact (lintegral_const_mul _ hF.lintegral_prod_right').trans
        (congrArg _ (lintegral_lintegral_swap hF.aemeasurable))
    _ ≤ A ^ (p / q) * ∫⁻ _, wp_ω N * (∫⁻ z, h z ^ p) ∂κ := by
      gcongr 1
      refine lintegral_mono_ae (h0.mono fun w hw => ?_)
      have hh' : Measurable fun z => h z ^ p := by fun_prop
      rw [Measure.volume_eq_prod ℝ, lintegral_prod _ hh'.aemeasurable]
      refine le_trans (le_of_eq ?_) (wp_scale (t := t) (p := p) hN hh'.lintegral_prod_right' hσ hw)
      rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by fun_prop),
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun v => ?_
      dsimp only [F]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
      congr 2
      exact lintegral_add_right_eq_self (fun x => h (t + σ * (‖v‖ * w.1) ^ 2, x) ^ p) _
    _ = _ := by
      rw [lintegral_const]
      ring

/-- the integral of the time derivative and the Hessian over a cone up to the scale `R` -/
private noncomputable def wp_J (e : ℝ^N) (c σ : ℝ) (y : Fd N) (t R : ℝ) (x : ℝ^N) : ℝ :=
  ∫ a in 0..R, ∫ z in closedBall e c,
    (|y.dt (t + σ * a ^ 2) (x + a • z)| + ‖y.hess (t + σ * a ^ 2) (x + a • z)‖)

/-- Differences of the gradient at nearby points. By Baire's theorem the constant in `cone_est` is
uniform for small translations of the weight, so one average serves both points. -/
private theorem wp_unif (hΩ : IsC2Domain Ω ρ) (hc : 0 < c) {S : Set (ℝ^N)} (hS : S ⊆ closure Ω)
    (hin : ∀ x ∈ S, ∀ z, ‖z - e‖ ≤ c → ∀ t ∈ Ioc 0 r₀, x + t • z ∈ Ω) :
    ∃ C L : ℝ, 0 ≤ C ∧ 2 ≤ L ∧ ∀ y g', Nice Ω ρ T y g' → ∀ σ t r, |σ| ≤ 1 → 0 < r → r * L ≤ r₀ →
      (∀ a ∈ Icc 0 (r * L), t + σ * a ^ 2 ∈ Icc 0 T) → ∀ x ∈ S, ∀ x' ∈ S, ‖x - x'‖ = r →
      ‖y.grad t x - y.grad t x'‖ ≤ C * (wp_J e c σ y t (r * L) x + wp_J e c σ y t (r * L) x') := by
  let b : ContDiffBump e := ⟨c / 4, c / 2, by positivity, by linarith⟩
  set φ := b.normed volume
  have hφ : Continuous φ := b.continuous_normed
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support b.hasCompactSupport_normed
  set B := closedBall e c
  have hB : MeasurableSet B := measurableSet_closedBall
  let Q : Set (((ℝ^N) → ℝ^N) × (ℝ^N) × ℝ) := {q | ∃ y g' σ t R x, Nice Ω ρ T y g' ∧ |σ| ≤ 1 ∧
    0 < R ∧ R ≤ r₀ ∧ (∀ a ∈ Icc 0 R, t + σ * a ^ 2 ∈ Icc 0 T) ∧ x ∈ S ∧
    q = (fun z => y.grad (t + σ * R ^ 2) (x + R • z), y.grad t x, wp_J e c σ y t R x)}
  let P : (ℝ^N) → ℝ → Prop := fun h C => ∀ q ∈ Q,
    ‖(∫ z in B, φ (z - h) • q.1 z) - q.2.1‖ ≤ C * q.2.2
  have hs : ∀ h ∈ ball (0 : ℝ^N) (c / 2), tsupport (fun z => φ (z - h)) ⊆ B :=
    fun h hh => closure_minimal (fun z (hz : z - h ∈ support φ) => by
      rw [b.support_normed_eq, mem_ball_iff_norm] at hz
      rw [mem_ball_zero_iff] at hh
      rw [mem_closedBall_iff_norm, show z - e = z - h - e + h by abel]
      linarith [norm_add_le (z - h - e) h, show b.rOut = c / 2 from rfl]) Metric.isClosed_closedBall
  have hf : ∀ h ∈ ball (0 : ℝ^N) (c / 2), ∀ G : (ℝ^N) → ℝ^N,
      ∫ z in B, φ (z - h) • G z = ∫ z, φ (z - h) • G z := fun h hh G =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (f := fun z => φ (z - h)) fun h' => hz (hs h hh h'),
        zero_smul]
  have h1 : ∀ h, c / 2 ≤ ‖h‖ ∨ ∃ n : ℕ, P h n := fun h => or_iff_not_imp_left.2 fun hh => by
    have hh := mem_ball_zero_iff.2 (not_le.1 hh)
    obtain ⟨C, -, hC⟩ := cone_est hΩ (η := fun z => φ (z - h))
      (b.contDiff_normed.comp (contDiff_id.sub contDiff_const)) (hs h hh) hS hin
    obtain ⟨n, hn⟩ := exists_nat_ge C
    refine ⟨n, ?_⟩
    rintro _ ⟨y, g', σ, t, R, x, hy, a1, a2, a3, a4, hx, rfl⟩
    have h2 := hC T y g' hy σ t R a1 a2 a3 a4 x hx
    rw [integral_sub_right_eq_self φ h, b.integral_normed, one_smul, ← hf h hh] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hn (intervalIntegral.integral_nonneg a2.le
      fun a _ => integral_nonneg fun z => by positivity))
  have h2 : ∀ C, IsClosed {h | P h C} := fun C => by
    simp only [P, ofPred_forall]
    refine isClosed_biInter fun q hq => ?_
    obtain ⟨y, g', σ, t, R, x, hy, a1, a2, a3, a4, hx, rfl⟩ := hq
    have hG : ContinuousOn (fun z => y.grad (t + σ * R ^ 2) (x + R • z)) B :=
      hy.cgrad.comp (f := fun z => (t + σ * R ^ 2, x + R • z)) (by fun_prop) fun z hz =>
        ⟨a4 R ⟨a2.le, le_rfl⟩,
          subset_closure (hin x hx z (mem_closedBall_iff_norm.1 hz) R ⟨a2, a3⟩)⟩
    obtain ⟨K, hK⟩ := (isCompact_closedBall e c).exists_bound_of_continuousOn hG
    refine isClosed_le ((continuous_of_dominated (bound := fun _ => M * K)
      (F := fun h z => φ (z - h) • y.grad (t + σ * R ^ 2) (x + R • z)) (fun h => ((hφ.comp
      (by fun_prop)).continuousOn.smul hG).aestronglyMeasurable hB) (fun h => ?_)
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
      (Eventually.of_forall fun z => by fun_prop)).sub continuous_const).norm continuous_const
    filter_upwards [ae_restrict_mem hB] with z hz
    rw [norm_smul]
    exact mul_le_mul (hM _) (hK z hz) (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
  obtain ⟨h₀, hh₀, hb⟩ := (dense_iUnion_interior_of_closed (f := fun n : ℕ => {h | c / 2 ≤ ‖h‖} ∪
    {h | P h n}) (fun n => (isClosed_le continuous_const continuous_norm).union (h2 n))
    (eq_univ_of_forall fun h => mem_iUnion.2 ((h1 h).elim (fun h => ⟨0, .inl h⟩)
      fun ⟨n, h⟩ => ⟨n, .inr h⟩))).exists_mem_open Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self (by positivity : 0 < c / 2)⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hh₀
  obtain ⟨ε, hε, hεn⟩ := Metric.mem_nhds_iff.1 (inter_mem (Metric.isOpen_ball.mem_nhds hb)
    (mem_interior_iff_mem_nhds.1 hn))
  have h3 : ∀ h ∈ ball h₀ ε, P h n := fun h hh =>
    (hεn hh).2.resolve_left (not_le.2 (mem_ball_zero_iff.1 (hεn hh).1))
  refine ⟨n, 2 / ε + 2, n.cast_nonneg, by linarith [div_pos two_pos hε],
    fun y g' hy σ t r a1 hr a3 a4 x hx x' hx' hxr => ?_⟩
  set R := r * (2 / ε + 2) with hRd
  have hR : 0 < R := by positivity
  set v := R⁻¹ • (x - x') with hv
  have hvm : h₀ + v ∈ ball h₀ ε := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hxr, Real.norm_of_nonneg (by positivity),
      inv_mul_lt_iff₀ hR, hRd]
    field_simp
    linarith
  have e1 := h3 h₀ (Metric.mem_ball_self hε) _ ⟨y, g', σ, t, R, x, hy, a1, hR, a3, a4, hx, rfl⟩
  have e2 := h3 _ hvm _ ⟨y, g', σ, t, R, x', hy, a1, hR, a3, a4, hx', rfl⟩
  have e3 : ∀ z, x' + R • (z + v) = x + R • z := fun z => by
    rw [smul_add, hv, smul_inv_smul₀ hR.ne']
    abel
  rw [hf _ hb] at e1
  rw [hf _ (hεn hvm).1, ← integral_add_right_eq_self _ v] at e2
  simp only [add_sub_add_right_eq_sub, e3] at e1 e2
  rw [norm_sub_rev] at e1
  linarith [norm_sub_le_norm_sub_add_norm_sub (y.grad t x) (∫ z, φ (z - h₀) • y.grad
    (t + σ * R ^ 2) (x + R • z)) (y.grad t x')]

/-- The functions with `Q` satisfy the trace estimate on the set `S` of pairs. -/
private def wp_P (Ω : Set (ℝ^N)) (p T : ℝ) (Q : Fd N → Prop) (S : Set ((ℝ^N) × ℝ^N)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (y : Fd N) (η : ℝ), 0 < η → Q y →
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ‖y.grad t x‖ ≤ η) → Nm p Ω T y ≤ ofReal η → ∀ t ∈ Icc 0 T,
    ∫⁻ z in S, ofReal (gagliardo N (2 - 2 / p) p (y.grad t) z) ≤ C * ofReal η ^ p

private theorem wp_cpt (hΩ : IsC2Domain Ω ρ) : IsCompact (closure Ω) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ.2.1.closure

private theorem wp_near (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : 3 < p) (hT : 0 < T)
    (hr₀ : 0 < r₀) (hc : 0 < c)
    (hin : ∀ x ∈ closure Ω ∩ ball x₀ r₀, ∀ z, ‖z - e‖ ≤ c → ∀ t ∈ Ioc 0 r₀, x + t • z ∈ Ω) :
    wp_P Ω p T (fun y => ∃ g', Nice Ω ρ T y g') ((ball x₀ (r₀ / 2) ∩ Ω) ×ˢ Ω) := by
  have hΩo := om_open hΩ
  have hp0 : 0 < p := by linarith
  obtain ⟨C, L, hC0, hL, hC⟩ := wp_unif (T := T) hΩ hc inter_subset_left hin
  obtain ⟨C₂, hC₂, h2⟩ := wp_key hN hp e c L
  set a₀ := min r₀ (min 1 (T / 4))
  have ha₀ : 0 < a₀ := by positivity
  have ha₀r : a₀ ≤ r₀ := min_le_left _ _
  have ha1 : a₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ha2 : a₀ ≤ T / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hL0 : 0 < L := by linarith
  set δ := a₀ / L
  have hδ : 0 < δ := by positivity
  have hδR : δ * L = a₀ := div_mul_cancel₀ _ hL0.ne'
  have hδr : δ ≤ r₀ / 2 := by nlinarith
  have hexp : (N : ℝ) + (2 - 2 / p - 1) * p = N + p - 2 := by field_simp; ring
  have hm : 0 ≤ (N : ℝ) + p - 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have hvol : volume (Ω ×ˢ Ω) ≠ ⊤ := (hΩ.2.1.prod hΩ.2.1).measure_lt_top.ne
  have h2p : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  set A : ℝ≥0∞ := ofReal C ^ p * 2 ^ (p - 1)
  refine ⟨ofReal (2 ^ p / δ ^ (N + p - 2)) * volume (Ω ×ˢ Ω) + A * (2 * C₂),
    by finiteness, fun y η hη0 ⟨g', hy⟩ hη hNm t ht => ?_⟩
  obtain ⟨σ, hσ, hσT⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ a ∈ Ioc 0 a₀, t + σ * a ^ 2 ∈ Ioo 0 T := by
    rcases le_total t (T / 2) with h | h
    · exact ⟨1, by simp, fun a ha => by constructor <;> nlinarith [ha.1, ha.2, ht.1]⟩
    · exact ⟨-1, by simp, fun a ha => by constructor <;> nlinarith [ha.1, ha.2, ht.2]⟩
  classical
  have hQ : MeasurableSet (Ioo 0 T ×ˢ Ω) := measurableSet_Ioo.prod hΩo.measurableSet
  have hsub : Ioo 0 T ×ˢ Ω ⊆ Icc 0 T ×ˢ Ω := prod_mono Ioo_subset_Icc_self subset_rfl
  have hcy : cylinder Ω T = volume.restrict (Ioo 0 T ×ˢ Ω) := Measure.prod_restrict _ _
  have k1 := hy.cdt.mono hsub
  have k2 := hy.chess.mono hsub
  have m1 := k1.aestronglyMeasurable (μ := volume) hQ
  have m2 := k2.aestronglyMeasurable (μ := volume) hQ
  set u : ℝ × (ℝ^N) → ℝ≥0∞ := (Ioo 0 T ×ˢ Ω).indicator fun z =>
    ‖uncurry y.dt z‖ₑ + ‖uncurry y.hess z‖ₑ with hud
  have hum : Measurable u := by
    rw [hud, ← piecewise_eq_indicator]
    exact (k1.eNorm.add k2.eNorm).measurable_piecewise continuousOn_const hQ
  have hu : ∫⁻ z, u z ^ p ≤ ofReal η ^ p := by
    have h3 := (ENNReal.lintegral_Lp_add_le (p := p) m1.eNorm m2.eNorm (by linarith)).trans
      (hNm.trans' (le_of_eq (by
        simp [Nm, hcy, eLpNorm_eq_lintegral_rpow_eNorm_toReal, hp0, hp0.le, m1, m2])))
    rw [one_div, ENNReal.rpow_inv_le_iff hp0, ← lintegral_indicator hQ] at h3
    exact (le_of_eq (lintegral_congr fun z => (congrFun (indicator_comp_of_zero (g := (· ^ p))
      (by simp [hp0])) z).symm)).trans h3
  set E : (ℝ^N) × (ℝ^N) → ℝ≥0∞ := fun z => ofReal ‖z.1 - z.2‖ ^ p *
    ofReal (‖z.1 - z.2‖ ^ (-(N + p - 2) : ℝ)) * wp_Φ e c L t σ u z.1 ‖z.1 - z.2‖ ^ p
  have : SFinite (wp_κ e c L) := by unfold wp_κ; infer_instance
  have hE : Measurable E := by
    have h1 : Measurable fun z : (ℝ^N) × (ℝ^N) => wp_Φ e c L t σ u z.1 ‖z.1 - z.2‖ :=
      Measurable.lintegral_prod_right' (f := fun q : ((ℝ^N) × (ℝ^N)) × ℝ × (ℝ^N) =>
        u (t + σ * (‖q.1.1 - q.1.2‖ * q.2.1) ^ 2, q.1.1 + (‖q.1.1 - q.1.2‖ * q.2.1) • q.2.2))
        (by fun_prop)
    fun_prop
  have hE1 : ∫⁻ z, E z ≤ C₂ * ofReal η ^ p :=
    (lintegral_prod _ hE.aemeasurable).trans_le ((h2 t σ hσ u hum).trans (by gcongr))
  set S := closure Ω ∩ ball x₀ r₀
  have hpair : ∀ {r x x'}, x ∈ S → x' ∈ S → 0 < r → ‖x - x'‖ = r → r * L ≤ a₀ →
      ‖y.grad t x - y.grad t x'‖ₑ ≤ ofReal C *
        (ofReal r * (wp_Φ e c L t σ u x r + wp_Φ e c L t σ u x' r)) := by
    intro r x x' hx hx' hr hxr hra
    have hRr := hra.trans ha₀r
    have hT := fun a (ha : a ∈ Ioc 0 (r * L)) => hσT a ⟨ha.1, ha.2.trans hra⟩
    set R := r * L
    have hR : 0 < R := by positivity
    have hJ : ∀ x ∈ S, ofReal (wp_J e c σ y t R x) ≤ ofReal r * wp_Φ e c L t σ u x r :=
        fun x hx => by
      have h3 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := L) (fun a =>
        ∫ z in closedBall e c, (|y.dt (t + σ * a ^ 2) (x + a • z)| +
          ‖y.hess (t + σ * a ^ 2) (x + a • z)‖)) r
      rw [mul_zero] at h3
      rw [wp_J, ← h3, intervalIntegral.integral_of_le hL0.le, smul_eq_mul,
        ENNReal.ofReal_mul hr.le, wp_Φ, wp_κ, lintegral_prod _ (by fun_prop)]
      refine mul_le_mul_right ((Real.ofReal_le_eNorm _).trans <|
        (eNorm_integral_le_lintegral_eNorm _).trans <| setLIntegral_mono' measurableSet_Ioc
          fun s hs => (eNorm_integral_le_lintegral_eNorm _).trans <|
            setLIntegral_mono' measurableSet_closedBall fun z hz => ?_) _
      have h4 : r * s ∈ Ioc 0 R := ⟨mul_pos hr hs.1, mul_le_mul_of_nonneg_left hs.2 hr.le⟩
      have h5 : (t + σ * (r * s) ^ 2, x + (r * s) • z) ∈ Ioo 0 T ×ˢ Ω :=
        ⟨hT _ h4, hin x hx z (mem_closedBall_iff_norm.1 hz) _ ⟨h4.1, h4.2.trans hRr⟩⟩
      rw [hud, indicator_of_mem h5]
      exact (eNorm_add_le _ _).trans (by simp [uncurry])
    have h1 := hC y g' hy σ t r hσ.le hr hRr (fun a ha => by
      rcases ha.1.eq_or_lt with h | h
      · simpa [← h] using ht
      · exact Ioo_subset_Icc_self (hT a ⟨h, ha.2⟩)) x hx x' hx' hxr
    rw [← ofReal_norm, mul_add]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul hC0]
    exact mul_le_mul_right (ENNReal.ofReal_add_le.trans (add_le_add (hJ x hx) (hJ x' hx'))) _
  have hpt : ∀ z ∈ (ball x₀ (r₀ / 2) ∩ Ω) ×ˢ Ω, ofReal
      (gagliardo N (2 - 2 / p) p (y.grad t) z) ≤ ofReal (2 ^ p / δ ^ (N + p - 2)) *
        ofReal η ^ p + A * (E z + E z.swap) := by
    rintro ⟨x, x'⟩ ⟨⟨hxb, hx⟩, hx'⟩
    rw [gagliardo, hexp]
    dsimp only
    rcases (norm_nonneg (x - x')).eq_or_lt with h0 | h0
    · simp [sub_eq_zero.1 (norm_eq_zero.1 h0.symm), Real.zero_rpow hp0.ne']
    rcases le_total ‖x - x'‖ δ with h | h
    · refine le_trans ?_ le_add_self
      have hx'b : x' ∈ ball x₀ r₀ := by
        rw [Metric.mem_ball] at hxb ⊢
        linarith [dist_triangle_left x' x₀ x, dist_eq_norm x x']
      have h4 := hpair ⟨subset_closure hx, Metric.ball_subset_ball (by linarith) hxb⟩
        ⟨subset_closure hx', hx'b⟩ h0 rfl (hδR ▸ mul_le_mul_of_nonneg_right h hL0.le)
      rw [div_eq_mul_inv, ← Real.rpow_neg h0.le, ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
      refine (mul_le_mul_left (ENNReal.rpow_le_rpow h4 hp0.le) _).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      refine (mul_le_mul_left (mul_le_mul_right (mul_le_mul_right
        (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith : 1 ≤ p)) _) _) _).trans_eq ?_
      simp only [E, Prod.swap, norm_sub_rev x' x, A]
      ring
    · refine le_trans ?_ le_self_add
      rw [ENNReal.ofReal_rpow_of_pos hη0, ← ENNReal.ofReal_mul (by positivity),
        div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) hη0.le]
      have h3 : ‖y.grad t x - y.grad t x'‖ ≤ 2 * η :=
        (norm_sub_le _ _).trans (by linarith [hη t ht x hx, hη t ht x' hx'])
      gcongr
  calc
    _ ≤ _ := setLIntegral_mono' ((Metric.isOpen_ball.inter hΩo).prod hΩo).measurableSet hpt
    _ ≤ ofReal (2 ^ p / δ ^ (N + p - 2)) * ofReal η ^ p * volume (Ω ×ˢ Ω) +
        A * (2 * (C₂ * ofReal η ^ p)) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const]
      gcongr
      · exact inter_subset_right
      · refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hE, Measure.volume_eq_prod,
          lintegral_prod_swap, ← two_mul]
        exact mul_le_mul_right (mul_le_mul_right hE1 _) _
    _ = _ := by ring

private theorem wp_nice (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : 3 < p) (hT : 0 < T) :
    wp_P Ω p T (fun y => ∃ g', Nice Ω ρ T y g') ((closure Ω ∩ Ω) ×ˢ Ω) := by
  obtain ⟨r₀, c, hr₀, hc, -, h1⟩ := inward_dir (by lia) hΩ
  refine (wp_cpt hΩ).induction_on (p := fun A => wp_P Ω p T _ ((A ∩ Ω) ×ˢ Ω))
    ⟨0, by simp, by simp⟩ (fun A B h ⟨C, hC, H⟩ => ⟨C, hC, fun y η a1 a2 a3 a4 t ht =>
      (lintegral_mono_set (by gcongr)).trans (H y η a1 a2 a3 a4 t ht)⟩)
    (fun A B ⟨C, hC, H⟩ ⟨C', hC', H'⟩ => ⟨C + C', by finiteness, fun y η a1 a2 a3 a4 t ht => ?_⟩)
    fun x hx => ?_
  · rw [union_inter_distrib_right, union_prod, add_mul]
    exact (lintegral_union_le _ _ _).trans
      (add_le_add (H y η a1 a2 a3 a4 t ht) (H' y η a1 a2 a3 a4 t ht))
  · obtain ⟨e, -, he⟩ := h1 x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)),
      wp_near hN hΩ hp hT hr₀ hc he⟩

private theorem wp_gm (hΩ : IsOpen Ω) {q : ℝ} (ht : t ∈ Icc 0 T) {G : ℝ → (ℝ^N) → ℝ^N}
    (hG : ContinuousOn (uncurry G) (Icc 0 T ×ˢ closure Ω)) :
    AEMeasurable (gagliardo N q p (G t)) (volume.restrict (Ω ×ˢ Ω)) := by
  have h : ∀ {f : (ℝ^N) × (ℝ^N) → ℝ^N}, Continuous f → MapsTo f (Ω ×ˢ Ω) Ω →
      ContinuousOn (fun z => G t (f z)) (Ω ×ˢ Ω) := fun hf hm =>
    hG.comp (f := fun z => (t, _)) (by fun_prop) fun z hz => ⟨ht, subset_closure (hm hz)⟩
  exact ((((h continuous_fst fun z hz => hz.1).sub (h continuous_snd fun z hz => hz.2)).aemeasurable
    (hΩ.prod hΩ).measurableSet).norm.pow_const p).div (by fun_prop)

private theorem wp_el {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : ℝ × (ℝ^N) → F)
    {q : ℝ≥0∞} {μ : Measure (ℝ × ℝ^N)} (hq : 1 ≤ q) :
    eLpNorm f q μ ≤ eLpNorm g q μ + eLpNorm (fun z => (1 : ℝ) • f z + (-1 : ℝ) • g z) q μ := by
  have h : f = g + fun z => (1 : ℝ) • f z + (-1 : ℝ) • g z := by ext z; simp
  exact (congrArg (eLpNorm · q μ) h).trans_le (eLpNorm_add_le hq)

private theorem wp_E1 (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : 3 < p) (hT : 0 < T) :
    wp_P Ω p T (E1 p Ω ρ T) (Ω ×ˢ Ω) := by
  obtain ⟨C, hC, h⟩ := wp_nice hN hΩ hp hT
  have hp0 : 0 < p := by linarith
  have hΩo := om_open hΩ
  rw [inter_eq_right.2 subset_closure] at h
  refine ⟨C * 2 ^ p, by finiteness, fun y η hη ⟨_, _, a, ha, _, hg, hn⟩ hB hNm t ht => ?_⟩
  choose _ g' hk using ha
  have hle : ∀ᶠ k in atTop, ∫⁻ z in Ω ×ˢ Ω,
      ofReal (gagliardo N (2 - 2 / p) p ((a k).grad t) z) ≤
      C * 2 ^ p * ofReal η ^ p := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hg η hη,
      ENNReal.tendsto_nhds_zero.1 hn (ofReal η) (by simpa using hη)] with k h1 h2
    have h3 : ofReal (2 * η) = 2 * ofReal η := by simp [ENNReal.ofReal_mul]
    rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← h3]
    refine h (a k) (2 * η) (by positivity) ⟨g' k, hk k⟩ (fun s hs x hx => ?_) ?_ t ht
    · have h4 : ‖y.grad s x - (a k).grad s x‖ < η :=
        (dist_eq_norm _ _).symm.trans_lt (h1 (s, x) ⟨hs, subset_closure hx⟩)
      linarith [norm_le_norm_add_norm_sub (y.grad s x) ((a k).grad s x), hB s hs x hx]
    · have hp1 : 1 ≤ ofReal p := ENNReal.one_le_ofReal.2 (by linarith)
      rw [h3, two_mul]
      exact ((add_le_add (wp_el (uncurry (a k).dt) (uncurry y.dt) hp1) (wp_el (uncurry (a k).hess)
        (uncurry y.hess) hp1)).trans_eq (add_add_add_comm _ _ _ _)).trans (add_le_add hNm h2)
  refine (le_of_eq ?_).trans ((lintegral_liminf_le' fun k =>
    (wp_gm hΩo ht (hk k).cgrad).ennreal_ofReal).trans
      ((liminf_le_liminf hle).trans_eq (liminf_const _)))
  exact setLIntegral_congr_fun (hΩo.prod hΩo).measurableSet fun z hz =>
    (ENNReal.tendsto_ofReal ((((hg.tendsto_at (x := (t, z.1)) ⟨ht, subset_closure hz.1⟩).sub
      (hg.tendsto_at (x := (t, z.2)) ⟨ht, subset_closure hz.2⟩)).norm.rpow_const
        (Or.inr hp0.le)).div_const _)).liminf_eq.symm

private theorem wp_trans (hΩ : IsOpen Ω) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → (ℝ^N) → F} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ⊤) {S α : ℝ} {A : Set ℝ} (ht : t ∈ A)
    (hf : MemLp (uncurry f) q (cylinder Ω T)) (h : ∀ᶠ s in 𝓝[A] t, 0 ≤ s - α ∧ s - α + S ≤ T) :
    Tendsto (fun s => eLpNorm (fun z : ℝ × (ℝ^N) => (1 : ℝ) • f (s - α + z.1) z.2 +
      (-1 : ℝ) • f (t - α + z.1) z.2) q (cylinder Ω S)) (𝓝[A] t) (𝓝 0) := by
  have hc : ∀ S, cylinder Ω S = volume.restrict (Ioo 0 S ×ˢ Ω) := fun S =>
    Measure.prod_restrict _ _
  have hs : ∀ S : ℝ, MeasurableSet (Ioo 0 S ×ˢ Ω) := fun S =>
    measurableSet_Ioo.prod hΩ.measurableSet
  rw [hc, ← memLp_indicator_iff_restrict (hs T).nullMeasurableSet] at hf
  have : Fact (1 ≤ q) := ⟨hq1⟩
  let g : ℝ → C(ℝ × ℝ^N, ℝ × ℝ^N) := fun s => ⟨fun z => (s - α + z.1, z.2), by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    simp only [g, ContinuousMap.coe_mk]
    fun_prop)
  have hm : ∀ s, MeasurePreserving (g s) := fun s =>
    (measurePreserving_add_left volume (s - α)).prod (MeasurePreserving.id volume)
  have h1 := tendsto_iff_edist_tendsto_0.1 (((continuous_const
    (y := hf.toLp)).compMeasurePreservingLp hg hm hq).tendsto t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h1.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ => zero_le) ?_
  have h2 : ∀ s, 0 ≤ s - α ∧ s - α + S ≤ T → ∀ z ∈ Ioo 0 S ×ˢ Ω, f (s - α + z.1) z.2 =
      (Ioo 0 T ×ˢ Ω).indicator (uncurry f) (g s z) := fun s h3 z hz => by
    have h4 : (s - α + z.1, z.2) ∈ Ioo 0 T ×ˢ Ω :=
      ⟨⟨by linarith [hz.1.1, h3.1], by linarith [hz.1.2, h3.2]⟩, hz.2⟩
    exact (indicator_of_mem h4 (uncurry f)).symm
  filter_upwards [h] with s h3
  rw [Lp.toLp_compMeasurePreserving, Lp.toLp_compMeasurePreserving, Lp.edist_toLp_toLp, hc]
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem (hs S)] with z hz
  rw [h2 s h3 z hz, h2 t (h.self_of_nhdsWithin ht) z hz, one_smul, neg_one_smul, ← sub_eq_add_neg]
  rfl

/-- The gradient of an `E1` function is continuous in time with values in `W^{1-2/p,p}(Ω)`. -/
private theorem E1.trace (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p) {T : ℝ}
    (hT : 0 < T) {y : Fd N} (h : E1 p Ω ρ T y) : ∀ t ∈ Icc 0 T,
      IntegrableOn (gagliardo N (2 - 2 / p) p (y.grad t)) (Ω ×ˢ Ω) ∧
      Tendsto (fun s => ∫⁻ z in Ω ×ˢ Ω,
        ENNReal.ofReal (gagliardo N (2 - 2 / p) p (y.grad s - y.grad t) z)) (𝓝[Icc 0 T] t)
        (𝓝 0) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by lia : 2 ≤ N)
  have hp3 : 3 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hΩo := om_open hΩ
  have hK := (isCompact_Icc (a := 0) (b := T)).prod (wp_cpt hΩ)
  obtain ⟨-, hg, -, -, hdt, hhe, -⟩ := h.props hΩ (by linarith) hT
  intro t ht
  constructor
  · obtain ⟨C, hC, hE⟩ := wp_E1 hN hΩ hp3 hT
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg
    have hNm : Nm p Ω T y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hdt.eLpNorm_ne_top, hhe.eLpNorm_ne_top⟩
    refine (lintegral_ofReal_ne_top_iff_integrable (wp_gm hΩo ht hg).aestronglyMeasurable
      (Eventually.of_forall fun z => div_nonneg (by positivity) (by positivity))).1
      (ne_top_of_le_ne_top ?_ (hE y (|B| + (Nm p Ω T y).toReal + 1) (by positivity) h
        (fun t ht x hx => (hB (t, x) ⟨ht, subset_closure hx⟩).trans ?_)
        (ENNReal.le_ofReal_iff_toReal_le hNm (by positivity) |>.2 ?_) t ht))
    · finiteness
    · linarith [le_abs_self B, ENNReal.toReal_nonneg (a := Nm p Ω T y)]
    · linarith [abs_nonneg B]
  · have hS : 0 < T / 3 := by positivity
    obtain ⟨C, hC, hE⟩ := wp_E1 hN hΩ hp3 hS
    obtain ⟨α, hα, hs⟩ : ∃ α ∈ Icc 0 (T / 3), ∀ᶠ s in 𝓝[Icc 0 T] t,
        0 ≤ s - α ∧ s - α + T / 3 ≤ T := by
      rcases lt_or_ge t (T / 2) with h | h
      · refine ⟨0, ⟨le_rfl, hS.le⟩, ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (by linarith : t < 2 * T / 3))] with s hs (hs' : s < 2 * T / 3)
        constructor <;> linarith [hs.1]
      · refine ⟨T / 3, ⟨hS.le, le_rfl⟩, ?_⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (by linarith : T / 3 < t))] with s hs (hs' : T / 3 < s)
        constructor <;> linarith [hs.2]
    have hst := hs.self_of_nhdsWithin ht
    have hsh := fun a h1 h2 => (E1.ops (z := y) hΩ hp1 hT).2.2.2.2.2.1 h a (T / 3) h1 hS h2
    have hq1 : 1 ≤ ofReal p := ENNReal.one_le_ofReal.2 hp1
    let d : ℝ → Fd N := fun s => (y.shift (s - α)).dif (y.shift (t - α))
    have hNm : Tendsto (fun s => Nm p Ω (T / 3) (d s)) (𝓝[Icc 0 T] t) (𝓝 0) := by
      simpa only [add_zero] using! (wp_trans hΩo hq1 (by simp) ht hdt hs).add
        (wp_trans hΩo hq1 (by simp) ht hhe hs)
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have hb : Tendsto (fun η => C * ofReal η ^ p) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun η => C * ofReal η ^ p :=
        (ENNReal.continuous_const_mul hC).comp
          (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)
      simpa [(by linarith : 0 < p)] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨η, hη, hη0 : 0 < η⟩ := ((hb.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hg) η hη0
    filter_upwards [hs, ENNReal.tendsto_nhds_zero.1 hNm (ofReal η) (by simpa using hη0),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s h1 h2 h3
    have hd : ∀ τ, (d s).grad τ = y.grad (s - α + τ) - y.grad (t - α + τ) := fun τ => by
      funext x; simp [d, Fd.dif, Fd.lin, Fd.shift, sub_eq_add_neg]
    have h4 := hE (d s) η hη0 ((E1.ops hΩ hp1 hS).2.1 (hsh _ h1.1 h1.2) (hsh _ hst.1 hst.2) 1 (-1))
      (fun τ hτ x hx => ?_) h2 α hα
    · rw [hd, sub_add_cancel, sub_add_cancel] at h4
      exact h4.trans hη.le
    · rw [hd, Pi.sub_apply, ← dist_eq_norm]
      refine (huc (s - α + τ, x) ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, subset_closure hx⟩
        (t - α + τ, x) ⟨⟨by linarith [hτ.1, hst.1], by linarith [hτ.2, hst.2]⟩, subset_closure hx⟩
        ?_).le
      simpa [Prod.dist_eq, hδ] using h3

end

end

section

/-! The seminorm of `W^{1-2/p,p}`. -/

variable {Ω : Set (ℝ^N)} {p : ℝ}

/-- the Gagliardo integral of the identity on a bounded set is finite -/
private theorem wn_ker (hN : 0 < N) (hp : 2 < p) (hb : Bornology.IsBounded Ω) :
    ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal
      (‖z.1 - z.2‖ ^ p / ‖z.1 - z.2‖ ^ ((N : ℝ) + (2 - 2 / p - 1) * p)) < ⊤ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  let k : (ℝ^N) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (‖w‖ ^ p / ‖w‖ ^ ((N : ℝ) + (2 - 2 / p - 1) * p))
  have hk : Measurable k := by fun_prop
  have h1 : ∫⁻ w in Metric.ball 0 (R + R), k w < ⊤ := by
    refine IntegrableOn.setLIntegral_lt_top ((integrableOn_fun_norm_addHaar volume
      (f := fun y : ℝ => y ^ p / y ^ ((N : ℝ) + (2 - 2 / p - 1) * p))).mpr ?_)
    refine (continuous_id.integrableOn_Icc (a := 0) (b := R + R)).mono_set Ioo_subset_Icc_self
      |>.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have hy0 : 0 < y := hy.1
    rw [finrank_euclideanSpace_fin, id, smul_eq_mul, ← Real.rpow_natCast, Nat.cast_pred hN,
      ← Real.rpow_sub hy0, ← Real.rpow_add hy0]
    conv_lhs => rw [← Real.rpow_one y]
    congr 1
    field_simp
    ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (lintegral_prod_le _).trans_lt ?_
  have h2 : ∀ x ∈ Ω, ∫⁻ y in Ω, k (x - y) ≤ ∫⁻ w in Metric.ball 0 (R + R), k w := fun x hx => by
    rw [← lintegral_indicator measurableSet_ball,
      ← lintegral_sub_left_eq_self (μ := (volume : Measure (ℝ^N))) _ x]
    refine (setLIntegral_mono ((hk.indicator measurableSet_ball).comp
      (measurable_const.sub measurable_id)) fun y hy => ?_).trans (setLIntegral_le_lintegral Ω _)
    have h3 := hR hx
    have h4 := hR hy
    rw [mem_ball_zero_iff] at h3 h4
    exact (indicator_of_mem
      (mem_ball_zero_iff.2 ((norm_sub_le _ _).trans_lt (add_lt_add h3 h4))) k).ge
  refine (setLIntegral_mono measurable_const h2).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top h1 hb.measure_lt_top

/-- the Gagliardo integrand is measurable -/
private theorem wn_meas {G : (ℝ^N) → ℝ^N} (hG : AEStronglyMeasurable G (volume.restrict Ω))
    (d : ℝ) :
    AEMeasurable (fun z : (ℝ^N) × (ℝ^N) => ‖G z.1 - G z.2‖ ^ p / ‖z.1 - z.2‖ ^ d)
      (volume.restrict (Ω ×ˢ Ω)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact ((hG.comp_fst.sub hG.comp_snd).norm.aemeasurable.pow_const p).div (by fun_prop)

/-- the basic estimate -/
private theorem wn_gag (hp : 1 ≤ p) (hm : MeasurableSet Ω) {d a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {F G : (ℝ^N) → ℝ^N} {Z : (ℝ^N) × (ℝ^N) → ℝ^N}
    (hG : AEStronglyMeasurable G (volume.restrict Ω))
    (h : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖F x - F y‖ ≤ a * ‖G x - G y‖ + b * ‖Z (x, y)‖) :
    ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (‖F z.1 - F z.2‖ ^ p / ‖z.1 - z.2‖ ^ d) ≤
      ENNReal.ofReal (2 ^ (p - 1)) * (ENNReal.ofReal a ^ p *
        (∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (‖G z.1 - G z.2‖ ^ p / ‖z.1 - z.2‖ ^ d)) +
        ENNReal.ofReal b ^ p * ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (‖Z z‖ ^ p / ‖z.1 - z.2‖ ^ d)) := by
  have h0 : 0 ≤ p := by linarith
  rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_add_left' ((wn_meas hG d).ennreal_ofReal.const_mul _),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_mono' (hm.prod hm) fun z hz => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg ha h0, ENNReal.ofReal_rpow_of_nonneg hb h0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Real.mul_rpow ha (norm_nonneg _), ← Real.mul_rpow hb (norm_nonneg _)]
  refine (Real.rpow_le_rpow (norm_nonneg _) (h _ hz.1 _ hz.2) h0).trans ?_
  have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a * ‖G z.1 - G z.2‖, by positivity⟩
    ⟨b * ‖Z z‖, by positivity⟩ hp
  exact_mod_cast this

/-- differences of products -/
private theorem wn_smul {f : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N} {K L B : ℝ} {x y : ℝ^N} (hL : 0 ≤ L)
    (h2 : |f x| ≤ K) (h3 : |f x - f y| ≤ L * ‖x - y‖) (h4 : ‖G y‖ ≤ B) :
    ‖f x • G x - f y • G y‖ ≤ K * ‖G x - G y‖ + L * ‖x - y‖ * B := by
  rw [show f x • G x - f y • G y = f x • (G x - G y) + (f x - f y) • G y by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  gcongr
  exacts [h2, h3]

/-- Lipschitz fields, sums, and products with bounded Lipschitz functions. -/
private theorem gag_ops (hN : N = 2 ∨ N = 3) (hp : (N : ℝ) + 2 < p) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) : ∃ C : ℝ≥0,
    (∀ (G : (ℝ^N) → ℝ^N) (L : ℝ), 0 ≤ L → (∀ x ∈ Ω, ∀ y ∈ Ω, ‖G x - G y‖ ≤ L * ‖x - y‖) →
      ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p G z) ≤
        C * ENNReal.ofReal L ^ p) ∧
    (∀ G H : (ℝ^N) → ℝ^N, AEStronglyMeasurable G (volume.restrict Ω) →
      ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p (G + H) z) ≤
        C * ((∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p G z)) +
          ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p H z))) ∧
    (∀ (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N) (K L B : ℝ), 0 ≤ K → 0 ≤ L → 0 ≤ B →
      AEStronglyMeasurable G (volume.restrict Ω) →
      (∀ x ∈ Ω, |f x| ≤ K) → (∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖) → (∀ x ∈ Ω, ‖G x‖ ≤ B) →
      ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p (fun x => f x • G x) z) ≤
        C * (ENNReal.ofReal K ^ p *
          (∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p G z)) +
          ENNReal.ofReal (L * B) ^ p)) := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : 1 ≤ p := by linarith
  have hI := wn_ker hN0 (by linarith : 2 < p) hb
  unfold gagliardo
  generalize (N : ℝ) + (2 - 2 / p - 1) * p = d at hI ⊢
  set I := ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (‖z.1 - z.2‖ ^ p / ‖z.1 - z.2‖ ^ d)
  have hC : ENNReal.ofReal (2 ^ (p - 1)) * (1 + I) ≠ ⊤ := by finiteness
  refine ⟨(ENNReal.ofReal (2 ^ (p - 1)) * (1 + I)).toNNReal, ?_, ?_, ?_⟩ <;>
    rw [ENNReal.coe_toNNReal hC]
  · intro G L hL h
    refine (wn_gag (G := 0) (Z := fun z => z.1 - z.2) (a := 0) h1 hm le_rfl hL
      aestronglyMeasurable_zero (by simpa using h)).trans ?_
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by linarith), zero_mul, zero_add, mul_assoc,
      mul_comm (_ ^ p)]
    gcongr
    exact le_add_self
  · intro G H hG
    refine (wn_gag (F := G + H) (G := G) (Z := fun z => H z.1 - H z.2) (a := 1) (b := 1) h1 hm
      zero_le_one zero_le_one hG fun x _ y _ => ?_).trans ?_
    · rw [one_mul, one_mul, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact norm_add_le _ _
    · rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, one_mul]
      gcongr
      exact le_mul_of_one_le_right' le_self_add
  · intro f G K L B hK hL hB hG h2 h3 h4
    refine (wn_gag (F := fun x => f x • G x) (G := G) (Z := fun z => z.1 - z.2) (a := K)
      (b := L * B) h1 hm hK (by positivity) hG fun x hx y hy => ?_).trans ?_
    · rw [mul_right_comm]
      exact wn_smul hL (h2 x hx) (h3 x hx y hy) (h4 y hy)
    · rw [mul_assoc]
      gcongr
      rw [add_mul, one_mul, mul_comm (_ ^ p) I, mul_add]
      exact add_le_add le_self_add le_add_self

end

/-! The Lipschitz bound for the interaction kernel. -/

/-- translation of an integral over a ball -/
private theorem wq_shift (g : (ℝ^N) → ℝ≥0∞) {r s : ℝ} {h : ℝ^N} (hs : ‖h‖ ≤ s) :
    ∫⁻ z in Metric.ball 0 r, g (z + h) ≤ ∫⁻ z in Metric.ball 0 (r + s), g z := by
  refine (lintegral_mono_set fun z hz => ?_).trans_eq
    ((measurePreserving_add_right volume h).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight h) g _)
  have := norm_add_le z h
  simp only [mem_preimage, mem_ball_zero_iff] at hz ⊢
  linarith

/-- translations of a function that is `C¹` off the origin -/
private theorem wq_transl (hN : 2 ≤ N) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : (ℝ^N) → F} (hk : ContDiffOn ℝ 1 k {0}ᶜ) (r : ℝ) (h : ℝ^N) :
    ∫⁻ z in Metric.ball 0 r, ‖k (z + h) - k z‖ₑ ≤
      ‖h‖ₑ * ∫⁻ z in Metric.ball 0 (r + ‖h‖), ‖fderiv ℝ k z‖ₑ := by
  have hs : (Submodule.span ℝ {h}) ≠ ⊤ := fun e => by
    have h1 : Module.finrank ℝ (ℝ ∙ h) ≤ 1 :=
      (finrank_span_le_card (R := ℝ) ({h} : Set (ℝ^N))).trans_eq (by simp)
    rw [e, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  refine (lintegral_mono_ae (g := fun z => ∫⁻ s in Icc (0 : ℝ) 1, ‖h‖ₑ *
    ‖fderiv ℝ k (z + s • h)‖ₑ) (ae_restrict_of_ae ?_)).trans ?_
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_submodule volume _ hs)]
      with z hz
    have hz' (s : ℝ) : z + s • h ≠ 0 := fun e => hz (Submodule.mem_span_singleton.mpr
      ⟨-s, by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left e).symm⟩)
    have hd (s : ℝ) : ContDiffAt ℝ 1 k (z + s • h) :=
      hk.contDiffAt (isOpen_compl_singleton.mem_nhds (hz' s))
    have h2 := eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (f := fun s : ℝ => k (z + s • h))
      (a := 0) (b := 1) (fun s _ => ((hd s).comp s (contDiffAt_const.add
        (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt) zero_le_one
    simp only [one_smul, zero_smul, add_zero] at h2
    refine h2.trans (lintegral_mono fun s => ?_)
    have h3 := ((hd s).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const h).const_add z)
    rw [one_smul] at h3
    beta_reduce
    rw [show deriv (fun s : ℝ => k (z + s • h)) s = _ from h3.deriv, mul_comm]
    exact ContinuousLinearMap.le_opENorm _ _
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold uncurry; fun_prop))]
  calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ‖h‖ₑ * ∫⁻ z in Metric.ball 0 (r + ‖h‖), ‖fderiv ℝ k z‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        refine mul_le_mul' le_rfl (wq_shift (fun z => ‖fderiv ℝ k z‖ₑ) ?_)
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    _ = _ := by simp

/-- translations of a function with a weak gradient -/
private theorem wq_weak (hN : 2 ≤ N) {g : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}
    (hg : IsWeakGradientOn univ g G)
    (r : ℝ) (h : ℝ^N) : ∫⁻ z in Metric.ball 0 r, ‖g (z + h) - g z‖ₑ ≤
      ‖h‖ₑ * ∫⁻ z in Metric.ball 0 (r + ‖h‖ + 1), ‖G z‖ₑ := by
  have hgl := locallyIntegrableOn_univ.mp hg.1
  have hGl := locallyIntegrableOn_univ.mp hg.2.1
  let φ (n : ℕ) : ContDiffBump (0 : ℝ^N) :=
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  let ψ (n : ℕ) : (ℝ^N) → ℝ := (φ n).normed volume
  let w (n : ℕ) : (ℝ^N) → ℝ := convolution g (ψ n) (.lsmul ℝ ℝ) volume
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n) := (φ n).contDiff_normed
  have hψ1 (n : ℕ) := (hψ n).of_le (m := 1) (by simp)
  have hψc (n : ℕ) : HasCompactSupport (ψ n) := (φ n).hasCompactSupport_normed
  have hw (n : ℕ) : ContDiff ℝ 1 (w n) :=
    (hψc n).contDiff_convolution_right (n := 1) _ hgl (hψ1 n)
  have hd (n : ℕ) (x : ℝ^N) : ‖fderiv ℝ (w n) x‖ₑ ≤ ∫⁻ y, ‖G y‖ₑ * ‖ψ n (x - y)‖ₑ := by
    refine ContinuousLinearMap.opENorm_le_bound _ fun v => ?_
    have h1 := (hψc n).hasFDerivAt_convolution_right (.lsmul ℝ ℝ) hgl (hψ1 n) x
    have h2 := hg.2.2 (fun y => ψ n (x - y)) ⟨(hψ n).comp (contDiff_const.sub contDiff_id),
      (hψc n).comp_homeomorph (Homeomorph.subLeft x)⟩ (subset_univ _) v
    have h3 (y : ℝ^N) : fderiv ℝ (fun y => ψ n (x - y)) y v = -fderiv ℝ (ψ n) (x - y) v := by
      have h4 := ((hψ1 n).differentiable one_ne_zero (x - y)).hasFDerivAt.comp y
        ((hasFDerivAt_id y).const_sub x)
      exact congr($(h4.fderiv) v).trans (by simp)
    simp only [setIntegral_univ, h3, mul_neg, integral_neg, neg_inj] at h2
    rw [h1.fderiv, convolution_precompR_apply _ hgl ((hψc n).fderiv ℝ)
      ((hψ1 n).continuous_fderiv one_ne_zero), convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [h2, ← lintegral_mul_const' _ _ eNorm_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
    rw [eNorm_mul, mul_right_comm]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
  have hb (n : ℕ) : ∫⁻ z in Metric.ball 0 r, ‖w n (z + h) - w n z‖ₑ ≤
      ‖h‖ₑ * ∫⁻ z in Metric.ball 0 (r + ‖h‖ + 1), ‖G z‖ₑ := by
    refine (wq_transl hN (hw n).contDiffOn r h).trans (mul_le_mul' le_rfl ?_)
    refine (setLIntegral_mono' (g := fun x => ∫⁻ y in Metric.ball 0 (r + ‖h‖ + 1),
      ‖G y‖ₑ * ‖ψ n (x - y)‖ₑ) measurableSet_ball fun x hx =>
        (hd n x).trans_eq (setLIntegral_eq_of_support_subset fun y hy => ?_).symm).trans ?_
    · have h1 : ψ n (x - y) ≠ 0 := fun h => hy (by simp [h])
      rw [← mem_support, (φ n).support_normed_eq] at h1
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
      have h3 := (mem_ball_zero_iff.mp h1).trans_le h2
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_sub_rev] at h3
      linarith [norm_sub_norm_le y x]
    rw [lintegral_lintegral_swap (hGl.aestronglyMeasurable.restrict.eNorm.comp_snd.mul
      ((hψ n).continuous.comp (continuous_fst.sub
        continuous_snd)).eNorm.measurable.aemeasurable)]
    refine lintegral_mono fun y => ?_
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    refine mul_le_of_le_one_right' ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_sub_right_eq_self (fun x => ‖ψ n x‖ₑ) y,
      ← ofReal_integral_norm_eq_lintegral_eNorm (φ n).integrable_normed]
    simp only [Real.norm_of_nonneg ((φ n).nonneg_normed _), (φ n).integral_normed,
      ENNReal.ofReal_one, le_refl]
  have ha : ∀ᵐ z, Tendsto (fun n => w n z) atTop (𝓝 (g z)) := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ)
      (K := 2) (l := atTop) tendsto_one_div_add_atTop_nhds_zero_nat
      (.of_forall fun n => le_of_eq (mul_div_cancel₀ _ two_ne_zero).symm) hgl] with z hz
    refine hz.congr fun n => ?_
    rw [convolution_eq_swap]
    exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  have ha' := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae ha
  calc _ ≤ ∫⁻ z in Metric.ball 0 r, liminf (fun n => ‖w n (z + h) - w n z‖ₑ) atTop := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [ha, ha'] with z h1 h2
        exact (h2.sub h1).eNorm.liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ z in Metric.ball 0 r, ‖w n (z + h) - w n z‖ₑ) atTop :=
        lintegral_liminf_le fun n => by
          have := (hw n).continuous
          fun_prop
    _ ≤ _ := (liminf_le_liminf (.of_forall hb)).trans (liminf_const _).le

/-- integrability on balls -/
private theorem wq_ball {F : Type*} [NormedAddCommGroup F] {g : (ℝ^N) → F}
    (hg : LocallyIntegrable g)
    (r : ℝ) : IntegrableOn g (Metric.ball 0 r) :=
  (hg.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall

/-- the Lipschitz bound from a translation estimate for the kernel -/
private theorem wq_lip (M : Model N) (hm : MeasurableSet M.Ω) {j : (ℝ^N) → ℝ^N}
    (hj : LocallyIntegrable j)
    {r : ℝ} (hr : M.Ω ⊆ Metric.ball 0 r) {C : ℝ≥0} (hC : ∀ h : ℝ^N, ‖h‖ ≤ 2 * r →
      ∫⁻ z in Metric.ball 0 (2 * r), ‖z‖ₑ * ‖j (z + h) - j z‖ₑ ≤ C * ‖h‖ₑ)
    {f : (ℝ^N) → ℝ} {K L : ℝ} (hK : ∀ x ∈ M.Ω, |f x| ≤ K)
    (hL : ∀ x ∈ M.Ω, ∀ y ∈ M.Ω, |f x - f y| ≤ L * ‖x - y‖) {x y : ℝ^N} (hx : x ∈ M.Ω)
    (hy : y ∈ M.Ω) : ‖(dc M j f x - f x • dc M j (fun _ => 1) x) -
      (dc M j f y - f y • dc M j (fun _ => 1) y)‖ ≤
        (C + ∫ z in Metric.ball 0 (2 * r), ‖j z‖) * (K + L) * ‖x - y‖ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK x hx)
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hL0 := (mul_nonneg_iff_of_pos_right hn).mp ((abs_nonneg _).trans (hL x hx y hy))
  have hB := wq_ball hj (2 * r)
  have hsub {a w : ℝ^N} (ha : a ∈ M.Ω) (hw : w ∈ M.Ω) : a - w ∈ Metric.ball 0 (2 * r) := by
    have h1 := mem_ball_zero_iff.mp (hr ha)
    have h2 := mem_ball_zero_iff.mp (hr hw)
    rw [mem_ball_zero_iff]
    linarith [norm_sub_le a w]
  have hmp (a : ℝ^N) := Measure.measurePreserving_sub_left (volume : Measure (ℝ^N)) a
  have hme (a : ℝ^N) := (Homeomorph.subLeft a).measurableEmbedding
  have i0 {a : ℝ^N} (ha : a ∈ M.Ω) : IntegrableOn (fun w => j (a - w)) M.Ω :=
    (((hmp a).integrableOn_comp_preimage (hme a)).mpr hB).mono_set fun w hw => hsub ha hw
  have hf : AEStronglyMeasurable f (volume.restrict M.Ω) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun a ha b hb => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hL a ha b hb).continuousOn.aestronglyMeasurable hm
  have i1 {a : ℝ^N} (ha : a ∈ M.Ω) : IntegrableOn (fun w => f w • j (a - w)) M.Ω :=
    (i0 ha).bdd_smul K hf ((ae_restrict_mem hm).mono hK)
  have i3 (c : ℝ) {a : ℝ^N} (ha : a ∈ M.Ω) : IntegrableOn (fun w => c • j (a - w)) M.Ω :=
    (i0 ha).smul c
  have i2 {a : ℝ^N} (ha : a ∈ M.Ω) :
      IntegrableOn (fun w => f w • j (a - w) - f x • j (a - w)) M.Ω := (i1 ha).sub (i3 _ ha)
  have e : (dc M j f x - f x • dc M j (fun _ => 1) x) -
      (dc M j f y - f y • dc M j (fun _ => 1) y) =
      (∫ w in M.Ω, (f w - f x) • (j (x - w) - j (y - w))) +
        (f y - f x) • ∫ w in M.Ω, j (y - w) := by
    have h1 (w : ℝ^N) : (f w - f x) • (j (x - w) - j (y - w)) =
        (f w • j (x - w) - f x • j (x - w)) - (f w • j (y - w) - f x • j (y - w)) := by module
    simp only [h1, dc, one_smul]
    rw [integral_sub (i2 hx) (i2 hy), integral_sub (i1 hx) (i3 _ hx),
      integral_sub (i1 hy) (i3 _ hy), integral_smul, integral_smul]
    module
  have b1 : ‖∫ w in M.Ω, (f w - f x) • (j (x - w) - j (y - w))‖ₑ ≤
      ENNReal.ofReal L * (C * ‖y - x‖ₑ) := by
    let g (z : ℝ^N) := ‖z‖ₑ * ‖j (z + (y - x)) - j z‖ₑ
    calc _ ≤ ∫⁻ w in M.Ω, ENNReal.ofReal L * g (x - w) := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono' hm fun w hw => ?_)
          simp only [g]
          rw [eNorm_smul, ← mul_assoc, show x - w + (y - x) = y - w by abel,
            eNorm_sub_rev (j (y - w))]
          gcongr
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hL0, norm_sub_rev x w]
          exact ENNReal.ofReal_le_ofReal (hL w hw x hx)
      _ = ENNReal.ofReal L * ∫⁻ w in M.Ω, g (x - w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (((lintegral_mono_set fun w hw => hsub hx hw).trans_eq
          ((hmp x).setLIntegral_comp_preimage_emb (hme x) g _)).trans
            (hC _ (mem_ball_zero_iff.mp (hsub hy hx)).le))
  have b1' := ENNReal.toReal_mono (by finiteness) b1
  rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL0,
    toReal_eNorm, ENNReal.coe_toReal, norm_sub_rev y x] at b1'
  have b2 : ‖∫ w in M.Ω, j (y - w)‖ ≤ ∫ z in Metric.ball 0 (2 * r), ‖j z‖ := by
    refine (norm_integral_le_integral_norm _).trans (Eq.trans_ge
      ((hmp y).setIntegral_preimage_emb (hme y) (fun z => ‖j z‖) _).symm ?_)
    exact setIntegral_mono_set (((hmp y).integrableOn_comp_preimage (hme y)).mpr hB).norm
      (ae_of_all _ fun _ => norm_nonneg _)
      (.of_forall fun w hw => hsub hy hw)
  have b3 : ‖f y - f x‖ ≤ L * ‖x - y‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hL x hx y hy
  have b4 := mul_le_mul b3 b2 (norm_nonneg _) (by positivity)
  have b5 : 0 ≤ (C + ∫ z in Metric.ball 0 (2 * r), ‖j z‖) * K * ‖x - y‖ := by positivity
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  linarith

/-- translations of a field with weakly differentiable components -/
private theorem wq_loc (hN : 2 ≤ N) {j : (ℝ^N) → ℝ^N} {H : (ℝ^N) → (ℝ^N) → ℝ^N}
    (hH : ∀ v, IsWeakGradientOn univ (fun x => ⟪j x, v⟫) (fun x => H x v)) (r : ℝ) :
    ∃ C : ℝ≥0, ∀ h : ℝ^N, ‖h‖ ≤ r →
      ∫⁻ z in Metric.ball 0 r, ‖z‖ₑ * ‖j (z + h) - j z‖ₑ ≤ C * ‖h‖ₑ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let I := ∑ i, ∫⁻ z in Metric.ball 0 (r + r + 1), ‖H z (b i)‖ₑ
  have hI : ENNReal.ofReal r * I ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr fun i _ =>
      (wq_ball (locallyIntegrableOn_univ.mp (hH (b i)).2.1) _).2.ne)
  refine ⟨(ENNReal.ofReal r * I).toNNReal, fun h hh => ?_⟩
  rw [ENNReal.coe_toNNReal hI]
  refine (setLIntegral_mono' (g := fun z => ENNReal.ofReal r *
    ∑ i, ‖⟪j (z + h), b i⟫ - ⟪j z, b i⟫‖ₑ) measurableSet_ball fun z hz =>
      mul_le_mul' ?_ ?_).trans ?_
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hz).le
  · conv_lhs => rw [← b.sum_repr' (j (z + h) - j z)]
    refine (eNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have h1 : ‖b i‖ₑ = 1 := by rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one]
    rw [eNorm_smul, h1, mul_one, real_inner_comm, inner_sub_left]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum', mul_assoc,
    Finset.sum_mul]
  · refine mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => (wq_weak hN (hH (b i)) r h).trans ?_)
    rw [mul_comm]
    exact mul_le_mul' (lintegral_mono_set (Metric.ball_subset_ball (by linarith))) le_rfl
  · intro i _
    have h1 := (locallyIntegrableOn_univ.mp (hH (b i)).1).aestronglyMeasurable
    exact ((h1.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume h).quasiMeasurePreserving).sub h1).eNorm.restrict

/-- a bound of the derivative, integrated along rays -/
private theorem wq_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (ℝ^N) → F}
    (hf : ∀ x : ℝ^N, x ≠ 0 → DifferentiableAt ℝ f x) {m : ℕ} {C ρ A : ℝ}
    (hρ : 0 < ρ) (hC : ∀ x : ℝ^N, x ≠ 0 → ‖fderiv ℝ f x‖ * ‖x‖ ^ (m + 2) ≤ C)
    (hA : ∀ x : ℝ^N, ‖x‖ = ρ → ‖f x‖ ≤ A) (x : ℝ^N) (hx : x ≠ 0) (hxρ : ‖x‖ ≤ ρ) :
    ‖f x‖ * ‖x‖ ^ (m + 1) ≤ A * ρ ^ (m + 1) + C := by
  have hr := norm_pos_iff.mpr hx
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC x hx)
  have hq : 0 < ‖x‖ / ρ := by positivity
  have hq1 : ‖x‖ / ρ ≤ 1 := (div_le_one hρ).mpr hxρ
  have hn (u : ℝ) (hu : 0 < u) : ‖u⁻¹ • x‖ = u⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h0 (u : ℝ) (hu : u ∈ Icc (‖x‖ / ρ) 1) : u⁻¹ • x ≠ 0 :=
    smul_ne_zero (inv_ne_zero (hq.trans_le hu.1).ne') hx
  have h1 := (convex_Icc (‖x‖ / ρ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => f (u⁻¹ • x)) (C := C / ‖x‖ ^ (m + 1))
    (fun u hu => ((hf _ (h0 u hu)).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_inv
      (hq.trans_le hu.1).ne').smul_const x)).hasDerivWithinAt) (fun u hu => by
        have hu0 : 0 < u := hq.trans_le hu.1
        refine (ContinuousLinearMap.le_opNorm _ _).trans ((le_div_iff₀ (by positivity)).mpr ?_)
        rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
        calc _ = ‖fderiv ℝ f (u⁻¹ • x)‖ * ‖u⁻¹ • x‖ ^ (m + 2) * u ^ m := by
              rw [hn u hu0, mul_pow, inv_pow]
              generalize ‖fderiv ℝ f (u⁻¹ • x)‖ = q
              field_simp
              ring
          _ ≤ C * 1 := mul_le_mul (hC _ (h0 u hu)) (pow_le_one₀ hu0.le hu.2) (by positivity) hC0
          _ = C := mul_one C) ⟨le_rfl, hq1⟩ ⟨hq1, le_rfl⟩
  have h2 := hA ((‖x‖ / ρ)⁻¹ • x) (by
    rw [hn _ hq]
    field_simp)
  have h5 := mul_le_of_le_one_right (a := C / ‖x‖ ^ (m + 1)) (by positivity)
    (show ‖(1 : ℝ) - ‖x‖ / ρ‖ ≤ 1 by rw [Real.norm_of_nonneg (by linarith)]; linarith)
  simp only [inv_one, one_smul] at h1
  calc _ ≤ (A + C / ‖x‖ ^ (m + 1)) * ‖x‖ ^ (m + 1) := by
        gcongr
        linarith [norm_sub_norm_le (f x) (f ((‖x‖ / ρ)⁻¹ • x))]
    _ = A * ‖x‖ ^ (m + 1) + C := by field_simp
    _ ≤ _ := by
        have := (norm_nonneg _).trans h2
        gcongr

/-- the classical gradient off the origin is a weak gradient -/
private theorem wq_classical {J : (ℝ^N) → ℝ} {D : (ℝ^N) → ℝ^N} (hne : ∀ᵐ x : ℝ^N, x ≠ 0)
    (hJ : ContDiffOn ℝ 3 J {0}ᶜ) (hD : IsWeakGradientOn univ J D) :
    IsWeakGradientOn univ J (gradient J) := by
  have ho : IsOpen ({0}ᶜ : Set (ℝ^N)) := isOpen_compl_singleton
  have hJl := locallyIntegrableOn_univ.mp hD.1
  have hDl := locallyIntegrableOn_univ.mp hD.2.1
  have hat (x : ℝ^N) (hx : x ≠ 0) : ContDiffAt ℝ 3 J x := hJ.contDiffAt (ho.mem_nhds hx)
  have hc : ContinuousOn (gradient J) {0}ᶜ := fun x hx =>
    ((InnerProductSpace.toDual ℝ (ℝ^N)).symm.continuous.continuousAt.comp
      ((hat x hx).fderiv_right (m := 2) (by norm_num)).continuousAt).continuousWithinAt
  have key : D =ᵐ[volume] gradient J := by
    have h0 := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (f := fun x => D x - gradient J x) ((hDl.locallyIntegrableOn _).sub
        (hc.locallyIntegrableOn ho.measurableSet)) fun ψ q1 q2 q3 => ext_inner_left ℝ fun v => ?_
    · filter_upwards [h0, hne] with x hx hx0
      exact sub_eq_zero.mp (hx hx0)
    have i1 := hDl.integrable_smul_left_of_hasCompactSupport q1.continuous q2
    have i2 : Integrable fun x => ψ x • gradient J x :=
      (integrableOn_iff_integrable_of_support_subset fun x hx =>
        subset_tsupport ψ (left_ne_zero_of_smul hx)).mp
          ((q1.continuous.continuousOn.smul (hc.mono q3)).integrableOn_compact q2)
    have e0 (x : ℝ^N) : ψ x * fderiv ℝ J x v = ⟪v, ψ x • gradient J x⟫ := by
      rw [inner_smul_right, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    have e1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ) (g := J)
      (v := v) (hJl.integrable_smul_left_of_hasCompactSupport ((q1.continuous_fderiv
        (by simp)).clm_apply continuous_const) (q2.fderiv_apply (𝕜 := ℝ) v))
      (by simpa only [e0] using i2.const_inner v)
      (hJl.integrable_smul_left_of_hasCompactSupport q1.continuous q2)
      (fun x _ => q1.differentiable (by simp) x)
      fun x hx => (hat x (q3 hx)).differentiableAt (by norm_num)
    have e2 := hD.2.2 ψ ⟨q1, q2⟩ (subset_univ _) v
    have e3 (x : ℝ^N) : ⟪D x, v⟫ * ψ x = ⟪v, ψ x • D x⟫ := by
      rw [inner_smul_right, real_inner_comm, mul_comm]
    simp only [setIntegral_univ, mul_comm (J _), e3, integral_inner i1] at e2
    simp only [e0, integral_inner i2] at e1
    simp only [smul_sub]
    rw [integral_sub i1 i2, inner_sub_right, inner_zero_right]
    linarith
  exact ⟨hD.1, locallyIntegrableOn_univ.mpr (hDl.congr key), fun ψ hψ hs v =>
    (hD.2.2 ψ hψ hs v).trans (congrArg _ (integral_congr_ae ((ae_restrict_of_ae key).mono
      fun x hx => by beta_reduce; rw [hx])))⟩

/-- the derivative of `‖z‖ • f z` -/
private theorem wq_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (ℝ^N) → F}
    {x : ℝ^N}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun z => ‖z‖ • f z) x‖ ≤ ‖f x‖ + ‖x‖ * ‖fderiv ℝ f x‖ := by
  have : Nontrivial (ℝ^N) := ⟨x, 0, hx⟩
  have h := (contDiffAt_norm ℝ hx (n := 1)).differentiableAt one_ne_zero
  rw [show fderiv ℝ (fun z => ‖z‖ • f z) x = _ from (h.hasFDerivAt.smul hf.hasFDerivAt).fderiv]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_norm, ContinuousLinearMap.norm_smulRight_apply, norm_fderiv_norm h, one_mul,
    add_comm]

/-- translations of the gradient of an admissible kernel -/
private theorem wq_adm (hN : 2 ≤ N) {J : (ℝ^N) → ℝ} (h : Model.IsAdmissibleKernel J) {r : ℝ}
    (hr : 0 < r) : IsWeakGradientOn univ J (gradient J) ∧ ∃ C : ℝ≥0, ∀ h : ℝ^N, ‖h‖ ≤ r →
      ∫⁻ z in Metric.ball 0 r, ‖z‖ₑ * ‖gradient J (z + h) - gradient J z‖ₑ ≤ C * ‖h‖ₑ := by
  obtain ⟨⟨D, hD⟩, hJ, _, -, -, -, C, -, h3⟩ := h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hN)
  have hne : ∀ᵐ x : ℝ^(m + 1), x ≠ 0 := by simp [ae_iff]
  have hF (x : ℝ^(m + 1)) (hx : x ≠ 0) : ContDiffAt ℝ 2 (fderiv ℝ J) x :=
    (hJ.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).fderiv_right (by norm_num)
  have hF' (x : ℝ^(m + 1)) (hx : x ≠ 0) := (hF x hx).fderiv_right (m := 1) (by norm_num)
  have hw := wq_classical hne hJ hD
  have hjl := (wq_ball (locallyIntegrableOn_univ.mp hw.2.1) (r + r)).congr'
    (measurable_fderiv ℝ J).aestronglyMeasurable
    (ae_of_all _ fun a => LinearIsometryEquiv.norm_map _ (fderiv ℝ J a))
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℝ^(m + 1)) (r + r)).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ J)) fun x hx => (hF' x (norm_pos_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hx]
      positivity))).continuousAt.continuousWithinAt
  have h2 := wq_radial (fun x hx => (hF' x hx).differentiableAt one_ne_zero) (m := m) (C := C)
    (ρ := r + r) (by positivity) (fun x hx => by
      have h4 : ‖iteratedFDeriv ℝ (1 + 1 + 1) J x‖ ≤ _ := h3 x hx
      have h0 := norm_pos_iff.mpr hx
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
      rw [Real.rpow_neg h0.le, ← Nat.cast_add_one, Real.rpow_natCast]
      field_simp) fun x hx => hA x (mem_sphere_zero_iff_norm.mpr hx)
  set B := A * (r + r) ^ (m + 1) + C
  let k : (ℝ^(m + 1)) → (ℝ^(m + 1)) →L[ℝ] ℝ := fun z => ‖z‖ • fderiv ℝ J z
  have hk : ContDiffOn ℝ 1 k {0}ᶜ := fun x hx =>
    ((contDiffAt_norm ℝ hx).smul ((hF x hx).of_le (by norm_num))).contDiffWithinAt
  have hi : IntegrableOn (fun x : ℝ^(m + 1) => (‖x‖ ^ m)⁻¹) (Metric.ball 0 (r + r)) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => (y ^ m)⁻¹)]
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun (fun y hy => ?_)
      measurableSet_Ioo
    simp [mul_inv_cancel₀ (pow_pos hy.1 m).ne']
  let I₂ := ∫⁻ z in Metric.ball 0 (r + r), ‖fderiv ℝ k z‖ₑ
  have hI₂ : I₂ ≠ ⊤ := by
    refine ((lintegral_mono_ae ?_).trans_lt (hjl.norm.add (hi.const_mul |B|)).2).ne
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_ball] with x hx hx'
    have h0 := norm_pos_iff.mpr hx
    refine eNorm_le_iff_norm_le.mpr (((wq_norm hx ((hF x hx).differentiableAt
      two_ne_zero)).trans (add_le_add le_rfl ?_)).trans (le_abs_self _))
    beta_reduce
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((h2 x hx (mem_ball_zero_iff.mp hx').le).trans (le_abs_self B))
    ring
  refine ⟨hw, (I₂ + ∫⁻ z in Metric.ball 0 (r + r), ‖fderiv ℝ J z‖ₑ).toNNReal, fun h hh => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hI₂, hjl.2.ne⟩)]
  refine (lintegral_mono (g := fun z => ‖k (z + h) - k z‖ₑ + ‖h‖ₑ * ‖fderiv ℝ J (z + h)‖ₑ)
    fun z => ?_).trans ?_
  · have h1 : ‖gradient J (z + h) - gradient J z‖ₑ = ‖fderiv ℝ J (z + h) - fderiv ℝ J z‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, gradient, gradient, ← map_sub,
        LinearIsometryEquiv.norm_map]
    have h4 : ‖z‖ • (fderiv ℝ J (z + h) - fderiv ℝ J z) =
        (k (z + h) - k z) - (‖z + h‖ - ‖z‖) • fderiv ℝ J (z + h) := by
      simp only [k]
      module
    beta_reduce
    rw [h1, ← eNorm_norm z, ← eNorm_smul, h4]
    refine eNorm_sub_le.trans (add_le_add le_rfl ?_)
    rw [eNorm_smul]
    refine mul_le_mul' (eNorm_le_iff_norm_le.mpr ?_) le_rfl
    exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [add_sub_cancel_left])
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ eNorm_ne_top, mul_comm (_ + _),
    mul_add]
  exact add_le_add ((wq_transl hN hk r h).trans (mul_le_mul' le_rfl
    (lintegral_mono_set (Metric.ball_subset_ball (by linarith)))))
      (mul_le_mul' le_rfl (wq_shift (fun z => ‖fderiv ℝ J z‖ₑ) hh))

/-- Lipschitz bound for the commutator of `∇J ∗` and a Lipschitz function. -/
private theorem kr_lip (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) : ∃ (j : (ℝ^N) → ℝ^N) (C : ℝ),
    0 ≤ C ∧ IsWeakGradientOn univ M.J j ∧
    ∀ (f : (ℝ^N) → ℝ) (K L : ℝ), (∀ x ∈ M.Ω, |f x| ≤ K) →
      (∀ x ∈ M.Ω, ∀ y ∈ M.Ω, |f x - f y| ≤ L * ‖x - y‖) → ∀ x ∈ M.Ω, ∀ y ∈ M.Ω,
        ‖(dc M j f x - f x • dc M j (fun _ => 1) x) -
          (dc M j f y - f y • dc M j (fun _ => 1) y)‖ ≤ C * (K + L) * ‖x - y‖ := by
  have hN : 2 ≤ N := by rcases hS.hN with h | h <;> omega
  obtain ⟨-, hb, hρ, hΩ, -⟩ := hS.hΩ
  have hm : MeasurableSet M.Ω :=
    hΩ ▸ (isOpen_lt hρ.continuous continuous_const).measurableSet
  obtain ⟨r, hr, hsub⟩ := hb.subset_ball_lt 0 0
  obtain ⟨j, hj, C, hC⟩ : ∃ j, IsWeakGradientOn univ M.J j ∧ ∃ C : ℝ≥0, ∀ h : ℝ^N, ‖h‖ ≤ 2 * r →
      ∫⁻ z in Metric.ball 0 (2 * r), ‖z‖ₑ * ‖j (z + h) - j z‖ₑ ≤ C * ‖h‖ₑ := by
    rcases hS.hB1 with ⟨j, H, hj, hH⟩ | h
    · exact ⟨j, hj, wq_loc hN hH _⟩
    · exact ⟨_, wq_adm hN h (by positivity)⟩
  exact ⟨j, C + ∫ z in Metric.ball 0 (2 * r), ‖j z‖, by positivity, hj,
    fun f K L hK hL x hx y hy => wq_lip M hm (locallyIntegrableOn_univ.mp hj.2.1) hsub hC hK hL
      hx hy⟩

section

section

open Metric ENNReal
open ContinuousLinearMap (lsmul map_sub₂ integral_apply)

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z]

local notation h:67 " ⋆[" L "] " g:66 => convolution h g L volume
local notation "𝔹" => Metric.ball 0
local notation "𝔻" => closedBall 0
local notation "𝕣" => ENNReal.ofReal
local notation "𝕞" => ContinuousLinearMap.mul ℝ ℝ
local notation "𝕧" => Measure.restrict volume

variable {Ω : Set (ℝ^N)} {K R : ℝ}

/-- bounded measurable functions supported in a ball -/
private structure WoG (g : (ℝ^N) → Y) (K R : ℝ) : Prop where
  m : AEStronglyMeasurable g
  b : ∀ᵐ x, ‖g x‖ ≤ K
  s : ∀ x, x ∉ 𝔹 R → g x = 0
  K0 : 0 ≤ K

private theorem WoG.int {g : (ℝ^N) → Y} (hg : WoG g K R) : Integrable g :=
  (integrableOn_iff_integrable_of_support_subset
    fun x hx => by_contra fun h => hx (hg.s x h)).1
    (Measure.integrableOn_of_bounded (measure_ball_lt_top (x := 0) (r := R)).ne hg.m
      (ae_restrict_of_ae hg.b))

private theorem WoG.cs {g : (ℝ^N) → Y} (hg : WoG g K R) : HasCompactSupport g :=
  .of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx =>
    ball_subset_closedBall (by_contra fun h => hx (hg.s x h))

private theorem wo_wog (hm : MeasurableSet Ω) (hR : Ω ⊆ 𝔹 R) {f : (ℝ^N) → Y}
    (hf : AEStronglyMeasurable f (𝕧 Ω)) (hb : ∀ᵐ x ∂𝕧 Ω, ‖f x‖ ≤ K) :
    WoG (Ω.indicator f) |K| R := by
  refine ⟨(aestronglyMeasurable_indicator_iff hm).2 hf, ?_,
    fun x hx => indicator_of_notMem (fun h => hx (hR h)) _, abs_nonneg K⟩
  filter_upwards [(ae_restrict_iff' hm).1 hb] with x hx
  by_cases h : x ∈ Ω
  · simpa [h] using (hx h).trans (le_abs_self K)
  · simp [h]

/-- the integral of `‖h‖` over a ball -/
private noncomputable def woA (h : (ℝ^N) → X) (R : ℝ) : ℝ≥0∞ := ∫⁻ y in 𝔻 (2 * R), ‖h y‖ₑ

private theorem wo_qmp (Ω : Set (ℝ^N)) : QuasiMeasurePreserving (fun w : (ℝ^N) × ℝ^N => w.1 - w.2)
    ((𝕧 Ω).prod (𝕧 Ω)) volume :=
  (quasiMeasurePreserving_sub volume (𝕧 Ω)).mono_left
    (Measure.restrict_le_self.absolutelyContinuous.prod .rfl)

section

variable {h : (ℝ^N) → X} (hh : LocallyIntegrable h) (hm : MeasurableSet Ω) (hR : Ω ⊆ 𝔻 R)

include hh in
private theorem wo_A : woA h R ≠ ⊤ := (hh.integrableOn_isCompact (isCompact_closedBall _ _)).2.ne

include hm hR

private theorem wo_mass (h : (ℝ^N) → X) {x : ℝ^N} (hx : x ∈ 𝔻 R) : ∫⁻ y in Ω, ‖h
    (x - y)‖ₑ ≤ woA h R ∧
    ∫⁻ y in Ω, ‖h (y - x)‖ₑ ≤ woA h R := by
  set F := (𝔻 (2 * R)).indicator fun y => ‖h y‖ₑ
  have hF : ∫⁻ y, F y = woA h R := lintegral_indicator measurableSet_closedBall _
  have hy (s y : ℝ^N) (h1 : y ∈ Ω) (hs : ‖s‖ ≤ ‖x‖ + ‖y‖) : ‖h s‖ₑ ≤ F s := by
    have h2 := hR h1
    refine (indicator_of_mem (?_ : s ∈ 𝔻 (2 * R)) fun y => ‖h y‖ₑ).ge
    simp at hx h2 ⊢
    linarith
  exact ⟨((setLIntegral_mono' hm fun y h1 => hy _ y h1 (norm_sub_le _ _)).trans
      (setLIntegral_le_lintegral _ _)).trans_eq ((lintegral_sub_left_eq_self F x).trans hF),
    ((setLIntegral_mono' hm fun y h1 => hy _ y h1 (norm_sub_rev x y ▸ norm_sub_le _ _)).trans
      (setLIntegral_le_lintegral _ _)).trans_eq ((lintegral_sub_right_eq_self F x).trans hF)⟩

include hh

private theorem wo_intO {x : ℝ^N} (hx : x ∈ 𝔻 R) : Integrable (fun y => h (x - y)) (𝕧 Ω) :=
  ⟨(hh.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_left volume x)).restrict,
    (wo_mass hm hR h hx).1.trans_lt (wo_A hh).lt_top⟩

private theorem wo_schur1 {q : ℝ} (hq : 1 ≤ q) {f : (ℝ^N) → ℝ≥0∞} (hf : AEMeasurable f (𝕧 Ω)) :
    ∫⁻ x in Ω, (∫⁻ y in Ω, ‖h (x - y)‖ₑ * f y) ^ q ≤ woA h R ^ q * ∫⁻ y in Ω, f y ^ q := by
  have hA := wo_A hh (R := R)
  have hq0 : 0 < q := by linarith
  have h1 : 0 ≤ 1 - 1 / q := sub_nonneg.2 ((div_le_one hq0).2 hq)
  have h2 : 0 ≤ 1 / q := by positivity
  have hk := (hh.aestronglyMeasurable.comp_quasiMeasurePreserving (wo_qmp Ω)).eNorm
  have e (a b : ℝ≥0∞) : a ^ (1 - 1 / q) * (a * b ^ q) ^ (1 / q) = a * b := by
    rw [mul_rpow_of_nonneg _ _ h2, ← mul_assoc, ← rpow_add_of_nonneg _ _ h1 h2, sub_add_cancel,
      rpow_one, ← rpow_mul, mul_one_div_cancel hq0.ne', rpow_one]
  calc _ ≤ ∫⁻ x in Ω, woA h R ^ (q - 1) * ∫⁻ y in Ω, ‖h (x - y)‖ₑ * f y ^ q := by
        refine setLIntegral_mono' hm fun x hx => ?_
        have i := (wo_intO hh hm hR (hR hx)).1.eNorm
        have H := lintegral_mul_norm_pow_le i (i.mul (hf.pow_const q)) h1 h2 (by ring)
        simp only [Pi.mul_apply, e] at H
        refine (rpow_le_rpow H hq0.le).trans ?_
        rw [mul_rpow_of_nonneg _ _ hq0.le, ← rpow_mul, ← rpow_mul, one_div_mul_cancel hq0.ne',
          rpow_one, sub_mul, one_div_mul_cancel hq0.ne', one_mul]
        gcongr
        exact (wo_mass hm hR h (hR hx)).1
    _ = woA h R ^ (q - 1) * ∫⁻ y in Ω, ∫⁻ x in Ω, ‖h (x - y)‖ₑ * f y ^ q := by
        rw [lintegral_const_mul' _ _ (rpow_ne_top_of_nonneg (by linarith) hA),
          lintegral_lintegral_swap (hk.mul (hf.pow_const q).comp_snd)]
    _ ≤ woA h R ^ (q - 1) * ∫⁻ y in Ω, woA h R * f y ^ q :=
        mul_le_mul' le_rfl (setLIntegral_mono' hm fun y hy =>
          (lintegral_mul_const'' _ (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume y).quasiMeasurePreserving).restrict.eNorm).trans_le
              (mul_le_mul' (wo_mass hm hR h (hR hy)).2 le_rfl))
    _ = _ := by
        rw [lintegral_const_mul' _ _ hA, ← mul_assoc]
        nth_rw 2 [← rpow_one (woA h R)]
        rw [← rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] {L : X →L[ℝ] Y →L[ℝ] Z}
  (hL : ∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖) {C : ℝ} (hC : woA h R ≤ 𝕣 C)

include hL hC

private theorem wo_bd (h0 : 0 ≤ C) {x : ℝ^N} (hx : x ∈ 𝔻 R) {f : (ℝ^N) → Y} (hK : 0 ≤ K)
    (hf : ∀ᵐ y ∂𝕧 Ω, ‖f y‖ ≤ K) : ‖∫ y in Ω, L (h (x - y)) (f y)‖ ≤ C * K := by
  have hi := wo_intO hh hm hR hx
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const K) ?_).trans ?_
  · filter_upwards [hf] with y hy
    exact (hL _ _).trans (by gcongr)
  · rw [integral_mul_const, integral_norm_eq_lintegral_eNorm hi.1]
    gcongr
    exact toReal_le_of_le_ofReal h0 ((wo_mass hm hR h hx).1.trans hC)

private theorem wo_schur {τ : Measure ℝ} [SFinite τ] {q : ℝ} (hq : 1 ≤ q) {g : ℝ → (ℝ^N) → Y}
    (hg : MemLp (uncurry g) (𝕣 q) (τ.prod (𝕧 Ω))) :
    let F := fun z : ℝ × ℝ^N => ∫ y in Ω, L (h (z.2 - y)) (g z.1 y)
    let ν := τ.prod (𝕧 Ω)
    (∀ᵐ z ∂ν, Integrable (fun y => L (h (z.2 - y)) (g z.1 y)) (𝕧 Ω)) ∧
      MemLp F (𝕣 q) ν ∧ eLpNorm F (𝕣 q) ν ≤ 𝕣 C * eLpNorm (uncurry g) (𝕣 q) ν := by
  intro F ν
  set μ := 𝕧 Ω
  have hq0 : 0 < q := by linarith
  have hq' := (ofReal_pos.2 hq0).ne'
  have ht {a : ℝ} : 𝕣 a ≠ ⊤ := ofReal_ne_top
  have hgm := hg.aestronglyMeasurable
  have a1 := hh.aestronglyMeasurable.comp_quasiMeasurePreserving ((wo_qmp Ω).comp
    ((Measure.quasiMeasurePreserving_snd (μ := τ) (ν := μ)).prodMap (.id μ)))
  have a2 := hgm.comp_quasiMeasurePreserving
    ((Measure.quasiMeasurePreserving_fst (μ := τ) (ν := μ)).prodMap (.id μ))
  have hH : AEStronglyMeasurable (fun w : (ℝ × ℝ^N) × ℝ^N => L (h (w.1.2 - w.2)) (g w.1.1 w.2))
    (ν.prod μ) := L.aestronglyMeasurable_comp₂ a1 a2
  set S : ℝ × (ℝ^N) → ℝ≥0∞ := fun z => ∫⁻ y, ‖h (z.2 - y)‖ₑ * ‖g z.1 y‖ₑ ∂μ
  have hS : ∫⁻ z, S z ^ q ∂ν ≤ 𝕣 C ^ q * ∫⁻ z, ‖uncurry g z‖ₑ ^ q ∂ν := by
    rw [lintegral_prod _ (hgm.eNorm.pow_const q),
      ← lintegral_const_mul' _ _ (rpow_ne_top_of_nonneg hq0.le ht)]
    refine (lintegral_prod_le _).trans (lintegral_mono_ae ?_)
    filter_upwards [hgm.prodMk_left] with t ht
    exact (wo_schur1 hh hm hR hq ht.eNorm).trans (by gcongr)
  have hp (z : ℝ × ℝ^N) : ∫⁻ y, ‖L (h (z.2 - y)) (g z.1 y)‖ₑ ∂μ ≤ S z := by
    refine lintegral_mono fun y => ?_
    simp only [← ofReal_norm, ← ofReal_mul (norm_nonneg _)]
    exact ofReal_le_ofReal (hL _ _)
  have hle : eLpNorm F (𝕣 q) ν ≤ 𝕣 C * eLpNorm (uncurry g) (𝕣 q) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq' ht,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq' ht, toReal_ofReal hq0.le]
    · refine (rpow_le_rpow ((lintegral_mono fun z => rpow_le_rpow
        ((eNorm_integral_le_lintegral_eNorm _).trans (hp z)) hq0.le).trans hS)
          (by positivity)).trans_eq ?_
      rw [mul_rpow_of_nonneg _ _ (by positivity), ← rpow_mul,
        mul_one_div_cancel hq0.ne', rpow_one]
    exacts [hgm, hH.integral_prod_right']
  refine ⟨?_, hle.trans_lt (mul_lt_top ht.lt_top hg), hle⟩
  have h1 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq' ht hg
  rw [toReal_ofReal hq0.le] at h1
  filter_upwards [ae_lt_top' ((a1.eNorm.mul a2.eNorm).lintegral_prod_right'.pow_const q)
    (hS.trans_lt (mul_lt_top (rpow_lt_top_of_nonneg hq0.le ht) h1)).ne,
    hH.prodMk_left] with z hz hz'
  exact ⟨hz', (hp z).trans_lt ((rpow_lt_top_iff_of_pos hq0).1 hz)⟩

end

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]

/-- bump functions at `0` with radii `1 / (n + 1)` -/
private noncomputable def woB (N n : ℕ) : ContDiffBump (0 : ℝ^N) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by gcongr; linarith⟩

/-- mollification -/
private noncomputable def woM (n : ℕ) (g : (ℝ^N) → Y) : (ℝ^N) → Y :=
    (woB N n).normed volume ⋆[.lsmul ℝ ℝ] g

section

variable {h : (ℝ^N) → X} (hh : LocallyIntegrable h) {g : (ℝ^N) → Y} (hg : WoG g K R)

include hh hg

private theorem wo_int (L : X →L[ℝ] Y →L[ℝ] Z) (x : ℝ^N) :
    Integrable fun y => L (h (x - y)) (g y) := by
  have i := wo_intO hh measurableSet_closedBall subset_rfl (x := x) (R := max R ‖x‖) (by simp)
  refine (integrableOn_iff_integrable_of_support_subset (s := 𝔻 (max R ‖x‖)) fun y hy => ?_).1
    (L.integrable_of_bilin_of_bdd_right K i hg.m.restrict (ae_restrict_of_ae hg.b))
  by_contra h
  exact hy (by simp [hg.s y fun h' => h (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (le_max_left _ _)) h')])

private theorem wo_cont {L : X →L[ℝ] Y →L[ℝ] Z} (hL : ∀ a b, ‖L a b‖ ≤ ‖a‖ * ‖b‖) :
    Continuous (h ⋆[L] g) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ContinuousOn.continuousAt (s := 𝔹 (‖x₀‖ + 1))
    (continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_)
    (isOpen_ball.mem_nhds (by simp))
  obtain ⟨ε, hε, hu⟩ := mem_uniformity_dist.1 hu
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε K
  have h1 : Integrable ((𝔻 (‖x₀‖ + 1 + R)).indicator h) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (hh.integrableOn_isCompact (isCompact_closedBall _ _))
  obtain ⟨k, hkc, hk, hkk, hki⟩ := h1.exists_hasCompactSupport_integral_sub_le hδ
  refine ⟨k ⋆[L] g, (hkc.continuous_convolution_left L hkk hg.int.locallyIntegrable).continuousOn,
    fun x hx => hu ?_⟩
  rw [dist_eq_norm, convolution_eq_swap, convolution_eq_swap,
    ← integral_sub (wo_int hh hg L x) (wo_int hki.locallyIntegrable hg L x)]
  refine (norm_integral_le_of_norm_le
    (((h1.sub hki).comp_sub_left x).norm.const_mul K) ?_).trans_lt ?_
  · filter_upwards [hg.b] with y hy
    by_cases hy' : y ∈ 𝔹 R
    · rw [← map_sub₂, mul_comm, Pi.sub_apply, indicator_of_mem]
      · exact (hL _ _).trans (by gcongr)
      · simp at hx hy' ⊢
        linarith [norm_sub_le x y]
    · simp only [hg.s y hy', map_zero, sub_self, norm_zero]
      exact mul_nonneg hg.K0 (norm_nonneg _)
  · rw [integral_const_mul, integral_sub_left_eq_self (fun y => ‖(_ - k) y‖) volume x]
    exact (mul_le_mul_of_nonneg_left hk hg.K0).trans_lt hδε

private theorem wo_as [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z] (L : X →L[ℝ] Y →L[ℝ] Z)
    (S : X →L[ℝ] ℝ →L[ℝ] X) (hS : ∀ a r, S a r = r • a) (n : ℕ) :
    (h ⋆[S] (woB N n).normed volume) ⋆[L] g = h ⋆[L] woM n g ∧
      (h ⋆[S] (woB N n).normed volume) ⋆[L] g = woM n (h ⋆[L] g) := by
  have s : Continuous ((woB N n).normed volume) := (woB N n).continuous_normed
  have c := (woB N n).hasCompactSupport_normed (μ := volume)
  have i := hg.int.norm.locallyIntegrable
  have hn : LocallyIntegrable fun x => ‖h x‖ := fun y => (hh y).norm
  have gn : WoG (fun x => ‖g x‖) K R := ⟨hg.m.norm, by simpa using hg.b,
    fun x hx => by simp [hg.s x hx], hg.K0⟩
  obtain rfl : S = (lsmul ℝ ℝ).flip := by ext; simp [hS]
  refine ⟨funext fun x => convolution_assoc _ L L (.lsmul ℝ ℝ) (fun a b c => by simp)
    hh.aestronglyMeasurable s.aestronglyMeasurable hg.m
    (.of_forall fun y => c.convolutionExists_right _ hh s y)
    (.of_forall fun y => c.norm.convolutionExists_left _ s.norm i y)
    ((c.norm.convolution _ hg.cs.norm).convolutionExists_right _ hn
      (c.norm.continuous_convolution_left _ s.norm i) x), ?_⟩
  rw [convolution_flip]
  exact funext fun x => convolution_assoc _ L (.lsmul ℝ ℝ) L (fun a b c => by simp)
    s.aestronglyMeasurable hh.aestronglyMeasurable hg.m
    (.of_forall fun y => c.convolutionExists_left _ s hh y)
    (.of_forall fun y => convolutionExistsAt_iff_integrable_swap.2 (wo_int hn gn 𝕞 y))
    (c.norm.convolutionExists_left _ s.norm (wo_cont hn gn (L := 𝕞) (by simp)).locallyIntegrable x)

end

private theorem wo_lu [CompleteSpace Y] {u : (ℝ^N) → Y} (hu : Continuous u) :
    TendstoLocallyUniformlyOn (fun n => woM n u) u atTop univ :=
  tendstoLocallyUniformlyOn_univ.2 (tendstoLocallyUniformly_iff_forall_tendsto.2 fun x =>
    (((hu.tendsto x).comp tendsto_snd).prodMk_nhds (ContDiffBump.convolution_tendsto_right
      (φ := fun i : ℕ × ℝ^N => woB N i.1) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
      (.of_forall fun _ => hu.aestronglyMeasurable) ((hu.tendsto x).comp tendsto_snd)
      tendsto_snd)).mono_right (nhds_le_uniformity _))

private theorem wo_ind (hm : MeasurableSet Ω) (L : X →L[ℝ] Y →L[ℝ] Z) (h : (ℝ^N) → X)
    (f : (ℝ^N) → Y)
    (x : ℝ^N) : ∫ y in Ω, L (h (x - y)) (f y) = (h ⋆[L] Ω.indicator f) x := by
  rw [convolution_eq_swap, ← integral_indicator hm]
  congr 1 with y
  by_cases hy : y ∈ Ω <;> simp [hy]

/-- scalar multiplication with the scalar on the right -/
private noncomputable abbrev woL (N : ℕ) : (ℝ^N) →L[ℝ] ℝ →L[ℝ] ℝ^N := (lsmul ℝ ℝ).flip

private theorem wo_m (a b : ℝ) : ‖𝕞 a b‖ ≤ ‖a‖ * ‖b‖ := by simp

private theorem wo_L (a : ℝ^N) (b : ℝ) : ‖woL N a b‖ ≤ ‖a‖ * ‖b‖ := by simp [norm_smul, mul_comm]

/-- the trace as a continuous linear map -/
private noncomputable def woT : ((ℝ^N) →L[ℝ] ℝ^N) →L[ℝ] ℝ :=
  ∑ i : Fin N, (innerSL ℝ (EuclideanSpace.single i 1)).comp
    (ContinuousLinearMap.apply ℝ (ℝ^N) (EuclideanSpace.single i 1))

private theorem wo_T (A : (ℝ^N) →L[ℝ] ℝ^N) : woT A = tr A := by
  simp [woT, tr, _root_.sum_apply, real_inner_comm]

private theorem wo_sm (q v : ℝ^N) : woT ((innerSL ℝ q).smulRight v) = ⟪q, v⟫ := by
  simp [wo_T, tr, PiLp.inner_apply, inner_smul_left, mul_comm]

private theorem wo_dom {ρ : (ℝ^N) → ℝ} (hΩ : IsC2Domain Ω ρ) : IsOpen Ω ∧ MeasurableSet Ω ∧
    ∃ R, Ω ⊆ 𝔹 R ∧ Ω ⊆ 𝔻 R := by
  have h : IsOpen Ω := hΩ.2.2.2.1 ▸ isOpen_lt hΩ.2.2.1.continuous continuous_const
  obtain ⟨R, -, hR⟩ := hΩ.2.1.subset_ball_lt 0 0
  exact ⟨h, h.measurableSet, R, hR, hR.trans ball_subset_closedBall⟩

variable {J : (ℝ^N) → ℝ} {j : (ℝ^N) → ℝ^N} (hw : IsWeakGradientOn univ J j)

include hw

private theorem wo_lj : LocallyIntegrable J ∧ LocallyIntegrable j :=
  ⟨locallyIntegrableOn_univ.1 hw.1, locallyIntegrableOn_univ.1 hw.2.1⟩

private theorem wo_ders {ψ : (ℝ^N) → ℝ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) :
    (∀ x, HasFDerivAt (J ⋆[𝕞] ψ) (innerSL ℝ ((j ⋆[woL N] ψ) x)) x) ∧
      Continuous (j ⋆[woL N] ψ) := by
  obtain ⟨hJ, hj⟩ := wo_lj hw
  refine ⟨fun x => (h2.hasFDerivAt_convolution_right _ hJ (h1.of_le (by simp)) x).congr_fderiv ?_,
    h2.continuous_convolution_right _ hj h1.continuous⟩
  ext v
  have h := hw.2.2 (fun z => ψ (x - z)) ⟨h1.comp (contDiff_const.sub contDiff_id),
    h2.comp_homeomorph (Homeomorph.subLeft x)⟩ (subset_univ _) v
  have e (z : ℝ^N) : fderiv ℝ (fun z => ψ (x - z)) z v = -fderiv ℝ ψ (x - z) v := by
    refine (congrArg (· v) (((h1.differentiable (by simp)) (x - z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_sub x)).fderiv).trans ?_
    simp
  simp only [e, Measure.restrict_univ, mul_neg, integral_neg, neg_inj] at h
  have i : Integrable fun t => (𝕞).precompR (ℝ^N) (J t) (fderiv ℝ ψ (x - t)) :=
    (h2.fderiv ℝ).convolutionExists_right _ hJ (h1.continuous_fderiv (by simp)) x
  rw [convolution_def, integral_apply i, innerSL_apply_apply, real_inner_comm,
    convolution_def, ← integral_inner (h2.convolutionExists_right _ hj h1.continuous x)]
  exact Eq.trans (by simp) (h.trans (by simp [inner_smul_right, real_inner_comm, mul_comm]))

private theorem wo_der {f : (ℝ^N) → ℝ} (hf : WoG f K R) :
    (∀ x, HasFDerivAt (J ⋆[𝕞] f) (innerSL ℝ ((j ⋆[woL N] f) x)) x) ∧
      Continuous (j ⋆[woL N] f) := by
  obtain ⟨hJ, hj⟩ := wo_lj hw
  have hc := wo_cont hj hf wo_L
  refine ⟨fun x => hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    ((innerSL ℝ (E := ℝ^N)).uniformContinuous.comp_tendstoLocallyUniformlyOn (wo_lu hc))
    (fun n z _ => ?_) (fun z => (wo_lu (wo_cont hJ hf wo_m)).tendsto_at) (mem_univ x), hc⟩
  obtain ⟨h1, h2⟩ := wo_as hJ hf 𝕞 𝕞 mul_comm n
  obtain ⟨h3, h4⟩ := wo_as hj hf (woL N) (woL N) (fun _ _ => rfl) n
  rw [← h2, h1]
  simp only [comp_apply, ← h4, h3]
  exact (wo_ders hw ((woB N n).hasCompactSupport_normed.contDiff_convolution_left _
    (woB N n).contDiff_normed hf.int.locallyIntegrable)
    ((woB N n).hasCompactSupport_normed.convolution _ hf.cs)).1 z

variable {ρ : (ℝ^N) → ℝ} (hΩ : IsC2Domain Ω ρ)

include hΩ

section

variable {G : (ℝ^N) → ℝ^N} {D : (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N} (hc : ContinuousOn G (closure Ω))
  (hd : ∀ x ∈ Ω, HasFDerivAt G (D x) x) (hD : ContinuousOn D Ω) {C : ℝ} (hb : ∀ x ∈ Ω, ‖D x‖ ≤ C)
  (h0 : ∀ x ∈ frontier Ω, fderiv ℝ ρ x (G x) = 0)

include hc hd hD hb h0

omit hw in
private theorem wo_gz {P : (ℝ^N) → ℝ} {q : (ℝ^N) → ℝ^N}
    (hP : ∀ x, HasFDerivAt P (innerSL ℝ (q x)) x)
    (hq : Continuous q) : ∫ y in Ω, (P y * woT (D y) + ⟪q y, G y⟫) = 0 := by
  have cP : Continuous P := continuous_iff_continuousAt.2 fun x => (hP x).continuousAt
  have cq : ContinuousOn (fun y => (innerSL ℝ (q y)).smulRight (G y)) (closure Ω) :=
    continuousOn_clm_apply.2 fun v => (hq.inner (𝕜 := ℝ)
      (continuous_const (y := v))).continuousOn.smul hc
  have hk := hΩ.2.1.isCompact_closure
  obtain ⟨A, hA⟩ := hk.exists_bound_of_continuousOn cP.continuousOn
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn cq
  rw [← green_zero hΩ (G := fun y => P y • G y) (C := A * C + B)
    (D := fun y => P y • D y + (innerSL ℝ (q y)).smulRight (G y)) (cP.continuousOn.smul hc)
    (fun y hy => (hP y).smul (hd y hy))
    ((cP.continuousOn.smul hD).add (cq.mono subset_closure)) (fun y hy => ?_)
    (fun y hy => by rw [map_smul, h0 y hy, smul_zero])]
  · simp only [← wo_T, map_add, map_smul, smul_eq_mul, wo_sm]
  · have h1 := hA y (subset_closure hy)
    refine norm_add_le_of_le ?_ (hB y (subset_closure hy))
    rw [norm_smul]
    exact mul_le_mul h1 (hb y hy) (norm_nonneg _) ((norm_nonneg _).trans h1)

private theorem wo_gr (x : ℝ^N) : ∫ y in Ω, J (x - y) * woT (D y) = ∫ y in Ω, ⟪j (x - y), G y⟫ := by
  obtain ⟨hJ, hj⟩ := wo_lj hw
  obtain ⟨-, hm, R, hR, -⟩ := wo_dom hΩ
  obtain ⟨K, hK⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hc
  have hH := wo_wog hm hR ((hc.mono subset_closure).aestronglyMeasurable hm)
    ((ae_restrict_mem hm).mono fun y hy => hK y (subset_closure hy))
  have hg := wo_wog hm hR (f := fun y => woT (D y)) (K := ‖woT (N := N)‖ * C)
    ((woT.continuous.comp_continuousOn hD).aestronglyMeasurable hm)
    ((ae_restrict_mem hm).mono fun y hy => (woT.le_opNorm _).trans (by gcongr; exact hb y hy))
  refine (wo_ind hm 𝕞 J _ x).trans ((tendsto_nhds_unique
    (((wo_lu (wo_cont hJ hg wo_m)).tendsto_at (mem_univ x)).congr fun n => ?_)
    ((wo_lu (wo_cont hj hH (L := innerSL ℝ) norm_inner_le_norm)).tendsto_at (mem_univ x))).trans
    (wo_ind hm (innerSL ℝ) j G x).symm)
  obtain ⟨hP, hQ⟩ := wo_ders hw (woB N n).contDiff_normed
    ((woB N n).hasCompactSupport_normed (μ := volume))
  rw [← (wo_as hJ hg _ 𝕞 mul_comm n).2,
    ← (wo_as hj hH _ (woL N) (fun _ _ => rfl) n).2, convolution_eq_swap, convolution_eq_swap,
    ← sub_eq_zero, ← integral_sub (wo_int (continuous_iff_continuousAt.2 fun x =>
      (hP x).continuousAt).locallyIntegrable hg _ x) (wo_int hQ.locallyIntegrable hH _ x),
    ← wo_gz hΩ hc hd hD hb h0 (q := fun y => -(j ⋆[woL N] (woB N n).normed volume) (x - y))
      (fun y => ((hP (x - y)).comp y ((hasFDerivAt_id y).const_sub x)).congr_fderiv
        (by ext; simp)) (hQ.comp (continuous_const.sub continuous_id)).neg, ← integral_indicator hm]
  congr 1 with y
  by_cases hy : y ∈ Ω
  · simp [hy, ← sub_eq_add_neg]
    rfl
  · simp [hy]

end

private theorem wo_green (hm : MeasurableSet Ω) (hR : Ω ⊆ 𝔻 R) {C : ℝ} (hA : woA J R ≤ 𝕣 C)
    {p T : ℝ}
    (hp : 1 ≤ p) {y : Fd N} (h : E1 p Ω ρ T y) :
    ∀ᵐ z ∂cylinder Ω T, ∫ w in Ω, J (z.2 - w) * woT (y.hess z.1 w) =
      ∫ w in Ω, ⟪j (z.2 - w), y.grad z.1 w⟫ := by
  obtain ⟨-, -, a, ha, -, hgr, hn⟩ := h
  choose g' H using fun k => (ha k).2
  obtain ⟨hJ, hj⟩ := wo_lj hw
  have hz : ∀ᵐ z ∂cylinder Ω T, z ∈ Ioo 0 T ×ˢ Ω := by
    rw [show cylinder Ω T = 𝕧 (Ioo 0 T ×ˢ Ω) from Measure.prod_restrict _ _]
    exact ae_restrict_mem (measurableSet_Ioo.prod hm)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hn.eventually_lt_const zero_lt_top)
  set d : ℕ → ℝ → (ℝ^N) → ℝ := fun k t w => woT (((a (k + k₀)).dif y).hess t w)
  have hd1 (k : ℕ) := woT.continuous.comp_aestronglyMeasurable (MemLp.aestronglyMeasurable
    (le_add_self.trans_lt (hk₀ (k + k₀) (by omega))))
  have hd2 (k : ℕ) : eLpNorm (uncurry (d k)) (𝕣 p) (cylinder Ω T) ≤
      𝕣 ‖woT (N := N)‖ * Nm p Ω T ((a (k + k₀)).dif y) :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hd1 k) (.of_forall fun z => woT.le_opNorm _) _).trans
      (mul_le_mul' le_rfl le_add_self)
  have hs (k : ℕ) := wo_schur hJ hm hR wo_m hA hp
    ((hd2 k).trans_lt (mul_lt_top ofReal_lt_top (hk₀ _ (by omega))))
  have hl := ENNReal.Tendsto.const_mul (a := 𝕣 C * 𝕣 ‖woT (N := N)‖)
    (hn.comp (tendsto_add_atTop_nat k₀))
    (.inr (by finiteness))
  rw [mul_zero] at hl
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 𝕣 p) (g := 0)
    (f := fun k (z : ℝ × ℝ^N) => ∫ w in Ω, J (z.2 - w) * d k z.1 w)
    (ofReal_pos.2 (by linarith)).ne' (by
      simp only [sub_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
        fun k => (hs k).2.2.trans (by rw [mul_assoc]; gcongr; exact hd2 k))).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 fun k => (hs k).1, hz] with z h1 h2 h3
  have ht : z.1 ∈ Icc 0 T := Ioo_subset_Icc_self h3.1
  have hx := hR h3.2
  have cs (S : Set (ℝ^N)) : ContinuousOn (fun w => (z.1, w)) S := by fun_prop
  have cg (k : ℕ) : ContinuousOn ((a k).grad z.1) (closure Ω) :=
    (H k).cgrad.comp (cs _) fun w hw => ⟨ht, hw⟩
  have e (k : ℕ) : ∫ w in Ω, J (z.2 - w) * woT (y.hess z.1 w) =
      (∫ w in Ω, ⟪j (z.2 - w), (a (k + k₀)).grad z.1 w⟫) - ∫ w in Ω, J (z.2 - w) * d k z.1 w := by
    obtain ⟨C, hC⟩ := (H (k + k₀)).bdd
    have ch : ContinuousOn ((a (k + k₀)).hess z.1) Ω :=
      (H (k + k₀)).chess.comp (cs _) fun w hw => ⟨ht, hw⟩
    have i1 : Integrable (fun w => J (z.2 - w) * woT ((a (k + k₀)).hess z.1 w))
        (𝕧 Ω) := ((𝕞).flip.comp woT).flip.integrable_of_bilin_of_bdd_right C
        (wo_intO hJ hm hR hx) (ch.aestronglyMeasurable hm)
        ((ae_restrict_mem hm).mono fun w hw => (hC z.1 ht w hw).2.2)
    rw [← wo_gr hw hΩ (cg _) ((H _).dgrad z.1 ht) ch (fun w hw => (hC z.1 ht w hw).2.2)
      ((H _).neu z.1 ht) z.2]
    refine Eq.trans ?_ (integral_sub i1 (h2 k))
    congr 1 with w
    simp [d, Fd.dif, Fd.lin]
    ring
  obtain ⟨K, hK⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn
    ((hgr.continuousOn (.of_forall fun k => (H k).cgrad)).comp (cs _)
      fun w hw => ⟨ht, hw⟩)
  have t : Tendsto (fun k => ∫ w in Ω, ⟪j (z.2 - w), (a k).grad z.1 w⟫) atTop
      (𝓝 (∫ w in Ω, ⟪j (z.2 - w), y.grad z.1 w⟫)) := by
    have i0 := wo_intO hj hm hR hx
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖j (z.2 - w)‖ * (K + 1))
      (.of_forall fun k => i0.1.inner (((cg k).mono subset_closure).aestronglyMeasurable hm)) ?_
      (i0.norm.mul_const _) ((ae_restrict_mem hm).mono fun w hw =>
        tendsto_const_nhds.inner (hgr.tendsto_at (x := (z.1, w)) ⟨ht, subset_closure hw⟩))
    filter_upwards [tendstoUniformlyOn_iff.1 hgr 1 one_pos] with k hk
    filter_upwards [ae_restrict_mem hm] with w hw
    have q : ‖(a k).grad z.1 w - y.grad z.1 w‖ < 1 :=
      (dist_eq_norm' _ _).symm.trans_lt (hk (z.1, w) ⟨ht, subset_closure hw⟩)
    have q' : ‖y.grad z.1 w‖ ≤ K := hK w (subset_closure hw)
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    linarith [norm_le_norm_add_norm_sub' ((a k).grad z.1 w) (y.grad z.1 w)]
  simpa using tendsto_nhds_unique (tendsto_const_nhds.congr fun i => e (ns i))
    (((t.comp (tendsto_add_atTop_nat k₀)).comp hns.tendsto_atTop).sub h1)

omit hw hΩ in
private theorem exists_kr (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) : ∃ j C, Kr M j C := by
  obtain ⟨j, C, hC, hw, hl⟩ := kr_lip M ρΩ hS
  obtain ⟨hJ, hj⟩ := wo_lj hw
  obtain ⟨hO, hm, R, hR, hR'⟩ := wo_dom hS.hΩ
  have hc : closure M.Ω ⊆ 𝔻 R := closure_minimal hR' isClosed_closedBall
  have hA := add_ne_top.2 ⟨wo_A hJ (R := R), wo_A hj (R := R)⟩
  set A := woA M.J R + woA j R
  have h0 : 0 ≤ C + A.toReal := by positivity
  have hA1 : A ≤ 𝕣 (C + A.toReal) := (ofReal_toReal hA).ge.trans (ofReal_le_ofReal (by linarith))
  have a1 := le_self_add.trans hA1
  have a2 := le_add_self.trans hA1
  refine ⟨j, C + A.toReal, h0, hj, hJ, fun f K hf hK => ?_, fun f K L hK hL x hx y hy => ?_,
    fun q T g hq hg => (wo_schur hJ hm hR' wo_m a1 hq hg).2, fun q T G hq hG =>
      (wo_schur hj hm hR' (L := innerSL ℝ) norm_inner_le_norm a2 hq hG).2,
    fun p T ρ y hΩ hp _ h => by
      have := wo_green hw hΩ hm hR' a1 hp h
      simp only [wo_T] at this
      exact this⟩
  · have : (ae (𝕧 M.Ω)).NeBot :=
      ae_restrict_neBot.2 (hO.measure_pos volume hS.hΩ.1.1).ne'
    obtain ⟨x₀, hx₀⟩ := hK.exists
    have hK0 := (abs_nonneg _).trans hx₀
    have h := wo_der hw (wo_wog hm hR hf hK)
    have e1 : M.convolve f = M.J ⋆[𝕞] M.Ω.indicator f := funext fun x => wo_ind hm 𝕞 M.J f x
    have e2 : dc M j f = j ⋆[woL N] M.Ω.indicator f := funext fun x => wo_ind hm (woL N) j f x
    exact ⟨fun x => by rw [e1, e2]; exact h.1 x, by rw [e2]; exact h.2, fun x hx =>
      ⟨wo_bd hJ hm hR' wo_m a1 h0 (hc hx) hK0 hK, wo_bd hj hm hR' wo_L a2 h0 (hc hx) hK0 hK⟩⟩
  · have hA0 := toReal_nonneg (a := A)
    nlinarith [hl f K L hK hL x hx y hy, mul_nonneg hA0 (mul_nonneg ((abs_nonneg _).trans (hK x hx))
      (norm_nonneg (x - y))), mul_nonneg hA0 ((abs_nonneg _).trans (hL x hx y hy))]

end

end

section

/-! The lift of the initial values: cutoffs. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

/-- `f` is `C¹` up to the boundary with gradient `F` and zero normal derivative. -/
private def wjA (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (f : (ℝ^N) → ℝ) (F : (ℝ^N) → ℝ^N) : Prop :=
  ContinuousOn f (closure Ω) ∧ ContinuousOn F (closure Ω) ∧
    (∀ x ∈ Ω, HasFDerivAt f (innerSL ℝ (F x)) x) ∧ ∀ x ∈ frontier Ω, fderiv ℝ ρ x (F x) = 0

private theorem wj_mul {f g : (ℝ^N) → ℝ} {F G : (ℝ^N) → ℝ^N} (hf : wjA Ω ρ f F) (hg : wjA Ω ρ g G) :
    wjA Ω ρ (fun x => f x * g x) fun x => f x • G x + g x • F x := by
  refine ⟨hf.1.mul hg.1, (hf.1.smul hg.2.1).add (hg.1.smul hf.2.1), fun x hx => ?_, fun x hx => ?_⟩
  · refine ((hf.2.2.1 x hx).mul (hg.2.2.1 x hx)).congr_fderiv ?_
    simp only [map_add, map_smul]
  · simp [hf.2.2.2 x hx, hg.2.2.2 x hx]

private theorem wj_inv {f : (ℝ^N) → ℝ} {F : (ℝ^N) → ℝ^N} (hf : wjA Ω ρ f F)
    (h1 : ∀ x ∈ closure Ω, 1 ≤ f x) :
    wjA Ω ρ (fun x => (f x)⁻¹) fun x => ((f x)⁻¹ * (f x)⁻¹) • -F x := by
  have h0 (x) (hx : x ∈ closure Ω) : f x ≠ 0 := (one_pos.trans_le (h1 x hx)).ne'
  have hi := hf.1.inv₀ h0
  refine ⟨hi, (hi.mul hi).smul hf.2.1.neg, fun x hx => ?_, fun x hx => ?_⟩
  · refine ((hasDerivAt_inv (h0 x (subset_closure hx))).comp_hasFDerivAt x
      (hf.2.2.1 x hx)).congr_fderiv ?_
    beta_reduce
    rw [smul_neg, ← neg_smul, map_smul, sq, mul_inv]
  · simp [hf.2.2.2 x hx]

private theorem wj_bd (hΩ : IsC2Domain Ω ρ) {f : (ℝ^N) → ℝ} {F : (ℝ^N) → ℝ^N} (hf : wjA Ω ρ f F) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ (∀ x ∈ Ω, |f x| ≤ K) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC, h⟩ := lip_of_grad hΩ
  obtain ⟨K, hK⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hf.1
  obtain ⟨K', hK'⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hf.2.1
  obtain ⟨x, hx⟩ := hΩ.1.nonempty
  have h0 : 0 ≤ max K K' :=
    (abs_nonneg _).trans ((hK x (subset_closure hx)).trans (le_max_left _ _))
  have hb (x) (hx : x ∈ Ω) : |f x| ≤ max K K' ∧ ‖F x‖ ≤ max K K' :=
    ⟨(hK x (subset_closure hx)).trans (le_max_left _ _),
      (hK' x (subset_closure hx)).trans (le_max_right _ _)⟩
  exact ⟨_, _, h0, mul_nonneg hC h0, fun x hx => (hb x hx).1, h f F _ hf.2.2.1 hb⟩

private theorem wj_lip (hΩ : IsC2Domain Ω ρ) {F : (ℝ^N) → ℝ^N} {H : (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N} {K : ℝ}
    (hF : ContinuousOn F (closure Ω)) (hd : ∀ x ∈ Ω, HasFDerivAt F (H x) x)
    (hK : ∀ x ∈ Ω, ‖H x‖ ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, ‖F x - F y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC, h⟩ := lip_of_grad hΩ
  obtain ⟨K', hK'⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hF
  obtain ⟨x, hx⟩ := hΩ.1.nonempty
  have h0 : 0 ≤ max K K' := (norm_nonneg _).trans ((hK x hx).trans (le_max_left _ _))
  refine ⟨_, mul_nonneg hC h0, fun x hx y hy => ?_⟩
  obtain ⟨φ, hφ, he⟩ := exists_dual_vector'' ℝ (F x - F y)
  have := h (fun z => φ (F z)) (fun z => (InnerProductSpace.toDual ℝ (ℝ^N)).symm (φ ∘L H z))
    (max K K') (fun z hz => (φ.hasFDerivAt.comp z (hd z hz)).congr_fderiv (by ext; simp))
    (fun z hz => ⟨(φ.le_of_opNorm_le hφ _).trans (by
        simpa using (hK' z (subset_closure hz)).trans (le_max_right _ _)), by
      rw [LinearIsometryEquiv.norm_map]
      refine (φ.opNorm_comp_le _).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) hφ).trans ((hK z hz).trans (le_max_left _ _))⟩)
    x hx y hy
  rw [← map_sub, he] at this
  exact (le_abs_self _).trans this

private theorem wj_even (hop : IsOpen Ω) {x₀ : ℝ^N} {lam δ : ℝ} (c : Ch Ω ρ x₀ lam δ) :
    ∃ v : (ℝ^N) → ℝ, ContDiff ℝ ∞ v ∧ (∀ y, v (rfl' c.e y) = v y) ∧
      ∀ x ∈ closure Ω ∩ Metric.ball x₀ c.r, c.θ (c.Ψ x) * v (c.Ψ x) = c.χ (c.Ψ x) := by
  have hθ (y) : c.θ y * c.χ y = c.χ y := by
    by_cases hy : y ∈ tsupport c.χ
    · rw [c.oneθ y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  rcases c.evθ with h | h
  swap
  · exact ⟨c.χ, c.sχ.1, fun y => (h y).2, fun x _ => hθ _⟩
  have hin (x) (hx : x ∈ closure Ω ∩ Metric.ball x₀ c.r) : 0 < ⟪c.Ψ x, c.e⟫ := by
    refine c.pos x ⟨by_contra fun hn => ?_, hx.2⟩
    exact notMem_empty x (h ▸ ⟨hop.frontier_eq ▸ ⟨hx.1, hn⟩, hx.2⟩)
  let u := {y : ℝ^N | 0 < ⟪y, c.e⟫}.indicator c.χ
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun y => by
    have hc : Continuous fun y : ℝ^N => ⟪y, c.e⟫ := by fun_prop
    rcases lt_trichotomy ⟪y, c.e⟫ 0 with hy | hy | hy
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hy] with z hz
      exact indicator_of_notMem (fun h : 0 < ⟪z, c.e⟫ => h.not_gt hz) _
    · have hy' : y ∉ tsupport c.χ := fun hn => by
        obtain ⟨x, hx, hxy, -⟩ := c.surj y (subset_tsupport _ (by simp [c.oneθ y hn])) hy.ge
        have := hin x ⟨hx.1, Metric.ball_subset_ball (by linarith [c.hr]) hx.2⟩
        rw [hxy, hy] at this
        exact this.false
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
      simp only [u, indicator_apply, hz, Pi.zero_apply, ite_self]
    · refine c.sχ.1.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hy] with z hz
      exact indicator_of_mem (s := {y : ℝ^N | 0 < ⟪y, c.e⟫}) hz _
  have hr (y) : ⟪rfl' c.e y, c.e⟫ = -⟪y, c.e⟫ := by
    simp only [rfl', inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, c.he]
    simp
    ring
  refine ⟨fun y => u y + u (rfl' c.e y), hu.add (hu.comp ?_), fun y => ?_, fun x hx => ?_⟩
  · exact contDiff_id.sub ((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).smul
      contDiff_const)
  · have : rfl' c.e (rfl' c.e y) = y := by
      rw [rfl', hr]
      simp only [rfl']
      module
    simp only [this, add_comm]
  · have h₁ : u (c.Ψ x) = c.χ (c.Ψ x) := indicator_of_mem (hin x hx) _
    have h₂ : u (rfl' c.e (c.Ψ x)) = 0 := indicator_of_notMem (by simp [hr, (hin x hx).le]) _
    simp only [h₁, h₂, add_zero, hθ]

end

section

/-! Boundary charts. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ}

/-- a smooth radial cutoff, `1` for `‖y‖ ≤ a` and `0` for `b ≤ ‖y‖` -/
private noncomputable def wc_cut (a b : ℝ) (y : ℝ^N) : ℝ :=
  Real.smoothTransition ((b ^ 2 - ‖y‖ ^ 2) / (b ^ 2 - a ^ 2))

private theorem wc_cut_props {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℝ^N) :
    (ContDiff ℝ ∞ (fun y => wc_cut a b (y - c)) ∧ HasCompactSupport (fun y => wc_cut a b (y - c)) ∧
      ∀ y, 0 ≤ wc_cut a b (y - c) ∧ wc_cut a b (y - c) ≤ 1) ∧
    (∀ y, ‖y - c‖ ≤ a → wc_cut a b (y - c) = 1) ∧
    ∀ y ∈ tsupport (fun y => wc_cut a b (y - c)), ‖y - c‖ ≤ b := by
  have h0 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hs : tsupport (fun y => wc_cut a b (y - c)) ⊆ Metric.closedBall c b := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    by_contra h
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
    exact hy (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) h0.le))
  refine ⟨⟨?_, (isCompact_closedBall c b).of_isClosed_subset (isClosed_tsupport _) hs,
    fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩,
    fun y hy => Real.smoothTransition.one_of_one_le ?_, fun y hy => ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)
  · rw [le_div_iff₀ h0]
    nlinarith [norm_nonneg (y - c)]
  · simpa [dist_eq_norm] using hs hy

private theorem wc_norm_rfl {e : ℝ^N} (he : ‖e‖ = 1) (y : ℝ^N) : ‖rfl' e y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [rfl', norm_sub_sq_real, norm_smul, he, inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- Assembly of a chart from unscaled coordinates. -/
private theorem wc_mk {x₀ : ℝ^N} {lam δ r K : ℝ} (hl : 0 < lam) (hδ1 : δ ≤ 1 / 2) (hr : 0 < r)
    {Ψ : (ℝ^N) → ℝ^N} {e : ℝ^N} (he : ‖e‖ = 1) (h1 : ContDiffOn ℝ 2 Ψ (Metric.ball x₀ r))
    (h2 : ∀ x ∈ Metric.ball x₀ r, ‖fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ (ℝ^N)‖ ≤ δ)
    (h3 : ∀ x ∈ Metric.ball x₀ r, ‖fderiv ℝ (fderiv ℝ Ψ) x‖ ≤ K)
    (pos : ∀ x ∈ Ω ∩ Metric.ball x₀ r, 0 < ⟪Ψ x, e⟫)
    (bdry : ∀ x ∈ frontier Ω ∩ Metric.ball x₀ r,
      ⟪Ψ x, e⟫ = 0 ∧ ∃ c : ℝ, fderiv ℝ Ψ x (gradient ρ x) = c • e)
    (h0 : frontier Ω ∩ Metric.ball x₀ r = ∅ ∨ Ψ x₀ = 0)
    (surj : ∀ y, ‖y - Ψ x₀‖ ≤ 6 / 25 * r → 0 ≤ ⟪y, e⟫ →
      ∃ x ∈ closure Ω ∩ Metric.ball x₀ (r / 2), Ψ x = y ∧ (0 < ⟪y, e⟫ → x ∈ Ω)) :
    ∃ c : Ch Ω ρ x₀ lam δ, c.r = r := by
  have ho := Metric.isOpen_ball (x := x₀) (ε := r)
  have hd : ContDiffOn ℝ 1 (fderiv ℝ Ψ) (Metric.ball x₀ r) :=
    h1.fderiv_of_isOpen ho (by norm_num)
  have hΨ : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt Ψ (fderiv ℝ Ψ x) x := fun x hx =>
    ((h1.differentiableOn (by norm_num)).differentiableAt (ho.mem_nhds hx)).hasFDerivAt
  have hD : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) x) x :=
    fun x hx => ((hd.differentiableOn (by norm_num)).differentiableAt (ho.mem_nhds hx)).hasFDerivAt
  have hL : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      ‖Ψ x - Ψ y - (x - y)‖ ≤ δ * ‖x - y‖ := fun x hx y hy =>
    (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := ContinuousLinearMap.id ℝ _) (fun z hz => (hΨ z hz).hasFDerivWithinAt) h2 hy hx
  have hc := Metric.mem_ball_self (x := x₀) hr
  have hlr : 0 < lam * r := mul_pos hl hr
  have hn : ∀ x, ‖lam • Ψ x - lam • Ψ x₀‖ = lam * ‖Ψ x - Ψ x₀‖ := fun x => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
  obtain ⟨s1, s2, s3⟩ := wc_cut_props (a := 1 / 5 * (lam * r)) (b := 6 / 25 * (lam * r))
    (by positivity) (by linarith) (lam • Ψ x₀)
  obtain ⟨t1, t2, t3⟩ := wc_cut_props (a := 3 / 16 * (lam * r)) (b := 1 / 5 * (lam * r))
    (by positivity) (by linarith) (lam • Ψ x₀)
  refine ⟨{
    r := r
    Ψ := fun x => lam • Ψ x
    D := fun x => lam • fderiv ℝ Ψ x
    H := fun x => lam • fderiv ℝ (fderiv ℝ Ψ) x
    K := lam * K
    e := e
    θ := _
    χ := _
    hr := hr
    he := he
    cΨ := (h1.continuousOn.mono inter_subset_right).const_smul lam
    cD := (hd.continuousOn.mono inter_subset_right).const_smul lam
    cH := ((hd.continuousOn_fderiv_of_isOpen ho le_rfl).mono inter_subset_right).const_smul lam
    dΨ := fun x hx => (hΨ x hx.2).const_smul lam
    dD := fun x hx => (hD x hx.2).const_smul lam
    bH := fun x hx => ?_
    bD := fun x hx => ?_
    inj := fun x hx y hy => ?_
    pos := fun x hx => ?_
    bdry := fun x hx => ?_
    sθ := s1
    sχ := t1
    evθ := h0.imp id fun h y => ?_
    oneθ := fun y hy => s2 y (t3 y hy)
    oneχ := fun x hx => t2 _ ?_
    supp := fun x hx hy => ?_
    surj := fun y hy h => ?_ }, rfl⟩
  · refine (ContinuousLinearMap.opNorm_smul_le lam _).trans ?_
    rw [Real.norm_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_left (h3 x hx.2) hl.le
  · have h : lam • fderiv ℝ Ψ x - lam • ContinuousLinearMap.id ℝ (ℝ^N) =
        lam • (fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ (ℝ^N)) := (smul_sub _ _ _).symm
    rw [h]
    refine (ContinuousLinearMap.opNorm_smul_le lam _).trans ?_
    rw [Real.norm_of_nonneg hl.le, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (h2 x hx.2) hl.le
  · rw [← smul_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le, mul_comm δ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL x hx.2 y hy.2) hl.le
  · rw [real_inner_smul_left]
    exact mul_pos hl (pos x hx)
  · obtain ⟨h, c, hc⟩ := bdry x hx
    exact ⟨by rw [real_inner_smul_left, h, mul_zero], lam * c, by simp [hc, mul_smul]⟩
  · simp [h, wc_cut, wc_norm_rfl he]
  · have h8 := mem_ball_iff_norm.1 hx.2
    have h := hL x (Metric.ball_subset_ball (by linarith) hx.2) x₀ hc
    have h' := norm_le_norm_add_norm_sub' (Ψ x - Ψ x₀) (x - x₀)
    have h5 : ‖Ψ x - Ψ x₀‖ ≤ 3 / 16 * r := by nlinarith [norm_nonneg (x - x₀)]
    rw [hn]
    linarith [mul_le_mul_of_nonneg_left h5 hl.le]
  · have h := hL x hx.2 x₀ hc
    have h' := norm_le_norm_add_norm_sub (Ψ x - Ψ x₀) (x - x₀)
    have h4 := s3 _ hy
    rw [hn] at h4
    have h5 : ‖Ψ x - Ψ x₀‖ ≤ 6 / 25 * r := le_of_mul_le_mul_left (by linarith) hl
    rw [mem_ball_iff_norm]
    nlinarith [norm_nonneg (x - x₀)]
  · have hy' := s3 y hy
    have hy2 : y = lam • lam⁻¹ • y := by rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    have h4 : ‖y - lam • Ψ x₀‖ = lam * ‖lam⁻¹ • y - Ψ x₀‖ := by
      conv_lhs => rw [hy2]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
    have h5 : ⟪lam⁻¹ • y, e⟫ = lam⁻¹ * ⟪y, e⟫ := real_inner_smul_left _ _ _
    obtain ⟨x, hx, hxy, hxΩ⟩ := surj (lam⁻¹ • y)
      (le_of_mul_le_mul_left (by linarith) hl) (h5 ▸ by positivity)
    exact ⟨x, hx, by rw [hxy, ← hy2], fun h => hxΩ (h5 ▸ by positivity)⟩

/-- A local `C²` inverse. -/
private theorem wc_inv {f : (ℝ^N) → ℝ^N} {a : ℝ^N} (hf : ContDiffAt ℝ 2 f a)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ (ℝ^N)) a) :
    ∃ g : (ℝ^N) → ℝ^N, ContDiffAt ℝ 2 g (f a) ∧
      HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ^N)) (f a) ∧ g (f a) = a ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ ∀ᶠ y in 𝓝 (f a), f (g y) = y := by
  have hd' : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ (ℝ^N) : (ℝ^N) ≃L[ℝ] ℝ^N) :
    (ℝ^N) →L[ℝ] ℝ^N) a := hd
  have hs := hf.hasStrictFDerivAt hd' (by norm_num)
  exact ⟨hs.localInverse f _ a, hf.to_localInverse hd' (by norm_num),
    hs.to_localInverse.hasFDerivAt, hs.localInverse_apply_image, hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩

private theorem wc_grad (f : (ℝ^N) → ℝ) (x v : ℝ^N) : ⟪gradient f x, v⟫ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

/-- A `C²` parametrisation of a neighbourhood of a boundary point, normal at the boundary. -/
private theorem wc_par (hρ : ContDiff ℝ 2 ρ) {x₀ : ℝ^N} (h0 : ρ x₀ = 0) (hd : fderiv ℝ ρ x₀ ≠ 0) :
    ∃ (e : ℝ^N) (Φ : (ℝ^N) → ℝ^N), ‖e‖ = 1 ∧ ContDiffAt ℝ 2 Φ 0 ∧
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ (ℝ^N)) 0 ∧ Φ 0 = x₀ ∧ ∀ᶠ y in 𝓝 (0 : ℝ^N),
        (⟪y, e⟫ = 0 → ρ (Φ y) = 0 ∧ ∃ c : ℝ, c • fderiv ℝ Φ y e = gradient ρ (Φ y)) ∧
        (0 < ⟪y, e⟫ → ρ (Φ y) < 0) ∧ (⟪y, e⟫ < 0 → 0 < ρ (Φ y)) := by
  set g := gradient ρ x₀ with hg
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 fun h => hd (by simpa [hg, gradient] using h)
  set G := ‖g‖ with hG
  set e : ℝ^N := -(G⁻¹ • g) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hg0.le, inv_mul_cancel₀ hg0.ne']
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have hge : g = -(G • e) := by
    rw [he, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hg0.ne', one_smul]
  have hDρ : ∀ v, fderiv ℝ ρ x₀ v = -(G * ⟪v, e⟫) := fun v => by
    rw [← wc_grad, ← hg, hge, inner_neg_left, real_inner_smul_left, real_inner_comm]
  have hρd : ∀ x, HasFDerivAt ρ (fderiv ℝ ρ x) x := fun x =>
    (hρ.differentiable (by norm_num) x).hasFDerivAt
  set L : (ℝ^N) →L[ℝ] ℝ := innerSL ℝ e with hL
  have hLa : ∀ v, L v = ⟪v, e⟫ := fun v => by rw [hL, innerSL_apply_apply, real_inner_comm]
  set P : (ℝ^N) →L[ℝ] ℝ^N := ContinuousLinearMap.id ℝ _ - L.smulRight e with hP
  have hPa : ∀ v, P v = v - ⟪v, e⟫ • e := fun v => by simp [hP, hLa]
  have hPe : ∀ v, ⟪P v, e⟫ = 0 := fun v => by
    rw [hPa, inner_sub_left, real_inner_smul_left, hee, mul_one, sub_self]
  -- the straightening map and its inverse
  let S : (ℝ^N) → ℝ^N := fun x => P (x - x₀) - (G⁻¹ * ρ x) • e
  have hS0 : S x₀ = 0 := by simp [S, h0]
  have hSc : ContDiff ℝ 2 S := (P.contDiff.comp (contDiff_id.sub contDiff_const)).sub
    ((contDiff_const.mul hρ).smul contDiff_const)
  have hSd : HasFDerivAt S (ContinuousLinearMap.id ℝ (ℝ^N)) x₀ := by
    have h := (P.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).sub
      (((hρd x₀).const_mul G⁻¹).smul_const e)
    refine h.congr_fderiv ?_
    ext1 v
    simp [hPa, hDρ, hg0.ne']
  obtain ⟨Λ, cΛ, dΛ, hΛ0, -, hΛ⟩ := wc_inv hSc.contDiffAt hSd
  rw [hS0] at cΛ dΛ hΛ0 hΛ
  have hρΛ : ∀ᶠ y in 𝓝 (0 : ℝ^N), ⟪y, e⟫ = 0 → ρ (Λ y) = 0 := by
    filter_upwards [hΛ] with y hy hye
    have h : ⟪S (Λ y), e⟫ = 0 := by rw [hy, hye]
    rw [inner_sub_left, hPe, real_inner_smul_left, hee] at h
    simpa [hg0.ne'] using h
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let Φ : (ℝ^N) → ℝ^N := fun y => Λ (P y) - G⁻¹ • ∑ i, ρ (Λ (P y) + L y • b i) • b i
  have hP0 : P 0 = 0 := map_zero P
  have cΛP : ContDiffAt ℝ 2 (fun y => Λ (P y)) 0 :=
    ContDiffAt.comp (0 : ℝ^N) (hP0.symm ▸ cΛ) P.contDiff.contDiffAt
  have cS : ContDiffAt ℝ 2 (fun y => ∑ i, ρ (Λ (P y) + L y • b i) • b i) 0 :=
    ContDiffAt.sum fun i _ => ContDiffAt.smul (f := fun y => ρ (Λ (P y) + L y • b i))
      (hρ.contDiffAt.comp (0 : ℝ^N) (cΛP.add (L.contDiff.contDiffAt.smul contDiffAt_const)))
      contDiffAt_const
  have cΦ : ContDiffAt ℝ 2 Φ 0 := cΛP.sub (cS.const_smul _)
  have hsum : ∀ x, ∑ i, fderiv ℝ ρ x (b i) • b i = gradient ρ x := fun x => by
    conv_rhs => rw [← b.sum_repr' (gradient ρ x)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, wc_grad]
  have hΦ0 : Φ 0 = x₀ := by simp [Φ, hΛ0, h0]
  have dΦ : HasFDerivAt Φ (ContinuousLinearMap.id ℝ (ℝ^N)) 0 := by
    have h1 : HasFDerivAt (fun y => Λ (P y)) P 0 := by
      have := HasFDerivAt.comp (0 : ℝ^N) (hP0.symm ▸ dΛ) P.hasFDerivAt
      exact this.congr_fderiv (ContinuousLinearMap.id_comp P)
    have h2 : ∀ i, HasFDerivAt (fun y => ρ (Λ (P y) + L y • b i) • b i)
        (((fderiv ℝ ρ x₀).comp (P + L.smulRight (b i))).smulRight (b i)) 0 := fun i => by
      refine HasFDerivAt.smul_const (HasFDerivAt.comp (0 : ℝ^N) ?_
        (h1.add (L.hasFDerivAt.smul_const (b i)))) (b i)
      simpa [hΛ0] using hρd x₀
    refine (h1.sub ((HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h2 i).const_smul
      G⁻¹)).congr_fderiv ?_
    ext1 v
    have h3 : ∑ i, (fderiv ℝ ρ x₀ (P v + L v • b i)) • b i = -((G * L v) • e) := by
      have : ∀ i, fderiv ℝ ρ x₀ (P v + L v • b i) • b i = L v • fderiv ℝ ρ x₀ (b i) • b i :=
        fun i => by rw [map_add, hDρ (P v), hPe, map_smul, smul_smul]; simp
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, hsum, ← hg, hge, smul_neg,
        smul_smul, mul_comm]
    simp only [sub_apply, smul_apply, sum_apply, add_apply, h3,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
    rw [smul_neg, smul_smul, ← mul_assoc, inv_mul_cancel₀ hg0.ne', one_mul, hPa, hLa]
    simp
  have hb : ∀ᶠ y in 𝓝 (0 : ℝ^N), ⟪y, e⟫ = 0 → ρ (Φ y) = 0 ∧
      ∃ c : ℝ, c • fderiv ℝ Φ y e = gradient ρ (Φ y) := by
    filter_upwards [hρΛ, cΦ.eventually (by norm_num)] with y hy hyΦ hye
    have hPy : P y = y := by rw [hPa, hye, zero_smul, sub_zero]
    have hyL : Φ y = Λ y := by simp [Φ, hPy, hLa, hye, hy hye]
    refine ⟨by rw [hyL, hy hye], -G, ?_⟩
    have h1 : HasDerivAt (fun t : ℝ => Φ (y + t • e)) (fderiv ℝ Φ y e) 0 := by
      have := (hyΦ.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt e
      exact this
    have h2 : (fun t : ℝ => Φ (y + t • e)) =
        fun t => Λ y - G⁻¹ • ∑ i, ρ (Λ y + t • b i) • b i := by
      funext t
      have h3 : P (y + t • e) = y := by
        rw [hPa, inner_add_left, hye, real_inner_smul_left, hee]
        simp
      have h4 : L (y + t • e) = t := by
        rw [hLa, inner_add_left, hye, real_inner_smul_left, hee]
        simp
      simp only [Φ, h3, h4]
    have h5 : HasDerivAt (fun t : ℝ => Λ y - G⁻¹ • ∑ i, ρ (Λ y + t • b i) • b i)
        (-(G⁻¹ • ∑ i, fderiv ℝ ρ (Λ y) (b i) • b i)) 0 :=
      ((HasDerivAt.fun_sum fun i _ => HasDerivAt.smul_const
        ((hρd (Λ y)).hasLineDerivAt (b i)) (b i)).const_smul G⁻¹).const_sub _
    rw [h2] at h1
    rw [h1.unique h5, hsum, hyL, smul_neg, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hg0.ne',
      one_smul]
  refine ⟨e, Φ, he1, cΦ, dΦ, hΦ0, ?_⟩
  -- the sign of `ρ ∘ Φ` by the mean value theorem
  have cψ : ContDiffAt ℝ 2 (fun y => ρ (Φ y)) 0 := hρ.contDiffAt.comp _ cΦ
  have hψ0 : fderiv ℝ (fun y => ρ (Φ y)) 0 e < 0 := by
    have h : HasFDerivAt (fun y => ρ (Φ y)) _ 0 :=
      HasFDerivAt.comp (0 : ℝ^N) (hΦ0.symm ▸ hρd x₀) dΦ
    rw [h.fderiv]
    simp [hΦ0, hDρ, he1, hg0]
  have hψ1 : ∀ᶠ y in 𝓝 (0 : ℝ^N), fderiv ℝ (fun y => ρ (Φ y)) y e < 0 :=
    (((cψ.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).eventually_lt continuousAt_const hψ0)
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.1
    (hψ1.and (hb.and (cψ.eventually (by norm_num))))
  filter_upwards [hb, Metric.ball_mem_nhds _ hs] with y hy hys
  have hPs : P y ∈ Metric.ball (0 : ℝ^N) s := by
    have h : ‖P y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, e⟫ ^ 2 := by
      rw [hPa, norm_sub_sq_real, norm_smul, he1, inner_smul_right, Real.norm_eq_abs, mul_one,
        sq_abs]
      ring
    rw [mem_ball_zero_iff] at hys ⊢
    exact (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg y)).2.trans_lt hys
  obtain ⟨z, hz, hzy⟩ := domain_mvt (fun x hx =>
    ((hsb x hx).2.2.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    (convex_ball (0 : ℝ^N) s) hPs hys
  have h1 := (hsb z ((convex_ball _ _).segment_subset hPs hys hz)).1
  rw [((hsb _ hPs).2.1 (hPe y)).1, sub_zero, show y - P y = ⟪y, e⟫ • e by rw [hPa]; abel, map_smul,
    smul_eq_mul] at hzy
  exact ⟨hy, fun h => hzy ▸ mul_neg_of_pos_of_neg h h1, fun h => hzy ▸ mul_pos_of_neg_of_neg h h1⟩

/-- Charts exist at every point of the closure, with arbitrarily small radius. -/
private theorem exists_ch (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) {x₀ : ℝ^N} (hx₀ : x₀ ∈ closure Ω)
    {lam δ r₁ : ℝ} (hl : 0 < lam) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hr₁ : 0 < r₁) :
    ∃ c : Ch Ω ρ x₀ lam δ, c.r ≤ r₁ := by
  obtain ⟨-, -, hρ, hΩρ, hne⟩ := hΩ
  have hmem : ∀ x, x ∈ Ω ↔ ρ x < 0 := fun x => by rw [hΩρ]; rfl
  have hopen : IsOpen Ω := hΩρ ▸ isOpen_lt hρ.continuous continuous_const
  have hfr : ∀ x ∈ closure Ω, x ∉ Ω → ρ x = 0 := fun x hx hx' => by
    have h : closure Ω ⊆ {x | ρ x ≤ 0} :=
      closure_minimal (fun y hy => ((hmem y).1 hy).le) (isClosed_le hρ.continuous continuous_const)
    exact le_antisymm (h hx) (not_lt.1 fun h => hx' ((hmem x).2 h))
  by_cases hx : x₀ ∈ Ω
  · obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.1 hopen x₀ hx
    have hr : 0 < min s r₁ := lt_min hs hr₁
    set r := min s r₁
    have hB : Metric.ball x₀ r ⊆ Ω := (Metric.ball_subset_ball (min_le_left _ _)).trans hsΩ
    have hF : frontier Ω ∩ Metric.ball x₀ r = ∅ := by
      rw [hopen.frontier_eq]
      exact eq_empty_of_forall_notMem fun x hx => hx.1.2 (hB hx.2)
    let e : ℝ^N := EuclideanSpace.single ⟨0, hN⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hd : ∀ x, HasFDerivAt (fun x => x - x₀ + (2 * r) • e)
        (ContinuousLinearMap.id ℝ (ℝ^N)) x := fun x =>
      ((hasFDerivAt_id x).sub_const x₀).add_const _
    have hd' : fderiv ℝ (fun x => x - x₀ + (2 * r) • e) =
        fun _ => ContinuousLinearMap.id ℝ (ℝ^N) := funext fun x => (hd x).fderiv
    refine Exists.imp (fun c (hc : c.r = r) => hc.trans_le (min_le_right _ _))
      (wc_mk (Ω := Ω) (ρ := ρ) (δ := δ) (K := 0) (Ψ := fun x => x - x₀ + (2 * r) • e) hl hδ1 hr he
      ((contDiff_id.sub contDiff_const).add contDiff_const).contDiffOn
      (fun x _ => by rw [hd']; simpa using hδ.le) (fun x _ => by
        rw [hd', fderiv_fun_const]
        exact ContinuousLinearMap.opNorm_zero.le)
      (fun x hx => ?_) (fun x hx => (hF.subset hx).elim) (.inl hF)
      (fun y hy _ => ⟨y - (2 * r) • e + x₀, ?_, by abel, fun _ => ?_⟩))
    · have h1 := mem_ball_iff_norm.1 hx.2
      have h2 := abs_real_inner_le_norm (x - x₀) e
      rw [he, mul_one, abs_le] at h2
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
      linarith
    all_goals
      have h : y - (2 * r) • e + x₀ ∈ Metric.ball x₀ (r / 2) := by
        rw [mem_ball_iff_norm, add_sub_cancel_right]
        rw [sub_self, zero_add] at hy
        linarith
    · exact ⟨subset_closure (hB (Metric.ball_subset_ball (by linarith) h)), h⟩
    · exact hB (Metric.ball_subset_ball (by linarith) h)
  have h0 := hfr x₀ hx₀ hx
  obtain ⟨e, Φ, he, cΦ, dΦ, hΦ0, hΦ⟩ := wc_par hρ h0 (hne x₀ h0)
  obtain ⟨Ψ, cΨ, dΨ, hΨ0, hl1, hr1⟩ := wc_inv cΦ dΦ
  rw [hΦ0] at cΨ dΨ hΨ0 hr1
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have cΨ1 := cΨ.fderiv_right (m := 1) (by norm_num)
  have cΨ2 := cΨ1.fderiv_right (m := 0) (by norm_num)
  have ht : Tendsto Ψ (𝓝 x₀) (𝓝 0) := by simpa [hΨ0] using cΨ.continuousAt.tendsto
  -- neighbourhoods of `x₀`
  have e1 : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ (ℝ^N)‖ < δ := by
    refine ((cΨ1.continuousAt.sub continuousAt_const).norm).eventually_lt continuousAt_const ?_
    simpa [dΨ.fderiv] using hδ
  have e2 : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ (fderiv ℝ Ψ) x‖ < ‖fderiv ℝ (fderiv ℝ Ψ) x₀‖ + 1 :=
    cΨ2.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (hr1.and
    ((ht.eventually (hΦ.and (hl1.eventually_nhds.and (cΦ.eventually (by norm_num))))).and
      (cΨ.eventually (by norm_num))))))
  -- neighbourhoods of `0`
  have e3 : ∀ᶠ y in 𝓝 (0 : ℝ^N), ‖Φ y - x₀‖ ≤ 2 * ‖y‖ := by
    filter_upwards [dΦ.isLittleO.def one_pos] with y hy
    have h := norm_le_norm_add_norm_sub' (Φ y - x₀) y
    simp only [hΦ0, sub_zero, ContinuousLinearMap.id_apply, one_mul] at hy
    linarith
  obtain ⟨s', hs', hsb'⟩ := Metric.eventually_nhds_iff_ball.1
    (e3.and (hl1.and (hΦ.eventually_nhds.and (cΦ.eventually (by norm_num)))))
  have hr : 0 < min (min s s') r₁ := lt_min (lt_min hs hs') hr₁
  set r := min (min s s') r₁
  have hrs : Metric.ball x₀ r ⊆ Metric.ball x₀ s :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hrs' : r ≤ s' := (min_le_left _ _).trans (min_le_right _ _)
  refine Exists.imp (fun c (hc : c.r = r) => hc.trans_le (min_le_right _ _))
    (wc_mk (Ω := Ω) (ρ := ρ) hl hδ1 hr he
    (fun x hx => (hsb x (hrs hx)).2.2.2.2.contDiffWithinAt) (fun x hx => (hsb x (hrs hx)).1.le)
    (fun x hx => (hsb x (hrs hx)).2.1.le) (fun x hx => ?_) (fun x hx => ?_) (.inr hΨ0)
    (fun y hy hye => ?_))
  · obtain ⟨-, -, h1, ⟨⟨h2, -, h3⟩, -⟩, -⟩ := hsb x (hrs hx.2)
    have hx' := (hmem x).1 hx.1
    rw [h1] at h2 h3
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact hx'.not_gt (h3 h)
    · exact hx'.ne (h2 h).1
  · obtain ⟨-, -, h1, ⟨⟨h2, h3, h4⟩, h5, h6⟩, h7⟩ := hsb x (hrs hx.2)
    rw [hopen.frontier_eq] at hx
    have hx' := hfr x hx.1.1 hx.1.2
    rw [h1] at h2 h3 h4
    have h8 : ⟪Ψ x, e⟫ = 0 :=
      le_antisymm (not_lt.1 fun h => (h3 h).ne hx') (not_lt.1 fun h => (h4 h).ne' hx')
    obtain ⟨-, c, hc⟩ := h2 h8
    refine ⟨h8, c, ?_⟩
    have h9 : HasFDerivAt (fun y => Ψ (Φ y)) ((fderiv ℝ Ψ x).comp (fderiv ℝ Φ (Ψ x))) (Ψ x) :=
      HasFDerivAt.comp (Ψ x) (h1.symm ▸ (h7.differentiableAt (by norm_num)).hasFDerivAt)
        (h6.differentiableAt (by norm_num)).hasFDerivAt
    have h10 := h9.unique ((hasFDerivAt_id (Ψ x)).congr_of_eventuallyEq h5)
    rw [← hc, map_smul]
    exact congrArg (c • ·) (DFunLike.congr_fun h10 e)
  · rw [hΨ0, sub_zero] at hy
    obtain ⟨h1, h2, h3, h4⟩ := hsb' y (mem_ball_zero_iff.2 (by linarith))
    refine ⟨Φ y, ⟨?_, mem_ball_iff_norm.2 (by linarith)⟩, h2,
      fun h => (hmem _).2 (h3.self_of_nhds.2.1 h)⟩
    have h5 : Tendsto (fun t : ℝ => y + t • e) (𝓝[>] 0) (𝓝 y) := by
      have : Continuous fun t : ℝ => y + t • e := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto (h4.continuousAt.tendsto.comp h5) ?_
    filter_upwards [h5.eventually h3, self_mem_nhdsWithin] with t ht ht0
    refine (hmem _).2 (ht.2.1 ?_)
    rw [inner_add_left, real_inner_smul_left, hee, mul_one]
    exact add_pos_of_nonneg_of_pos hye ht0

end

section

/-! Derivatives of smooth functions of `(t, x)`. -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial derivatives in `x` and `t` from the full derivative. -/
private theorem wd_slice {f : ℝ × (ℝ^N) → F} {L : ℝ × (ℝ^N) →L[ℝ] F} {t : ℝ} {x : ℝ^N}
    (h : HasFDerivAt f L (t, x)) :
    HasFDerivAt (fun y => f (t, y)) (L ∘L .inr ℝ ℝ (ℝ^N)) x ∧
      HasDerivAt (fun s => f (s, x)) (L (1, 0)) t :=
  ⟨h.comp x (hasFDerivAt_prodMk_right t x),
    h.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))⟩

private theorem wd_fd {f : ℝ × (ℝ^N) → F} {U : Set (ℝ × ℝ^N)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    {z : ℝ × ℝ^N} (hz : z ∈ U) : HasFDerivAt f (fderiv ℝ f z) z :=
  ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

private theorem wd_gx_inner (w : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) (h : ℝ^N) :
    ⟪gx w z, h⟫ = fderiv ℝ (fun x => w (z.1, x)) z.2 h := by
  simp [gx, gradient]

variable {w : ℝ × (ℝ^N) → ℝ} {U : Set (ℝ × ℝ^N)}

/-- `gx`, `hx` and `dx` in terms of the full derivative. -/
private theorem wd_eq (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) {z : ℝ × ℝ^N} (hz : z ∈ U) :
    (∀ h, ⟪gx w z, h⟫ = fderiv ℝ w z (0, h)) ∧ dx w z = fderiv ℝ w z (1, 0) :=
  ⟨fun h => by rw [wd_gx_inner, (wd_slice (wd_fd hU hw hz)).1.fderiv]; simp,
    (wd_slice (wd_fd hU hw hz)).2.deriv⟩

/-- The partial derivatives of a smooth function are smooth. -/
private theorem wd_smooth (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) :
    ContDiffOn ℝ ∞ (gx w) U ∧ ContDiffOn ℝ ∞ (hx w) U ∧ ContDiffOn ℝ ∞ (dx w) U := by
  have hd := hw.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hg : ContDiffOn ℝ ∞ (gx w) U := contDiffOn_euclidean.2 fun i =>
    (hd.clm_apply contDiffOn_const).congr fun z hz => by
      rw [← (wd_eq hU hw hz).1 (EuclideanSpace.single i 1)]
      simp [EuclideanSpace.inner_single_right]
  exact ⟨hg, ((hg.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_comp contDiffOn_const).congr
    fun z hz => (wd_slice (wd_fd hU hg hz)).1.fderiv,
    (hd.clm_apply contDiffOn_const).congr fun z hz => (wd_eq hU hw hz).2⟩

/-- `gx`, `hx` and `dx` are the partial derivatives, and `∂ₜ` commutes with the gradient. -/
private theorem wd_deriv (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) {t : ℝ} {x : ℝ^N}
    (hz : (t, x) ∈ U) :
    HasFDerivAt (fun y => w (t, y)) (innerSL ℝ (gx w (t, x))) x ∧
    HasFDerivAt (fun y => gx w (t, y)) (hx w (t, x)) x ∧
    HasDerivAt (fun s => w (s, x)) (dx w (t, x)) t ∧
    HasDerivAt (fun s => gx w (s, x)) (gx (dx w) (t, x)) t := by
  obtain ⟨hg, -, hdx⟩ := wd_smooth hU hw
  have h1 := wd_slice (wd_fd hU hw hz)
  have h2 := wd_slice (wd_fd hU hg hz)
  have hd := wd_fd hU (hw.fderiv_of_isOpen (m := ∞) hU (by simp)) hz
  refine ⟨?_, h2.1.differentiableAt.hasFDerivAt, h1.2.differentiableAt.hasDerivAt, ?_⟩
  · convert h1.1 using 1
    ext h
    simp [(wd_eq hU hw hz).1]
  · convert h2.2 using 1
    refine ext_inner_right ℝ fun h => ?_
    have e1 : (fun z => ⟪gx w z, h⟫) =ᶠ[𝓝 (t, x)] fun z => fderiv ℝ w z (0, h) :=
      eventually_of_mem (hU.mem_nhds hz) fun z hz => (wd_eq hU hw hz).1 h
    have e2 : dx w =ᶠ[𝓝 (t, x)] fun z => fderiv ℝ w z (1, 0) :=
      eventually_of_mem (hU.mem_nhds hz) fun z hz => (wd_eq hU hw hz).2
    have a1 := ((wd_fd hU hg hz).inner ℝ (hasFDerivAt_const h (t, x))).unique
      ((hd.clm_apply (hasFDerivAt_const _ _)).congr_of_eventuallyEq e1)
    have a2 := (wd_fd hU hdx hz).unique
      ((hd.clm_apply (hasFDerivAt_const _ _)).congr_of_eventuallyEq e2)
    have hs := (hw.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp)
    have b1 : ⟪fderiv ℝ (gx w) (t, x) (1, 0), h⟫ =
        fderiv ℝ (fderiv ℝ w) (t, x) (1, 0) (0, h) := by
      simpa using congr($a1 (1, 0))
    rw [(wd_eq hU hdx hz).1, a2, b1, hs]
    simp

/-- If `w` vanishes outside a closed set `S`, then its partial derivatives also vanish outside
`S`. -/
private theorem wd_zero {S : Set (ℝ^N)} (hS : IsClosed S) (h0 : ∀ z : ℝ × ℝ^N, z.2 ∉ S → w z = 0)
    {z : ℝ × ℝ^N} (hz : z.2 ∉ S) : gx w z = 0 ∧ hx w z = 0 ∧ dx w z = 0 := by
  have h1 : ∀ z : ℝ × ℝ^N, z.2 ∉ S → gx w z = 0 := fun z hz => by
    have : (fun x => w (z.1, x)) =ᶠ[𝓝 z.2] fun _ => 0 :=
      eventually_of_mem (hS.isOpen_compl.mem_nhds hz) fun x hx => h0 (z.1, x) hx
    simp [gx, gradient, this.fderiv_eq]
  have h2 : (fun x => gx w (z.1, x)) =ᶠ[𝓝 z.2] fun _ => 0 :=
    eventually_of_mem (hS.isOpen_compl.mem_nhds hz) fun x hx => h1 (z.1, x) hx
  exact ⟨h1 z hz, by simp [hx, h2.fderiv_eq], by
    simp [dx, show (fun t => w (t, z.2)) = fun _ => 0 from funext fun t => h0 (t, z.2) hz]⟩

/-- A continuous function with compact support in `x` is bounded on `[0, T]`. -/
private theorem wd_bdd {F : Type*} [NormedAddCommGroup F] {S : Set (ℝ^N)} (hS : IsCompact S)
    {f : ℝ × (ℝ^N) → F}
    (hf : ContinuousOn f U) {T : ℝ} (hT : Icc 0 T ×ˢ univ ⊆ U)
    (h0 : ∀ z : ℝ × ℝ^N, z.2 ∉ S → f z = 0) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ y, ‖f (t, y)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn
    (hf.mono ((prod_mono_right (subset_univ S)).trans hT))
  refine ⟨max C 0, le_max_right _ _, fun t ht y => ?_⟩
  by_cases hy : y ∈ S
  · exact (hC (t, y) ⟨ht, hy⟩).trans (le_max_left _ _)
  · simp [h0 (t, y) hy]

end

section

/-! Pull-backs of functions of `(t, x)` by the coordinates of a chart. -/

variable {F : Type*} [NormedAddCommGroup F]

/-- The normal derivative of an even function vanishes on the hyperplane. -/
private theorem wd_even {f : (ℝ^N) → ℝ} {e y : ℝ^N} (he : ‖e‖ = 1) (hf : ∀ y, f (rfl' e y) = f y)
    (hy : ⟪y, e⟫ = 0) {L : (ℝ^N) →L[ℝ] ℝ} (h : HasFDerivAt f L y) : L e = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => f (y + s • e)) (L e) 0 := h.hasLineDerivAt e
  have h2 : HasDerivAt (fun s : ℝ => f (y + s • -e)) (L (-e)) 0 := h.hasLineDerivAt (-e)
  have h3 : (fun s : ℝ => f (y + s • -e)) = fun s => f (y + s • e) := funext fun s => by
    rw [← hf (y + s • e)]
    congr 1
    simp only [rfl', inner_add_left, inner_smul_left, hy, real_inner_self_eq_norm_sq, he]
    simp only [conj_trivial]
    module
  have h4 := (h3 ▸ h2).unique h1
  rw [map_neg] at h4
  linarith

/-- the adjoint as a continuous linear map -/
private noncomputable def wd_adj (N : ℕ) : ((ℝ^N) →L[ℝ] ℝ^N) →L[ℝ] (ℝ^N) →L[ℝ] ℝ^N :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℝ^N)
    (F := ℝ^N)).toContinuousLinearEquiv.toContinuousLinearMap

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {x₀ : ℝ^N} {lam δ : ℝ} (c : Ch Ω ρ x₀ lam δ)

include c in
private theorem Ch.wd_out {f : ℝ × (ℝ^N) → F} (h0 : ∀ t, ∀ x ∈ closure Ω ∩ Metric.ball x₀ c.r,
    c.Ψ x ∉ tsupport c.θ → f (t, x) = 0) {x : ℝ^N} (hx : x ∉ Metric.ball x₀ c.r) :
    ∀ᶠ y in 𝓝 x, y ∈ closure Ω → ∀ t,
      (Metric.ball x₀ c.r).indicator (fun y => f (t, y)) y = 0 := by
  have h : x ∈ (Metric.closedBall x₀ (c.r / 2))ᶜ := fun h => hx
    (Metric.closedBall_subset_ball (by linarith [c.hr]) h)
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy hyc t
  by_cases hb : y ∈ Metric.ball x₀ c.r
  · rw [indicator_of_mem hb]
    exact h0 t y ⟨hyc, hb⟩ fun h => hy (Metric.ball_subset_closedBall (c.supp y ⟨hyc, hb⟩ h))
  · exact indicator_of_notMem hb _

/-- Extension by zero outside the ball of the chart preserves continuity. -/
private theorem Ch.wd_cont {f : ℝ × (ℝ^N) → F} (h0 : ∀ t, ∀ x ∈ closure Ω ∩ Metric.ball x₀ c.r,
    c.Ψ x ∉ tsupport c.θ → f (t, x) = 0) {Z : Set (ℝ^N)} (hZ : Z ⊆ closure Ω) {I : Set ℝ}
    (hf : ContinuousOn f (I ×ˢ (Z ∩ Metric.ball x₀ c.r))) :
    ContinuousOn (uncurry fun t => (Metric.ball x₀ c.r).indicator fun y => f (t, y))
      (I ×ˢ Z) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hs : ∀ᶠ z in 𝓝[I ×ˢ Z] (t, x), z ∈ I ×ˢ Z := self_mem_nhdsWithin
  have hn : ∀ {V : Set (ℝ^N)}, V ∈ 𝓝 x → ∀ᶠ z in 𝓝[I ×ˢ Z] (t, x), z.2 ∈ V := fun hV =>
    nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds hV)
  by_cases hb : x ∈ Metric.ball x₀ c.r
  · have hn := hn (Metric.isOpen_ball.mem_nhds hb)
    refine ((hf (t, x) ⟨ht, hx, hb⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
      (by rw [uncurry, indicator_of_mem hb])
    · filter_upwards [hs, hn] with z hz hzb using ⟨hz.1, hz.2, hzb⟩
    · filter_upwards [hn] with z hz using by rw [uncurry, indicator_of_mem hz]
  · refine (continuousWithinAt_const (b := (0 : F))).congr_of_eventuallyEq ?_
      (by rw [uncurry, indicator_of_notMem hb])
    filter_upwards [hs, hn (c.wd_out h0 hb)] with z hz h using h (hZ hz.2) z.1

/-- Extension by zero outside the ball of the chart preserves derivatives. -/
private theorem Ch.wd_diff [NormedSpace ℝ F] (hΩ : IsOpen Ω) {f : ℝ × (ℝ^N) → F}
    (h0 : ∀ t, ∀ x ∈ closure Ω ∩ Metric.ball x₀ c.r, c.Ψ x ∉ tsupport c.θ → f (t, x) = 0)
    {t : ℝ} {x : ℝ^N} (hx : x ∈ Ω) {L : (ℝ^N) →L[ℝ] F}
    (h1 : x ∈ Metric.ball x₀ c.r → HasFDerivAt (fun y => f (t, y)) L x)
    (h2 : x ∉ Metric.ball x₀ c.r → L = 0) :
    HasFDerivAt ((Metric.ball x₀ c.r).indicator fun y => f (t, y)) L x := by
  by_cases hb : x ∈ Metric.ball x₀ c.r
  · refine (h1 hb).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with z hz using indicator_of_mem hz _
  · rw [h2 hb]
    refine (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hx, c.wd_out h0 hb] with z hz h using h (subset_closure hz) t

private theorem Ch.wd_D {x : ℝ^N} (hx : x ∈ closure Ω ∩ Metric.ball x₀ c.r) :
    ‖c.D x‖ ≤ δ * lam + |lam| := by
  have h := norm_add_le (c.D x - lam • ContinuousLinearMap.id ℝ (ℝ^N))
    (lam • ContinuousLinearMap.id ℝ (ℝ^N))
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h
  exact h.trans (add_le_add (c.bD x hx)
    (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le))

variable {U : Set (ℝ × ℝ^N)} {u : ℝ × (ℝ^N) → ℝ} {T : ℝ}

/-- Values and gradients of the pull-back of a smooth function. -/
private theorem Ch.wd_pull (hΩ : IsOpen Ω) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (h0 : ∀ z : ℝ × ℝ^N, z.2 ∉ tsupport c.θ → u z = 0) (hT : Icc 0 T ×ˢ univ ⊆ U) :
    ContinuousOn (uncurry fun t => (Metric.ball x₀ c.r).indicator fun x => u (t, c.Ψ x))
      (Icc 0 T ×ˢ closure Ω) ∧
    ContinuousOn (uncurry fun t => (Metric.ball x₀ c.r).indicator fun x =>
      (c.D x).adjoint (gx u (t, c.Ψ x))) (Icc 0 T ×ˢ closure Ω) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      HasFDerivAt ((Metric.ball x₀ c.r).indicator fun x => u (t, c.Ψ x))
        (innerSL ℝ ((Metric.ball x₀ c.r).indicator
          (fun x => (c.D x).adjoint (gx u (t, c.Ψ x))) x)) x) ∧
    ∃ C, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      |(Metric.ball x₀ c.r).indicator (fun x => u (t, c.Ψ x)) x| ≤ C ∧
      ‖(Metric.ball x₀ c.r).indicator (fun x => (c.D x).adjoint (gx u (t, c.Ψ x))) x‖ ≤ C := by
  have hz := fun (z : ℝ × ℝ^N) hz => (wd_zero (isClosed_tsupport c.θ) h0 (z := z) hz).1
  have hg := (wd_smooth hU hu).1.continuousOn
  have hΨ : ContinuousOn (fun z : ℝ × ℝ^N => (z.1, c.Ψ z.2))
      (Icc 0 T ×ˢ (closure Ω ∩ Metric.ball x₀ c.r)) :=
    continuousOn_fst.prodMk (c.cΨ.comp continuousOn_snd fun z hz => hz.2)
  have hm : MapsTo (fun z : ℝ × ℝ^N => (z.1, c.Ψ z.2))
      (Icc 0 T ×ˢ (closure Ω ∩ Metric.ball x₀ c.r)) U := fun z hz => hT ⟨hz.1, mem_univ _⟩
  obtain ⟨C₁, hC₁, h₁⟩ := wd_bdd c.sθ.2.1 hu.continuousOn hT h0
  obtain ⟨C₂, hC₂, h₂⟩ := wd_bdd c.sθ.2.1 hg hT hz
  refine ⟨c.wd_cont (f := fun z => u (z.1, c.Ψ z.2)) (fun t x _ h => h0 (t, c.Ψ x) h) subset_rfl
    (hu.continuousOn.comp hΨ hm), c.wd_cont (f := fun z => (c.D z.2).adjoint (gx u (z.1, c.Ψ z.2)))
    (fun t x _ h => by simp [hz (t, c.Ψ x) h]) subset_rfl
    (ContinuousOn.clm_apply ((wd_adj N).continuous.comp_continuousOn
      (c.cD.comp continuousOn_snd fun z hz => hz.2)) (hg.comp hΨ hm)), fun t ht x hx => ?_,
    max C₁ ((δ * lam + |lam|) * C₂), fun t ht x hx => ?_⟩
  · refine c.wd_diff hΩ (f := fun z => u (z.1, c.Ψ z.2)) (fun t x _ h => h0 (t, c.Ψ x) h) hx
      (fun hb => ?_) fun hb => by simp [hb]
    refine ((wd_deriv hU hu (hT ⟨ht, mem_univ (c.Ψ x)⟩)).1.comp x (c.dΨ x ⟨hx, hb⟩)).congr_fderiv
      (ContinuousLinearMap.ext fun h => ?_)
    rw [indicator_of_mem hb]
    simp [ContinuousLinearMap.adjoint_inner_left]
  · by_cases hb : x ∈ Metric.ball x₀ c.r
    · have hD := c.wd_D ⟨subset_closure hx, hb⟩
      rw [indicator_of_mem hb, indicator_of_mem hb]
      refine ⟨(h₁ t ht _).trans (le_max_left _ _), (ContinuousLinearMap.le_opNorm _ _).trans
        (le_trans ?_ (le_max_right _ _))⟩
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hD (h₂ t ht _) (norm_nonneg _) ((norm_nonneg _).trans hD)
    · simp [hb, hC₁]

end

section

/-! Pull-backs of smooth functions, even across the boundary, are nice. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {x₀ : ℝ^N} {lam δ : ℝ}
  {U : Set (ℝ × ℝ^N)} {u : ℝ × (ℝ^N) → ℝ} {T : ℝ}

/-- the Hessian of the pull-back of `u` -/
private noncomputable def Ch.wd_h (c : Ch Ω ρ x₀ lam δ) (u : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) :
    (ℝ^N) →L[ℝ] ℝ^N :=
  (c.D z.2).adjoint ∘L hx u (z.1, c.Ψ z.2) ∘L c.D z.2 +
    (wd_adj N ∘L c.H z.2).flip (gx u (z.1, c.Ψ z.2))

/-- The Hessian of the pull-back of a smooth function. -/
private theorem Ch.wd_hess (c : Ch Ω ρ x₀ lam δ) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (h0 : ∀ z : ℝ × ℝ^N, z.2 ∉ tsupport c.θ → u z = 0)
    (hT : Icc 0 T ×ˢ univ ⊆ U) :
    ContinuousOn (uncurry fun t => (Metric.ball x₀ c.r).indicator fun x => c.wd_h u (t, x))
      (Icc 0 T ×ˢ Ω) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasFDerivAt
      ((Metric.ball x₀ c.r).indicator fun x => (c.D x).adjoint (gx u (t, c.Ψ x)))
      ((Metric.ball x₀ c.r).indicator (fun x => c.wd_h u (t, x)) x) x) ∧
    ∃ C, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      ‖(Metric.ball x₀ c.r).indicator (fun x => c.wd_h u (t, x)) x‖ ≤ C := by
  have hz := fun (z : ℝ × ℝ^N) hz => wd_zero (isClosed_tsupport c.θ) h0 (z := z) hz
  obtain ⟨hg, hh, -⟩ := wd_smooth hU hu
  have hs : Ω ∩ Metric.ball x₀ c.r ⊆ closure Ω ∩ Metric.ball x₀ c.r :=
    inter_subset_inter_left _ subset_closure
  have hm2 : MapsTo Prod.snd (Icc 0 T ×ˢ (Ω ∩ Metric.ball x₀ c.r)) (Ω ∩ Metric.ball x₀ c.r) :=
    fun z hz => hz.2
  have hΨ : ContinuousOn (fun z : ℝ × ℝ^N => (z.1, c.Ψ z.2))
      (Icc 0 T ×ˢ (Ω ∩ Metric.ball x₀ c.r)) :=
    continuousOn_fst.prodMk ((c.cΨ.mono hs).comp continuousOn_snd hm2)
  have hm : MapsTo (fun z : ℝ × ℝ^N => (z.1, c.Ψ z.2))
      (Icc 0 T ×ˢ (Ω ∩ Metric.ball x₀ c.r)) U := fun z hz => hT ⟨hz.1, mem_univ _⟩
  have hD := (c.cD.mono hs).comp continuousOn_snd hm2
  obtain ⟨C₁, hC₁, h₁⟩ := wd_bdd c.sθ.2.1 hg.continuousOn hT fun z h => (hz z h).1
  obtain ⟨C₂, hC₂, h₂⟩ := wd_bdd c.sθ.2.1 hh.continuousOn hT fun z h => (hz z h).2.1
  refine ⟨c.wd_cont (f := c.wd_h u) (fun t x _ h => ?_) subset_closure ?_, fun t ht x hx =>
    c.wd_diff hΩ (f := fun z => (c.D z.2).adjoint (gx u (z.1, c.Ψ z.2)))
      (fun t x _ h => by simp [(hz (t, c.Ψ x) h).1]) hx (fun hb => ?_) fun hb => by simp [hb],
    max 0 ((δ * lam + |lam|) * (C₂ * (δ * lam + |lam|)) + ‖wd_adj N‖ * c.K * C₁),
    fun t ht x hx => ?_⟩
  · simp [Ch.wd_h, (hz (t, c.Ψ x) h).1, (hz (t, c.Ψ x) h).2.1]
  · exact (((wd_adj N).continuous.comp_continuousOn hD).clm_comp
      ((hh.continuousOn.comp hΨ hm).clm_comp hD)).add
      (((ContinuousLinearMap.flipₗᵢ ℝ (ℝ^N) (ℝ^N) (ℝ^N)).continuous.comp_continuousOn
        (continuousOn_const.clm_comp (c.cH.comp continuousOn_snd hm2))).clm_apply
        (hg.continuousOn.comp hΨ hm))
  · rw [indicator_of_mem hb]
    exact ((wd_adj N).hasFDerivAt.comp x (c.dD x ⟨hx, hb⟩)).clm_apply
      ((wd_deriv hU hu (hT ⟨ht, mem_univ (c.Ψ x)⟩)).2.1.comp x (c.dΨ x ⟨hx, hb⟩))
  · by_cases hb : x ∈ Metric.ball x₀ c.r
    · have hD := c.wd_D ⟨subset_closure hx, hb⟩
      have hd := (norm_nonneg _).trans hD
      have hK := (norm_nonneg (c.H x)).trans (c.bH x ⟨hx, hb⟩)
      rw [indicator_of_mem hb]
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans (le_max_right _ _))
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul hD ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (h₂ t ht _) hD (norm_nonneg _) hC₂)) (norm_nonneg _) hd
      · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [ContinuousLinearMap.opNorm_flip]
        exact mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (c.bH x ⟨hx, hb⟩) (norm_nonneg _))) (h₁ t ht _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg (wd_adj N)) hK)
    · simp [hb]

/-- Pull-backs of smooth functions, even across the boundary, are nice. -/
private theorem Ch.pb_nice (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) {x₀ : ℝ^N} {lam δ : ℝ} (hl : 0 < lam)
    (hδ1 : δ ≤ 1 / 2) (c : Ch Ω ρ x₀ lam δ) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {v : ℝ × (ℝ^N) → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Ioi (-ε) ×ˢ univ)) (he : ∀ t y, v (t, rfl' c.e y) = v (t, y)) :
    ∃ g', Nice Ω ρ T (c.pb v) g' := by
  have _ := And.intro hN (And.intro hl (And.intro hδ1 hT))
  let w : ℝ × (ℝ^N) → ℝ := fun z => c.θ z.2 * v z
  have ho := om_open hΩ
  have hU : IsOpen (Ioi (-ε) ×ˢ (univ : Set (ℝ^N))) := isOpen_Ioi.prod isOpen_univ
  have hT' : Icc 0 T ×ˢ (univ : Set (ℝ^N)) ⊆ Ioi (-ε) ×ˢ univ :=
    prod_mono_left fun t ht => (neg_lt_zero.2 hε).trans_le ht.1
  have hw : ContDiffOn ℝ ∞ w (Ioi (-ε) ×ˢ univ) :=
    (c.sθ.1.comp contDiff_snd).contDiffOn.mul hv
  have h0 : ∀ z : ℝ × ℝ^N, z.2 ∉ tsupport c.θ → w z = 0 := fun z hz => by
    simp [w, image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨a1, a2, a3, C₁, a4⟩ := c.wd_pull ho hU hw h0 hT'
  obtain ⟨b1, b2, b3, C₂, b4⟩ := c.wd_pull ho hU (wd_smooth hU hw).2.2
    (fun z hz => (wd_zero (isClosed_tsupport c.θ) h0 hz).2.2) hT'
  obtain ⟨d1, d2, C₃, d3⟩ := c.wd_hess ho hU hw h0 hT'
  have hd := fun t ht x => wd_deriv hU hw (hT' ⟨ht, mem_univ (c.Ψ x)⟩ : (t, c.Ψ x) ∈ _)
  have hs : Icc 0 T ×ˢ Ω ⊆ Icc 0 T ×ˢ closure Ω := prod_mono_right subset_closure
  refine ⟨fun t => (Metric.ball x₀ c.r).indicator fun x => (c.D x).adjoint (gx (dx w) (t, c.Ψ x)),
    a1, a2, b1.mono hs, b2.mono hs, d1, ⟨max C₂ C₃, fun t ht x hx => ⟨(b4 t ht x hx).1.trans
      (le_max_left _ _), (b4 t ht x hx).2.trans (le_max_left _ _), (d3 t ht x hx).trans
      (le_max_right _ _)⟩⟩, a3, d2, fun t ht x hx => ?_, fun t ht x hx => ?_, b3,
      fun t ht x hx => ?_⟩
  · by_cases hb : x ∈ Metric.ball x₀ c.r
    · simpa only [Ch.pb, indicator_of_mem hb] using (hd t ht x).2.2.1
    · simpa only [Ch.pb, indicator_of_notMem hb] using hasDerivAt_const t (0 : ℝ)
  · by_cases hb : x ∈ Metric.ball x₀ c.r
    · simp only [Ch.pb, indicator_of_mem hb]
      exact (c.D x).adjoint.hasFDerivAt.comp_hasDerivAt t (hd t ht x).2.2.2
    · simpa only [Ch.pb, indicator_of_notMem hb] using hasDerivAt_const t (0 : ℝ^N)
  · by_cases hb : x ∈ Metric.ball x₀ c.r
    · obtain ⟨h1, k, hk⟩ := c.bdry x ⟨hx, hb⟩
      have hev := c.evθ.resolve_left (nonempty_iff_ne_empty.1 ⟨x, hx, hb⟩)
      have h2 := wd_even c.he (fun y => by simp only [w, (hev y).1, he]) h1 (hd t ht x).1
      rw [innerSL_apply_apply] at h2
      have h3 : ∀ y, fderiv ℝ ρ x y = ⟪gradient ρ x, y⟫ := fun y => by simp [gradient]
      simp only [Ch.pb, indicator_of_mem hb]
      rw [h3, ContinuousLinearMap.adjoint_inner_right, hk, inner_smul_left, real_inner_comm]
      exact mul_eq_zero_of_right _ h2
    · simp [Ch.pb, hb]

end

section

/-! Heat flow of continuous functions with compact support. -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem wl_eq {t : ℝ} (ht : 0 < t) (x : ℝ^N) :
    hk t x = (4 * Real.pi * t) ^ (-(N : ℝ) / 2) * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
  rw [hk, ite_eq_left ht]
  congr 2
  ring

private theorem wl_meas : Measurable fun q : ℝ × ℝ^N => hk q.1 q.2 := by
  unfold hk
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (by fun_prop) (by simp)

private theorem wl_mass {t : ℝ} (ht : 0 < t) : ∫ x : ℝ^N, hk t x = 1 := by
  simp_rw [wl_eq ht]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin, show Real.pi / (1 / (4 * t)) = 4 * Real.pi * t by field_simp,
    ← Real.rpow_add (by positivity), show -(N : ℝ) / 2 + N / 2 = 0 by ring, Real.rpow_zero]

private theorem wl_int {t : ℝ} (ht : 0 < t) : Integrable (hk (N := N) t) :=
  .of_integral_ne_zero (by rw [wl_mass ht]; exact one_ne_zero)

private theorem wl_exp {t : ℝ} (ht : 0 < t) (u : ℝ^N) :
    ‖u‖ ≤ (1 + t) * Real.exp (1 / (4 * t) * ‖u‖ ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have : (1 + t) * (1 / (4 * t) * ‖u‖ ^ 2 + 1) =
      1 + t + 1 / (4 * t) * ‖u‖ ^ 2 + ‖u‖ ^ 2 / 4 := by field_simp; ring
  rw [this]
  nlinarith [sq_nonneg (‖u‖ - 2), show 0 ≤ 1 / (4 * t) * ‖u‖ ^ 2 by positivity]

private theorem wl_mom {t : ℝ} (ht : 0 < t) : Integrable fun x : ℝ^N => hk t x * ‖x‖ := by
  have h : Integrable fun x : ℝ^N => Real.exp (-(1 / (8 * t)) * ‖x‖ ^ 2) :=
    .of_integral_ne_zero (by
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]; positivity)
  refine (h.const_mul ((4 * Real.pi * t) ^ (-(N : ℝ) / 2) * (1 + 2 * t))).mono'
    ((wl_int ht).1.mul continuous_norm.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hk_nonneg t x) (norm_nonneg x)), wl_eq ht, mul_assoc,
    mul_assoc ((4 * Real.pi * t) ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ‖x‖ ≤ (1 + 2 * t) * Real.exp (1 / (8 * t) * ‖x‖ ^ 2) := by
    simpa [← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num] using
      wl_exp (mul_pos two_pos ht) x
  calc _ ≤ Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) *
      ((1 + 2 * t) * Real.exp (1 / (8 * t) * ‖x‖ ^ 2)) := by gcongr
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      field_simp
      ring

private theorem wl_A : 0 ≤ ∫ w : ℝ^N, hk 1 w * ‖w‖ :=
  integral_nonneg fun w => mul_nonneg (hk_nonneg 1 w) (norm_nonneg w)

private theorem wl_scale {t : ℝ} (ht : 0 < t) (g : (ℝ^N) → W) :
    ∫ z, hk t z • g z = ∫ w, hk 1 w • g (√t • w) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have h := Measure.integral_comp_smul volume (fun z => √t ^ N • hk t z • g z) √t
  rw [integral_smul _ fun z => hk t z • g z, finrank_euclideanSpace_fin, smul_smul,
    abs_of_pos (by positivity), inv_mul_cancel₀ (by positivity), one_smul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [smul_smul]
  congr 1
  rw [wl_eq ht, wl_eq one_pos, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.sq_sqrt ht.le,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_one,
    Real.mul_rpow (z := -(N : ℝ) / 2) (by positivity) ht.le, ← mul_assoc, mul_left_comm,
    ← Real.rpow_add ht, show 1 / 2 * (N : ℝ) + -N / 2 = 0 by ring, Real.rpow_zero, mul_one]
  congr 2
  field_simp

/-- the heat flow of `F`, constant in time for `t ≤ 0` -/
private noncomputable def wlV (F : (ℝ^N) → W) (z : ℝ × ℝ^N) : W := ∫ w, hk 1 w • F (z.2 - √z.1 • w)

private theorem wl_ker {t : ℝ} (ht : 0 < t) (F : (ℝ^N) → W) (x : ℝ^N) :
    wlV F (t, x) = ∫ y, hk t (x - y) • F y := by
  rw [wlV, ← wl_scale ht fun z => F (x - z),
    ← integral_sub_left_eq_self (fun z => hk t z • F (x - z)) volume x]
  simp

private theorem wl_bd {V : Type*} [NormedAddCommGroup V] {F : (ℝ^N) → V} (hF : Continuous F)
    (hc : HasCompactSupport F) :
    ∃ M, 0 ≤ M ∧ ∀ x, ‖F x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hF
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

private theorem wl_ig {F : (ℝ^N) → W} (hF : Continuous F) (hc : HasCompactSupport F) (z : ℝ × ℝ^N) :
    Integrable fun w => hk 1 w • F (z.2 - √z.1 • w) := by
  obtain ⟨M, -, hM⟩ := wl_bd hF hc
  exact (wl_int one_pos).smul_bdd M
    (hF.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun w => hM _)

private theorem wl_le {F : (ℝ^N) → W} {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (z : ℝ × ℝ^N) :
    ‖wlV F z‖ ≤ M := by
  refine (norm_integral_le_of_norm_le ((wl_int one_pos).mul_const M)
    (.of_forall fun w => ?_)).trans_eq (by rw [integral_mul_const, wl_mass one_pos, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hk_nonneg 1 w)]
  exact mul_le_mul_of_nonneg_left (hM _) (hk_nonneg 1 w)

private theorem wl_unif {F : (ℝ^N) → W} (hF : Continuous F) (hc : HasCompactSupport F) :
    TendstoUniformlyOn (fun (a : ℝ) z => wlV F (a + z.1, z.2)) (wlV F) (𝓝[>] 0)
      (Icc 0 1 ×ˢ univ) := by
  obtain ⟨M, hM0, hM⟩ := wl_bd hF hc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hF)
    (ε / 2) (half_pos hε)
  have hA := wl_A (N := N)
  have hl : Tendsto (fun a : ℝ => ε / 2 + 2 * M / δ * √a * ∫ w : ℝ^N, hk 1 w * ‖w‖) (𝓝[>] 0)
      (𝓝 (ε / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  filter_upwards [hl.eventually_lt_const (half_lt_self hε), self_mem_nhdsWithin] with a ha ha0
  rintro ⟨t, x⟩ ⟨ht, -⟩
  refine lt_of_le_of_lt ?_ ha
  have h0 : √(a + t) - √t ≤ √a := by
    rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (le_of_lt ha0), Real.sq_sqrt ht.1, Real.sqrt_nonneg a,
      Real.sqrt_nonneg t, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg t)]
  have h1 : 0 ≤ √(a + t) - √t := sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith [mem_Ioi.1 ha0]))
  rw [dist_comm, dist_eq_norm, wlV, wlV, ← integral_sub (wl_ig hF hc _) (wl_ig hF hc _)]
  refine (norm_integral_le_of_norm_le (((wl_int one_pos).const_mul (ε / 2)).add
    ((wl_mom one_pos).const_mul (2 * M / δ * √a))) (.of_forall fun w => ?_)).trans_eq ?_
  · have h2 : ‖F (x - √(a + t) • w) - F (x - √t • w)‖ ≤ ε / 2 + 2 * M / δ * √a * ‖w‖ := by
      have h3 : dist (x - √(a + t) • w) (x - √t • w) ≤ √a * ‖w‖ := by
        rw [dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg h1]
        gcongr
      by_cases h4 : dist (x - √(a + t) • w) (x - √t • w) < δ
      · rw [← dist_eq_norm]
        exact (h h4).le.trans (le_add_of_nonneg_right (by positivity))
      · have h5 : 1 ≤ √a * ‖w‖ / δ := (one_le_div hδ).2 ((not_lt.1 h4).trans h3)
        calc _ ≤ M + M := (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
          _ ≤ 2 * M * (√a * ‖w‖ / δ) := by nlinarith
          _ = 2 * M / δ * √a * ‖w‖ := by ring
          _ ≤ _ := by linarith
    simp only [Pi.add_apply]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hk_nonneg 1 w)]
    exact (mul_le_mul_of_nonneg_left h2 (hk_nonneg 1 w)).trans_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add ((wl_int one_pos).const_mul _) ((wl_mom one_pos).const_mul _),
      integral_const_mul, integral_const_mul, wl_mass one_pos, mul_one]

private theorem wl_smooth {f : (ℝ^N) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContDiffOn ℝ ∞ (wlV f) (Ioi 0 ×ˢ univ) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : ℝ^N) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let g : ℝ × (ℝ^N) → (ℝ^N) → ℝ := fun q y => hk q.1 (q.2 + y) * χ y
  have hg : ContDiffOn ℝ ∞ ↿g ((Ioi 0 ×ˢ univ) ×ˢ univ) := by
    have h : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ^N) × ℝ^N => (4 * Real.pi * q.1.1) ^ (-(N : ℝ) / 2) *
        Real.exp (-(1 / (4 * q.1.1)) * ‖q.1.2 + q.2‖ ^ 2) * χ q.2) ((Ioi 0 ×ˢ univ) ×ˢ univ) := by
      have h0 : ∀ q ∈ ((Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ^N))) ×ˢ (univ : Set (ℝ^N))),
          4 * Real.pi * q.1.1 ≠ 0 ∧ 4 * q.1.1 ≠ 0 := fun q hq => by
        have : 0 < q.1.1 := hq.1.1
        constructor <;> positivity
      refine ((ContDiffOn.rpow_const_of_ne (by fun_prop) fun q hq => (h0 q hq).1).mul
        (ContDiffOn.exp (((contDiffOn_const.div (by fun_prop) fun q hq => (h0 q hq).2).neg).mul
          (ContDiff.contDiffOn (ContDiff.norm_sq ℝ (by fun_prop)))))).mul
        (χ.contDiff.comp contDiff_snd).contDiffOn
    exact h.congr fun q hq => by
      change hk q.1.1 (q.1.2 + q.2) * χ q.2 = _
      rw [wl_eq hq.1.1]
  have h := contDiffOn_convolution_right_with_param (μ := volume) (f := f)
    (ContinuousLinearMap.mul ℝ ℝ) (isOpen_Ioi.prod isOpen_univ)
    (isCompact_closedBall (0 : ℝ^N) (|R| + 2)) (fun q y _ hy => by
      have : χ y = 0 := by
        rw [← notMem_support, χ.support_eq]
        exact fun h => hy (Metric.ball_subset_closedBall h)
      simp [g, this]) hf.locallyIntegrable hg
  refine (h.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun q hq => ⟨hq, mem_univ (0 : ℝ^N)⟩).congr fun q hq => ?_
  rw [show q = (q.1, q.2) from rfl, wl_ker hq.1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.mul_apply', g, id, smul_eq_mul, zero_sub, ← sub_eq_add_neg]
  by_cases hy : f y = 0
  · simp [hy]
  · have : χ (-y) = 1 := χ.one_of_mem_closedBall (by
      have := hR (subset_tsupport f hy)
      rw [mem_closedBall_zero_iff] at this ⊢
      rw [norm_neg]
      exact this.trans ((le_abs_self R).trans (by simp [χ])))
    rw [this]
    ring

private theorem wl_even {e : ℝ^N} (he : ‖e‖ = 1) {f : (ℝ^N) → W} (hr : ∀ y, f (rfl' e y) = f y)
    (t : ℝ)
    (y : ℝ^N) : wlV f (t, rfl' e y) = wlV f (t, y) := by
  let R := (ℝ ∙ e)ᗮ.reflection
  have hR : ∀ z, R z = rfl' e z := fun z => by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
      Submodule.starProjection_unit_singleton ℝ he, rfl', real_inner_comm, two_smul, two_mul,
      add_smul]
    abel
  rw [wlV, ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [← hR, ← map_smul, ← map_sub]
  rw [hR (y - _), hr]
  simp [hk]

private theorem wl_dg {f : (ℝ^N) → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ^N) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  (hf.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt

private theorem wl_cg {f : (ℝ^N) → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (ℝ^N)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private theorem wl_sg {f : (ℝ^N) → ℝ} (hc : HasCompactSupport f) : HasCompactSupport (gradient f) :=
  (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (ℝ^N)).symm) (map_zero _)

private theorem wl_grad {f : (ℝ^N) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    gx (wlV f) = wlV (gradient f) := by
  funext z
  obtain ⟨M, -, hM⟩ := wl_bd (wl_cg hf) (wl_sg hc)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := z.2) (s := univ)
    (F := fun x w => hk 1 w • f (x - √z.1 • w))
    (F' := fun x w => hk 1 w • innerSL ℝ (gradient f (x - √z.1 • w)))
    (bound := fun w => hk 1 w * M) univ_mem
    (.of_forall fun x => (wl_ig hf.continuous hc (z.1, x)).1) (wl_ig hf.continuous hc z)
    ((wl_int one_pos).1.smul (by
      have := wl_cg hf
      exact Continuous.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun w x _ => by
      rw [norm_smul, Real.norm_of_nonneg (hk_nonneg 1 w), innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (hM _) (hk_nonneg 1 w))
    ((wl_int one_pos).mul_const M)
    (.of_forall fun w x _ => ((hasFDerivAt_comp_sub (√z.1 • w)).2 (wl_dg hf _)).const_smul (hk 1 w))
  have h2 : ∫ w, hk 1 w • innerSL ℝ (gradient f (z.2 - √z.1 • w)) =
      innerSL ℝ (wlV (gradient f) z) := by
    rw [wlV, ← (innerSL ℝ).integral_comp_comm (wl_ig (wl_cg hf) (wl_sg hc) z)]
    simp
  rw [h2] at h
  exact HasGradientAt.gradient h

private theorem wl_hess {F : (ℝ^N) → W} (hF : Continuous F) (hc : HasCompactSupport F) {t : ℝ}
    (ht : 0 < t) (x : ℝ^N) : HasFDerivAt (fun x => wlV F (t, x))
      (-(1 / (2 * t)) • ∫ z, hk t z • (innerSL ℝ z).smulRight (F (x - z))) x := by
  let c : ℝ := (4 * Real.pi * t) ^ (-(N : ℝ) / 2)
  have hdk : ∀ u : ℝ^N, HasFDerivAt (hk t) (hk t u • (-(1 / (2 * t))) • innerSL ℝ u) u := by
    intro u
    have h := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (-(1 / (4 * t)))).exp.const_mul c
    refine (h.congr_of_eventuallyEq (.of_forall fun y => wl_eq ht y)).congr_fderiv ?_
    rw [wl_eq ht]
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, c, nsmul_eq_mul]
    field_simp
    ring
  have hb : ∀ u : ℝ^N, hk t u * ‖u‖ ≤ c * (1 + t) := by
    intro u
    rw [wl_eq ht, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    exact wl_exp ht u
  have hm : ∀ x : ℝ^N, Continuous fun y : ℝ^N => hk t (x - y) := fun x => by
    simp_rw [wl_eq ht]
    fun_prop
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := x) (s := univ)
    (F := fun x y => hk t (x - y) • F y)
    (F' := fun x y => (hk t (x - y) • (-(1 / (2 * t))) • innerSL ℝ (x - y)).smulRight (F y))
    (bound := fun y => c * (1 + t) * (1 / (2 * t)) * ‖F y‖) univ_mem
    (.of_forall fun x => ((hm x).smul hF).aestronglyMeasurable)
    (((hm x).smul hF).integrable_of_hasCompactSupport hc.smul_left)
    (by
      have := hm x
      have h2 : Continuous fun y => (hk t (x - y) • (-(1 / (2 * t))) • innerSL ℝ (x - y)) := by
        fun_prop
      exact ((ContinuousLinearMap.smulRightL ℝ (ℝ^N) W).continuous₂.comp
        (h2.prodMk hF)).aestronglyMeasurable)
    (.of_forall fun y x _ => by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, innerSL_apply_norm,
        Real.norm_of_nonneg (hk_nonneg t _), norm_neg, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_left_comm, mul_comm (1 / (2 * t))]
      exact mul_le_mul_of_nonneg_right (hb _) (by positivity))
    ((hF.norm.integrable_of_hasCompactSupport hc.norm).const_mul _)
    (.of_forall fun y x _ => ((hasFDerivAt_comp_sub y).2 (hdk _)).smul_const (F y))
  simp_rw [wl_ker ht]
  refine h.congr_fderiv ?_
  rw [← integral_smul, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (.of_forall fun y => ?_)
  ext v
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul,
    sub_sub_cancel, smul_eq_mul]
  congr 1
  ring

private theorem wl_dt {f : (ℝ^N) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {t : ℝ}
    (ht : 0 < t) (x : ℝ^N) : HasDerivAt (fun s => wlV f (s, x))
      (-(1 / (2 * t)) • ∫ z, hk t z • innerSL ℝ z (gradient f (x - z))) t := by
  obtain ⟨M, hM0, hM⟩ := wl_bd (wl_cg hf) (wl_sg hc)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (s := Ioi (t / 2)) (F := fun s w => hk 1 w • f (x - √s • w))
    (F' := fun s w => hk 1 w • innerSL ℝ (gradient f (x - √s • w)) (-((1 / (2 * √s)) • w)))
    (bound := fun w => M * (1 / (2 * √(t / 2))) * (hk 1 w * ‖w‖)) (Ioi_mem_nhds (by linarith))
    (.of_forall fun s => (wl_ig hf.continuous hc (s, x)).1) (wl_ig hf.continuous hc (t, x))
    ((wl_int one_pos).1.smul (by
      have := wl_cg hf
      exact Continuous.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun w s hs => by
      rw [norm_smul, Real.norm_of_nonneg (hk_nonneg 1 w), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hk_nonneg 1 w)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [innerSL_apply_norm, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      have h1 : 0 < √(t / 2) := Real.sqrt_pos.2 (by positivity)
      have h2 : √(t / 2) ≤ √s := Real.sqrt_le_sqrt (le_of_lt hs)
      gcongr
      exact hM _)
    ((wl_mom one_pos).const_mul _)
    (.of_forall fun w s hs => ((wl_dg hf _).comp_hasDerivAt s (((Real.hasDerivAt_sqrt
      ((half_pos ht).trans hs).ne').smul_const w).const_sub x)).const_smul (hk 1 w))).2
  refine h.congr_deriv ?_
  rw [wl_scale ht, ← integral_smul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [innerSL_apply_apply, inner_neg_right, inner_smul_right, inner_smul_left, smul_eq_mul,
    real_inner_comm w]
  have h1 : 0 < √t := Real.sqrt_pos.2 ht
  have h2 : √t * √t = t := Real.mul_self_sqrt ht.le
  rw [show 1 / (2 * √t) = √t * (1 / (2 * t)) by field_simp; linarith]
  simp only [conj_trivial]
  ring

end

section

/-! Fractional Hardy inequality on a half-space, and even extension across a hyperplane. -/

local macro "wkH" e:term:max : term => `({y | 0 < ⟪y, $e⟫})

local macro "wkS" y:term:max e:term:max p:term:max : term =>
  `(ENNReal.ofReal ⟪$y, $e⟫ ^ (2 - $p))

variable {p : ℝ} {e : ℝ^N}

section

open ENNReal (ofReal ofReal_mul ofReal_ne_top)

private theorem wk_cv {v : ℝ^N} {l : ℝ} (hl : 0 < l) (hv : ⟪v, e⟫ = l - 1) {φ : (ℝ^N) → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ y, φ (y + ⟪y, e⟫ • v) = ofReal l⁻¹ * ∫⁻ y, φ y := by
  have hd : LinearMap.det (LinearMap.transvection (innerₛₗ ℝ e) v) = l := by
    rw [LinearMap.transvection.det, innerₛₗ_apply_apply, real_inner_comm, hv]
    ring
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ^N))
    (hd.trans_ne hl.ne')
  rw [hd, abs_of_pos (inv_pos.2 hl)] at h
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← h,
    lintegral_map hφ (LinearMap.continuous_of_finiteDimensional _).measurable]
  simp [LinearMap.transvection.apply, real_inner_comm]

private theorem wk_cs (b : ℝ^N) {r : ℝ} (hr : 0 < r) {φ : (ℝ^N) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ (b + r • y) = ofReal (r ^ N)⁻¹ * ∫⁻ y, φ y := by
  have h := Measure.map_addHaar_smul (volume : Measure (ℝ^N)) hr.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
  rw [← lintegral_add_left_eq_self φ b, ← smul_eq_mul, ← lintegral_smul_measure, ← h,
    lintegral_map (by fun_prop) (by fun_prop)]

/-- the enorm form of the Gagliardo integrand -/
private noncomputable def wk_D {F : Type*} [NormedAddCommGroup F] (p : ℝ) (u : (ℝ^N) → F)
    (x y : ℝ^N) :
    ℝ≥0∞ :=
  ‖u x - u y‖ₑ ^ p * ‖x - y‖ₑ ^ (-(N + p - 2))

/-- the Hardy integral -/
private noncomputable def wk_I (p : ℝ) (e : ℝ^N) (u : (ℝ^N) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in wkH e, ‖u y‖ₑ ^ p * wkS y e p

/-- the Gagliardo integral over the half-space -/
private noncomputable def wk_A {F : Type*} [NormedAddCommGroup F] (p : ℝ) (e : ℝ^N)
    (u : (ℝ^N) → F) :
    ℝ≥0∞ :=
  ∫⁻ y in wkH e, ∫⁻ z in wkH e, wk_D p u y z

private theorem wk_pw {s : ℝ} (hs : 0 < s) (q : ℝ) : ofReal s ^ q = ofReal (s ^ q) :=
  ENNReal.ofReal_rpow_of_pos hs

private theorem wk_neg (hp : 3 < p) {x y : ℝ≥0∞} (h : x ≤ y) :
    y ^ (-(N + p - 2)) ≤ x ^ (-(N + p - 2)) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  gcongr
  linarith [N.cast_nonneg (α := ℝ)]

private theorem wk_gag (hp : 3 < p) (G : (ℝ^N) → ℝ^N) (z : (ℝ^N) × ℝ^N) :
    ‖gagliardo N (2 - 2 / p) p G z‖ₑ = wk_D p G z.1 z.2 := by
  have h1 : (N : ℝ) + (2 - 2 / p - 1) * p = N + p - 2 := by
    field_simp
    ring
  rw [gagliardo, h1, Real.eNorm_of_nonneg (by positivity), wk_D]
  by_cases h : z.1 = z.2
  · simp [h, Real.zero_rpow (by linarith : p ≠ 0), ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  · rw [← ofReal_norm, ← ofReal_norm, wk_pw (norm_sub_pos_iff.2 h),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
      ← ofReal_mul (by positivity), Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]

private theorem wk_mH (e : ℝ^N) : MeasurableSet {y : ℝ^N | 0 < ⟪y, e⟫} :=
  measurableSet_lt (by fun_prop) (by fun_prop)

variable (hp : 3 < p) (he : ‖e‖ = 1)

include he

private theorem wk_inner (y : ℝ^N) : ⟪rfl' e y, e⟫ = -⟪y, e⟫ := by
  rw [rfl', inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]
  simp
  ring

private theorem wk_refl : ∃ R : (ℝ^N) ≃ₗᵢ[ℝ] ℝ^N, ⇑R = rfl' e ∧ ∀ y, R (R y) = y :=
  ⟨(ℝ ∙ e)ᗮ.reflection, funext fun y => by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, he, rfl',
      real_inner_comm]
    simp [two_smul, two_mul, add_smul], Submodule.reflection_reflection _⟩

private theorem wk_half {φ : (ℝ^N) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y = ∫⁻ y in wkH e, (φ y + φ (rfl' e y)) := by
  obtain ⟨R, hR, hRR⟩ := wk_refl he
  have h0 := Measure.addHaar_submodule (volume : Measure (ℝ^N)) (LinearMap.ker (innerₛₗ ℝ e))
    fun h => by
      have : e ∈ LinearMap.ker (innerₛₗ ℝ e) := h ▸ Submodule.mem_top
      simp [he] at this
  have h1 : (wkH e : Set (ℝ^N))ᶜ =ᵐ[volume] R ⁻¹' wkH e := by
    rw [eventuallyEqSet_iff]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    have hy : ⟪y, e⟫ ≠ 0 := by simpa [real_inner_comm] using hy
    simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, hR, wk_inner he, not_lt, neg_pos]
    exact ⟨fun h => lt_of_le_of_ne h hy, le_of_lt⟩
  have h2 := R.measurePreserving.setLIntegral_comp_preimage (wk_mH e)
    (hφ.comp R.continuous.measurable)
  simp only [comp_apply, hRR] at h2
  rw [← lintegral_add_compl φ (wk_mH e), setLIntegral_congr h1, lintegral_add_left hφ, ← hR, h2]

include hp

private theorem wk_abs : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : (ℝ^N) → ℝ, Continuous u →
    wk_I p e u ≠ ⊤ → wk_I p e u ≤ C * wk_A p e u := by
  have hee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  obtain ⟨κ, hκ0, hκ1, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ (2 * κ) ^ (p - 3) = 2 ^ (-p) := by
    refine ⟨2 ^ (-p / (p - 3)) / 2, by positivity, ?_, ?_⟩
    · gcongr
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · rw [mul_div_cancel₀ _ two_ne_zero, ← Real.rpow_mul zero_le_two,
        div_mul_cancel₀ _ (by linarith)]
  set H : Set (ℝ^N) := wkH e with hH
  have mH : MeasurableSet H := wk_mH e
  set B := Metric.ball e (1 / 2) with hB
  have vB : volume B ≠ 0 := (Metric.measure_ball_pos _ _ (by norm_num)).ne'
  have vB' : volume B ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(volume B)⁻¹ * (2 ^ (p - 1) * 2 * ofReal (2 ^ (N + p - 2) * (κ ^ N)⁻¹)),
    by finiteness, fun u hu hI => ?_⟩
  unfold wk_I at hI ⊢
  unfold wk_A
  set I := ∫⁻ y in H, ‖u y‖ₑ ^ p * wkS y e p with hId
  have hw : ∀ w ∈ B, 1 / 2 < ⟪w, e⟫ ∧ ⟪w, e⟫ < 2 ∧ ‖w‖ < 3 / 2 := fun w hw => by
    rw [hB, mem_ball_iff_norm] at hw
    have h1 := (abs_real_inner_le_norm (w - e) e).trans_lt (by rwa [he, mul_one])
    rw [inner_sub_left, hee, abs_lt] at h1
    have h2 := norm_add_le (w - e) e
    rw [sub_add_cancel, he] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have key : ∀ w ∈ B, I ≤ 2 ^ (p - 1) * 2 * ∫⁻ y in H,
      ‖u y - u (y + ⟪y, e⟫ • (κ • w - e))‖ₑ ^ p * wkS y e p := by
    intro w hwB
    obtain ⟨w1, w2, -⟩ := hw w hwB
    set l := κ * ⟪w, e⟫ with hl
    have l0 : 0 < l := by positivity
    obtain ⟨v, hv⟩ : ∃ v, κ • w - e = v := ⟨_, rfl⟩
    rw [hv]
    have hin : ∀ y, ⟪y + ⟪y, e⟫ • v, e⟫ = l * ⟪y, e⟫ := fun y => by
      simp only [inner_add_left, inner_smul_left, inner_sub_left, hee, hl, ← hv]
      simp
      ring
    have h2 : ∫⁻ y in H, ‖u (y + ⟪y, e⟫ • v)‖ₑ ^ p * wkS y e p =
        ofReal (l ^ (p - 3)) * I := by
      rw [hId, ← lintegral_indicator mH, ← lintegral_indicator mH]
      have h3 := wk_cv (e := e) (v := v) l0
        (by rw [← hv, inner_sub_left, inner_smul_left, hee]; simp [hl])
        (φ := H.indicator fun y => ‖u y‖ₑ ^ p * wkS y e p)
        (Measurable.indicator (by fun_prop) mH)
      have h4 : l ^ (p - 3) = l ^ (p - 2) * l⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add l0]
        ring_nf
      rw [h4, ofReal_mul (by positivity), mul_assoc, ← h3,
        ← lintegral_const_mul' _ _ ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      by_cases hy : 0 < ⟪y, e⟫
      · rw [indicator_of_mem (show y ∈ H from hy), indicator_of_mem
          (show _ ∈ H by rw [hH, mem_ofPred_eq, hin]; positivity), hin, wk_pw hy,
          wk_pw (by positivity), Real.mul_rpow l0.le hy.le, ofReal_mul (by positivity),
          mul_left_comm, ← mul_assoc (ofReal _) (ofReal _),
          ← ofReal_mul (by positivity), ← Real.rpow_add l0]
        simp
      · rw [indicator_of_notMem (show y ∉ H from hy), indicator_of_notMem
          (show _ ∉ H by
            rw [hH, mem_ofPred_eq, hin, mul_pos_iff_of_pos_left l0]; exact hy), mul_zero]
    set A := ∫⁻ y in H, ‖u y - u (y + ⟪y, e⟫ • v)‖ₑ ^ p * wkS y e p with hA
    have h5 : I ≤ 2 ^ (p - 1) * (A + ofReal (l ^ (p - 3)) * I) := by
      rw [hA, ← h2, ← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono fun y => ?_
      rw [← add_mul, ← mul_assoc]
      gcongr
      refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith))
      gcongr
      simpa using eNorm_add_le (u y - u (y + ⟪y, e⟫ • v)) (u (y + ⟪y, e⟫ • v))
    have h6 : (2 : ℝ≥0∞) ^ (p - 1) * ofReal (l ^ (p - 3)) ≤ 2⁻¹ := by
      calc _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * ofReal ((2 * κ) ^ (p - 3)) := by
            gcongr
            rw [hl]
            nlinarith
        _ = 2⁻¹ := by
            rw [hκ, ← wk_pw two_pos, ENNReal.ofReal_ofNat, ← ENNReal.rpow_add _ _ (by simp)
              (by simp), ← ENNReal.rpow_neg_one]
            ring_nf
    rw [mul_add, ← mul_assoc] at h5
    have h7 : I / 2 + I / 2 ≤ 2 ^ (p - 1) * A + I / 2 := by
      rw [ENNReal.add_halves]
      refine h5.trans ?_
      gcongr
      rw [ENNReal.div_eq_inv_mul]
      gcongr
    have h8 := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hI two_ne_zero)).1 h7
    rw [ENNReal.div_le_iff two_ne_zero (by simp)] at h8
    exact h8.trans_eq (mul_right_comm _ _ _)
  have h9 : volume B * I ≤ 2 ^ (p - 1) * 2 * (ofReal (2 ^ (N + p - 2) * (κ ^ N)⁻¹) *
      ∫⁻ y in H, ∫⁻ z in H, wk_D p u y z) := by
    rw [mul_comm, ← setLIntegral_const]
    refine (setLIntegral_mono' measurableSet_ball key).trans ?_
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap (by fun_prop),
      ← lintegral_const_mul' _ _ ofReal_ne_top]
    gcongr 1
    refine setLIntegral_mono' mH fun y hy => ?_
    have hs : 0 < ⟪y, e⟫ := hy
    set s := ⟪y, e⟫
    have mD : Measurable (H.indicator (wk_D p u y)) :=
      Measurable.indicator (by unfold wk_D; fun_prop) mH
    have h10 := wk_cs (y - s • e) (mul_pos hκ0 hs) mD
    rw [← lintegral_indicator mH]
    have h11 : ofReal (2 ^ (N + p - 2) * (κ ^ N)⁻¹) =
        ofReal (2 ^ (N + p - 2) * s ^ N) * ofReal ((κ * s) ^ N)⁻¹ := by
      rw [← ofReal_mul (by positivity), mul_pow]
      congr 1
      field_simp
    rw [h11, mul_assoc, ← h10, ← lintegral_const_mul' _ _ ofReal_ne_top,
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun w => indicator_apply_le' (fun hwB => ?_) fun _ => zero_le
    obtain ⟨w1, w2, w3⟩ := hw w hwB
    have hz : y + s • (κ • w - e) = y - s • e + (κ * s) • w := by module
    have hzH : y + s • (κ • w - e) ∈ H := by
      rw [hH, mem_ofPred_eq, inner_add_left, inner_smul_left, inner_sub_left, inner_smul_left, hee]
      have : 0 < s * (κ * ⟪w, e⟫) := by positivity
      simpa [s, mul_sub] using this
    have hd : ‖y - (y + s • (κ • w - e))‖ₑ ≤ ofReal (2 * s) := by
      rw [← ofReal_norm]
      gcongr
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, he, Real.norm_of_nonneg hκ0.le]
      nlinarith
    rw [← hz, indicator_of_mem hzH, wk_D, mul_left_comm]
    gcongr
    calc _ = ofReal (2 ^ (N + p - 2) * s ^ N) *
          ofReal (2 * s) ^ (-(N + p - 2)) := by
          rw [wk_pw hs, wk_pw (by positivity), ← ofReal_mul (by positivity),
            Real.mul_rpow two_pos.le hs.le, mul_mul_mul_comm, ← Real.rpow_add two_pos,
            ← Real.rpow_natCast, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul]
          ring_nf
      _ ≤ _ := by
          gcongr ofReal _ * ?_
          exact wk_neg hp hd
  rw [mul_assoc, mul_assoc]
  exact (ENNReal.mul_le_iff_le_inv vB vB').1 h9

private theorem wk_tail : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y : ℝ^N, 0 < ⟪y, e⟫ →
    ∫⁻ x in wkH e, ‖x - rfl' e y‖ₑ ^ (-(N + p - 2)) ≤ C * wkS y e p := by
  have ha0 : 0 < N + p - 2 := by linarith [N.cast_nonneg (α := ℝ)]
  have hfin := finite_integral_one_add_norm (E := ℝ^N) (μ := volume) (r := N + p - 2)
    (by rw [finrank_euclideanSpace_fin]; linarith)
  refine ⟨ofReal (2 ^ (N + p - 2)) * ∫⁻ w : ℝ^N, ofReal
    ((1 + ‖w‖) ^ (-(N + p - 2))), ENNReal.mul_ne_top ofReal_ne_top hfin.ne,
    fun y hs => ?_⟩
  have h := wk_cs (-(⟪y, e⟫⁻¹ • rfl' e y)) (inv_pos.2 hs)
    (φ := fun w : ℝ^N => ofReal ((1 + ‖w‖) ^ (-(N + p - 2)))) (by fun_prop)
  have hR := wk_inner he y
  set s := ⟪y, e⟫
  have h2 : s ^ (2 - p) = s ^ (-(N + p - 2)) * ((s⁻¹) ^ N)⁻¹ := by
    rw [inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_add hs]
    ring_nf
  rw [wk_pw hs, h2, ofReal_mul (by positivity), mul_mul_mul_comm, mul_comm (∫⁻ _, _), ← h,
    ← ofReal_mul (by positivity), ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine (setLIntegral_mono' (wk_mH e) fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
  have hx : 0 < ⟪x, e⟫ := hx
  have hd : s ≤ ‖x - rfl' e y‖ := by
    have h3 := real_inner_le_norm (x - rfl' e y) e
    rw [inner_sub_left, hR, he] at h3
    linarith
  have h4 : ‖-(s⁻¹ • rfl' e y) + s⁻¹ • x‖ = s⁻¹ * ‖x - rfl' e y‖ := by
    rw [neg_add_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [h4, ← ofReal_norm, wk_pw (hs.trans_le hd), ← ofReal_mul (by positivity)]
  gcongr
  set d := ‖x - rfl' e y‖
  have h5 : (2 : ℝ) ^ (N + p - 2) = 2⁻¹ ^ (-(N + p - 2)) := by
    rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
  rw [h5, ← Real.mul_rpow (by positivity) hs.le, ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have : s * (s⁻¹ * d) = d := by field_simp
  nlinarith

private theorem wk_hardy : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : (ℝ^N) → ℝ, Continuous F →
    HasCompactSupport F → (∀ y, ⟪y, e⟫ = 0 → F y = 0) → wk_I p e F ≤ C * wk_A p e F := by
  obtain ⟨C, hC, h⟩ := wk_abs (N := N) hp he
  refine ⟨C, hC, fun F hF hc h0 => ?_⟩
  set u : ℕ → (ℝ^N) → ℝ := fun k y => max (|F y| - 1 / ((k : ℝ) + 1)) 0
  have cu : ∀ k, Continuous (u k) := fun k => by fun_prop
  have hle : ∀ k y, ‖u k y‖ₑ ≤ ‖F y‖ₑ := fun k y => by
    rw [eNorm_le_iff_norm_le, Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by rw [Real.norm_eq_abs]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := k)])
      (norm_nonneg _)
  have hfin : ∀ k, wk_I p e (u k) ≠ ⊤ := fun k => by
    unfold wk_I
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hF) _
      (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
    have h1 : eLpNorm F (ofReal p) volume < ⊤ := hF.memLp_of_hasCompactSupport hc
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp; linarith) (by simp),
      ENNReal.toReal_ofReal (by linarith)] at h1
    swap
    · exact hF.aestronglyMeasurable
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h1.ne (ofReal_ne_top (r := δ ^ (2 - p))))
      ?_
    rw [← lintegral_mul_const' _ _ ofReal_ne_top]
    refine (setLIntegral_mono' (wk_mH e) fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    have hy : 0 < ⟪y, e⟫ := hy
    by_cases hyd : ⟪y, e⟫ < δ
    · have h2 := @hd y (y - ⟪y, e⟫ • e) (by
        rwa [dist_eq_norm, sub_sub_cancel, norm_smul, he, mul_one, Real.norm_of_nonneg hy.le])
      have h4 := h0 (y - ⟪y, e⟫ • e) (by simp [inner_sub_left, inner_smul_left, he])
      rw [h4, dist_zero_right, Real.norm_eq_abs] at h2
      have h3 : u k y = 0 := max_eq_right (by linarith)
      rw [h3, eNorm_zero, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
      exact zero_le
    · rw [wk_pw hy]
      gcongr ?_ ^ p * ofReal ?_
      · exact hle k y
      · exact Real.rpow_le_rpow_of_nonpos hδ (not_lt.1 hyd) (by linarith)
  calc _ ≤ ∫⁻ y in wkH e, liminf (fun k => ‖u k y‖ₑ ^ p * wkS y e p) atTop := by
        refine setLIntegral_mono' (wk_mH e) fun y hy => le_of_eq ?_
        refine (Tendsto.liminf_eq ?_).symm
        refine ENNReal.Tendsto.mul_const ?_ (.inr (by
          rw [wk_pw hy]; exact ofReal_ne_top))
        refine ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp ?_
        have h1 : Tendsto (fun k => u k y) atTop (𝓝 (max (|F y| - 0) 0)) :=
          (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).max tendsto_const_nhds
        have h2 := (continuous_eNorm.tendsto _).comp h1
        rwa [sub_zero, max_eq_left (abs_nonneg _), Real.eNorm_abs] at h2
    _ ≤ liminf (fun k => wk_I p e (u k)) atTop := lintegral_liminf_le fun k => by fun_prop
    _ ≤ liminf (fun _ : ℕ => C * wk_A p e F) atTop := by
        refine liminf_le_liminf (.of_forall fun k => (h _ (cu k) (hfin k)).trans ?_)
        unfold wk_A wk_D
        gcongr C * ∫⁻ y in _, ∫⁻ z in _, ?_ ^ p * _ with y z
        rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [sub_sub_sub_cancel_right]
        exact abs_abs_sub_abs_le _ _
    _ = _ := liminf_const _

variable {G : (ℝ^N) → ℝ^N} (cG : Continuous G) (cc : HasCompactSupport G)
  (hGR : ∀ y, G (rfl' e y) = rfl' e (G y))

include hGR

private theorem wk_le {x y : ℝ^N} (hx : 0 < ⟪x, e⟫) (hy : 0 < ⟪y, e⟫) :
    wk_D p G x (rfl' e y) ≤ 2 ^ (p - 1) * wk_D p G x y +
      2 ^ (p - 1) * 2 ^ p * (‖⟪G y, e⟫‖ₑ ^ p * ‖x - rfl' e y‖ₑ ^ (-(N + p - 2))) := by
  have h1 : ‖G x - G (rfl' e y)‖ₑ ≤ ‖G x - G y‖ₑ + 2 * ‖⟪G y, e⟫‖ₑ := by
    have h2 : G x - G (rfl' e y) = (G x - G y) + (2 * ⟪G y, e⟫) • e := by
      rw [hGR, rfl']
      module
    rw [h2]
    refine (eNorm_add_le _ _).trans_eq ?_
    rw [eNorm_smul, eNorm_mul, ← ofReal_norm e, he, Real.eNorm_of_nonneg two_pos.le,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_one, mul_one]
  have h3 : ‖x - y‖ₑ ≤ ‖x - rfl' e y‖ₑ := by
    rw [eNorm_le_iff_norm_le, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), rfl', ← sub_add,
      norm_add_sq_real, norm_smul, he, inner_smul_right, inner_sub_left, Real.norm_eq_abs,
      mul_one, sq_abs]
    nlinarith [mul_pos hx hy]
  calc _ ≤ (2 ^ (p - 1) * (‖G x - G y‖ₑ ^ p + (2 * ‖⟪G y, e⟫‖ₑ) ^ p)) *
        ‖x - rfl' e y‖ₑ ^ (-(N + p - 2)) := by
        unfold wk_D
        gcongr
        refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith))
        gcongr
    _ = 2 ^ (p - 1) * (‖G x - G y‖ₑ ^ p * ‖x - rfl' e y‖ₑ ^ (-(N + p - 2))) +
        2 ^ (p - 1) * 2 ^ p * (‖⟪G y, e⟫‖ₑ ^ p * ‖x - rfl' e y‖ₑ ^ (-(N + p - 2))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        ring
    _ ≤ _ := by
        unfold wk_D
        gcongr 2 ^ (p - 1) * (‖G x - G y‖ₑ ^ p * ?_) + _
        exact wk_neg hp h3

include cG

private theorem wk_row {x : ℝ^N} (hx : 0 < ⟪x, e⟫) :
    (∫⁻ y, wk_D p G x y) + ∫⁻ y, wk_D p G (rfl' e x) y ≤
      2 * ((1 + 2 ^ (p - 1)) * (∫⁻ y in wkH e, wk_D p G x y) + 2 ^ (p - 1) * 2 ^ p *
        ∫⁻ y in wkH e, ‖⟪G y, e⟫‖ₑ ^ p * ‖x - rfl' e y‖ₑ ^ (-(N + p - 2))) := by
  obtain ⟨R, hR, -⟩ := wk_refl he
  have cR : Continuous (rfl' e) := hR ▸ R.continuous
  have mG : ∀ x, Measurable (wk_D p G x) := fun x => by
    unfold wk_D
    fun_prop
  have h8 : ∫⁻ y, wk_D p G (rfl' e x) y = ∫⁻ y, wk_D p G x y := by
    have h := R.measurePreserving.lintegral_comp (mG (rfl' e x))
    rw [← h]
    simp only [wk_D, hR, hGR]
    simp only [← hR, ← map_sub, R.eNorm_map]
  rw [h8, ← two_mul, wk_half he (mG x)]
  gcongr
  rw [← lintegral_const_mul _ (mG x), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left ((mG x).const_mul _)]
  have h9 : ∀ y ∈ wkH e, wk_D p G x y + wk_D p G x (rfl' e y) ≤
      (1 + 2 ^ (p - 1)) * wk_D p G x y + 2 ^ (p - 1) * 2 ^ p *
        (‖⟪G y, e⟫‖ₑ ^ p * ‖x - rfl' e y‖ₑ ^ (-(N + p - 2))) := fun y hy => by
    rw [add_mul, one_mul, add_assoc]
    gcongr
    exact wk_le hp he hGR hx hy
  exact setLIntegral_mono' (wk_mH e) h9

include cc

private theorem wk_fin (hA : wk_A p e G ≠ ⊤) :
    ∫⁻ x in wkH e, ∫⁻ y in wkH e,
      ‖⟪G y, e⟫‖ₑ ^ p * ‖x - rfl' e y‖ₑ ^ (-(N + p - 2)) ≠ ⊤ := by
  obtain ⟨C, hC, hardy⟩ := wk_hardy (N := N) hp he
  obtain ⟨C', hC', tail⟩ := wk_tail (N := N) hp he
  have cR : Continuous (rfl' e) := by
    unfold rfl'
    fun_prop
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC' (ENNReal.mul_ne_top hC hA)) ?_
  rw [lintegral_lintegral_swap (by fun_prop)]
  calc _ ≤ ∫⁻ y in wkH e, C' * (‖⟪G y, e⟫‖ₑ ^ p * wkS y e p) := by
        refine setLIntegral_mono' (wk_mH e) fun y hy => ?_
        rw [lintegral_const_mul _ (by fun_prop), mul_left_comm]
        gcongr
        exact tail y hy
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ hC']
        gcongr C' * ?_
        refine (hardy (fun y => ⟪G y, e⟫) (by fun_prop) ?_ fun y hy => ?_).trans ?_
        · exact cc.comp_left (g := fun v : ℝ^N => ⟪v, e⟫) (inner_zero_left _)
        · have h1 : rfl' e y = y := by rw [rfl', hy]; simp
          have h2 := wk_inner he (G y)
          rw [← hGR, h1] at h2
          linarith
        · unfold wk_A wk_D
          gcongr C * ∫⁻ y in _, ∫⁻ z in _, ?_ ^ p * _ with y z
          rw [eNorm_le_iff_norm_le, ← inner_sub_left]
          simpa [he] using norm_inner_le_norm (𝕜 := ℝ) (G y - G z) e

private theorem wk_ext (hA : wk_A p e G ≠ ⊤) : ∫⁻ x, ∫⁻ y, wk_D p G x y < ⊤ := by
  have hB := wk_fin hp he cG cc hGR hA
  unfold wk_A at hA
  have mg : Measurable fun z : (ℝ^N) × ℝ^N => wk_D p G z.1 z.2 := by
    unfold wk_D
    fun_prop
  have mI : Measurable fun x => ∫⁻ y, wk_D p G x y := mg.lintegral_prod_right'
  have mJ : Measurable fun x => ∫⁻ y in wkH e, wk_D p G x y := mg.lintegral_prod_right'
  rw [wk_half he mI]
  have h9 := setLIntegral_mono' (μ := volume) (wk_mH e) fun x hx => wk_row hp he cG hGR (x := x) hx
  refine lt_of_le_of_lt h9 ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (mJ.const_mul _),
    lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
  finiteness

end

private theorem half_gag (hN : N = 2 ∨ N = 3) (hp : (N : ℝ) + 2 < p) {e : ℝ^N} (he : ‖e‖ = 1)
    {f : (ℝ^N) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hr : ∀ y, f (rfl' e y) = f y)
    (hG : IntegrableOn (gagliardo N (2 - 2 / p) p (gradient f))
      ({y | 0 < ⟪y, e⟫} ×ˢ {y | 0 < ⟪y, e⟫})) :
    Integrable (gagliardo N (2 - 2 / p) p (gradient f)) := by
  have hp3 : 3 < p := by
    rcases hN with rfl | rfl <;> norm_num at hp <;> linarith
  obtain ⟨R, hR, -⟩ := wk_refl he
  have cG : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (ℝ^N)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have cc : HasCompactSupport (gradient f) := (hc.fderiv ℝ).comp_left (map_zero _)
  have mg : Measurable fun z : (ℝ^N) × ℝ^N => wk_D p (gradient f) z.1 z.2 := by
    unfold wk_D
    fun_prop
  have hd : ∀ y, HasFDerivAt f (innerSL ℝ (gradient f y)) y := fun y =>
    (hf.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt
  have hGR : ∀ y, gradient f (rfl' e y) = rfl' e (gradient f y) := fun y => by
    refine ext_inner_right ℝ fun v => ?_
    have h4 : f ∘ R = f := funext fun y => by rw [comp_apply, hR, hr]
    have h2 : HasFDerivAt (f ∘ R) (innerSL ℝ (gradient f y)) y := by rw [h4]; exact hd y
    have h5 := DFunLike.congr_fun
      (((hd (R y)).comp y R.toContinuousLinearEquiv.hasFDerivAt).unique h2) (R.symm v)
    have h6 : ⟪gradient f (R y), R (R.symm v)⟫ = ⟪gradient f y, R.symm v⟫ := h5
    rwa [← R.inner_map_map (gradient f y), R.apply_symm_apply, hR] at h6
  refine ⟨(show Measurable _ by unfold gagliardo; fun_prop).aestronglyMeasurable, ?_⟩
  have h1 := hG.2
  rw [HasFiniteIntegral, Measure.volume_eq_prod] at h1 ⊢
  simp only [wk_gag hp3] at h1 ⊢
  rw [setLIntegral_prod _ mg.aemeasurable] at h1
  rw [lintegral_prod _ mg.aemeasurable]
  exact wk_ext hp3 he cG cc hGR h1.ne

end

section

/-! The `Lᵖ` bound of the second derivatives of the heat flow and the lift of an initial value. -/

variable {p : ℝ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem wl_time {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(a + 1)) * Real.exp (-(r / t))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => y ^ (a - 1) * Real.exp (-(r * y)))
    (neg_ne_zero.2 one_ne_zero)
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr] at h
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ (-(a + 1)) * Real.exp (-(r / t)) =
      (1 / r) ^ a * Real.Gamma a := by
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
    rw [← Real.rpow_mul (le_of_lt ht), ← mul_assoc, ← Real.rpow_add ht, Real.rpow_neg_one,
      div_eq_mul_inv]
    congr 2
    ring
  rw [← h2, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_integral_ne_zero ?_
    rw [h2]
    have := Real.Gamma_pos_of_pos ha
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := mem_Ioi.1 ht
    simp only [Pi.zero_apply]
    positivity

private theorem wl_holder {α : Type*} [MeasurableSpace α] {μ : Measure α} (hp : 1 < p)
    {k g : α → ℝ≥0∞} (hk : AEMeasurable k μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, k x * g x ∂μ) ^ p ≤ (∫⁻ x, k x ∂μ) ^ (p - 1) * ∫⁻ x, k x * g x ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hq := (Real.HolderConjugate.conjExponent hp).symm
  have hq0 := hq.pos
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq (hk.pow_const (1 / p.conjExponent))
    ((hk.pow_const (1 / p)).mul hg)
  have h1 : ∀ x, ((fun x => k x ^ (1 / p.conjExponent)) * ((fun x => k x ^ (1 / p)) * g)) x =
      k x * g x := fun x => by
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), one_div,
      one_div, hq.inv_add_inv_eq_one, ENNReal.rpow_one]
  simp_rw [h1, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
  refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, Real.conjExponent]
  congr 2
  field_simp

private theorem wl_ptw (hp : 1 < p) {F : (ℝ^N) → ℝ^N} (hF : Continuous F)
    (hc : HasCompactSupport F) (L : (ℝ^N) →L[ℝ] (ℝ^N) →L[ℝ] W) (hL : ∀ z w, ‖L z w‖ ≤ ‖z‖ * ‖w‖)
    {t : ℝ} (ht : 0 < t) (x : ℝ^N) :
    ‖-(1 / (2 * t)) • ∫ z, hk t z • L z (F (x - z))‖ₑ ^ p ≤
      ENNReal.ofReal ((1 / (2 * t)) ^ p * (√t * ∫ w : ℝ^N, hk 1 w * ‖w‖) ^ (p - 1)) *
        ∫⁻ z, ENNReal.ofReal (hk t z * ‖z‖) * ‖F (x - z) - F x‖ₑ ^ p := by
  obtain ⟨M, hM0, hM⟩ := wl_bd hF hc
  have hp0 : 0 < p := by linarith
  have hi : ∀ G : (ℝ^N) → ℝ^N, Continuous G → (∀ z, ‖G z‖ ≤ M) →
      Integrable fun z => hk t z • L z (G z) := fun G hG hM => by
    refine ((wl_mom ht).mul_const M).mono' ((wl_int ht).1.smul
      (L.continuous.clm_apply hG).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hk_nonneg t z), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hL _ _).trans
      (mul_le_mul_of_nonneg_left (hM z) (norm_nonneg z))) (hk_nonneg t z)
  have h0 : ∫ z, hk t z • L z (F x) = 0 := by
    have h := integral_neg_eq_self (fun z => hk t z • L z (F x)) volume
    simp only [map_neg, neg_apply, smul_neg, integral_neg, hk, norm_neg] at h
    have h2 : (2 : ℝ) • ∫ z, hk t z • L z (F x) = 0 := by
      rw [two_smul]
      nth_rw 1 [show ∫ z, hk t z • L z (F x) = -∫ z, hk t z • L z (F x) by
        simpa only [hk] using h.symm]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h1 : ∫ z, hk t z • L z (F (x - z)) = ∫ z, hk t z • L z (F (x - z) - F x) := by
    simp_rw [map_sub, smul_sub]
    rw [integral_sub (hi (fun z => F (x - z)) (by fun_prop) fun z => hM _)
      (hi (fun _ => F x) continuous_const fun z => hM _), h0, sub_zero]
  have hm : ∫⁻ z : ℝ^N, ENNReal.ofReal (hk t z * ‖z‖) =
      ENNReal.ofReal (√t * ∫ w : ℝ^N, hk 1 w * ‖w‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (wl_mom ht)
      (.of_forall fun z => mul_nonneg (hk_nonneg t z) (norm_nonneg z)), ← integral_const_mul]
    congr 1
    refine (wl_scale ht fun z => ‖z‖).trans (integral_congr_ae (.of_forall fun w => ?_))
    simp only [norm_smul, smul_eq_mul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    ring
  have hA := wl_A (N := N)
  have h2 : ‖∫ z, hk t z • L z (F (x - z))‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (hk t z * ‖z‖) * ‖F (x - z) - F x‖ₑ := by
    rw [h1]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z => ?_)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul
      (mul_nonneg (hk_nonneg t z) (norm_nonneg z)), norm_smul, Real.norm_of_nonneg (hk_nonneg t z),
      mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL _ _) (hk_nonneg t z))
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_mul (by positivity),
    mul_assoc, eNorm_neg, Real.eNorm_of_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
  refine mul_le_mul_right ((ENNReal.rpow_le_rpow h2 hp0.le).trans ((wl_holder hp
    (wl_mom ht).1.aemeasurable.ennreal_ofReal (by fun_prop)).trans_eq ?_)) _
  rw [hm, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]

private theorem wl_swap {S : ℝ → (ℝ^N) → ℝ≥0∞} (hS : Measurable (uncurry S))
    {D : (ℝ^N) × (ℝ^N) → ℝ≥0∞}
    (hD : Measurable D) : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ∫⁻ z, S t z * D (x, z) =
      ∫⁻ q : (ℝ^N) × ℝ^N, (∫⁻ t in Ioi (0 : ℝ), S t q.2) * D q := by
  have h : Measurable fun r : ℝ × ((ℝ^N) × ℝ^N) => S r.1 r.2.2 * D r.2 :=
    (hS.comp (measurable_fst.prodMk measurable_snd.snd)).mul (hD.comp measurable_snd)
  calc _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ q : (ℝ^N) × ℝ^N, S t q.2 * D q := lintegral_congr fun t =>
        (lintegral_prod _ (h.comp measurable_prodMk_left).aemeasurable).symm
    _ = _ := (lintegral_lintegral_swap h.aemeasurable).trans (lintegral_congr fun q =>
        lintegral_mul_const _ (hS.comp measurable_prodMk_right))

private theorem wl_shear {g : (ℝ^N) × (ℝ^N) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q : (ℝ^N) × ℝ^N, g (q.1, q.1 - q.2) = ∫⁻ q, g q := by
  have h : Measurable fun q : (ℝ^N) × ℝ^N => g (q.1, q.1 - q.2) := hg.comp (by fun_prop)
  rw [Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable, lintegral_prod _ h.aemeasurable]
  exact lintegral_congr fun x => lintegral_sub_left_eq_self (fun y => g (x, y)) x

private theorem wl_Lp (hp : 2 < p) {F : (ℝ^N) → ℝ^N} (hF : Continuous F)
    (hc : HasCompactSupport F) (hG : Integrable (gagliardo N (2 - 2 / p) p F))
    (L : (ℝ^N) →L[ℝ] (ℝ^N) →L[ℝ] W) (hL : ∀ z w, ‖L z w‖ ≤ ‖z‖ * ‖w‖) {U : ℝ × (ℝ^N) → W}
    (hU : ∀ t, 0 < t → ∀ x, U (t, x) = -(1 / (2 * t)) • ∫ z, hk t z • L z (F (x - z))) :
    MemLp U (ENNReal.ofReal p) (volume.restrict (Ioo 0 2 ×ˢ univ)) := by
  have hp0 : 0 < p := by linarith
  let U' : ℝ × (ℝ^N) → W := fun q => -(1 / (2 * q.1)) • ∫ z, hk q.1 z • L z (F (q.2 - z))
  have hUm : StronglyMeasurable U' := by
    refine StronglyMeasurable.smul (by fun_prop : Measurable _).stronglyMeasurable ?_
    refine StronglyMeasurable.integral_prod_right'
      (f := fun r : (ℝ × ℝ^N) × ℝ^N => hk r.1.1 r.2 • L r.2 (F (r.1.2 - r.2))) ?_
    exact (wl_meas.comp (by fun_prop :
      Measurable fun r : (ℝ × ℝ^N) × ℝ^N => (r.1.1, r.2))).stronglyMeasurable.smul
      (by fun_prop : Continuous fun r : (ℝ × ℝ^N) × ℝ^N =>
        L r.2 (F (r.1.2 - r.2))).stronglyMeasurable
  have hUU : U' =ᵐ[volume.restrict (Ioo (0 : ℝ) 2 ×ˢ (univ : Set (ℝ^N)))] U := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod .univ)] with q hq
    exact (hU q.1 hq.1.1 q.2).symm
  refine MemLp.ae_eq hUU ?_
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hp0) (by simp)
    hUm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod _ (hUm.eNorm.pow_const p).aemeasurable]
  let A : ℝ := ∫ w : ℝ^N, hk 1 w * ‖w‖
  have hA : 0 ≤ A := wl_A
  let a : ℝ := (N + p - 1) / 2
  have ha : 0 < a := by
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    simp only [a]
    linarith
  let C : ℝ := (1 / 2) ^ p * A ^ (p - 1) * (4 * Real.pi) ^ (-(N : ℝ) / 2)
  have hC : 0 ≤ C := by positivity
  let D : (ℝ^N) × (ℝ^N) → ℝ≥0∞ := fun q => ‖F (q.1 - q.2) - F q.1‖ₑ ^ p
  have hD : Measurable D := by
    have : Continuous fun q : (ℝ^N) × (ℝ^N) => F (q.1 - q.2) - F q.1 := by fun_prop
    exact this.measurable.eNorm.pow_const p
  let S : ℝ → (ℝ^N) → ℝ≥0∞ := fun t z =>
    ENNReal.ofReal (C * ‖z‖) * ENNReal.ofReal (t ^ (-(a + 1)) * Real.exp (-(‖z‖ ^ 2 / 4 / t)))
  have hS : Measurable (uncurry S) := by unfold S uncurry; fun_prop
  have h1 : ∀ t : ℝ, 0 < t → ∀ x : ℝ^N, ‖U' (t, x)‖ₑ ^ p ≤ ∫⁻ z, S t z * D (x, z) := by
    intro t ht x
    refine (wl_ptw (by linarith) hF hc L hL ht x).trans_eq ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    simp only [S, D]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [wl_eq ht, Real.mul_rpow (Real.sqrt_nonneg t) hA,
      Real.mul_rpow (z := -(N : ℝ) / 2) (by positivity) ht.le, one_div (2 * t), mul_inv,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
      show -(a + 1) = -p + 1 / 2 * (p - 1) + -(N : ℝ) / 2 by simp only [a]; ring,
      Real.rpow_add ht, Real.rpow_add ht,
      show -(1 / (4 * t)) * ‖z‖ ^ 2 = -(‖z‖ ^ 2 / 4 / t) by field_simp]
    simp only [C, one_div]
    ring
  have h2 : ∀ q : (ℝ^N) × ℝ^N, (∫⁻ t in Ioi (0 : ℝ), S t q.2) * D q ≤
      ENNReal.ofReal (C * 4 ^ a * Real.Gamma a) *
        ENNReal.ofReal (gagliardo N (2 - 2 / p) p F (q.1, q.1 - q.2)) := by
    rintro ⟨x, z⟩
    simp only [S, D]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hΓ := Real.Gamma_pos_of_pos ha
    rw [wl_time ha (by positivity), ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
      hp0.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg _ ?_)
    simp only [gagliardo, sub_sub_cancel]
    rw [norm_sub_rev, one_div, inv_div, Real.div_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hz'.le,
      show (N : ℝ) + (2 - 2 / p - 1) * p = ((2 : ℕ) : ℝ) * a - 1 by
        simp only [a]; field_simp; push_cast; ring, Real.rpow_sub hz', Real.rpow_one]
    field_simp
  have hG2 : ∫⁻ q : (ℝ^N) × ℝ^N, ENNReal.ofReal (gagliardo N (2 - 2 / p) p F q) < ⊤ :=
    (lintegral_mono fun q => Real.ofReal_le_eNorm _).trans_lt hG.2
  have hGm : Measurable fun q : (ℝ^N) × ℝ^N =>
      ENNReal.ofReal (gagliardo N (2 - 2 / p) p F q) := by
    have := hF.measurable
    unfold gagliardo
    fun_prop
  calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) 2, ∫⁻ x, ∫⁻ z, S t z * D (x, z) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht => lintegral_mono fun x => h1 t ht.1 x
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ∫⁻ z, S t z * D (x, z) :=
        lintegral_mono_set Ioo_subset_Ioi_self
    _ = _ := wl_swap hS hD
    _ ≤ _ := lintegral_mono h2
    _ = ENNReal.ofReal (C * 4 ^ a * Real.Gamma a) *
        ∫⁻ q : (ℝ^N) × ℝ^N, ENNReal.ofReal (gagliardo N (2 - 2 / p) p F q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact wl_shear hGm
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG2

/-- Heat flow of an even function whose gradient is in `W^{1-2/p,p}` of the half-space. -/
private theorem half_lift (hN : N = 2 ∨ N = 3) (hp : (N : ℝ) + 2 < p) {e : ℝ^N} (he : ‖e‖ = 1)
    {f : (ℝ^N) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hr : ∀ y, f (rfl' e y) = f y)
    (hG : IntegrableOn (gagliardo N (2 - 2 / p) p (gradient f))
      ({y | 0 < ⟪y, e⟫} ×ˢ {y | 0 < ⟪y, e⟫})) :
    ∃ v : ℝ × (ℝ^N) → ℝ, ContDiffOn ℝ ∞ v (Ioi 0 ×ˢ univ) ∧ (∀ t y, v (t, rfl' e y) = v (t, y)) ∧
      (∀ y, v (0, y) = f y) ∧
      TendstoUniformlyOn (fun a z => v (a + z.1, z.2)) v (𝓝[>] 0) (Icc 0 1 ×ˢ univ) ∧
      TendstoUniformlyOn (fun a z => gx v (a + z.1, z.2)) (gx v) (𝓝[>] 0) (Icc 0 1 ×ˢ univ) ∧
      (∃ K, ∀ z ∈ Icc 0 2 ×ˢ univ, |v z| ≤ K ∧ ‖gx v z‖ ≤ K) ∧
      MemLp (dx v) (ENNReal.ofReal p) (volume.restrict (Ioo 0 2 ×ˢ univ)) ∧
      MemLp (hx v) (ENNReal.ofReal p) (volume.restrict (Ioo 0 2 ×ˢ univ)) := by
  have hG' := half_gag hN hp he hf hc hr hG
  have hp2 : 2 < p := by
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    linarith
  have hg := wl_cg hf
  have hs := wl_sg hc
  obtain ⟨M, -, hM⟩ := wl_bd hf.continuous hc
  obtain ⟨M', -, hM'⟩ := wl_bd hg hs
  refine ⟨wlV f, wl_smooth hf.continuous hc, wl_even he hr, fun y => ?_,
    wl_unif hf.continuous hc, ?_, ⟨max M M', fun z _ => ⟨(wl_le hM z).trans (le_max_left _ _), ?_⟩⟩,
    wl_Lp hp2 hg hs hG' (innerSL ℝ) (fun z w => ?_) fun t ht x => (wl_dt hf hc ht x).deriv,
    wl_Lp hp2 hg hs hG' ((ContinuousLinearMap.smulRightL ℝ (ℝ^N) (ℝ^N)).comp (innerSL ℝ))
      (fun z w => ?_) fun t ht x => ?_⟩
  · simp [wlV, integral_mul_const, wl_mass]
  · rw [wl_grad hf hc]
    exact wl_unif hg hs
  · rw [wl_grad hf hc]
    exact (wl_le hM' z).trans (le_max_right _ _)
  · exact norm_inner_le_norm z w
  · change ‖(innerSL ℝ z).smulRight w‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  · rw [hx, wl_grad hf hc]
    exact (wl_hess hg hs ht x).fderiv

end

section

/-! The lift of the initial value in one coordinate patch. -/

private theorem wm_rfl {e : ℝ^N} (he : ‖e‖ = 1) (y : ℝ^N) : ⟪rfl' e y, e⟫ = -⟪y, e⟫ ∧
    rfl' e (rfl' e y) = y ∧ ‖rfl' e y‖ = ‖y‖ ∧ ∀ z, ⟪rfl' e z, y⟫ = ⟪z, rfl' e y⟫ := by
  have h1 : ⟪rfl' e y, e⟫ = -⟪y, e⟫ := by
    rw [rfl', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  have h2 (z : ℝ^N) : ⟪rfl' e z, y⟫ = ⟪z, rfl' e y⟫ := by
    simp only [rfl', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e y]
    ring
  have h3 : rfl' e (rfl' e y) = y := by
    rw [rfl', h1, rfl']
    module
  refine ⟨h1, h3, ?_, h2⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, real_inner_comm, ← h2, h3]

/-- the reflection as a continuous linear map -/
private noncomputable def wm_R (e : ℝ^N) : (ℝ^N) →L[ℝ] ℝ^N :=
  .id ℝ _ - (innerSL ℝ e).smulRight ((2 : ℝ) • e)

private theorem wm_R_coe (e : ℝ^N) : ⇑(wm_R e) = rfl' e := by
  ext1 z
  simp only [wm_R, rfl', real_inner_comm e z, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  module

private theorem wm_conv (e : ℝ^N) : Convex ℝ {y : ℝ^N | 0 < ⟪y, e⟫} := by
  convert (convex_Ioi (0 : ℝ)).linear_preimage (innerSL ℝ e).toLinearMap using 1
  ext x
  simp [real_inner_comm]

/-- The even extension of a `C¹` function on a half-space with zero normal derivative is `C¹`. -/
private theorem wm_even {e : ℝ^N} (he : ‖e‖ = 1) {u : (ℝ^N) → ℝ} {U : (ℝ^N) → ℝ^N}
    (hu : ContinuousOn u {y | 0 ≤ ⟪y, e⟫}) (hU : ContinuousOn U {y | 0 ≤ ⟪y, e⟫})
    (hd : ∀ y, 0 < ⟪y, e⟫ → HasFDerivAt u (innerSL ℝ (U y)) y)
    (h0 : ∀ y, ⟪y, e⟫ = 0 → ⟪U y, e⟫ = 0) :
    ∃ f : (ℝ^N) → ℝ, ContDiff ℝ 1 f ∧ (∀ y, f (rfl' e y) = f y) ∧
      (∀ y, 0 ≤ ⟪y, e⟫ → f y = u y ∧ gradient f y = U y) ∧ ∀ y, ∃ z, ‖z‖ = ‖y‖ ∧ f y = u z := by
  have hi : Continuous fun y : ℝ^N => ⟪y, e⟫ := by fun_prop
  have hz (y : ℝ^N) (h : ⟪y, e⟫ = 0) : rfl' e y = y := by simp [rfl', h]
  have hm : MapsTo (rfl' e) {y | ⟪y, e⟫ ≤ 0} {y | 0 ≤ ⟪y, e⟫} := fun y hy => by
    simpa [(wm_rfl he y).1] using hy
  let f : (ℝ^N) → ℝ := fun y => if 0 ≤ ⟪y, e⟫ then u y else u (rfl' e y)
  let V : (ℝ^N) → ℝ^N := fun y => if 0 ≤ ⟪y, e⟫ then U y else rfl' e (U (rfl' e y))
  have g1 (y : ℝ^N) (h : 0 ≤ ⟪y, e⟫) : f y = u y ∧ V y = U y := ⟨ite_eq_left h, ite_eq_left h⟩
  have g2 (y : ℝ^N) (h : ⟪y, e⟫ ≤ 0) : f y = u (rfl' e y) ∧ V y = rfl' e (U (rfl' e y)) := by
    rcases h.eq_or_lt with h | h
    · rw [(g1 y h.ge).1, (g1 y h.ge).2, hz y h, hz _ (h0 y h)]; exact ⟨rfl, rfl⟩
    · exact ⟨ite_eq_right h.not_ge, ite_eq_right h.not_ge⟩
  have hR : Continuous (rfl' e) := wm_R_coe e ▸ (wm_R e).continuous
  have cV : Continuous V := continuous_if_le continuous_const hi hU
    (hR.comp_continuousOn (hU.comp hR.continuousOn hm)) fun y hy =>
      (g1 y hy.le).2.symm.trans (g2 y hy.ge).2
  have k (x : ℝ^N) (hx : 0 ≤ ⟪x, e⟫) :
      HasFDerivWithinAt u (innerSL ℝ (U x)) {y | 0 ≤ ⟪y, e⟫} x := by
    have hs : {y : ℝ^N | 0 < ⟪y, e⟫} ⊆ {y | 0 ≤ ⟪y, e⟫} :=
      fun y (hy : 0 < ⟪y, e⟫) => hy.le
    refine (hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) (wm_conv e)
      (isOpen_lt continuous_const hi) (fun y hy => (hu y (closure_minimal hs
        (isClosed_le continuous_const hi) hy)).mono hs) <|
      (((innerSL ℝ).continuous.continuousAt.comp_continuousWithinAt (hU x hx)).mono hs).congr' <|
        eventually_nhdsWithin_of_forall fun y hy => (hd y hy).fderiv.symm).mono fun y hy => ?_
    refine mem_closure_of_tendsto (f := fun t : ℝ => y + t • e) (((by fun_prop : Continuous _)
      |>.tendsto' 0 y (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (eventually_nhdsWithin_of_forall fun t ht => ?_)
    simpa [inner_add_left, real_inner_smul_left, he] using add_pos_of_nonneg_of_pos hy ht
  have dV (x : ℝ^N) : HasFDerivAt f (innerSL ℝ (V x)) x := by
    have a1 (h : 0 ≤ ⟪x, e⟫) : HasFDerivWithinAt f (innerSL ℝ (V x)) {y | 0 ≤ ⟪y, e⟫} x := by
      rw [(g1 x h).2]
      exact (k x h).congr (fun y hy => (g1 y hy).1) (g1 x h).1
    have a2 (h : ⟪x, e⟫ ≤ 0) : HasFDerivWithinAt f (innerSL ℝ (V x)) {y | ⟪y, e⟫ ≤ 0} x := by
      have hk := k _ (hm h)
      rw [← wm_R_coe] at hk hm
      refine ((hk.comp x (wm_R e).hasFDerivWithinAt hm).congr_fderiv ?_).congr
        (fun y hy => ?_) ?_
      · ext z
        simp [(g2 x h).2, wm_R_coe, (wm_rfl he z).2.2.2]
      · simp [(g2 y hy).1, wm_R_coe]
      · simp [(g2 x h).1, wm_R_coe]
    rcases lt_trichotomy ⟪x, e⟫ 0 with h | h | h
    · exact (a2 h.le).hasFDerivAt ((hi.tendsto x).eventually_le_const h)
    · exact ((a1 h.ge).union (a2 h.le)).hasFDerivAt (univ_mem' fun y => le_total 0 ⟪y, e⟫)
    · exact (a1 h.le).hasFDerivAt ((hi.tendsto x).eventually_const_le h)
  refine ⟨f, contDiff_one_iff_hasFDerivAt.2 ⟨_, (innerSL ℝ).continuous.comp cV, dV⟩, fun y => ?_,
    fun y hy => ⟨(g1 y hy).1, ?_⟩, fun y => ?_⟩
  · have hy := (wm_rfl he y).1
    rcases le_total 0 ⟪y, e⟫ with h | h
    · rw [(g2 _ (by linarith)).1, (wm_rfl he y).2.1, (g1 y h).1]
    · rw [(g1 _ (by linarith)).1, (g2 y h).1]
  · rw [← (g1 y hy).2]
    exact (hasGradientAt_iff_hasFDerivAt.2 (dV y)).gradient
  · rcases le_total 0 ⟪y, e⟫ with h | h
    · exact ⟨y, rfl, (g1 y h).1⟩
    · exact ⟨_, (wm_rfl he y).2.2.1, (g2 y h).1⟩

private theorem wm_ring {R : Type*} [NormedRing R] [CompleteSpace R] (h1 : ‖(1 : R)‖ ≤ 1) {a : R}
    (h : ‖1 - a‖ ≤ 1 / 4) : Ring.inverse a * a = 1 ∧ a * Ring.inverse a = 1 ∧
      ‖Ring.inverse a‖ ≤ 4 / 3 ∧ ContinuousAt Ring.inverse a := by
  obtain ⟨u, rfl⟩ : IsUnit a := by
    simpa using (Units.oneSub (1 - a) (h.trans_lt (by norm_num))).isUnit
  have h3 : (↑u⁻¹ : R) = 1 + (1 - u) * ↑u⁻¹ := by simp [sub_mul]
  have h4 := (norm_add_le (1 : R) ((1 - u) * ↑u⁻¹)).trans (add_le_add h1 (norm_mul_le _ _))
  rw [← h3] at h4
  refine ⟨by simp, by simp, ?_, NormedRing.inverse_continuousAt u⟩
  rw [Ring.inverse_unit]
  nlinarith [norm_nonneg (↑u⁻¹ : R)]

/-- Images of Lebesgue measure under maps with Lipschitz inverse. -/
private theorem wm_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure] (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (T : F → F) (s t : Set F), MeasurableSet s → ContinuousOn T s → MapsTo T s t →
      MeasurableSet t → (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (T x) (T y)) →
      (μ.restrict s).map T ≤ C • μ.restrict t := by
  obtain ⟨c, hc0, hct, hc⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μH[Module.finrank ℝ F] = c • μ :=
    ⟨Measure.addHaarScalarFactor μH[Module.finrank ℝ F] μ, ENNReal.coe_ne_zero.2
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', ENNReal.coe_ne_top,
      Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨K ^ Module.finrank ℝ F, fun T s t hs hT hm ht hK => Measure.le_iff.2 fun B hB => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hT.aemeasurable hs) hB, Measure.restrict_apply' hs,
    smul_apply, Measure.restrict_apply' ht]
  have ha : AntilipschitzWith K (s.domRestrict T) := AntilipschitzWith.of_le_mul_dist fun x y =>
    hK x x.2 y y.2
  have h1 := ha.le_hausdorffMeasure_image (d := Module.finrank ℝ F) (by positivity)
    (Subtype.val ⁻¹' (T ⁻¹' B))
  rw [← isometry_subtype_coe.hausdorffMeasure_image (.inl (by positivity)),
    Subtype.image_preimage_coe, inter_comm] at h1
  have h2 := h1.trans (mul_le_mul_right (measure_mono (t := B ∩ t) ?_) _)
  · simp only [hc, smul_apply, smul_eq_mul] at h2
    rw [mul_left_comm, ENNReal.mul_le_mul_iff_right hc0 hct] at h2
    simpa [ENNReal.smul_def] using h2
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, hm x.2⟩

private theorem wm_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
    refine (Real.rpow_le_rpow (by positivity) (by linarith : a + b ≤ 2 * b) hp).trans ?_
    rw [Real.mul_rpow zero_le_two hb]
    gcongr
    linarith [Real.rpow_nonneg ha p]
  rcases le_total a b with hab | hab
  · exact h ha hb hab
  · rw [add_comm a, add_comm (a ^ p)]; exact h hb ha hab

private theorem wm_unif {X F : Type*} [NormedAddCommGroup F] {f : ℕ → X → F} {g : X → F} {S : Set X}
    {C : ℝ}
    (h : ∀ (k : ℕ), ∀ z ∈ S, ‖f k z - g z‖ ≤ C * (1 / ((k : ℝ) + 1))) :
    TendstoUniformlyOn f g atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have l := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at l
  filter_upwards [l.eventually_lt_const hε] with k hk z hz
  rw [dist_comm, dist_eq_norm]
  exact (h k z hz).trans_lt hk

/-- Convergence in `Lᵖ` from a bound by translations in time. -/
private theorem wm_tend {S : Set (ℝ^N)} (hS : MeasurableSet S) (hSb : volume S ≠ ⊤) {V V' : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup V'] {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ⊤)
    {F : ℝ × (ℝ^N) → V'} (hF : MemLp F q (volume.restrict (Ioo 0 2 ×ˢ S))) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs1 : ∀ k, s k ∈ Ioo 0 1) {f : ℕ → ℝ × (ℝ^N) → V} {C : ℝ}
    (hfm : ∀ k, AEStronglyMeasurable (f k) (volume.restrict (Ioo 0 1 ×ˢ S)))
    (hf : ∀ (k : ℕ), ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ S,
      ‖f k z‖ ≤ C * (‖F (s k + z.1, z.2) - F z‖ + 1 / ((k : ℝ) + 1))) :
    Tendsto (fun k => eLpNorm (f k) q (volume.restrict (Ioo 0 1 ×ˢ S))) atTop (𝓝 0) := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hG := (memLp_indicator_iff_restrict ((measurableSet_Ioo (a := (0 : ℝ)) (b := 2)).prod
    hS).nullMeasurableSet).2 hF
  let τ : ℝ → C(ℝ × ℝ^N, ℝ × ℝ^N) := fun s => ⟨fun z => (s + z.1, z.2), by fun_prop⟩
  have hτ : Continuous τ := ContinuousMap.continuous_of_continuous_uncurry _
    (by change Continuous fun q : ℝ × ℝ × ℝ^N => (q.1 + q.2.1, q.2.2); fun_prop)
  have hm (s : ℝ) : MeasurePreserving (τ s) volume volume :=
    (measurePreserving_add_left volume s).prod (MeasurePreserving.id _)
  have h1 := (continuous_const (y := hG.toLp _)).compMeasurePreservingLp hτ hm hq' |>.tendsto 0
  simp only [Lp.toLp_compMeasurePreserving] at h1
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm''] at h1
  have hν : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ S) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) hSb
  have h2 := ENNReal.Tendsto.mul_const ((continuous_eNorm.tendsto (0 : ℝ)).comp
    tendsto_one_div_add_atTop_nhds_zero_nat)
    (.inr (ENNReal.rpow_ne_top_of_nonneg (y := 1 / q.toReal) (by positivity) hν))
  have l3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) ((h1.comp hs).add h2)
    (.inr ENNReal.ofReal_ne_top)
  rw [eNorm_zero, zero_mul, add_zero, mul_zero] at l3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l3 (fun _ => zero_le)
    fun k => ?_
  have hd := (hG.comp_measurePreserving (hm (s k))).sub (hG.comp_measurePreserving (hm 0))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := (fun z => ‖_‖) + fun _ => 1 / ((k : ℝ) + 1))
    (hfm k) ?_ q).trans (mul_le_mul_right ((eLpNorm_add_le hq).trans (add_le_add
      ((eLpNorm_norm _ hd.aestronglyMeasurable.restrict).trans_le
        (eLpNorm_mono_measure _ Measure.restrict_le_self))
      (eLpNorm_const' _ (zero_lt_one.trans_le hq).ne' hq').le)) _)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hS)] with z hz
  have a1 : (s k + z.1, z.2) ∈ Ioo (0 : ℝ) 2 ×ˢ S :=
    ⟨⟨by linarith [(hs1 k).1, hz.1.1], by linarith [(hs1 k).2, hz.1.2]⟩, hz.2⟩
  have a2 : z ∈ Ioo (0 : ℝ) 2 ×ˢ S := ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
  rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (by positivity))]
  simpa [τ, indicator_of_mem a1, indicator_of_mem a2] using hf k z hz

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ} {x₀ : ℝ^N} {c : Ch Ω ρ x₀ 1 (1 / 4)}
  {Φ : (ℝ^N) → ℝ^N} {w : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}

/-- the part of the closed half-space where `θ` does not vanish -/
private def wm_A (c : Ch Ω ρ x₀ 1 (1 / 4)) : Set (ℝ^N) := {y | c.θ y ≠ 0 ∧ 0 ≤ ⟪y, c.e⟫}

/-- `Φ` inverts `Ψ` on `wm_A` -/
private structure wm_I (c : Ch Ω ρ x₀ 1 (1 / 4)) (Φ : (ℝ^N) → ℝ^N) : Prop where
  m : ∀ y ∈ wm_A c, Φ y ∈ closure Ω ∩ Metric.ball x₀ c.r
  l : ∀ y ∈ wm_A c, c.Ψ (Φ y) = y
  o : ∀ y ∈ wm_A c, 0 < ⟪y, c.e⟫ → Φ y ∈ Ω

private theorem wm_ex (c : Ch Ω ρ x₀ 1 (1 / 4)) : ∃ Φ, wm_I c Φ := by
  have h (y : ℝ^N) : ∃ x, y ∈ wm_A c → x ∈ closure Ω ∩ Metric.ball x₀ c.r ∧ c.Ψ x = y ∧
      (0 < ⟪y, c.e⟫ → x ∈ Ω) := by
    by_cases hy : y ∈ wm_A c
    · obtain ⟨x, hx, h⟩ := c.surj y (subset_tsupport _ hy.1) hy.2
      exact ⟨x, fun _ => ⟨⟨hx.1, Metric.ball_subset_ball (by linarith [c.hr]) hx.2⟩, h⟩⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose Φ hΦ using h
  exact ⟨Φ, fun y hy => (hΦ y hy).1, fun y hy => (hΦ y hy).2.1, fun y hy => (hΦ y hy).2.2⟩

private theorem wm_bi (c : Ch Ω ρ x₀ 1 (1 / 4)) {x y : ℝ^N}
    (hx : x ∈ closure Ω ∩ Metric.ball x₀ c.r)
    (hy : y ∈ closure Ω ∩ Metric.ball x₀ c.r) :
    ‖x - y‖ ≤ 4 / 3 * ‖c.Ψ x - c.Ψ y‖ ∧ ‖c.Ψ x - c.Ψ y‖ ≤ 5 / 4 * ‖x - y‖ := by
  have h := c.inj x hx y hy
  rw [one_smul, mul_one] at h
  have h1 := norm_sub_norm_le (x - y) (c.Ψ x - c.Ψ y)
  have h2 := norm_sub_norm_le (c.Ψ x - c.Ψ y) (x - y)
  rw [norm_sub_rev (x - y)] at h1
  constructor <;> linarith

/-- the inverse of the derivative of the coordinates -/
private noncomputable def wm_M (c : Ch Ω ρ x₀ 1 (1 / 4)) (x : ℝ^N) : (ℝ^N) →L[ℝ] ℝ^N :=
  Ring.inverse (c.D x)

set_option synthInstance.maxHeartbeats 200000 in
-- the space of operators is found to be complete only after a long search
private theorem wm_Ms {x : ℝ^N} (hx : x ∈ closure Ω ∩ Metric.ball x₀ c.r) :
    wm_M c x * c.D x = 1 ∧ c.D x * wm_M c x = 1 ∧ ‖wm_M c x‖ ≤ 4 / 3 ∧
      ContinuousAt Ring.inverse (c.D x) := by
  have h := c.bD x hx
  rw [one_smul, mul_one, norm_sub_rev] at h
  exact wm_ring ContinuousLinearMap.norm_id_le h

private theorem wm_I.lip (h : wm_I c Φ) {y z : ℝ^N} (hy : y ∈ wm_A c) (hz : z ∈ wm_A c) :
    ‖Φ y - Φ z‖ ≤ 4 / 3 * ‖y - z‖ ∧ ‖y - z‖ ≤ 5 / 4 * ‖Φ y - Φ z‖ := by
  simpa [h.l y hy, h.l z hz] using wm_bi c (h.m y hy) (h.m z hz)

private theorem wm_I.cont (h : wm_I c Φ) : ContinuousOn Φ (wm_A c) :=
  (LipschitzOnWith.of_dist_le_mul (K := 4 / 3) fun y hy z hz => by
    simpa [dist_eq_norm] using (h.lip hy hz).1).continuousOn

private theorem wm_nh {y : ℝ^N} (hy : c.θ y ≠ 0) : ∀ᶠ z in 𝓝 y, c.θ z ≠ 0 :=
  c.sθ.1.continuous.continuousAt.eventually_ne hy

private theorem wm_I.d (h : wm_I c Φ) {y : ℝ^N} (hy : y ∈ wm_A c) (h0 : 0 < ⟪y, c.e⟫) :
    HasFDerivAt Φ (wm_M c (Φ y)) y := by
  have hA : ∀ᶠ z in 𝓝 y, z ∈ wm_A c := by
    filter_upwards [wm_nh hy.1, (show Continuous fun y : ℝ^N => ⟪y, c.e⟫ by
      fun_prop).continuousAt.eventually_const_lt h0] with z h1 h2 using ⟨h1, h2.le⟩
  obtain ⟨h1, h2, -, -⟩ := wm_Ms (h.m y hy)
  let f' : (ℝ^N) ≃L[ℝ] ℝ^N := .equivOfInverse (c.D (Φ y)) (wm_M c (Φ y))
    (fun z => congr($h1 z)) fun z => congr($h2 z)
  exact HasFDerivAt.of_local_left_inverse (f' := f') (h.cont.continuousAt hA)
    (c.dΨ _ ⟨h.o y hy h0, (h.m y hy).2⟩) (hA.mono h.l)

private theorem wm_glu {F : Type*} [NormedAddCommGroup F] {k : (ℝ^N) → F}
    (hk : ContinuousOn k (wm_A c))
    (h0 : ∀ y ∉ tsupport c.χ, k y = 0) : ContinuousOn k {y | 0 ≤ ⟪y, c.e⟫} := by
  intro y hy
  by_cases h : y ∈ tsupport c.χ
  · have hθ : c.θ y ≠ 0 := by simp [c.oneθ y h]
    exact (hk y ⟨hθ, hy⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (wm_nh hθ)) self_mem_nhdsWithin)
  · refine (continuousAt_const (y := (0 : F)).congr ?_).continuousWithinAt
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with z hz using (h0 z hz).symm

/-- the function in the new coordinates -/
private noncomputable def wm_u (c : Ch Ω ρ x₀ 1 (1 / 4)) (Φ : (ℝ^N) → ℝ^N) (w : (ℝ^N) → ℝ)
    (y : ℝ^N) : ℝ :=
  c.χ y * w (Φ y)

/-- its gradient -/
private noncomputable def wm_U (c : Ch Ω ρ x₀ 1 (1 / 4)) (Φ : (ℝ^N) → ℝ^N) (w : (ℝ^N) → ℝ)
    (G : (ℝ^N) → ℝ^N) (y : ℝ^N) : ℝ^N :=
  w (Φ y) • gradient c.χ y + (c.χ y • wm_M c (Φ y)).adjoint (G (Φ y))

private theorem wm_χ0 {y : ℝ^N} (hy : y ∉ tsupport c.χ) : c.χ y = 0 ∧ gradient c.χ y = 0 := by
  refine ⟨image_eq_zero_of_notMem_tsupport hy, ?_⟩
  rw [gradient, image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_fderiv_subset ℝ h), map_zero]

private theorem wm_cut' {χ : (ℝ^N) → ℝ} (h : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (gradient χ) :=
  (InnerProductSpace.toDual ℝ (ℝ^N)).symm.toContinuousLinearEquiv.contDiff.comp
    (h.fderiv_right (by simp))

/-- Bounds of the derivatives of a cutoff. -/
private theorem wm_cut {χ : (ℝ^N) → ℝ} (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖gradient χ y‖ ≤ C ∧ ‖fderiv ℝ (gradient χ) y‖ ≤ C := by
  have h1 := wm_cut' h
  have h2 : HasCompactSupport (gradient χ) :=
    (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (ℝ^N)).symm) (map_zero _)
  obtain ⟨C₁, hC₁⟩ := h1.continuous.bounded_above_of_compact_support h2
  obtain ⟨C₂, hC₂⟩ := (h1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h2.fderiv ℝ)
  exact ⟨max C₁ C₂, ((norm_nonneg _).trans (hC₁ 0)).trans (le_max_left _ _),
    fun y => ⟨(hC₁ y).trans (le_max_left _ _), (hC₂ y).trans (le_max_right _ _)⟩⟩

/-- The transported function is the restriction of an even `C¹` function. -/
private theorem wm_f (hΩ : IsC2Domain Ω ρ) (h : wm_I c Φ) (hw : ContinuousOn w (closure Ω))
    (hGc : ContinuousOn G (closure Ω)) (hd : ∀ x ∈ Ω, HasFDerivAt w (innerSL ℝ (G x)) x)
    (h0 : ∀ x ∈ frontier Ω, fderiv ℝ ρ x (G x) = 0) :
    ∃ f : (ℝ^N) → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀ y, f (rfl' c.e y) = f y) ∧
      ∀ y, 0 ≤ ⟪y, c.e⟫ → f y = wm_u c Φ w y ∧ gradient f y = wm_U c Φ w G y := by
  have hm : MapsTo Φ (wm_A c) (closure Ω) := fun y hy => (h.m y hy).1
  have hχ := c.sχ.1.continuous
  have cM : ContinuousOn (fun y => wm_M c (Φ y)) (wm_A c) := fun y hy =>
    (wm_Ms (h.m y hy)).2.2.2.comp_continuousWithinAt (f := fun y => c.D (Φ y))
      ((c.cD.comp h.cont h.m) y hy)
  have p1 (y : ℝ^N) (hy : 0 < ⟪y, c.e⟫) :
      HasFDerivAt (wm_u c Φ w) (innerSL ℝ (wm_U c Φ w G y)) y := by
    by_cases hs : y ∈ tsupport c.χ
    · have hA : y ∈ wm_A c := ⟨by simp [c.oneθ y hs], hy.le⟩
      refine ((c.sχ.1.differentiable (by simp) y).hasFDerivAt.mul
        ((hd _ (h.o y hA hy)).comp y (h.d hA hy))).congr_fderiv ?_
      ext z
      simp [wm_U, inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, add_comm]
    · rw [show wm_U c Φ w G y = 0 by simp [wm_U, wm_χ0 hs], map_zero]
      refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hs] with z hz
      simp [wm_u, wm_χ0 hz]
  have p2 (y : ℝ^N) (hy : ⟪y, c.e⟫ = 0) : ⟪wm_U c Φ w G y, c.e⟫ = 0 := by
    by_cases hs : y ∈ tsupport c.χ
    · have hA : y ∈ wm_A c := ⟨by simp [c.oneθ y hs], hy.ge⟩
      obtain ⟨-, -, hρ, hΩρ, hn⟩ := hΩ
      have ho : IsOpen Ω := hΩρ ▸ isOpen_lt hρ.continuous continuous_const
      have hx := h.m y hA
      have hfr : Φ y ∈ frontier Ω := by
        refine ⟨hx.1, fun hi => ?_⟩
        have := c.pos _ ⟨interior_subset hi, hx.2⟩
        rw [h.l y hA, hy] at this
        exact this.false
      have hρ0 : ρ (Φ y) = 0 := frontier_lt_subset_eq hρ.continuous continuous_const (hΩρ ▸ hfr)
      obtain ⟨-, a, ha⟩ := c.bdry _ ⟨hfr, hx.2⟩
      have e1 : gradient ρ (Φ y) = a • wm_M c (Φ y) c.e := by
        rw [← map_smul, ← ha]
        exact congr($((wm_Ms hx).1) (gradient ρ (Φ y))).symm
      have ha0 : a ≠ 0 := fun h => hn _ hρ0 <| by
        ext z
        rw [← inner_gradient_left, e1, h]
        simp
      have e2 : ⟪G (Φ y), wm_M c (Φ y) c.e⟫ = 0 := by
        have := h0 _ hfr
        rw [← inner_gradient_left, e1, real_inner_smul_left, real_inner_comm] at this
        exact (mul_eq_zero.1 this).resolve_left ha0
      have hev := (c.evθ.resolve_left fun he => (he ▸ ⟨hfr, hx.2⟩ : Φ y ∈ (∅ : Set _)))
      have e3 : ⟪gradient c.χ y, c.e⟫ = 0 := by
        rw [inner_gradient_left]
        exact wd_even c.he (fun z => (hev z).2) hy
          (c.sχ.1.differentiable (by simp) y).hasFDerivAt
      simp [wm_U, inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
        e2, e3]
    · simp [wm_U, wm_χ0 hs]
  obtain ⟨f, h1, h2, h3, h4⟩ := wm_even c.he (u := wm_u c Φ w) (U := wm_U c Φ w G)
    (wm_glu (hχ.continuousOn.mul (hw.comp h.cont hm)) fun y hy => by simp [wm_u, wm_χ0 hy])
    (wm_glu (((hw.comp h.cont hm).smul (wm_cut' c.sχ.1).continuous.continuousOn).add
      (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℝ^N) (F := ℝ^N)).continuous.comp_continuousOn
        (hχ.continuousOn.smul cM)).clm_apply (hGc.comp h.cont hm)))
        fun y hy => by simp [wm_U, wm_χ0 hy]) p1 p2
  refine ⟨f, h1, ?_, h2, h3⟩
  obtain ⟨R, hR⟩ := c.sχ.2.1.isBounded.subset_closedBall 0
  refine .intro (isCompact_closedBall (0 : ℝ^N) R) fun y hy => ?_
  obtain ⟨z, hz, e⟩ := h4 y
  rw [e, wm_u, (wm_χ0 fun hz' => hy ?_).1, zero_mul]
  simpa [hz] using hR hz'

/-- The gradient in the new coordinates varies at most as the old one, up to a Lipschitz field. -/
private theorem wm_Ul (hΩ : IsC2Domain Ω ρ) (h : wm_I c Φ) (hw : ContinuousOn w (closure Ω))
    (hGc : ContinuousOn G (closure Ω)) (hd : ∀ x ∈ Ω, HasFDerivAt w (innerSL ℝ (G x)) x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q ⊆ wm_A c, Convex ℝ Q → (∀ y ∈ Q, 0 < ⟪y, c.e⟫) → ∀ y ∈ Q, ∀ z ∈ Q,
      ‖wm_U c Φ w G y - wm_U c Φ w G z‖ ≤ C * (‖y - z‖ + ‖G (Φ y) - G (Φ z)‖) := by
  obtain ⟨B₁, hB₁⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hw
  obtain ⟨B₂, hB₂⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hGc
  obtain ⟨C₁, hC₁0, hC⟩ := wm_cut c.sχ.1 c.sχ.2.1
  refine ⟨|B₂| * (4 / 3) * C₁ + |B₁| * C₁ + C₁ * (4 / 3 * |B₂|) +
    4 / 3 * (|c.K| * (4 / 3) * (4 / 3)) * |B₂| + 4 / 3, by positivity,
    fun Q hQ hc hQ0 y hy z hz => ?_⟩
  have mv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : (ℝ^N) → F}
      {k' : (ℝ^N) → (ℝ^N) →L[ℝ] F} {L : ℝ} (h1 : ∀ x ∈ Q, HasFDerivAt k (k' x) x)
      (h2 : ∀ x ∈ Q, ‖k' x‖ ≤ L) : ‖k y - k z‖ ≤ L * ‖y - z‖ :=
    hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x hx => (h1 x hx).hasFDerivWithinAt)
      h2 hz hy
  have hM (x : ℝ^N) (hx : x ∈ Q) := wm_Ms (h.m x (hQ hx))
  have hG (x : ℝ^N) (hx : x ∈ Q) := (hB₂ _ (h.m x (hQ hx)).1).trans (le_abs_self _)
  have hΦ (x : ℝ^N) (hx : x ∈ Q) := h.o x (hQ hx) (hQ0 x hx)
  have hd' (x : ℝ^N) (hx : x ∈ Q) := h.d (hQ hx) (hQ0 x hx)
  have hχ1 : ‖c.χ z‖ ≤ 1 := (Real.norm_of_nonneg (c.sχ.2.2 z).1).trans_le (c.sχ.2.2 z).2
  have d1 : ‖c.χ y - c.χ z‖ ≤ C₁ * ‖y - z‖ := mv
    (fun x _ => (c.sχ.1.differentiable (by simp) x).hasFDerivAt) fun x _ => by
      simpa only [gradient, LinearIsometryEquiv.norm_map] using (hC x).1
  have d2 : ‖gradient c.χ y - gradient c.χ z‖ ≤ C₁ * ‖y - z‖ := mv
    (fun x _ => ((wm_cut' c.sχ.1).differentiable (by simp) x).hasFDerivAt) fun x _ => (hC x).2
  have d3 : ‖w (Φ y) - w (Φ z)‖ ≤ |B₂| * (4 / 3) * ‖y - z‖ := mv (k := fun y => w (Φ y))
    (fun x hx => (hd _ (hΦ x hx)).comp x (hd' x hx)) fun x hx =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((innerSL_apply_norm ℝ _).trans_le
        (hG x hx)) (hM x hx).2.2.1 (norm_nonneg _) (abs_nonneg _))
  have d4 : ‖c.D (Φ y) - c.D (Φ z)‖ ≤ |c.K| * (4 / 3) * ‖y - z‖ := mv (k := fun y => c.D (Φ y))
    (fun x hx => (c.dD _ ⟨hΦ x hx, (h.m x (hQ hx)).2⟩).comp x (hd' x hx)) fun x hx =>
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ((c.bH _ ⟨hΦ x hx,
        (h.m x (hQ hx)).2⟩).trans (le_abs_self _)) (hM x hx).2.2.1 (norm_nonneg _) (abs_nonneg _))
  have d5 : ‖wm_M c (Φ y) - wm_M c (Φ z)‖ ≤ 4 / 3 * (|c.K| * (4 / 3) * ‖y - z‖ * (4 / 3)) := by
    have e : wm_M c (Φ y) - wm_M c (Φ z) =
        wm_M c (Φ y) ∘L (c.D (Φ z) - c.D (Φ y)) ∘L wm_M c (Φ z) := by
      ext1 x
      have e1 : c.D (Φ z) (wm_M c (Φ z) x) = x := congr($((hM z hz).2.1) x)
      have e2 : wm_M c (Φ y) (c.D (Φ y) (wm_M c (Φ z) x)) = _ :=
        congr($((hM y hy).1) (wm_M c (Φ z) x))
      simp [e1, e2]
    rw [e]
    rw [norm_sub_rev] at d4
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hM y hy).2.2.1
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul d4 (hM z hz).2.2.1
        (norm_nonneg _) (by positivity))) (norm_nonneg _) (by norm_num))
  have e : wm_U c Φ w G y - wm_U c Φ w G z =
      (w (Φ y) - w (Φ z)) • gradient c.χ y + w (Φ z) • (gradient c.χ y - gradient c.χ z) +
        ((c.χ y - c.χ z) • (wm_M c (Φ y)).adjoint (G (Φ y)) +
          c.χ z • (wm_M c (Φ y) - wm_M c (Φ z)).adjoint (G (Φ y)) +
            c.χ z • (wm_M c (Φ z)).adjoint (G (Φ y) - G (Φ z))) := by
    simp only [wm_U, map_smul, map_sub, smul_apply, sub_apply]
    module
  have sm {r a b : ℝ} {x : ℝ^N} (h1 : ‖r‖ ≤ a) (h2 : ‖x‖ ≤ b) : ‖r • x‖ ≤ a * b :=
    (norm_smul r x).trans_le (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
  have ad (A : (ℝ^N) →L[ℝ] ℝ^N) : ‖A.adjoint‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ _
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le (sm d3 (hC y).1)
    (sm ((hB₁ _ (h.m z (hQ hz)).1).trans (le_abs_self _)) d2)) (norm_add_le_of_le
      (norm_add_le_of_le (sm d1 (ContinuousLinearMap.le_of_opNorm_le_of_le _
        ((ad _).trans_le (hM y hy).2.2.1) (hG y hy))) (sm hχ1
          (ContinuousLinearMap.le_of_opNorm_le_of_le _ ((ad _).trans_le d5) (hG y hy))))
            (sm hχ1 (ContinuousLinearMap.le_of_opNorm_le_of_le _
              ((ad _).trans_le (hM z hz).2.2.1) le_rfl)))).trans ?_
  have q : 0 ≤ (|B₂| * (4 / 3) * C₁ + |B₁| * C₁ + C₁ * (4 / 3 * |B₂|) +
    4 / 3 * (|c.K| * (4 / 3) * (4 / 3)) * |B₂|) * ‖G (Φ y) - G (Φ z)‖ := by positivity
  linarith [norm_nonneg (y - z)]

private theorem wm_gag (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    (h : wm_I c Φ)
    (hG : IntegrableOn (gagliardo N (2 - 2 / p) p G) (Ω ×ˢ Ω)) {g : (ℝ^N) → ℝ^N}
    (cg : Continuous g) (cs : HasCompactSupport g)
    (h0 : ∀ y, 0 < ⟪y, c.e⟫ → y ∉ tsupport c.χ → g y = 0) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ Q ⊆ wm_A c, Convex ℝ Q → (∀ y ∈ Q, 0 < ⟪y, c.e⟫) → ∀ y ∈ Q, ∀ z ∈ Q,
      ‖g y - g z‖ ≤ C * (‖y - z‖ + ‖G (Φ y) - G (Φ z)‖)) :
    IntegrableOn (gagliardo N (2 - 2 / p) p g)
      ({y | 0 < ⟪y, c.e⟫} ×ˢ {y | 0 < ⟪y, c.e⟫}) := by
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hp0 : 0 < p := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (N : ℝ) + (2 - 2 / p - 1) * p := ⟨_, rfl⟩
  have hσN : (N : ℝ) < σ := by
    rw [hσ, show (2 - 2 / p - 1) * p = p - 2 by field_simp; ring]
    linarith
  have hσ0 : 0 < σ := by linarith
  set γ := gagliardo N (2 - 2 / p) p with hγ
  have gf (F : (ℝ^N) → ℝ^N) (y z : ℝ^N) : γ F (y, z) = ‖F y - F z‖ ^ p / ‖y - z‖ ^ σ := by
    rw [hγ, hσ]; rfl
  have hho : IsOpen Ω := om_open hΩ
  let H : Set (ℝ^N) := {y | 0 < ⟪y, c.e⟫}
  have hH : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  let A : Set (ℝ^N) := {y | c.θ y ≠ 0} ∩ H
  have hA : IsOpen A := (isOpen_ne_fun c.sθ.1.continuous continuous_const).inter hH
  have hAA (y : ℝ^N) (hy : y ∈ A) : y ∈ wm_A c := ⟨hy.1, le_of_lt hy.2⟩
  have hAb : Bornology.IsBounded A :=
    c.sθ.2.1.isBounded.subset fun y hy => subset_tsupport _ hy.1
  have meas (F : (ℝ^N) → ℝ^N) (hF : Continuous F) :
      Measurable (γ F) := by
    rw [hγ]; unfold gagliardo; fun_prop
  have nn (F : (ℝ^N) → ℝ^N) (z) : 0 ≤ γ F z := by
    rw [← Prod.mk.eta (p := z), gf]; positivity
  have i1 : IntegrableOn (fun z : (ℝ^N) × ℝ^N => γ G (Φ z.1, Φ z.2))
      (A ×ˢ A) := by
    have : (volume : Measure ((ℝ^N) × ℝ^N)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    obtain ⟨C₁, hC₁⟩ := wm_map (volume : Measure ((ℝ^N) × ℝ^N)) (5 / 4)
    have cΦ : ContinuousOn Φ A := h.cont.mono hAA
    have hc : ContinuousOn (Prod.map Φ Φ) (A ×ˢ A) := cΦ.prodMap cΦ
    have hm := hC₁ (Prod.map Φ Φ) (A ×ˢ A) (Ω ×ˢ Ω) (hA.prod hA).measurableSet hc
      (fun z hz => ⟨h.o _ (hAA _ hz.1) hz.1.2, h.o _ (hAA _ hz.2) hz.2.2⟩)
      (hho.prod hho).measurableSet fun x hx y hy => by
        have a1 := (h.lip (hAA _ hx.1) (hAA _ hy.1)).2
        have a2 := (h.lip (hAA _ hx.2) (hAA _ hy.2)).2
        simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat]
        exact max_le (a1.trans (by gcongr; exact le_max_left _ _))
          (a2.trans (by gcongr; exact le_max_right _ _))
    exact ((hG.smul_measure_nnreal (c := C₁)).mono_measure hm).comp_aemeasurable
      (hc.aemeasurable (hA.prod hA).measurableSet)
  have i2 : IntegrableOn (γ fun y => y) (A ×ˢ A) := by
    obtain ⟨C₁, hC₁, -⟩ := gag_ops hN hp hAb hA.measurableSet
    refine ⟨(meas _ continuous_id).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z => nn _ z)]
    exact (hC₁ (fun y => y) 1 zero_le_one fun x _ y _ => by simp).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp))
  have hK : IsCompact (tsupport c.χ) := c.sχ.2.1
  let J : (ℝ^N) × (ℝ^N) → ℝ := fun z => ‖g z.2‖ ^ p * (1 + ‖z.1 - z.2‖) ^ (-σ)
  have J0 (z) : 0 ≤ J z := by positivity
  have i3 : Integrable J := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    ((cg.norm.rpow_const fun _ => .inr hp0.le).integrable_of_hasCompactSupport
      (cs.comp_left (g := fun v => ‖v‖ ^ p) (by simp [hp0.ne'])))
    (integrable_one_add_norm (by simpa using hσN))
  obtain ⟨d, hd, hd'⟩ := hK.exists_thickening_subset_open
    (isOpen_ne_fun c.sθ.1.continuous continuous_const) fun y hy =>
      (by simp [c.oneθ y hy] : c.θ y ≠ 0)
  have far (y z : ℝ^N) (hr : d ≤ ‖y - z‖) :
      γ g (y, z) ≤ 2 ^ p * (1 + 1 / d) ^ σ * (J (y, z) + J (z, y)) := by
    have hr0 := hd.trans_le hr
    have h1 := (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le (g y) (g z)) hp0.le).trans
      (wm_pow (norm_nonneg _) (norm_nonneg _) hp0.le)
    have h2 := Real.rpow_le_rpow (by positivity) (by
      have := (one_le_div hd).2 hr
      rw [add_mul, one_mul, one_div_mul_eq_div]
      linarith : 1 + ‖y - z‖ ≤ (1 + 1 / d) * ‖y - z‖) hσ0.le
    rw [Real.mul_rpow (by positivity) hr0.le, ← one_le_div (by positivity)] at h2
    rw [gf, div_le_iff₀ (by positivity)]
    refine (h1.trans (le_mul_of_one_le_right (by positivity) h2)).trans_eq ?_
    simp only [J, norm_sub_rev z y, Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y - z‖)]
    ring
  have near (y z : ℝ^N) (hy : y ∈ A) (hz : z ∈ A)
      (hl : ‖g y - g z‖ ≤ C * (‖y - z‖ + ‖G (Φ y) - G (Φ z)‖)) : γ g (y, z) ≤
      C ^ p * 2 ^ p * (γ (fun y => y) (y, z) + (4 / 3) ^ σ * γ G (Φ y, Φ z)) := by
    rcases eq_or_ne y z with rfl | hyz
    · have := nn (fun y => y) (y, y)
      have := nn G (Φ y, Φ y)
      rw [gf g, sub_self, norm_zero, Real.zero_rpow hp0.ne', zero_div]
      positivity
    have hr := norm_pos_iff.2 (sub_ne_zero.2 hyz)
    obtain ⟨a1, a2⟩ := h.lip (hAA _ hy) (hAA _ hz)
    have hr' : 0 < ‖Φ y - Φ z‖ := by linarith
    simp only [gf]
    have b1 := Real.rpow_le_rpow (norm_nonneg _) hl hp0.le
    rw [Real.mul_rpow hC (by positivity)] at b1
    have b2 := b1.trans (mul_le_mul_of_nonneg_left
      (wm_pow (norm_nonneg _) (norm_nonneg _) hp0.le) (by positivity))
    have b3 := Real.rpow_le_rpow hr'.le a1 hσ0.le
    rw [Real.mul_rpow (by norm_num) hr.le] at b3
    have b4 : ‖G (Φ y) - G (Φ z)‖ ^ p / ‖y - z‖ ^ σ ≤
        (4 / 3) ^ σ * (‖G (Φ y) - G (Φ z)‖ ^ p / ‖Φ y - Φ z‖ ^ σ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ ‖G (Φ y) - G (Φ z)‖ ^ p * ((4 / 3) ^ σ * ‖y - z‖ ^ σ) := by gcongr
        _ = _ := by ring
    refine (div_le_div_of_nonneg_right b2 (by positivity)).trans ?_
    rw [← mul_assoc, mul_div_assoc, add_div]
    gcongr
  have iF := ((integrable_indicator_iff (hA.prod hA).measurableSet).2
    ((i2.add (i1.const_mul ((4 / 3) ^ σ))).const_mul (C ^ p * 2 ^ p))).add
      ((i3.add i3.swap).const_mul (2 ^ p * (1 + 1 / d) ^ σ))
  refine iF.integrableOn.mono' (meas _ cg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (hH.prod hH).measurableSet] with ⟨y, z⟩ ⟨hy, hz⟩
  rw [Real.norm_of_nonneg (nn _ _)]
  have q : 0 ≤ 2 ^ p * (1 + 1 / d) ^ σ * (J (y, z) + J (z, y)) :=
    mul_nonneg (by positivity) (add_nonneg (J0 _) (J0 _))
  by_cases hr : d ≤ ‖y - z‖
  · refine (far y z hr).trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ =>
      mul_nonneg (by positivity) (add_nonneg (nn _ _) (mul_nonneg (by positivity) (nn _ _)))) _))
  have hx : (y ∉ tsupport c.χ ∧ z ∉ tsupport c.χ) ∨
      ∃ x ∈ tsupport c.χ, y ∈ Metric.ball x d ∧ z ∈ Metric.ball x d := by
    rw [not_le, ← dist_eq_norm] at hr
    by_cases h1 : y ∈ tsupport c.χ
    · exact .inr ⟨y, h1, Metric.mem_ball_self hd, by rwa [Metric.mem_ball']⟩
    by_cases h2 : z ∈ tsupport c.χ
    · exact .inr ⟨z, h2, hr, Metric.mem_ball_self hd⟩
    · exact .inl ⟨h1, h2⟩
  rcases hx with ⟨h1, h2⟩ | ⟨x, hx, h1, h2⟩
  · rw [gf, h0 y hy h1, h0 z hz h2, sub_zero, norm_zero, Real.zero_rpow hp0.ne', zero_div]
    exact add_nonneg (indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (add_nonneg (nn _ _)
      (mul_nonneg (by positivity) (nn _ _)))) _) q
  have hQ : Metric.ball x d ∩ H ⊆ A := fun a ha =>
    ⟨hd' (Metric.mem_thickening_iff.2 ⟨x, hx, ha.1⟩), ha.2⟩
  refine le_add_of_le_of_nonneg ?_ q
  rw [indicator_of_mem (mk_mem_prod (hQ ⟨h1, hy⟩) (hQ ⟨h2, hz⟩))]
  exact near y z (hQ ⟨h1, hy⟩) (hQ ⟨h2, hz⟩) (hl _ (fun a ha => hAA a (hQ ha))
    ((convex_ball x d).inter (wm_conv c.e)) (fun a ha => ha.2) y ⟨h1, hy⟩ z ⟨h2, hz⟩)

variable (c)

/-- Pull-back of `Lᵖ` functions by the coordinates. -/
private theorem wm_cv (hΩ : IsC2Domain Ω ρ) {V : Type*} [NormedAddCommGroup V] {q : ℝ≥0∞}
    {F : ℝ × (ℝ^N) → V} (hF : MemLp F q (volume.restrict (Ioo 0 2 ×ˢ univ))) :
    MemLp (fun z => (Metric.ball x₀ c.r).indicator (fun x => F (z.1, c.Ψ x)) z.2) q
      (volume.restrict (Ioo 0 2 ×ˢ Ω)) := by
  have hm := measurableSet_Ioo (a := (0 : ℝ)) (b := 2) |>.prod
    ((om_open hΩ).inter (Metric.isOpen_ball (x := x₀) (ε := c.r))).measurableSet
  have hcl : Ω ∩ Metric.ball x₀ c.r ⊆ closure Ω ∩ Metric.ball x₀ c.r :=
    inter_subset_inter_left _ subset_closure
  have : (volume : Measure (ℝ × ℝ^N)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨C, hC⟩ := wm_map (volume : Measure (ℝ × ℝ^N)) (4 / 3)
  let T : ℝ × (ℝ^N) → ℝ × ℝ^N := fun z => (z.1, c.Ψ z.2)
  have cT : ContinuousOn T (Ioo 0 2 ×ˢ (Ω ∩ Metric.ball x₀ c.r)) := continuousOn_fst.prodMk
    ((c.cΨ.mono hcl).comp continuousOn_snd fun z hz => hz.2)
  have hT := hC T _ (Ioo 0 2 ×ˢ univ) hm cT (fun z hz => ⟨hz.1, trivial⟩)
    (measurableSet_Ioo.prod .univ) fun x hx y hy => by
      have a := (wm_bi c (hcl hx.2) (hcl hy.2)).1
      rw [Prod.dist_eq, Prod.dist_eq]
      simp only [T, dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat] at a ⊢
      refine max_le ?_ (a.trans (by gcongr; exact le_max_right _ _))
      linarith [le_max_left ‖x.1 - y.1‖ ‖c.Ψ x.2 - c.Ψ y.2‖, norm_nonneg (x.1 - y.1)]
  have hB : MeasurableSet ((univ : Set ℝ) ×ˢ Metric.ball x₀ c.r) :=
    .prod .univ Metric.isOpen_ball.measurableSet
  have h1 := (hF.of_measure_le_smul (c := C) ENNReal.coe_ne_top hT).comp_of_map
    (cT.aemeasurable hm)
  rw [inter_comm Ω, ← univ_inter (Ioo (0 : ℝ) 2), ← prod_inter_prod, ← Measure.restrict_restrict hB,
    ← memLp_indicator_iff_restrict hB.nullMeasurableSet] at h1
  convert h1 using 1
  ext z
  by_cases hz : z.2 ∈ Metric.ball x₀ c.r <;> simp [indicator, hz, T]

/-- Variation in time of a pull-back. -/
private theorem wm_dif (v : ℝ × (ℝ^N) → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₁ t₂ η : ℝ),
    Differentiable ℝ (fun y => v (t₁, y)) → Differentiable ℝ (fun y => v (t₂, y)) →
    ∀ x ∈ closure Ω, ‖v (t₁, c.Ψ x) - v (t₂, c.Ψ x)‖ ≤ η →
    ‖gx v (t₁, c.Ψ x) - gx v (t₂, c.Ψ x)‖ ≤ η →
    ‖(c.pb v).val t₁ x - (c.pb v).val t₂ x‖ ≤ C * η ∧
    ‖(c.pb v).grad t₁ x - (c.pb v).grad t₂ x‖ ≤ C * η ∧
    ‖(c.pb v).dt t₁ x - (c.pb v).dt t₂ x‖ ≤
      C * (‖(Metric.ball x₀ c.r).indicator (fun x => dx v (t₁, c.Ψ x)) x -
        (Metric.ball x₀ c.r).indicator (fun x => dx v (t₂, c.Ψ x)) x‖ + η) ∧
    (x ∈ Ω → HasFDerivAt (fun y => gx v (t₁, y)) (hx v (t₁, c.Ψ x)) (c.Ψ x) →
      HasFDerivAt (fun y => gx v (t₂, y)) (hx v (t₂, c.Ψ x)) (c.Ψ x) →
      ‖(c.pb v).hess t₁ x - (c.pb v).hess t₂ x‖ ≤
        C * (‖(Metric.ball x₀ c.r).indicator (fun x => hx v (t₁, c.Ψ x)) x -
          (Metric.ball x₀ c.r).indicator (fun x => hx v (t₂, c.Ψ x)) x‖ + η)) := by
  obtain ⟨C, hC, hθ⟩ := wm_cut c.sθ.1 c.sθ.2.1
  obtain ⟨E, hEe⟩ : ∃ E, E = ‖wd_adj N‖ * |c.K| * (C + 1) := ⟨_, rfl⟩
  have hE : 0 ≤ E := by rw [hEe]; positivity
  refine ⟨2 + 5 * C + E, by positivity, fun t₁ t₂ η d1 d2 x hx' hv hg => ?_⟩
  have hη := (norm_nonneg _).trans hv
  by_cases hB : x ∉ Metric.ball x₀ c.r
  · have : 0 ≤ (2 + 5 * C + E) * η := by positivity
    simp only [Ch.pb, indicator_of_notMem hB, sub_self, norm_zero, zero_add]
    exact ⟨this, this, this, fun _ _ _ => this⟩
  rw [not_not] at hB
  let W : ℝ × (ℝ^N) → ℝ := fun z => c.θ z.2 * v z
  let y := c.Ψ x
  have hp := mul_nonneg hC hη
  have hp' := mul_nonneg hE hη
  have θ1 : ‖c.θ y‖ ≤ 1 := (Real.norm_of_nonneg (c.sθ.2.2 y).1).trans_le (c.sθ.2.2 y).2
  have hD : ‖c.D x‖ ≤ 5 / 4 := (c.wd_D ⟨hx', hB⟩).trans_eq (by norm_num)
  have hD' : ‖(c.D x).adjoint‖ ≤ 5 / 4 := (LinearIsometryEquiv.norm_map _ _).trans_le hD
  have dθ (y : ℝ^N) : HasFDerivAt c.θ (innerSL ℝ (gradient c.θ y)) y :=
    (c.sθ.1.differentiable (by simp) y).hasGradientAt.hasFDerivAt
  have e {t : ℝ} (h : Differentiable ℝ fun y => v (t, y)) (y : ℝ^N) :
      gx W (t, y) = v (t, y) • gradient c.θ y + c.θ y • gx v (t, y) := by
    refine (hasGradientAt_iff_hasFDerivAt.2 (((dθ y).mul
      (h y).hasGradientAt.hasFDerivAt).congr_fderiv ?_)).gradient
    ext z
    simp [gx, add_comm]
  have e' {t : ℝ} (h : Differentiable ℝ fun y => v (t, y))
      (h' : HasFDerivAt (fun y => gx v (t, y)) (hx v (t, y)) y) :
      hx W (t, y) = v (t, y) • fderiv ℝ (gradient c.θ) y +
        (innerSL ℝ (gx v (t, y))).smulRight (gradient c.θ y) +
          (c.θ y • hx v (t, y) + (innerSL ℝ (gradient c.θ y)).smulRight (gx v (t, y))) :=
    (((h y).hasGradientAt.hasFDerivAt.smul
      (((wm_cut' c.sθ.1).differentiable (by simp)) y).hasFDerivAt |>.add
        ((dθ y).smul h')).congr_of_eventuallyEq (.of_forall (e h))).fderiv
  have c1 := mul_le_mul hv (hθ y).1 (norm_nonneg _) hη
  have c2 := mul_le_mul hg (hθ y).1 (norm_nonneg _) hη
  have eg : ‖gx W (t₁, y) - gx W (t₂, y)‖ ≤ (C + 1) * η := by
    rw [e d1, e d2, add_sub_add_comm, ← sub_smul, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    linarith [mul_le_mul θ1 hg (norm_nonneg _) zero_le_one]
  simp only [indicator_of_mem hB]
  refine ⟨?_, ?_, ?_, fun hxΩ h2 h3 => ?_⟩
  · simp only [Ch.pb, indicator_of_mem hB, ← mul_sub, norm_mul]
    linarith [mul_le_mul θ1 hv (norm_nonneg _) zero_le_one]
  · simp only [Ch.pb, indicator_of_mem hB, ← map_sub]
    refine ((c.D x).adjoint.le_of_opNorm_le_of_le hD' eg).trans ?_
    linarith
  · have e3 (t : ℝ) : (c.pb v).dt t x = c.θ y * dx v (t, y) := by
      simp only [Ch.pb, indicator_of_mem hB]
      exact deriv_const_mul_field (c.θ y)
    rw [e3, e3, ← mul_sub, norm_mul]
    have := mul_le_of_le_one_left (norm_nonneg (dx v (t₁, y) - dx v (t₂, y))) θ1
    have := mul_nonneg (by positivity : 0 ≤ 5 * C + E) (norm_nonneg (dx v (t₁, y) - dx v (t₂, y)))
    linarith [norm_nonneg (dx v (t₁, y) - dx v (t₂, y))]
  · have l1 (g h a : ℝ^N) : (innerSL ℝ g).smulRight a - (innerSL ℝ h).smulRight a =
        (innerSL ℝ (g - h)).smulRight a := by
      ext1; simp [sub_smul]
    have l2 (g h a : ℝ^N) : (innerSL ℝ a).smulRight g - (innerSL ℝ a).smulRight h =
        (innerSL ℝ a).smulRight (g - h) := by
      ext1; simp [smul_sub]
    have l3 (r s : ℝ) (A : (ℝ^N) →L[ℝ] ℝ^N) : r • A - s • A = (r - s) • A := by
      ext1; simp [sub_smul]
    have l4 (r : ℝ) (A B : (ℝ^N) →L[ℝ] ℝ^N) : r • A - r • B = r • (A - B) := by
      ext1; simp [smul_sub]
    have eh : ‖hx W (t₁, y) - hx W (t₂, y)‖ ≤ ‖hx v (t₁, y) - hx v (t₂, y)‖ + 3 * C * η := by
      rw [e' d1 h2, e' d2 h3, add_sub_add_comm, add_sub_add_comm, add_sub_add_comm (c.θ y • _),
        l1, l2, l3, l4]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans ?_
      rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
        ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, innerSL_apply_norm,
        mul_comm ‖gradient c.θ y‖]
      linarith [mul_le_mul hv (hθ y).2 (norm_nonneg _) hη,
        mul_le_of_le_one_left (norm_nonneg (hx v (t₁, y) - hx v (t₂, y))) θ1]
    have e4 : (c.pb v).hess t₁ x - (c.pb v).hess t₂ x =
        (c.D x).adjoint ∘L (hx W (t₁, y) - hx W (t₂, y)) ∘L c.D x +
          (wd_adj N ∘L c.H x).flip (gx W (t₁, y) - gx W (t₂, y)) := by
      have (t : ℝ) : (c.pb v).hess t x = c.wd_h W (t, x) := by
        simp only [Ch.pb, indicator_of_mem hB]; rfl
      simp only [this, Ch.wd_h, map_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_sub]
      abel
    have a1 := (ContinuousLinearMap.opNorm_comp_le (c.D x).adjoint
      ((hx W (t₁, y) - hx W (t₂, y)) ∘L c.D x)).trans (mul_le_mul hD'
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul eh hD (norm_nonneg _)
          (by positivity))) (norm_nonneg _) (by norm_num))
    have a2 := (wd_adj N ∘L c.H x).flip.le_of_opNorm_le_of_le
      (((wd_adj N ∘L c.H x).opNorm_flip.trans_le (ContinuousLinearMap.opNorm_comp_le _ _)).trans
        (mul_le_mul_of_nonneg_left ((c.bH x ⟨hxΩ, hB⟩).trans (le_abs_self _)) (norm_nonneg _))) eg
    rw [e4]
    refine ((norm_add_le _ _).trans (add_le_add a1 a2)).trans ?_
    have := mul_nonneg (by positivity : 0 ≤ 5 * C + E) (norm_nonneg (hx v (t₁, y) - hx v (t₂, y)))
    have e5 : E * η = ‖wd_adj N‖ * |c.K| * ((C + 1) * η) := by rw [hEe]; ring
    linarith [norm_nonneg (hx v (t₁, y) - hx v (t₂, y))]

/-- The part of the initial value in one coordinate patch is the initial value of an `E1`
function. -/
private theorem patch_lift (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {x₀ : ℝ^N} (c : Ch Ω ρ x₀ 1 (1 / 4)) {w : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}
    (hw : ContinuousOn w (closure Ω)) (hGc : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt w (innerSL ℝ (G x)) x)
    (h0 : ∀ x ∈ frontier Ω, fderiv ℝ ρ x (G x) = 0)
    (hG : IntegrableOn (gagliardo N (2 - 2 / p) p G) (Ω ×ˢ Ω)) :
    ∃ y, E1 p Ω ρ 1 y ∧ ∀ x ∈ closure Ω,
      y.val 0 x = (Metric.ball x₀ c.r).indicator (fun x => c.χ (c.Ψ x) * w x) x := by
  have ho := om_open hΩ
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)])
  obtain ⟨Φ, hΦ⟩ := wm_ex c
  obtain ⟨f, f1, f2, f3, f4⟩ := wm_f hΩ hΦ hw hGc hd h0
  obtain ⟨C₀, hC₀, hl⟩ := wm_Ul hΩ hΦ hw hGc hd
  obtain ⟨v, v1, v2, v3, v4, v5, -, v7, v8⟩ := half_lift hN hp c.he f1 f2 f3
    (wm_gag hN hΩ hp hΦ hG
      ((InnerProductSpace.toDual ℝ (ℝ^N)).symm.continuous.comp (f1.continuous_fderiv (by simp)))
      ((f2.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (ℝ^N)).symm) (map_zero _))
      (fun y hy hs => by rw [(f4 y hy.le).2]; simp [wm_U, wm_χ0 hs]) hC₀
      fun Q q1 q2 q3 y hy z hz => by
        rw [(f4 y (q3 y hy).le).2, (f4 z (q3 z hz).le).2]; exact hl Q q1 q2 q3 y hy z hz)
  have hk (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hs (k : ℕ) : ∃ s ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)), ∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
      ‖v (s + t, y) - v (t, y)‖ ≤ 1 / ((k : ℝ) + 1) ∧
        ‖gx v (s + t, y) - gx v (t, y)‖ ≤ 1 / ((k : ℝ) + 1) := by
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (((Metric.tendstoUniformlyOn_iff.1 v4 _ (hk k)).and
      (Metric.tendstoUniformlyOn_iff.1 v5 _ (hk k))).and (Ioo_mem_nhdsGT (hk k))).exists
    refine ⟨s, h3, fun t ht y => ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (gx v _)]
    exact ⟨(h1 (t, y) ⟨ht, trivial⟩).le, (h2 (t, y) ⟨ht, trivial⟩).le⟩
  choose s s1 s2 using hs
  have s3 (k : ℕ) : s k ∈ Ioo 0 1 := ⟨(s1 k).1, (s1 k).2.trans_le
    ((div_le_one (by positivity)).2 (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))⟩
  have s4 : Tendsto s atTop (𝓝 0) := squeeze_zero (fun k => (s1 k).1.le) (fun k => (s1 k).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ^N))) := isOpen_Ioi.prod isOpen_univ
  have dv (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ fun y => v (t, y) := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [funext v3]; exact f1.differentiable (by simp)
    · exact fun y => (wd_deriv hU v1 (t := t) (x := y) ⟨ht, trivial⟩).1.differentiableAt
  obtain ⟨C, hC, hb⟩ := wm_dif c v
  have b (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ^N) (hx : x ∈ closure Ω) :=
    hb (s k + t) t _ (dv _ (add_nonneg (s3 k).1.le ht.1)) (dv t ht.1) x hx (s2 k t ht _).1
      (s2 k t ht _).2
  let a : ℕ → Fd N := fun k => c.pb fun z => v (s k + z.1, z.2)
  have ea (k : ℕ) (t : ℝ) (x : ℝ^N) : (a k).dt t x = (c.pb v).dt (s k + t) x :=
    congrArg (fun F : (ℝ^N) → ℝ => (Metric.ball x₀ c.r).indicator F x) <| funext fun x =>
      deriv_comp_const_add (fun r => c.θ (c.Ψ x) * v (r, c.Ψ x)) (s k) t
  have na (k : ℕ) : ∃ g', Nice Ω ρ 1 (a k) g' :=
    Ch.pb_nice (by omega) hΩ one_pos (by norm_num) c (s3 k).1 one_pos
      (v1.comp (by fun_prop) fun z hz => ⟨by simpa using neg_lt_iff_pos_add'.1 hz.1, trivial⟩)
      fun t y => v2 _ _
  have hcyl : cylinder Ω 1 = volume.restrict (Ioo 0 1 ×ˢ Ω) := Measure.prod_restrict _ _
  have hQ := (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)).prod ho.measurableSet
  have cz {F : Type} [NormedAddCommGroup F] (φ : Fd N → ℝ → (ℝ^N) → F)
      (h1 : ∀ k t x, φ (a k) t x = φ (c.pb v) (s k + t) x)
      (h2 : ∀ k, ContinuousOn (uncurry (φ (a k))) (Icc 0 1 ×ˢ Ω)) :
      AEStronglyMeasurable (uncurry (φ (c.pb v))) (cylinder Ω 1) ∧
        ∀ k, AEStronglyMeasurable (uncurry (φ (a k))) (cylinder Ω 1) := by
    rw [hcyl]
    refine ⟨ContinuousOn.aestronglyMeasurable (fun z hz => ?_) hQ, fun k => ((h2 k).mono
      (prod_mono Ioo_subset_Icc_self subset_rfl)).aestronglyMeasurable hQ⟩
    obtain ⟨k, hk⟩ := (s4.eventually_lt_const hz.1.1).exists
    have := ((h2 k).continuousAt (x := (z.1 - s k, z.2)) (prod_mem_nhds (Icc_mem_nhds (by linarith)
      (by linarith [hz.1.2, (s3 k).1])) (ho.mem_nhds hz.2))).comp
        (f := fun z : ℝ × ℝ^N => (z.1 - s k, z.2)) (by fun_prop)
    exact (this.congr (.of_forall fun q => by simp [uncurry, h1])).continuousWithinAt
  choose g' n using na
  obtain ⟨m1, m3⟩ := cz Fd.dt ea fun k => (n k).cdt
  obtain ⟨m2, m4⟩ := cz Fd.hess (fun _ _ _ => rfl) fun k => (n k).chess
  refine ⟨c.pb v, ⟨m1, m2, a, fun k => ⟨trivial, _, n k⟩,
    wm_unif fun k z hz => (b k z.1 hz.1 z.2 hz.2).1,
    wm_unif fun k z hz => (b k z.1 hz.1 z.2 hz.2).2.1, ?_⟩, fun x hx => ?_⟩
  · rw [← add_zero 0]
    simp only [Nm, hcyl] at m1 m2 m3 m4 ⊢
    refine Tendsto.add (wm_tend ho.measurableSet hΩ.2.1.measure_lt_top.ne hp1
      ENNReal.ofReal_ne_top (wm_cv c hΩ v7) s4 s3
      (fun k => ((m3 k).const_mul 1).add (m1.const_mul (-1))) (C := C) fun k z hz => ?_)
      (wm_tend ho.measurableSet hΩ.2.1.measure_lt_top.ne hp1 ENNReal.ofReal_ne_top
        (wm_cv c hΩ v8) s4 s3
        (fun k => ((m4 k).const_smul (1 : ℝ)).add (m2.const_smul (-1 : ℝ))) (C := C)
          fun k z hz => ?_)
    all_goals have h1 := (b k z.1 (Ioo_subset_Icc_self hz.1) z.2 (subset_closure hz.2)).2.2
    · convert h1.1 using 2
      simp only [uncurry, Fd.dif, Fd.lin, ea]
      ring
    · convert h1.2 hz.2 (wd_deriv hU v1 (x := c.Ψ z.2) ⟨add_pos (s3 k).1 hz.1.1, trivial⟩).2.1
        (wd_deriv hU v1 (x := c.Ψ z.2) ⟨hz.1.1, trivial⟩).2.1 using 2
      change (1 : ℝ) • (c.pb v).hess (s k + z.1) z.2 + (-1 : ℝ) • _ = _
      module
  · by_cases hB : x ∈ Metric.ball x₀ c.r
    · have hy : 0 ≤ ⟪c.Ψ x, c.e⟫ := by
        by_cases hx' : x ∈ Ω
        · exact (c.pos x ⟨hx', hB⟩).le
        · exact (c.bdry x ⟨⟨hx, by rwa [ho.interior_eq]⟩, hB⟩).1.ge
      rw [indicator_of_mem hB, show (c.pb v).val 0 x = c.θ (c.Ψ x) * v (0, c.Ψ x) by
        simp only [Ch.pb, indicator_of_mem hB], v3, (f4 _ hy).1, wm_u]
      by_cases hχ : c.Ψ x ∈ tsupport c.χ
      · have hA : c.Ψ x ∈ wm_A c := ⟨by simp [c.oneθ _ hχ], hy⟩
        have := (wm_bi c (hΦ.m _ hA) ⟨hx, hB⟩).1
        rw [hΦ.l _ hA, sub_self, norm_zero, mul_zero] at this
        rw [c.oneθ _ hχ, one_mul, sub_eq_zero.1 (norm_le_zero_iff.1 this)]
      · simp [wm_χ0 hχ]
    · simp only [Ch.pb, indicator_of_notMem hB]

end

section

/-! The lift of the initial values. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

/-- the seminorm of `W^{1-2/p,p}` to the power `p` -/
private noncomputable def wjG (p : ℝ) (Ω : Set (ℝ^N)) (G : (ℝ^N) → ℝ^N) : ℝ≥0∞ :=
  ∫⁻ z in Ω ×ˢ Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p G z)

private theorem wj_int (hΩ : IsC2Domain Ω ρ) {G : (ℝ^N) → ℝ^N} (hG : ContinuousOn G (closure Ω))
    (h : wjG p Ω G < ⊤) : IntegrableOn (gagliardo N (2 - 2 / p) p G) (Ω ×ˢ Ω) := by
  refine (lintegral_ofReal_ne_top_iff_integrable ?_ (ae_of_all _ fun z => ?_)).1 h.ne
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hm : AEMeasurable G (volume.restrict Ω) := ((hG.mono subset_closure).aestronglyMeasurable
      (om_open hΩ).measurableSet).aemeasurable
    exact ((((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).norm.pow_const p).div
      (by fun_prop)).aestronglyMeasurable
  · simp only [gagliardo, Pi.zero_apply]
    positivity

private theorem wj_prod (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {f : (ℝ^N) → ℝ} {F G : (ℝ^N) → ℝ^N} (hf : wjA Ω ρ f F) (hG : ContinuousOn G (closure Ω))
    (h : wjG p Ω G < ⊤) : wjG p Ω (fun x => f x • G x) < ⊤ := by
  have hp0 : 0 ≤ p := by linarith [N.cast_nonneg (α := ℝ)]
  have hm := (om_open hΩ).measurableSet
  obtain ⟨C, -, -, hC⟩ := gag_ops hN hp hΩ.2.1 hm
  obtain ⟨K, L, hK, hL, h₁, h₂⟩ := wj_bd hΩ hf
  obtain ⟨B, hB⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hG
  refine (hC f G K L |B| hK hL (abs_nonneg B) ((hG.mono subset_closure).aestronglyMeasurable hm)
    h₁ h₂ fun x hx => (hB x (subset_closure hx)).trans (le_abs_self B)).trans_lt ?_
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top) h,
    ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top⟩)

/-- There is a nonnegative cutoff `Θ`, at least one on `A`, such that `Θ w` can be lifted. -/
private def wjB (p : ℝ) (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (A : Set (ℝ^N)) : Prop :=
  ∃ (Θ : (ℝ^N) → ℝ) (F : (ℝ^N) → ℝ^N) (L : ℝ), wjA Ω ρ Θ F ∧ 0 ≤ L ∧
    (∀ x ∈ Ω, ∀ y ∈ Ω, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧ (∀ x ∈ closure Ω, 0 ≤ Θ x) ∧
    (∀ x ∈ closure Ω ∩ A, 1 ≤ Θ x) ∧ ∀ w G, wjA Ω ρ w G → wjG p Ω G < ⊤ →
      ∃ y, E1 p Ω ρ 1 y ∧ ∀ x ∈ closure Ω, y.val 0 x = Θ x * w x

private theorem wj_pb (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) {x₀ : ℝ^N} (c : Ch Ω ρ x₀ 1 (1 / 4)) :
    ∃ (y : Fd N) (g' : ℝ → (ℝ^N) → ℝ^N), Nice Ω ρ 1 y g' ∧ ∀ x ∈ closure Ω,
      y.val 0 x = (Metric.ball x₀ c.r).indicator (fun x => c.χ (c.Ψ x)) x := by
  obtain ⟨v, hv, hve, hvθ⟩ := wj_even (om_open hΩ) c
  obtain ⟨g', hn⟩ := Ch.pb_nice hN hΩ one_pos (by norm_num) c one_pos one_pos (v := fun z => v z.2)
    (hv.comp contDiff_snd).contDiffOn fun _ => hve
  refine ⟨_, g', hn, fun x hx => ?_⟩
  change (Metric.ball x₀ c.r).indicator (fun x => c.θ (c.Ψ x) * v (c.Ψ x)) x = _
  by_cases hxB : x ∈ Metric.ball x₀ c.r
  · rw [indicator_of_mem hxB, indicator_of_mem hxB, hvθ x ⟨hx, hxB⟩]
  · rw [indicator_of_notMem hxB, indicator_of_notMem hxB]

private theorem wj_loc (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p) {x₀ : ℝ^N}
    (hx₀ : x₀ ∈ closure Ω) : ∃ r > 0, wjB p Ω ρ (Metric.ball x₀ r) := by
  have hN0 : 0 < N := by omega
  obtain ⟨c, -⟩ := exists_ch hN0 hΩ hx₀ (lam := 1) (δ := 1 / 4) one_pos (by norm_num) (by norm_num)
    one_pos
  obtain ⟨y, g', hn, hΘ⟩ := wj_pb hN0 hΩ c
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc : ContinuousOn (fun x : ℝ^N => ((0 : ℝ), x)) (closure Ω) := by fun_prop
  have hA : wjA Ω ρ (y.val 0) (y.grad 0) :=
    ⟨hn.cval.comp hc fun x hx => ⟨h0, hx⟩, hn.cgrad.comp hc fun x hx => ⟨h0, hx⟩, hn.dval 0 h0,
      hn.neu 0 h0⟩
  obtain ⟨K, hK⟩ := hn.bdd
  obtain ⟨L, hL, hLF⟩ := wj_lip hΩ hA.2.1 (hn.dgrad 0 h0) fun x hx => (hK 0 h0 x hx).2.2
  refine ⟨c.r / 8, by linarith [c.hr], _, _, L, hA, hL, hLF, fun x hx => ?_, fun x hx => ?_,
    fun w G hw hG => ?_⟩
  · rw [hΘ x hx]
    exact indicator_nonneg (fun x _ => (c.sχ.2.2 _).1) x
  · rw [hΘ x hx.1, indicator_of_mem (Metric.ball_subset_ball (by linarith [c.hr]) hx.2),
      c.oneχ x hx]
  · obtain ⟨y, hy, hy'⟩ := patch_lift hN hΩ hp c hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
      (wj_int hΩ hw.2.1 hG)
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [hy' x hx, hΘ x hx, indicator_mul_left]

private theorem wj_all (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p) :
    wjB p Ω ρ (closure Ω) := by
  have hm ⦃s t : Set (ℝ^N)⦄ (hst : s ⊆ t) : wjB p Ω ρ t → wjB p Ω ρ s :=
    fun ⟨Θ, F, L, h₁, h₂, h₃, h₄, h₅, h₆⟩ =>
      ⟨Θ, F, L, h₁, h₂, h₃, h₄, fun x hx => h₅ x ⟨hx.1, hst hx.2⟩, h₆⟩
  refine hΩ.2.1.isCompact_closure.induction_on ?_ hm ?_ fun x hx => ?_
  · obtain ⟨x, hx⟩ := hΩ.1.nonempty
    obtain ⟨r, -, h⟩ := wj_loc hN hΩ hp (subset_closure hx)
    exact hm (empty_subset _) h
  · rintro s t ⟨Θ, F, L, h₁, h₂, h₃, h₄, h₅, h₆⟩ ⟨Θ', F', L', h₁', h₂', h₃', h₄', h₅', h₆'⟩
    refine ⟨fun x => Θ x + Θ' x, fun x => F x + F' x, L + L', ⟨h₁.1.add h₁'.1, h₁.2.1.add h₁'.2.1,
      fun x hx => ((h₁.2.2.1 x hx).add (h₁'.2.2.1 x hx)).congr_fderiv (map_add _ _ _).symm,
      fun x hx => ?_⟩, add_nonneg h₂ h₂', fun x hx y hy => ?_,
      fun x hx => add_nonneg (h₄ x hx) (h₄' x hx), ?_, fun w G hw hG => ?_⟩
    · rw [map_add, h₁.2.2.2 x hx, h₁'.2.2.2 x hx, add_zero]
    · rw [add_sub_add_comm, add_mul]
      exact norm_add_le_of_le (h₃ x hx y hy) (h₃' x hx y hy)
    · rintro x ⟨hx, h | h⟩
      · linarith [h₅ x ⟨hx, h⟩, h₄' x hx]
      · linarith [h₅' x ⟨hx, h⟩, h₄ x hx]
    · obtain ⟨y, hy, hy0⟩ := h₆ w G hw hG
      obtain ⟨y', hy', hy0'⟩ := h₆' w G hw hG
      refine ⟨_, (E1.ops hΩ (by linarith [N.cast_nonneg (α := ℝ)]) one_pos).2.1 hy hy' 1 1,
        fun x hx => ?_⟩
      simp only [Fd.lin, hy0 x hx, hy0' x hx]
      ring
  · obtain ⟨r, hr, h⟩ := wj_loc hN hΩ hp hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), h⟩

private theorem lift_ex (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {w : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}
    (hw : ContinuousOn w (closure Ω)) (hGc : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt w (innerSL ℝ (G x)) x)
    (h0 : ∀ x ∈ frontier Ω, fderiv ℝ ρ x (G x) = 0)
    (hG : IntegrableOn (gagliardo N (2 - 2 / p) p G) (Ω ×ˢ Ω)) :
    ∃ y, E1 p Ω ρ 1 y ∧ ∀ x ∈ closure Ω, y.val 0 x = w x := by
  have hm := (om_open hΩ).measurableSet
  have hp0 : 0 ≤ p := by linarith [N.cast_nonneg (α := ℝ)]
  obtain ⟨Θ, F, L, hΘ, hL, hF, -, h1, hl⟩ := wj_all hN hΩ hp
  have hi := wj_inv hΘ fun x hx => h1 x ⟨hx, hx⟩
  have hA : wjA Ω ρ w G := ⟨hw, hGc, hd, h0⟩
  obtain ⟨C, hC, hC', -⟩ := gag_ops hN hp hΩ.2.1 hm
  have g₁ : wjG p Ω (fun x => -F x) < ⊤ :=
    (hC (fun x => -F x) L hL fun x hx y hy => by
      rw [neg_sub_neg, norm_sub_rev]
      exact hF x hx y hy).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top))
  have g₂ := wj_prod hN hΩ hp hA hi.2.1 (wj_prod hN hΩ hp (wj_mul hi hi) hΘ.2.1.neg g₁)
  have g₃ := wj_prod hN hΩ hp hi hGc hG.lintegral_lt_top
  obtain ⟨y, hy, hy'⟩ := hl _ _ (wj_mul hi hA) ((hC' _ _
    (((hi.1.smul hGc).mono subset_closure).aestronglyMeasurable hm)).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨g₃, g₂⟩)))
  refine ⟨y, hy, fun x hx => ?_⟩
  rw [hy' x hx, mul_inv_cancel_left₀ (one_pos.trans_le (h1 x ⟨hx, hx⟩)).ne']

end

section

/-! Coercivity of the weight, the gradient of the phase, and the initial data. -/

open MeasureTheory Set Filter Topology Function Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Convolution
open ContinuousLinearMap (lsmul)

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {u : (ℝ^N) → ℝ} {G E : (ℝ^N) → ℝ^N} {p : ℝ}

/-- a differentiable function with `c₀ ≤ deriv b s` (`0 < c₀`) satisfies
`c₀ * |s - t| ≤ |b s - b t|` and is surjective -/
private theorem wr_b {b : ℝ → ℝ} {c₀ : ℝ} (hc : 0 < c₀) (hb : Differentiable ℝ b)
    (h : ∀ s, c₀ ≤ deriv b s) : (∀ s t, c₀ * |s - t| ≤ |b s - b t|) ∧ Surjective b := by
  have h1 := mul_sub_le_image_sub_of_le_deriv hb h
  refine ⟨fun s t => ?_, hb.continuous.surjective ?_ ?_⟩
  · rcases le_total s t with hs | hs
    · rw [abs_sub_comm s, abs_sub_comm (b s), abs_of_nonneg (sub_nonneg.2 hs)]
      exact (h1 hs).trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.2 hs)]
      exact (h1 hs).trans (le_abs_self _)
  · refine tendsto_atTop_mono' _ (f₁ := fun s => b 0 + c₀ * s) ?_
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop 0] with s hs
    linarith [h1 hs]
  · refine tendsto_atBot_mono' _ (f₁ := fun s => b 0 + c₀ * s) ?_
      (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hc))
    filter_upwards [eventually_le_atBot 0] with s hs
    linarith [h1 hs]

private theorem wr_F {M : Model N} {ρΩ : (ℝ^N) → ℝ} (hS : Std M ρΩ) :
    ContDiff ℝ 3 (deriv M.F) ∧ ∀ a s, HasDerivAt (fun s => M.A * deriv M.F s + M.B * a * s)
      (M.A * iteratedDeriv 2 M.F s + M.B * a) s := by
  have h : ContDiff ℝ 3 (deriv M.F) :=
    ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 3)).1 (by norm_num; exact hS.hB2)).2.2
  refine ⟨h, fun a s => ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (((h.differentiable (by simp) s).hasDerivAt.const_mul M.A).add
    ((hasDerivAt_id s).const_mul (M.B * a))).congr_deriv (by rw [mul_one])

/-- The weight is bounded below by a positive constant and the kernel mass is `C¹`. -/
private theorem Std.coer {M : Model N} {ρΩ : (ℝ^N) → ℝ} (hS : Std M ρΩ) {j : (ℝ^N) → ℝ^N} {C : ℝ}
    (hK : Kr M j C) :
    (∀ x, HasFDerivAt M.kernelMass (innerSL ℝ (dc M j (fun _ => 1) x)) x) ∧
    Continuous (dc M j fun _ => 1) ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ closure M.Ω, ∀ s : ℝ,
      c₀ ≤ M.A * iteratedDeriv 2 M.F s + M.B * M.kernelMass x := by
  obtain ⟨h1, h2, -⟩ := hK.der (fun _ => 1) 1 aestronglyMeasurable_const (by simp)
  rw [show M.convolve (fun _ => 1) = M.kernelMass by
    funext x; simp [Model.convolve, Model.kernelMass]] at h1
  obtain ⟨-, c₀, hc, h3⟩ := hS.hM.2.2.1
  rw [hS.hχ, zero_pow two_ne_zero] at hc
  refine ⟨h1, h2, c₀, hc, fun x hx s => ?_⟩
  have h4 := (Measure.dense_of_ae ((ae_restrict_iff' (om_open hS.hΩ).measurableSet).1
    h3)).open_subset_closure_inter (om_open hS.hΩ)
  have h5 : IsClosed {x | c₀ ≤ M.A * iteratedDeriv 2 M.F s + M.B * M.kernelMass x} :=
    isClosed_le continuous_const (continuous_const.add (continuous_const.mul
      (continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt)))
  refine closure_minimal (h4.trans (closure_minimal (fun y hy => ?_) h5)) h5 hx
  exact hy.2 hy.1 s

/-- a product with a continuous factor is differentiable where the other factor vanishes -/
private theorem wr_mul {a f : (ℝ^N) → ℝ} {x a' : ℝ^N} (ha : HasFDerivAt a (innerSL ℝ a') x)
    (hf : ContinuousAt f x) :
    HasFDerivAt (fun y => (a y - a x) * f y) (innerSL ℝ (f x • a')) x := by
  have h1 := ha.isLittleO.norm_right.mul_isBigO (hf.isBigO_one ℝ)
  have h2 := (((innerSL ℝ a').isBigO_sub (𝓝 x) x).norm_right).mul_isLittleO
    ((Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hf))
  refine .of_isLittleO ((Asymptotics.isLittleO_norm_right.1 (by simpa using h1.add h2)).congr_left
    fun y => ?_)
  simp only [innerSL_apply_apply, inner_smul_left, conj_trivial, sub_self]
  ring

/-- Pointwise Fréchet derivative formula for a continuous phase whose potential is Fréchet
differentiable on `M.Ω`. -/
private theorem phase_grad {M : Model N} {ρΩ : (ℝ^N) → ℝ} (hS : Std M ρΩ) {j : (ℝ^N) → ℝ^N} {C : ℝ}
    (hK : Kr M j C) {f m : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N} (hf : ContinuousOn f (closure M.Ω))
    (hm : ∀ x ∈ M.Ω, HasFDerivAt m (innerSL ℝ (G x)) x) (he : ∀ x ∈ M.Ω, m x = pot M f x) :
    ∀ x ∈ M.Ω, HasFDerivAt f (innerSL ℝ ((wt M f x)⁻¹ •
      (G x + M.B • (dc M j f x - f x • dc M j (fun _ => 1) x)))) x := by
  intro x hx
  have ho := om_open hS.hΩ
  have hn := ho.mem_nhds hx
  have hfx := hf.continuousAt (mem_of_superset hn subset_closure)
  obtain ⟨h1, -, c₀, hc, h2⟩ := hS.coer hK
  obtain ⟨K, hKb⟩ := hS.hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hf
  have h3 := (hK.der f K ((hf.mono subset_closure).aestronglyMeasurable ho.measurableSet)
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => hKb y (subset_closure hy))).1 x
  have hR := ((hm x hx).add (h3.const_mul M.B)).sub ((wr_mul (h1 x) hfx).const_mul M.B)
  have hd : HasStrictDerivAt (fun s => M.A * deriv M.F s + M.B * M.kernelMass x * s) (wt M f x)
      (f x) := ContDiffAt.hasStrictDerivAt (n := 1) (((contDiff_const.mul
        ((wr_F hS).1.of_le (by norm_num))).add (contDiff_const.mul contDiff_id)).contDiffAt)
        ((wr_F hS).2 _ _) one_ne_zero
  have h0 : wt M f x ≠ 0 := (hc.trans_le (h2 x (subset_closure hx) _)).ne'
  have e (y) (hy : y ∈ M.Ω) : M.A * deriv M.F (f y) + M.B * M.kernelMass x * f y =
      m y + M.B * M.convolve f y - M.B * ((M.kernelMass y - M.kernelMass x) * f y) := by
    rw [he y hy, pot]; ring
  have h4 := (hd.to_localInverse h0).hasDerivAt
  rw [e x hx] at h4
  refine ((h4.comp_hasFDerivAt x hR).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hn, hfx.eventually (hd.eventually_left_inverse h0)] with y hy h5
    rw [comp_apply, ← h5]
    simp only [Pi.add_apply, Pi.sub_apply, ← e y hy, h5]
  · ext z
    simp only [smul_apply, add_apply, smul_eq_mul, sub_apply, innerSL_apply_apply,
      inner_smul_left, inner_add_left, inner_sub_left, conj_trivial]
    ring

/-- the gradient of a mollification -/
private theorem wr_conv (hw : IsWeakGradientOn Ω u G) (he : ∀ᵐ x ∂volume.restrict Ω, E x = G x)
    {K : Set (ℝ^N)} (hKc : IsClosed K) (hKΩ : K ⊆ Ω) (hu : Integrable (K.indicator u))
    (hE : Integrable (K.indicator E)) (φ : ContDiffBump (0 : ℝ^N)) {x : ℝ^N}
    (hx : closedBall x φ.rOut ⊆ K) :
    HasFDerivAt (φ.normed volume ⋆[lsmul ℝ ℝ, volume] K.indicator u)
      (innerSL ℝ ((φ.normed volume ⋆[lsmul ℝ ℝ, volume] K.indicator E) x)) x := by
  set f := φ.normed volume with hfd
  have hf : ContDiff ℝ ∞ f := φ.contDiff_normed
  have hfc : HasCompactSupport f := φ.hasCompactSupport_normed
  refine (hfc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hf.of_le (by simp))
    hu.locallyIntegrable x).congr_fderiv ?_
  ext v
  have hi := (hfc.fderiv (𝕜 := ℝ)).convolutionExists_left ((lsmul ℝ ℝ).precompL (ℝ^N))
    (hf.continuous_fderiv (by simp)) hu.locallyIntegrable x
  have hi2 := (hfc.convolutionExists_left (lsmul ℝ ℝ) hf.continuous hE.locallyIntegrable x)
  have h1 (y : ℝ^N) (hy : y ∉ K) : f (x - y) = 0 ∧ fderiv ℝ f (x - y) = 0 := by
    have : x - y ∉ tsupport f := fun h => hy (hx (by
      rwa [φ.tsupport_normed_eq, mem_closedBall_zero_iff, ← dist_eq_norm, dist_comm] at h))
    exact ⟨image_eq_zero_of_notMem_tsupport this, image_eq_zero_of_notMem_tsupport
      fun h => this (tsupport_fderiv_subset ℝ h)⟩
  have h2 (y : ℝ^N) : fderiv ℝ (fun y => f (x - y)) y v = -fderiv ℝ f (x - y) v := by
    have : HasFDerivAt (fun y => f (x - y)) _ y :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
    rw [this.fderiv]
    simp
  have hs : tsupport (fun y => f (x - y)) ⊆ K :=
    closure_minimal (fun y hy => by_contra fun h => hy (h1 y h).1) hKc
  have h3 := hw.2.2 (fun y => f (x - y)) ⟨hf.comp (contDiff_const.sub contDiff_id),
    hfc.comp_homeomorph (Homeomorph.subLeft x)⟩ (hs.trans hKΩ) v
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hi.integrable_swap,
    innerSL_apply_apply, convolution_eq_swap, real_inner_comm,
    ← integral_inner hi2.integrable_swap]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun y hy => by
      simp [(h1 y fun h => hy (hKΩ h)).2],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ω) fun y hy => by
      simp [(h1 y fun h => hy (hKΩ h)).1]]
  calc _ = -∫ y in Ω, u y * fderiv ℝ (fun y => f (x - y)) y v := by
        rw [← integral_neg]
        congr 1 with y
        rw [h2]
        by_cases hy : y ∈ K
        · simp [ContinuousLinearMap.precompL_apply, hy, mul_comm]
        · simp [hy, (h1 y hy).2]
    _ = _ := by
        rw [h3, neg_neg]
        refine integral_congr_ae (he.mono fun y hy => ?_)
        by_cases h : y ∈ K
        · simp [h, hy, inner_smul_right, real_inner_comm, mul_comm]
        · simp [(h1 y h).1]

private theorem wr_loc (ho : IsOpen Ω) (hw : IsWeakGradientOn Ω u G) (hc : ContinuousOn E Ω)
    (he : ∀ᵐ x ∂volume.restrict Ω, E x = G x) {x₀ : ℝ^N} (hx₀ : x₀ ∈ Ω) :
    ∃ R > 0, ball x₀ R ⊆ Ω ∧ ∃ w : (ℝ^N) → ℝ,
      (∀ x ∈ ball x₀ R, HasFDerivAt w (innerSL ℝ (E x)) x) ∧
        w =ᵐ[volume.restrict (ball x₀ R)] u := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hx₀)
  have hK := isCompact_closedBall x₀ r
  have hbK : ball x₀ (r / 2) ⊆ closedBall x₀ r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))
  have hu : Integrable ((closedBall x₀ r).indicator u) :=
    (integrable_indicator_iff hK.measurableSet).2 (hw.1.integrableOn_compact_subset hb hK)
  have hE : Integrable ((closedBall x₀ r).indicator E) :=
    (integrable_indicator_iff hK.measurableSet).2 ((hc.mono hb).integrableOn_compact hK)
  let φ (n : ℕ) : ContDiffBump (0 : ℝ^N) := ⟨r / 4 / (n + 1), r / 2 / (n + 1), by positivity, by
    gcongr; linarith⟩
  have h0 : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 (n) : (φ n).rOut ≤ r / 2 :=
    div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  have hsub {x} (hx : x ∈ ball x₀ (r / 2)) (n) : closedBall x (φ n).rOut ⊆ closedBall x₀ r :=
    closedBall_subset_closedBall' (by linarith [h1 n, mem_ball.1 hx])
  have hd (n) (x) (hx : x ∈ ball x₀ (r / 2)) :=
    wr_conv hw he hK.isClosed hb hu hE (φ n) (hsub hx n)
  have hV : TendstoUniformlyOn (fun n x => ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume]
      (closedBall x₀ r).indicator E) x) E atTop (ball x₀ (r / 2)) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous (hc.mono hb)) (ε / 2) (half_pos hε)
    filter_upwards [h0.eventually_lt_const hδ] with n hn x hx
    have hxK := hbK hx
    have h3 := (φ n).dist_normed_convolution_le (x₀ := x) (ε := ε / 2) hE.aestronglyMeasurable
      fun y hy => by
        have hyK := hsub hx n (ball_subset_closedBall hy)
        rw [indicator_of_mem hyK, indicator_of_mem hxK]
        exact (h2 y hyK x hxK ((mem_ball.1 hy).trans hn)).le
    rw [indicator_of_mem hxK, dist_comm] at h3
    exact h3.trans_lt (half_lt_self hε)
  have hV' := (innerSL ℝ (E := ℝ^N)).uniformContinuous.comp_tendstoUniformlyOn hV
  have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) h0
    (.of_forall fun n => le_of_eq (by simp only [φ]; ring)) (hu.locallyIntegrable (μ := volume))
  obtain ⟨a, h2, h3⟩ := (Measure.dense_of_ae ha).exists_mem_open isOpen_ball
    ⟨x₀, mem_ball_self (half_pos hr)⟩
  have h4 (x) (hx : x ∈ ball x₀ (r / 2)) := CompleteSpace.complete
    (cauchy_map_of_uniformCauchySeqOn_fderiv isOpen_ball (convex_ball _ _).isPreconnected
      hV'.uniformCauchySeqOn hd h3 hx h2.cauchy_map)
  choose! w hw' using h4
  refine ⟨r / 2, half_pos hr, hbK.trans hb, w, fun x hx =>
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hV' hd hw' hx, ?_⟩
  filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem measurableSet_ball] with x h5 hx
  rw [tendsto_nhds_unique (hw' x hx) h5, indicator_of_mem (hbK hx)]

/-- a continuous weak gradient is a classical gradient, after a change on a null set -/
private theorem wr_glue (ho : IsOpen Ω) (hw : IsWeakGradientOn Ω u G) (hc : ContinuousOn E Ω)
    (he : ∀ᵐ x ∂volume.restrict Ω, E x = G x) : ∃ w : (ℝ^N) → ℝ,
      (∀ x ∈ Ω, HasFDerivAt w (innerSL ℝ (E x)) x) ∧ w =ᵐ[volume.restrict Ω] u := by
  choose! R hR hs w hd hu using fun x (hx : x ∈ Ω) => wr_loc ho hw hc he hx
  have key (x) (hx : x ∈ Ω) : EqOn (fun y => w y y) (w x) (ball x (R x)) := fun y hy => by
    have hy' := hs x hx hy
    have hi := isOpen_ball.inter isOpen_ball (s := ball x (R x)) (t := ball y (R y))
    exact Measure.eqOn_open_of_ae_eq (μ := volume)
      (EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hu y hy'))
        (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hu x hx)))) hi
      (fun z hz => (hd y hy' z hz.2).continuousAt.continuousWithinAt)
      (fun z hz => (hd x hx z hz.1).continuousAt.continuousWithinAt)
      ⟨hy, mem_ball_self (hR y hy')⟩
  refine ⟨fun y => w y y, fun x hx => (hd x hx x (mem_ball_self (hR x hx))).congr_of_eventuallyEq
    ((key x hx).eventuallyEq_of_mem (ball_mem_nhds x (hR x hx))), ?_⟩
  rw [EventuallyEq, ae_restrict_iff' ho.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxΩ : x ∈ Ω := by_contra fun h => hx fun h' => (h h').elim
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x (hR x hxΩ)), ?_⟩
  have h1 := (ae_restrict_iff' measurableSet_ball).1 (hu x hxΩ)
  rw [ae_iff] at h1
  refine measure_mono_null ?_ h1
  exact fun y hy h => hy.1 fun _ => (key x hxΩ hy.2).trans (h hy.2)

/-- a representative that is continuous up to the boundary, if the weak gradient is -/
private theorem wr_rep (hΩ : IsC2Domain Ω ρ) (hw : IsWeakGradientOn Ω u G)
    (hc : ContinuousOn E (closure Ω)) (he : ∀ᵐ x ∂volume.restrict Ω, E x = G x) :
    ∃ w : (ℝ^N) → ℝ, Continuous w ∧ (∀ x ∈ Ω, HasFDerivAt w (innerSL ℝ (E x)) x) ∧
      w =ᵐ[volume.restrict Ω] u := by
  have ho := om_open hΩ
  obtain ⟨w, hd, hu⟩ := wr_glue ho hw (hc.mono subset_closure) he
  obtain ⟨K, hK⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hc
  obtain ⟨L, hL0, hL⟩ := lip_of_grad hΩ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x ∈ Ω, |w x| ≤ B := by
    have hr : 0 < 1 / (L * max 2 K + 1) := by positivity
    have h1 (t : ℝ) : |Real.arctan t| ≤ 2 := by
      have := Real.neg_pi_div_two_lt_arctan t
      have := Real.arctan_lt_pi_div_two t
      exact abs_le.2 ⟨by linarith [Real.pi_le_four], by linarith [Real.pi_le_four]⟩
    obtain ⟨t, ht, htf, hc⟩ := finite_approx_of_totallyBounded
      (hΩ.2.1.isCompact_closure.totallyBounded.subset subset_closure) _ hr
    obtain ⟨B, hB⟩ := (htf.image fun y => |w y|).bddAbove
    refine ⟨B + Real.tan 1, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hc hx)
    have h2 := hL (fun x => Real.arctan (w x - w y)) (fun x => (1 / (1 + (w x - w y) ^ 2)) • E x)
      (max 2 K) (fun x hx => ((hd x hx).sub_const (w y)).arctan.congr_fderiv (by
        ext z; simp)) (fun x hx => ⟨le_max_of_le_left (h1 _), by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact le_max_of_le_right ((mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀
          (by linarith [sq_nonneg (w x - w y)]) (by positivity))).trans
            (hK x (subset_closure hx)))⟩) x hx y (ht hy)
    rw [mem_ball_iff_norm, lt_div_iff₀ (by positivity), mul_add_one] at hxy
    simp only [sub_self, Real.arctan_zero, sub_zero] at h2
    have h4 := abs_lt.1 (by linarith [norm_nonneg (x - y)] : |Real.arctan (w x - w y)| < 1)
    have h5 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (Real.neg_pi_div_two_lt_arctan _)
      (by linarith [Real.pi_gt_three]) h4.2
    have h6 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_gt_three])
      (Real.arctan_lt_pi_div_two _) h4.1
    rw [Real.tan_arctan] at h5 h6
    rw [Real.tan_neg] at h6
    have h7 : |w y| ≤ B := hB ⟨y, hy, rfl⟩
    linarith [abs_sub_abs_le_abs_sub (w x) (w y), abs_lt.2 ⟨h6, h5⟩]
  have h6 := hL w E (max B K) hd fun x hx =>
    ⟨le_max_of_le_left (hB x hx),
      le_max_of_le_right (hK x (subset_closure hx))⟩
  obtain ⟨g, h7, h8⟩ := (LipschitzOnWith.of_dist_le_mul (K := (L * max B K).toNNReal) (f := w)
    (s := Ω) fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm]
      exact (h6 x hx y hy).trans (by gcongr; exact Real.le_coe_toNNReal _)).extend_real
  exact ⟨g, h7.continuous, fun x hx => (hd x hx).congr_of_eventuallyEq
    (h8.symm.eventuallyEq_of_mem (ho.mem_nhds hx)),
    EventuallyEq.trans ((ae_restrict_mem ho.measurableSet).mono fun x hx => (h8 hx).symm) hu⟩

/-- weak gradients are unique -/
private theorem wr_uniq (ho : IsOpen Ω) {f : (ℝ^N) → ℝ} (hw' : IsWeakGradientOn Ω f E)
    (hw : IsWeakGradientOn Ω u G) (he : f =ᵐ[volume.restrict Ω] u) :
    E =ᵐ[volume.restrict Ω] G := by
  have h := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (hw'.2.1.sub hw.2.1)
    fun ψ hψ hc hs => by
      have i {H : (ℝ^N) → ℝ^N} (hH : LocallyIntegrableOn H Ω) : Integrable fun x => ψ x • H x :=
        (integrableOn_iff_integrable_of_support_subset
          ((support_smul_subset_left _ _).trans (subset_tsupport ψ))).1
          ((hH.integrableOn_compact_subset hs hc).continuousOn_smul hψ.continuous.continuousOn hc)
      have k (H : (ℝ^N) → ℝ^N) (v) : ∫ x in Ω, ⟪H x, v⟫ * ψ x = ∫ x, ⟪v, ψ x • H x⟫ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ω) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]]
        congr 1 with x
        rw [inner_smul_right, real_inner_comm, mul_comm]
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub (i hw'.2.1) (i hw.2.1), sub_eq_zero]
      refine ext_inner_left ℝ fun v => ?_
      rw [← integral_inner (i hw'.2.1), ← integral_inner (i hw.2.1), ← k, ← k, ← neg_inj,
        ← hw.2.2 ψ ⟨hψ, hc⟩ hs v, ← hw'.2.2 ψ ⟨hψ, hc⟩ hs v]
      exact integral_congr_ae (he.mono fun x hx => by simp only [hx])
  exact (ae_restrict_iff' ho.measurableSet).2 (h.mono fun x hx h' => sub_eq_zero.1 (hx h'))

private theorem wr_gagc (s p : ℝ) {H : (ℝ^N) → ℝ^N} (h : ∀ᵐ x ∂volume.restrict Ω, G x = H x) :
    gagliardo N s p G =ᵐ[volume.restrict (Ω ×ˢ Ω)] gagliardo N s p H := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h]
    with z h1 h2
  rw [gagliardo, gagliardo, h1, h2]

/-- integrable functions dominated by a constant plus a convolution are bounded -/
private theorem wr_bdd {J : (ℝ^N) → ℝ} {K₁ B : ℝ} (hJ : LocallyIntegrable J)
    (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) (hu : IntegrableOn u Ω) (h0 : 0 ≤ B)
    (h : ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ K₁ + B * ∫ y in Ω, |J (x - y)| * |u y|) :
    ∃ K : ℝ, ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ K := by
  obtain ⟨D, hD⟩ := hb.subset_closedBall 0
  obtain ⟨j, hjd⟩ : ∃ j, j = (closedBall (0 : ℝ^N) (D + D)).indicator fun z => B * |J z| :=
    ⟨_, rfl⟩
  have hj : Integrable j := by
    rw [hjd]
    exact (integrable_indicator_iff measurableSet_closedBall).2
      (((hJ.integrableOn_isCompact (isCompact_closedBall _ _)).abs).const_mul B)
  obtain ⟨g, hgc, hg1, hg2, hg3⟩ := hj.exists_hasCompactSupport_integral_sub_le one_half_pos
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg2
  obtain ⟨s, hsd⟩ : ∃ s : (ℝ^N) → ℝ, s = fun z => ‖j z - g z‖ := ⟨_, rfl⟩
  have hs : Integrable s := hsd ▸ (hj.sub hg3).norm
  have hs0 (z) : 0 ≤ s z := by rw [hsd]; exact norm_nonneg _
  obtain ⟨U, hUd⟩ : ∃ U, U = Ω.indicator fun y => |u y| := ⟨_, rfl⟩
  have hU : Integrable U := hUd ▸ (integrable_indicator_iff hm).2 hu.abs
  have hU1 (y) (hy : y ∈ Ω) : U y = |u y| := by rw [hUd, indicator_of_mem hy]
  have hU2 (y) (hy : y ∉ Ω) : U y = 0 := by rw [hUd, indicator_of_notMem hy]
  have hU0 (y) : 0 ≤ U y := by rw [hUd]; exact indicator_nonneg (fun _ _ => abs_nonneg _) y
  obtain ⟨K, hK, hK1⟩ : ∃ K, 0 ≤ K ∧ K₁ + M * ∫ y, U y ≤ K := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨w, hwd⟩ : ∃ w : (ℝ^N) → ℝ, w = fun y => max 0 (U y - 2 * K) := ⟨_, rfl⟩
  have hw2 (y) : w y = max 0 (U y - 2 * K) := by rw [hwd]
  have hw0 (y) : 0 ≤ w y := hw2 y ▸ le_max_left _ _
  have hw1 (y) : U y - 2 * K ≤ w y := hw2 y ▸ le_max_right _ _
  have hw : Integrable w := hU.mono' (hwd ▸ aestronglyMeasurable_const.sup
    (hU.aestronglyMeasurable.sub aestronglyMeasurable_const)) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (hw0 y), hw2]
      exact max_le (hU0 y) (by linarith))
  have key : ∀ᵐ x, w x ≤ (s ⋆[lsmul ℝ ℝ, volume] w) x := by
    filter_upwards [hs.ae_convolution_exists (lsmul ℝ ℝ) hU,
      hs.ae_convolution_exists (lsmul ℝ ℝ) hw, (ae_restrict_iff' hm).1 h] with x h1 h2 h3
    replace h1 := h1.integrable_swap
    replace h2 := h2.integrable_swap
    rw [convolution_eq_swap]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1 h2 ⊢
    have h4 : 0 ≤ ∫ y, s (x - y) * w y := integral_nonneg fun y => mul_nonneg (hs0 _) (hw0 y)
    by_cases hx : x ∈ Ω
    · have hs' : Integrable fun y => s (x - y) := hs.comp_sub_left x
      have h5 : ∫ y, s (x - y) ≤ 1 / 2 := by
        rw [integral_sub_left_eq_self s volume x, hsd]
        exact hg1
      have h6 : B * ∫ y in Ω, |J (x - y)| * |u y| ≤ M * (∫ y, U y) + ∫ y, s (x - y) * U y := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hU.const_mul M) h1,
          ← integral_indicator hm]
        refine integral_mono_of_nonneg (.of_forall fun y => indicator_nonneg
          (fun y _ => by positivity) y) ((hU.const_mul M).add h1) (.of_forall fun y => ?_)
        by_cases hy : y ∈ Ω
        · have e : B * |J (x - y)| = j (x - y) := by
            rw [hjd, indicator_of_mem (mem_closedBall_zero_iff.2 ((norm_sub_le x y).trans
              (add_le_add (mem_closedBall_zero_iff.1 (hD hx))
                (mem_closedBall_zero_iff.1 (hD hy)))))]
          have h7 := norm_sub_norm_le (j (x - y)) (g (x - y))
          have h8 := hM (x - y)
          have h9 := Real.le_norm_self (j (x - y))
          have h10 : s (x - y) = ‖j (x - y) - g (x - y)‖ := by rw [hsd]
          simp only [indicator_of_mem hy, hU1 y hy]
          rw [← mul_assoc, e, ← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        · simp [hy, hU2 y hy]
      have h7 : ∫ y, s (x - y) * U y ≤ (∫ y, s (x - y) * w y) + K := by
        refine (integral_mono h1 (h2.add (hs'.const_mul (2 * K))) fun y => ?_).trans ?_
        · simp only [Pi.add_apply]
          nlinarith [hw1 y, hs0 (x - y)]
        · simp only [Pi.add_apply]
          rw [integral_add h2 (hs'.const_mul _), integral_const_mul]
          nlinarith
      rw [hw2 x, hU1 x hx]
      refine max_le h4 ?_
      linarith [h3 hx]
    · rw [hw2 x, hU2 x hx]
      exact max_le h4 (by linarith)
  have h1 := integral_mono_ae hw (hs.integrable_convolution (lsmul ℝ ℝ) hw) key
  rw [integral_convolution (lsmul ℝ ℝ) hs hw, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1
  have h2 : ∫ x, w x = 0 := by
    have h3 : ∫ x, s x ≤ 1 / 2 := hsd ▸ hg1
    have h4 : 0 ≤ ∫ x, w x := integral_nonneg hw0
    nlinarith
  refine ⟨2 * K, ?_⟩
  filter_upwards [ae_restrict_of_ae ((integral_eq_zero_iff_of_nonneg hw0 hw).1 h2),
    ae_restrict_mem hm] with x h3 hx
  have h4 := hw1 x
  rw [h3, hU1 x hx, Pi.zero_apply] at h4
  linarith

/-- Representatives of the initial data and their lifts. -/
private theorem init_data (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N}
    (h : M.IsCompatibleWsp ρΩ (2 - 2 / p) p φ₀ σ₀ Gφ₀ Gσ₀) :
    ∃ (f : (ℝ^N) → ℝ) (r q : Fd N), ContinuousOn f (closure M.Ω) ∧
      f =ᵐ[volume.restrict M.Ω] φ₀ ∧ E1 p M.Ω ρΩ 1 r ∧ E1 p M.Ω ρΩ 1 q ∧
      (∀ x ∈ closure M.Ω, r.val 0 x = pot M f x) ∧ q.val 0 =ᵐ[volume.restrict M.Ω] σ₀ := by
  obtain ⟨j, C, hK⟩ := exists_kr M ρΩ hS
  obtain ⟨hφ, hσ, ⟨Gμ, hμw, E, hEc, hEG, hE0⟩, S, hSc, hSG, hS0⟩ := h
  have ho := om_open hS.hΩ
  have hm := ho.measurableSet
  have hcp := hS.hΩ.2.1.isCompact_closure
  have hB : 0 < M.B := hS.hM.1.2.1
  rw [show M.chemicalPotential φ₀ σ₀ = pot M φ₀ by
    funext x; simp [Model.chemicalPotential, hS.hχ, pot]] at hμw
  rw [hS.hχ, zero_smul, sub_zero] at hSG
  obtain ⟨w, hwc, hwd, hwe⟩ := wr_rep hS.hΩ hμw hEc hEG
  obtain ⟨s, hsc, hsd, hse⟩ := wr_rep hS.hΩ hσ.1.2.1 hSc hSG
  have : IsFiniteMeasure (volume.restrict M.Ω) := ⟨by simpa using hS.hΩ.2.1.measure_lt_top⟩
  have hφi : IntegrableOn φ₀ M.Ω := hφ.1.1.integrable (ENNReal.one_le_ofReal.2
    (by linarith [N.cast_nonneg (α := ℝ)]))
  obtain ⟨h1, h1c, c₀, hc, h2⟩ := hS.coer hK
  have hb (x) (hx : x ∈ closure M.Ω) := wr_b hc
    (fun s => ((wr_F hS).2 (M.kernelMass x) s).differentiableAt) fun s => by
      rw [((wr_F hS).2 (M.kernelMass x) s).deriv]; exact h2 x hx s
  obtain ⟨Kw, hKw⟩ := hcp.exists_bound_of_continuousOn hwc.continuousOn
  have hmem := ae_restrict_mem (μ := volume) hm
  have hsub := hmem.mono fun x hx => subset_closure hx
  obtain ⟨K, hKb⟩ : ∃ K : ℝ, ∀ᵐ x ∂volume.restrict M.Ω, |φ₀ x| ≤ K := by
    refine wr_bdd (K₁ := (Kw + |M.A * deriv M.F 0|) / c₀) (B := M.B / c₀) hK.locJ hS.hΩ.2.1 hm hφi
      (by positivity) ?_
    filter_upwards [hwe, hsub] with x hx hxc
    have h3 := (hb x hxc).1 (φ₀ x) 0
    have h4 : |M.convolve φ₀ x| ≤ ∫ y in M.Ω, |M.J (x - y)| * |φ₀ y| := by
      simpa only [Model.convolve, Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (μ := volume.restrict M.Ω) fun y => M.J (x - y) * φ₀ y
    rw [show M.A * deriv M.F (φ₀ x) + M.B * M.kernelMass x * φ₀ x -
      (M.A * deriv M.F 0 + M.B * M.kernelMass x * 0) =
        w x + M.B * M.convolve φ₀ x - M.A * deriv M.F 0 by rw [hx, pot]; ring, sub_zero] at h3
    have h5 := (abs_sub (w x + M.B * M.convolve φ₀ x) (M.A * deriv M.F 0)).trans
      (add_le_add_left (abs_add_le _ _) _)
    rw [abs_mul M.B, abs_of_pos hB] at h5
    have h6 := hKw x hxc
    rw [Real.norm_eq_abs] at h6
    have h7 := mul_le_mul_of_nonneg_left h4 hB.le
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' hc]
    linarith
  have hJ : Continuous (M.convolve φ₀) := continuous_iff_continuousAt.2 fun x =>
    ((hK.der φ₀ K hφi.aestronglyMeasurable hKb).1 x).continuousAt
  have ha : Continuous M.kernelMass := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  choose! f hf' using fun x (hx : x ∈ closure M.Ω) => (hb x hx).2 (w x + M.B * M.convolve φ₀ x)
  have hf (x) (hx : x ∈ closure M.Ω) : M.A * deriv M.F (f x) + M.B * M.kernelMass x * f x =
      w x + M.B * M.convolve φ₀ x := hf' x hx
  have hfe : f =ᵐ[volume.restrict M.Ω] φ₀ := by
    filter_upwards [hwe, hsub] with x hx hxc
    have h3 := (hb x hxc).1 (f x) (φ₀ x)
    rw [hf x hxc, hx, pot, sub_add_cancel, sub_self, abs_zero] at h3
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right h3 hc))
  have hfc : ContinuousOn f (closure M.Ω) := fun y hy => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun x => norm_nonneg _)
      (g := fun x => c₀⁻¹ * |w x + M.B * M.convolve φ₀ x - (w y + M.B * M.convolve φ₀ y) -
        M.B * (M.kernelMass x - M.kernelMass y) * f y|) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have h3 := (hb x hx).1 (f x) (f y)
      rw [inv_mul_eq_div, le_div_iff₀' hc, Real.norm_eq_abs]
      refine h3.trans_eq (congrArg _ ?_)
      rw [hf x hx, ← hf y hy]
      ring
    · have h3 : Continuous fun x => c₀⁻¹ * |w x + M.B * M.convolve φ₀ x -
        (w y + M.B * M.convolve φ₀ y) - M.B * (M.kernelMass x - M.kernelMass y) * f y| := by
        fun_prop
      simpa using (h3.tendsto y).mono_left nhdsWithin_le_nhds
  have hfp (x) (hx : x ∈ closure M.Ω) : w x = pot M f x := by
    have h3 : M.convolve f x = M.convolve φ₀ x :=
      integral_congr_ae (hfe.mono fun y hy => by simp only [hy])
    rw [pot, hf x hx, h3, add_sub_cancel_right]
  obtain ⟨Kf, hKf⟩ := hcp.exists_bound_of_continuousOn hfc
  have hdc := (hK.der f Kf ((hfc.mono subset_closure).aestronglyMeasurable hm)
    (hmem.mono fun x hx => hKf x (subset_closure hx))).2.1
  have hF2 : ContDiff ℝ 2 (iteratedDeriv 2 M.F) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 2)).1 (wr_F hS).1).2.2
  have hwt : ContinuousOn (wt M f) (closure M.Ω) :=
    (continuousOn_const.mul (hF2.continuous.comp_continuousOn hfc)).add
      (continuous_const.mul ha).continuousOn
  have hwt0 (x) (hx : x ∈ closure M.Ω) : wt M f x ≠ 0 := (hc.trans_le (h2 x hx (f x))).ne'
  obtain ⟨D, hDd⟩ : ∃ D : (ℝ^N) → ℝ^N, D = fun x => (wt M f x)⁻¹ •
      (E x + M.B • (dc M j f x - f x • dc M j (fun _ => 1) x)) := ⟨_, rfl⟩
  have hD : ContinuousOn D (closure M.Ω) := hDd ▸ (hwt.inv₀ hwt0).smul
    (hEc.add ((hdc.continuousOn.sub (hfc.smul h1c.continuousOn)).const_smul M.B))
  have hDf (x) (hx : x ∈ M.Ω) : HasFDerivAt f (innerSL ℝ (D x)) x :=
    hDd ▸ phase_grad hS hK hfc hwd (fun x hx => hfp x (subset_closure hx)) x hx
  have hDG := wr_uniq ho (wz_wg ho hDf (hD.mono subset_closure)) hφ.1.2.1 hfe
  have hwtd (x) (hx : x ∈ M.Ω) : HasFDerivAt (wt M f) (innerSL ℝ
      ((M.A * deriv (iteratedDeriv 2 M.F) (f x)) • D x + M.B • dc M j (fun _ => 1) x)) x := by
    refine ((((hF2.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x
      (hDf x hx)).const_mul M.A).add ((h1 x).const_mul M.B)).congr_fderiv ?_
    ext z
    simp [mul_assoc]
  obtain ⟨K, hb⟩ := hcp.exists_bound_of_continuousOn
    (hfc.prodMk (hD.prodMk (hwt.prodMk (((continuousOn_const (c := M.A)).mul
      ((hF2.continuous_deriv (by simp)).comp_continuousOn hfc)).smul hD |>.add
        (h1c.const_smul M.B).continuousOn))))
  simp only [Prod.norm_def, sup_le_iff] at hb
  replace hb := fun x hx => hb x (subset_closure hx)
  have hK0 : 0 ≤ K := hS.hΩ.1.nonempty.elim fun x hx => (norm_nonneg _).trans (hb x hx).1
  obtain ⟨L, hL0, hL⟩ := lip_of_grad hS.hΩ
  have l1 := hL f D K hDf fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩
  have l2 := hL (wt M f) _ K hwtd fun x hx => (hb x hx).2.2
  have l3 := hK.lip f K _ (fun x hx => (hb x hx).1) l1
  obtain ⟨Cg, g1, g2, g3⟩ := gag_ops hS.hN hp hS.hΩ.2.1 hm
  have hC := hK.C0
  have hms {g : (ℝ^N) → ℝ^N} (h : ContinuousOn g (closure M.Ω)) :=
    (h.mono subset_closure).aestronglyMeasurable (μ := volume) hm
  obtain ⟨H, hH⟩ : ∃ H : (ℝ^N) → ℝ^N, H = fun x =>
      -(M.B • (dc M j f x - f x • dc M j (fun _ => 1) x)) := ⟨_, rfl⟩
  have t1 := g3 (wt M f) D K (L * K) K hK0 (by positivity) hK0 (hms hD)
    (fun x hx => (hb x hx).2.2.1) l2 fun x hx => (hb x hx).2.1
  have t2 := g1 H (M.B * (C * (K + L * K))) (by positivity) fun x hx y hy => by
      rw [hH, neg_sub_neg, norm_sub_rev, ← smul_sub, norm_smul, Real.norm_of_nonneg hB.le,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (l3 x hx y hy) hB.le
  have t3 := g2 _ H (hms (hwt.smul hD))
  have h0 (z) : 0 ≤ gagliardo N (2 - 2 / p) p E z := by rw [gagliardo]; positivity
  have t4 := (lintegral_congr_ae ((wr_gagc (2 - 2 / p) p hDG).mono fun z hz =>
    congrArg ENNReal.ofReal hz)).trans_lt hφ.2.lintegral_lt_top
  have hp0 : 0 ≤ p := by linarith [N.cast_nonneg (α := ℝ)]
  have hr (a : ℝ) : ENNReal.ofReal a ^ p < ⊤ := ENNReal.rpow_lt_top_of_nonneg hp0 (by simp)
  have hg {a : ℝ≥0∞} (ha : a < ⊤) : Cg * a < ⊤ := ENNReal.mul_lt_top (by simp) ha
  have t5 := wr_gagc (2 - 2 / p) p (H := (fun x => wt M f x • D x) + H)
    (hmem.mono fun x hx => (by
      rw [Pi.add_apply, hDd, hH, smul_inv_smul₀ (hwt0 x (subset_closure hx)), add_neg_cancel_right]
      : E x = _))
  have hEg : IntegrableOn (gagliardo N (2 - 2 / p) p E) (M.Ω ×ˢ M.Ω) := by
    refine ⟨(wn_meas (hms hEc) _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2 ?_⟩
    rw [lintegral_congr_ae (t5.mono fun z hz => congrArg ENNReal.ofReal hz)]
    exact t3.trans_lt (hg (ENNReal.add_lt_top.2 ⟨t1.trans_lt (hg (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (hr _) t4, hr _⟩)), t2.trans_lt (hg (hr _))⟩))
  obtain ⟨r, hr', hr0⟩ := lift_ex hS.hN hS.hΩ hp hwc.continuousOn hEc hwd hE0 hEg
  obtain ⟨q, hq, hq0⟩ := lift_ex hS.hN hS.hΩ hp hsc.continuousOn hSc hsd hS0
    (hσ.2.congr (wr_gagc _ _ (hSG.mono fun x hx => hx.symm)))
  exact ⟨f, r, q, hfc, hfe, hr', hq, fun x hx => (hr0 x hx).trans (hfp x hx),
    EventuallyEq.trans (hmem.mono fun x hx => hq0 x (subset_closure hx)) hse⟩

end

section

/-! Regularity of the phase. -/

variable {Ω : Set (ℝ^N)} {p : ℝ}

/-- a Lipschitz extension that depends continuously on a parameter -/
private theorem wn_ext {S : Set (ℝ^N)} (hS : IsCompact S) (hne : S.Nonempty) {T L : ℝ} (hT : 0 ≤ T)
    (hL : 0 ≤ L) {f : ℝ → (ℝ^N) → ℝ} (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ S))
    (hl : ∀ t ∈ Icc 0 T, ∀ x ∈ S, ∀ y ∈ S, |f t x - f t y| ≤ L * ‖x - y‖) :
    ∃ F : ℝ → (ℝ^N) → ℝ, Continuous (uncurry F) ∧ (∀ t, LipschitzWith L.toNNReal (F t)) ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ S, F t x = f t x := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have : Nonempty S := hne.to_subtype
  let h : ℝ × (ℝ^N) → S → ℝ := fun q y => f (projIcc 0 T hT q.1) y + L * ‖q.2 - y‖
  have hh : Continuous (uncurry h) :=
    (hf.comp_continuous (f := fun q : (ℝ × (ℝ^N)) × S =>
      ((projIcc 0 T hT q.1.1 : ℝ), (q.2 : ℝ^N))) (by fun_prop)
      fun q => ⟨(projIcc 0 T hT q.1.1).2, q.2.2⟩).add (by fun_prop)
  have hb (q) : BddBelow (h q '' univ) :=
    (isCompact_univ.image (hh.comp (Continuous.prodMk_right q))).bddBelow
  refine ⟨fun t x => sInf (h (t, x) '' univ), isCompact_univ.continuous_sInf hh, fun t =>
    LipschitzWith.of_le_add_mul _ fun x y => ?_, fun t ht x hx => le_antisymm ?_ ?_⟩
  · rw [← sub_le_iff_le_add, Real.coe_toNNReal L hL]
    refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨z, -, rfl⟩
    have h1 := csInf_le (hb (t, x)) (mem_image_of_mem _ (mem_univ z))
    have h2 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
    have h3 := mul_le_mul_of_nonneg_left h2 hL
    rw [dist_eq_norm]
    simp only [h] at h1 ⊢
    linarith
  · refine (csInf_le (hb (t, x)) (mem_image_of_mem _ (mem_univ ⟨x, hx⟩))).trans_eq ?_
    simp [h, projIcc_of_mem hT ht]
  · refine le_csInf (univ_nonempty.image _) ?_
    rintro _ ⟨z, -, rfl⟩
    have := (abs_le.1 (hl t ht x hx z z.2)).2
    simp only [h, projIcc_of_mem hT ht]
    linarith

/-- the gradient of a Lipschitz function is measurable and bounded -/
private theorem wn_grad {a : (ℝ^N) → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) :
    Measurable (gradient a) ∧ ∀ x, ‖gradient a x‖ ≤ L :=
  ⟨(InnerProductSpace.toDual ℝ _).symm.continuous.measurable.comp (measurable_fderiv ℝ a),
    fun x => by
      rw [gradient, LinearIsometryEquiv.norm_map]
      exact norm_fderiv_le_of_lipschitz ℝ ha⟩

/-- test functions and their derivatives are bounded -/
private theorem wn_test {ψ : (ℝ^N) → ℝ} (hψ : IsTestFunction ψ) (v : ℝ^N) :
    Continuous (fun x => fderiv ℝ ψ x v) ∧ (∃ K, ∀ x, ‖ψ x‖ ≤ K) ∧
      ∃ K, ∀ x, ‖fderiv ℝ ψ x v‖ ≤ K := by
  have h : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ⟨h, hψ.2.exists_bound_of_continuous hψ.1.continuous,
    (hψ.2.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous h⟩

open scoped Convolution in
/-- weak gradients can be tested with products of test functions and Lipschitz functions -/
private theorem wn_core {U : Set (ℝ^N)} (hU : MeasurableSet U) {g : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N}
    (h : IsWeakGradientOn U g G) (hg : IntegrableOn g U) (hG : IntegrableOn G U)
    {a : (ℝ^N) → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) {K : ℝ} (hK : ∀ x ∈ U, |a x| ≤ K)
    {ψ : (ℝ^N) → ℝ} (hψ : IsTestFunction ψ) (hs : tsupport ψ ⊆ U) (v : ℝ^N) :
    ∫ x in U, (a x * g x * fderiv ℝ ψ x v + ⟪g x • gradient a x, v⟫ * ψ x) =
      -∫ x in U, ⟪a x • G x, v⟫ * ψ x := by
  suffices h : ∫ x in U, g x * (a x * fderiv ℝ ψ x v + ⟪gradient a x, v⟫ * ψ x) =
      -∫ x in U, ⟪G x, v⟫ * (a x * ψ x) by
    simp only [real_inner_smul_left]
    exact Eq.trans (by congr 1; funext x; ring) (h.trans (by congr 2; funext x; ring))
  let η : ℕ → ContDiffBump (0 : ℝ^N) := fun n =>
    ⟨1 / (n + 1), 2 * (1 / (n + 1)), by positivity,
      lt_mul_of_one_lt_left (by positivity) one_lt_two⟩
  have hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rwa [mul_zero] at this
  have hη2 (n) : (η n).rOut ≤ 2 := (mul_le_mul_of_nonneg_left (div_le_one_of_le₀
    (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)) zero_le_two).trans_eq (mul_one 2)
  let A : ℕ → (ℝ^N) → ℝ := fun n =>
    (η n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a
  have haI : LocallyIntegrable a := ha.continuous.locallyIntegrable
  have hA (n) : ContDiff ℝ ∞ (A n) :=
    (η n).hasCompactSupport_normed.contDiff_convolution_left _ (η n).contDiff_normed haI
  have hA1 (n x) : |A n x - a x| ≤ L * 2 :=
    ContDiffBump.dist_normed_convolution_le ha.continuous.aestronglyMeasurable fun y hy =>
      (ha.dist_le_mul y x).trans (by gcongr; exact (Metric.mem_ball.1 hy).le.trans (hη2 n))
  have hA2 (n x) : fderiv ℝ (A n) x v = ((η n).normed volume
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => lineDeriv ℝ a y v) x := by
    have hc := (η n).hasCompactSupport_normed (μ := volume)
    have hd : ContDiff ℝ 1 ((η n).normed volume) := (η n).contDiff_normed
    obtain ⟨D, hD⟩ := hd.lipschitzWith_of_hasCompactSupport hc one_ne_zero
    have h1 := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume)
      (f := fun y => a (x - y)) (C := L) (LipschitzWith.of_dist_le_mul fun s t =>
        (ha.dist_le_mul _ _).trans_eq (by rw [dist_sub_left])) hD hc (-v)
    simp only [A]
    rw [← convolution_flip, (hc.hasFDerivAt_convolution_right _ haI hd x).fderiv,
      convolution_precompR_apply _ haI (hc.fderiv ℝ) (hd.continuous_fderiv one_ne_zero),
      convolution_flip, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [neg_neg] at h1
    refine Eq.trans ?_ (h1.symm.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [(hd.differentiable one_ne_zero t).lineDeriv_eq_fderiv]
    · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [mul_comm ((η n).normed volume t)]
      congr 1
      simp only [lineDeriv]
      congr 1
      funext s
      congr 1
      module
  have hA3 (n x) : |fderiv ℝ (A n) x v| ≤ L * ‖v‖ := by
    rw [hA2, convolution_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((η n).integrable_normed.mul_const (L * ‖v‖))
      (Eventually.of_forall fun t => ?_)).trans_eq ?_
    · rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_of_nonneg ((η n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (norm_lineDeriv_le_of_lipschitz ℝ ha)
        ((η n).nonneg_normed t)
    · rw [integral_mul_const, (η n).integral_normed, one_mul]
  have hl1 (x) : Tendsto (fun n => A n x) atTop (𝓝 (a x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hη ha.continuous x
  have hl2 : ∀ᵐ x, Tendsto (fun n => fderiv ℝ (A n) x v) atTop (𝓝 ⟪gradient a x, v⟫) := by
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hη
      (Eventually.of_forall fun n => le_rfl) (ha.locallyIntegrable_lineDeriv (μ := volume) v),
      ha.ae_differentiableAt (μ := volume)] with x h1 h2
    simp only [hA2]
    rwa [gradient, InnerProductSpace.toDual_symm_apply, ← h2.lineDeriv_eq_fderiv]
  have hAd (n) : Continuous fun x => fderiv ℝ (A n) x v :=
    ((hA n).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨hψd, ⟨K1, hK1⟩, K2, hK2⟩ := wn_test hψ v
  have hA4 (n) : ∀ x ∈ U, |A n x| ≤ K + L * 2 := fun x hx => by
    have h1 := abs_sub_abs_le_abs_sub (A n x) (a x)
    linarith [hA1 n x, hK x hx]
  have key (n) : ∫ x in U, g x * (A n x * fderiv ℝ ψ x v + fderiv ℝ (A n) x v * ψ x) =
      -∫ x in U, ⟪G x, v⟫ * (A n x * ψ x) := by
    rw [← h.2.2 (fun x => A n x * ψ x) ⟨(hA n).mul hψ.1, hψ.2.mul_left⟩
      ((tsupport_mul_subset_right (f := A n)).trans hs) v]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [fderiv_fun_mul ((hA n).differentiable (by simp) x) (hψ.1.differentiable (by simp) x)]
    simp [mul_comm (ψ x)]
  have lim {q χ₀ : (ℝ^N) → ℝ} {χ : ℕ → (ℝ^N) → ℝ} {k : ℝ} (hq : IntegrableOn q U volume)
      (h1 : ∀ n, Continuous (χ n)) (h2 : ∀ n, ∀ x ∈ U, ‖χ n x‖ ≤ k)
      (h3 : ∀ᵐ x, Tendsto (fun n => χ n x) atTop (𝓝 (χ₀ x))) :
      Tendsto (fun n => ∫ x in U, q x * χ n x) atTop (𝓝 (∫ x in U, q x * χ₀ x)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖q x‖ * k)
      (fun n => hq.1.mul (h1 n).aestronglyMeasurable) (hq.norm.mul_const _)
      (fun n => ae_restrict_of_forall_mem hU fun x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h2 n x hx) (norm_nonneg _))
      ((ae_restrict_of_ae h3).mono fun x hx => hx.const_mul _)
  have h0 (n) {x} (hx : x ∈ U) := (abs_nonneg _).trans (hA4 n x hx)
  refine tendsto_nhds_unique (lim (k := (K + L * 2) * K2 + L * ‖v‖ * K1) hg
    (fun n => ((hA n).continuous.mul hψd).add ((hAd n).mul hψ.1.continuous)) (fun n x hx => ?_)
    (hl2.mono fun x hx => ((hl1 x).mul_const _).add (hx.mul_const _)))
    ((tendsto_congr key).2 (lim (k := (K + L * 2) * K1) (Integrable.inner_const hG v)
      (fun n => (hA n).continuous.mul hψ.1.continuous) (fun n x hx => ?_)
      (Eventually.of_forall fun x => (hl1 x).mul_const _)).neg)
  · refine (norm_add_le _ _).trans ?_
    rw [Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hA4 n x hx) (hK2 x) (norm_nonneg _) (h0 n hx))
      (mul_le_mul (hA3 n x) (hK1 x) (norm_nonneg _) (by positivity))
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hA4 n x hx) (hK1 x) (norm_nonneg _) (h0 n hx)

/-- the product rule `∇(a g + b) = a ∇g + g ∇a + ∇b` for weak gradients and Lipschitz `a`, `b` -/
private theorem wn_prod {U : Set (ℝ^N)} (hU : MeasurableSet U) [IsFiniteMeasure (volume.restrict U)]
    {g f a b : (ℝ^N) → ℝ} {G : (ℝ^N) → ℝ^N} (h : IsWeakGradientOn U g G) (hg : IntegrableOn g U)
    (hG : IntegrableOn G U) {L L' : ℝ≥0} (ha : LipschitzWith L a) (hb : LipschitzWith L' b)
    {K K' : ℝ} (hK : ∀ x ∈ U, |a x| ≤ K) (hK' : ∀ x ∈ U, |b x| ≤ K')
    (hf : ∀ x ∈ U, f x = a x * g x + b x) :
    IsWeakGradientOn U f fun x => a x • G x + g x • gradient a x + gradient b x := by
  have bd {q : (ℝ^N) → ℝ} {k : ℝ} (hk : ∀ x ∈ U, |q x| ≤ k) :
      ∀ᵐ x ∂volume.restrict U, ‖q x‖ ≤ k :=
    ae_restrict_of_forall_mem hU hk
  have i1 : IntegrableOn (fun x => a x * g x) U :=
    hg.bdd_mul ha.continuous.aestronglyMeasurable (bd hK)
  have i2 : IntegrableOn (fun x => g x • gradient a x) U :=
    (hg.norm.mul_const L).mono' (hg.1.smul (wn_grad ha).1.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left ((wn_grad ha).2 x) (norm_nonneg _))
  have i3 : IntegrableOn (fun x => a x • G x) U :=
    hG.bdd_smul _ ha.continuous.aestronglyMeasurable (bd hK)
  have i4 : IntegrableOn b U := Integrable.of_bound hb.continuous.aestronglyMeasurable _ (bd hK')
  have i5 : IntegrableOn (gradient b) U :=
    Integrable.of_bound (wn_grad hb).1.aestronglyMeasurable _ (Eventually.of_forall (wn_grad hb).2)
  refine ⟨((i1.add i4).congr_fun (fun x hx => (hf x hx).symm) hU).locallyIntegrableOn,
    ((i3.add i2).add i5).locallyIntegrableOn, fun ψ hψ hs v => ?_⟩
  obtain ⟨hψd, ⟨K1, hK1⟩, K2, hK2⟩ := wn_test hψ v
  have J1 {q : (ℝ^N) → ℝ} (hq : IntegrableOn q U volume) :
      IntegrableOn (fun x => q x * fderiv ℝ ψ x v) U :=
    Integrable.mul_bdd (c := K2) hq hψd.aestronglyMeasurable (Eventually.of_forall hK2)
  have J2 {q : (ℝ^N) → ℝ^N} (hq : IntegrableOn q U volume) :
      IntegrableOn (fun x => ⟪q x, v⟫ * ψ x) U :=
    Integrable.mul_bdd (c := K1) (Integrable.inner_const hq v) hψ.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hK1)
  have e3 := wn_core hU h hg hG ha hK hψ hs v
  have e2 := wn_core hU (isWeakGradientOn_of_hasFDerivAt (f := fun _ => 1) (G := fun _ => 0)
    (fun x => by simpa using hasFDerivAt_const (1 : ℝ) x) continuous_const U)
    (integrable_const 1) integrableOn_zero hb hK' hψ hs v
  simp only [mul_one, one_smul, smul_zero, inner_zero_left, zero_mul, integral_zero,
    neg_zero] at e2
  rw [integral_add (J1 i4) (J2 i5)] at e2
  rw [integral_add (J1 i1) (J2 i2)] at e3
  rw [setIntegral_congr_fun hU fun x hx => by
    simp only [hf x hx, add_mul]; rfl, integral_add (J1 i1) (J1 i4)]
  simp only [inner_add_left, add_mul]
  have e4 := integral_add ((J2 i3).add (J2 i2)) (J2 i5)
  simp only [Pi.add_apply] at e4
  rw [e4, integral_add (J2 i3) (J2 i2)]
  linarith

variable {ρ : (ℝ^N) → ℝ} {T : ℝ}

/-- joint continuity on `[0, T] × S` -/
private abbrev wn_C {F : Type*} [TopologicalSpace F] (S : Set (ℝ^N)) (T : ℝ) (f : ℝ → (ℝ^N) → F) :
    Prop :=
  ContinuousOn (uncurry f) (Icc 0 T ×ˢ S)

/-- continuous fields on a compact cylinder are bounded and uniformly continuous in time -/
private theorem wn_unif {F : Type*} [NormedAddCommGroup F] {S : Set (ℝ^N)} (hS : IsCompact S)
    {f : ℝ → (ℝ^N) → F} (hf : wn_C S T f) :
    (∃ K, 0 ≤ K ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ S, ‖f t x‖ ≤ K) ∧ ∀ t ∈ Icc 0 T, ∀ ε > 0,
      ∀ᶠ a in 𝓝[Icc 0 T] t, a ∈ Icc 0 T ∧ ∀ x ∈ S, ‖f a x - f t x‖ ≤ ε := by
  have hc := isCompact_Icc (a := 0) (b := T) |>.prod hS
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨⟨max K 0, le_max_right _ _, fun t ht x hx =>
    (hK (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)⟩, fun t ht ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hc.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with a ha hb
  refine ⟨ha, fun x hx => ?_⟩
  rw [← dist_eq_norm]
  refine (h (a, x) ⟨ha, hx⟩ (t, x) ⟨ht, hx⟩ ?_).le
  rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]

/-- `f` is Lipschitz in space, with a constant that is continuous in time -/
private def wn_L {F : Type*} [NormedAddCommGroup F] (Ω : Set (ℝ^N)) (T : ℝ) (f : ℝ → (ℝ^N) → F) :
    Prop :=
  (∃ L, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ∀ y ∈ Ω, ‖f t x - f t y‖ ≤ L * ‖x - y‖) ∧
  ∀ t ∈ Icc 0 T, ∀ ε > 0, ∀ᶠ a in 𝓝[Icc 0 T] t, ∀ x ∈ Ω, ∀ y ∈ Ω,
    ‖(f a x - f t x) - (f a y - f t y)‖ ≤ ε * ‖x - y‖

/-- the choice of a small constant -/
private theorem wn_small {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    0 < ε / (C + 1) ∧ C * (ε / (C + 1)) ≤ ε := by
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- continuous functions are measurable -/
private theorem wn_aes {F : Type*} [NormedAddCommGroup F] (hm : MeasurableSet Ω) {f : (ℝ^N) → F}
    (hf : ContinuousOn f (closure Ω)) : AEStronglyMeasurable f (volume.restrict Ω) :=
  (hf.mono subset_closure).aestronglyMeasurable hm

/-- fields that are `C¹` up to the boundary are Lipschitz, continuously in time -/
private theorem wn_c1 (hΩ : IsC2Domain Ω ρ) {f : ℝ → (ℝ^N) → ℝ} {G : ℝ → (ℝ^N) → ℝ^N}
    (hf : wn_C (closure Ω) T f)
    (hG : wn_C (closure Ω) T G)
    (hd : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasFDerivAt (f t) (innerSL ℝ (G t x)) x) :
    wn_L Ω T f := by
  obtain ⟨C, hC, h⟩ := lip_of_grad hΩ
  obtain ⟨⟨K, hK, h1⟩, h1'⟩ := wn_unif hΩ.2.1.isCompact_closure hf
  obtain ⟨⟨K', hK', h2⟩, h2'⟩ := wn_unif hΩ.2.1.isCompact_closure hG
  refine ⟨⟨C * max K K', by positivity, fun t ht => h (f t) (G t) _ (hd t ht) fun x hx =>
    ⟨(h1 t ht x (subset_closure hx)).trans (le_max_left _ _),
      (h2 t ht x (subset_closure hx)).trans (le_max_right _ _)⟩⟩, fun t ht ε hε => ?_⟩
  obtain ⟨hε', h5⟩ := wn_small hC hε
  filter_upwards [h1' t ht _ hε', h2' t ht _ hε'] with a ⟨ha, h3⟩ ⟨_, h4⟩ x hx y hy
  refine (h (fun x => f a x - f t x) (fun x => G a x - G t x) _ (fun x hx => ?_)
    (fun x hx => ⟨h3 x (subset_closure hx), h4 x (subset_closure hx)⟩) x hx y hy).trans ?_
  · rw [map_sub]
    exact (hd a ha x hx).sub (hd t ht x hx)
  · gcongr

/-- Lipschitz bounds extend to the closure -/
private theorem wn_clos {q : (ℝ^N) → ℝ} {L : ℝ} (hq : ContinuousOn q (closure Ω))
    (h : ∀ x ∈ Ω, ∀ y ∈ Ω, |q x - q y| ≤ L * ‖x - y‖) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |q x - q y| ≤ L * ‖x - y‖ := fun x hx y hy => by
  have hc : closure (Ω ×ˢ Ω) = closure Ω ×ˢ closure Ω := closure_prod_eq
  refine le_on_closure (s := Ω ×ˢ Ω) (f := fun z => |q z.1 - q z.2|)
    (g := fun z => L * ‖z.1 - z.2‖) (fun z hz => h _ hz.1 _ hz.2) ?_
    (by fun_prop) (x := (x, y)) (hc ▸ ⟨hx, hy⟩)
  rw [hc]
  exact ((hq.comp continuousOn_fst fun z (hz : z ∈ closure Ω ×ˢ closure Ω) => hz.1).sub
    (hq.comp continuousOn_snd fun z (hz : z ∈ closure Ω ×ˢ closure Ω) => hz.2)).abs

/-- a criterion for convergence to zero -/
private theorem wn_lim {l : Filter ℝ} {u g : ℝ → ℝ≥0∞} {c A : ℝ≥0∞} (hp : 0 < p)
    (hg : Tendsto g l (𝓝 0))
    (hc : c ≠ ⊤) (hA : A ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, u a ≤ c * g a + A * ENNReal.ofReal ε ^ p) :
    Tendsto u l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have h2 : (0 : ℝ≥0∞) < δ / 2 := ENNReal.half_pos hδ.ne'
  have T1 : Tendsto (fun a => c * g a) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hg (Or.inr hc)
  have T2 : Tendsto (fun ε : ℝ => A * ENNReal.ofReal ε ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε ^ p) (𝓝 0) (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := p)).comp ENNReal.continuous_ofReal).tendsto 0
      rwa [comp_apply, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp] at this
    simpa using ENNReal.Tendsto.const_mul (h3.mono_left nhdsWithin_le_nhds) (Or.inr hA)
  obtain ⟨ε, h3, h4⟩ := ((ENNReal.tendsto_nhds_zero.1 T2 _ h2).and self_mem_nhdsWithin).exists
  filter_upwards [h ε h4, ENNReal.tendsto_nhds_zero.1 T1 _ h2] with a h5 h6
  exact h5.trans ((add_le_add h6 h3).trans_eq (ENNReal.add_halves δ))

/-- integrability of `a h + g k + l` for bounded `a`, `g`, `k`, `l` -/
private theorem wn_mem {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {q : ℝ≥0∞}
    {a g : X → ℝ} {h k l : X → ℝ^N} (hh : MemLp h q μ) (ha : AEStronglyMeasurable a μ)
    (hg : AEStronglyMeasurable g μ) (hk : AEStronglyMeasurable k μ)
    (hl : AEStronglyMeasurable l μ) {Ka Kg Kk Kl : ℝ} (ha' : ∀ᵐ x ∂μ, ‖a x‖ ≤ Ka)
    (hg' : ∀ᵐ x ∂μ, ‖g x‖ ≤ Kg) (hk' : ∀ x, ‖k x‖ ≤ Kk) (hl' : ∀ x, ‖l x‖ ≤ Kl) :
    MemLp (fun x => a x • h x + g x • k x + l x) q μ := by
  refine ((hh.of_le_mul (c := Ka) (ha.smul hh.aestronglyMeasurable) ?_).add
    (MemLp.of_bound (hg.smul hk) (Kg * Kk) ?_)).add
      (MemLp.of_bound hl Kl (Eventually.of_forall hl'))
  · filter_upwards [ha'] with x hx
    rw [Pi.smul_apply', norm_smul]
    gcongr
  · filter_upwards [hg'] with x hx
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul hx (hk' x) (norm_nonneg _) ((norm_nonneg _).trans hx)

variable {M : Model N} {j : (ℝ^N) → ℝ^N} {C : ℝ}

/-- the field `∇(J ∗ f) - f ∇(J ∗ 1)` -/
private noncomputable def wn_kap (M : Model N) (j : (ℝ^N) → ℝ^N) (f : (ℝ^N) → ℝ) (x : ℝ^N) : ℝ^N :=
  dc M j f x - f x • dc M j (fun _ => 1) x

/-- `dc` is linear -/
private theorem wn_dcsub (hK : Kr M j C) (hb : Bornology.IsBounded M.Ω) {f g : (ℝ^N) → ℝ}
    (hf : ContinuousOn f (closure M.Ω)) (hg : ContinuousOn g (closure M.Ω)) (x : ℝ^N) :
    dc M j (fun y => f y - g y) x = dc M j f x - dc M j g x := by
  have hS := hb.isCompact_closure
  have h1 : IntegrableOn (fun y => j (x - y)) (closure M.Ω) :=
    ((((volume : Measure (ℝ^N)).measurePreserving_sub_left x).integrableOn_comp_preimage
      (Homeomorph.subLeft x).measurableEmbedding).2 (hK.loc.integrableOn_isCompact
        (hS.image (by fun_prop)))).mono_set (subset_preimage_image (fun y => x - y) _)
  simp only [dc, sub_smul]
  exact integral_sub ((h1.continuousOn_smul hf hS).mono_set subset_closure)
    ((h1.continuousOn_smul hg hS).mono_set subset_closure)

/-- slices of continuous fields are continuous -/
private theorem wn_slice {F : Type*} [TopologicalSpace F] {S : Set (ℝ^N)} {f : ℝ → (ℝ^N) → F}
    (hf : wn_C S T f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (f t) S :=
  hf.comp (Continuous.prodMk_right t).continuousOn fun _ hx => ⟨ht, hx⟩

/-- `wn_kap` is continuous in time and space -/
private theorem wn_kapc (hK : Kr M j C) (hb : Bornology.IsBounded M.Ω) (hm : MeasurableSet M.Ω)
    {φ : ℝ → (ℝ^N) → ℝ} (hφ : wn_C (closure M.Ω) T φ) :
    wn_C (closure M.Ω) T fun t => wn_kap M j (φ t) := by
  have hC := hK.C0
  have h1 := (hK.der (fun _ => 1) 1 aestronglyMeasurable_const (by simp)).2.1
  refine ContinuousOn.sub (f := fun z => dc M j (φ z.1) z.2) ?_
    (hφ.smul (h1.comp continuous_snd).continuousOn)
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨hε', h8⟩ := wn_small hC (half_pos hε)
  obtain ⟨K, -, hKb⟩ := (wn_unif hb.isCompact_closure hφ).1
  have h2 := (hK.der (φ t) K (wn_aes hm (wn_slice hφ ht)) (ae_restrict_of_forall_mem hm
    fun y hy => hKb t ht y (subset_closure hy))).2.1
  have h3 : ∀ᶠ z in 𝓝[Icc 0 T ×ˢ closure M.Ω] (t, x), dist (dc M j (φ t) z.2)
      (dc M j (φ t) x) < ε / 2 :=
    Metric.tendsto_nhds.1 ((h2.comp continuous_snd).continuousWithinAt (x := (t, x))) _
      (half_pos hε)
  have h4 := ((continuousWithinAt_fst (p := (t, x))).tendsto_nhdsWithin
    fun z (hz : z ∈ Icc 0 T ×ˢ closure M.Ω) => hz.1).eventually
    ((wn_unif hb.isCompact_closure hφ).2 t ht _ hε')
  filter_upwards [h3, h4, self_mem_nhdsWithin] with z h5 ⟨hz, h6⟩ hz'
  refine (dist_triangle _ (dc M j (φ t) z.2) _).trans_lt ?_
  have h7 := ((hK.der (fun y => φ z.1 y - φ t y) _
    (wn_aes hm ((wn_slice hφ hz).sub (wn_slice hφ ht))) (ae_restrict_of_forall_mem hm
    fun y hy => h6 y (subset_closure hy))).2.2 z.2 hz'.2).2
  rw [wn_dcsub hK hb (wn_slice hφ hz) (wn_slice hφ ht), ← dist_eq_norm] at h7
  linarith

/-- `wn_kap` is Lipschitz in space, continuously in time -/
private theorem wn_kapl (hK : Kr M j C) (hb : Bornology.IsBounded M.Ω)
    {φ : ℝ → (ℝ^N) → ℝ} (hφ : wn_C (closure M.Ω) T φ)
    (h : wn_L M.Ω T φ) : wn_L M.Ω T fun t => wn_kap M j (φ t) := by
  have hC := hK.C0
  obtain ⟨⟨K, hK0, h3⟩, h4⟩ := wn_unif hb.isCompact_closure hφ
  obtain ⟨⟨L, hL, h5⟩, h2⟩ := h
  refine ⟨⟨C * (K + L), by positivity, fun t ht => hK.lip (φ t) K L
    (fun x hx => h3 t ht x (subset_closure hx)) (h5 t ht)⟩, fun t ht ε hε => ?_⟩
  obtain ⟨hε', h9⟩ := wn_small hC (half_pos hε)
  filter_upwards [h4 t ht _ hε', h2 t ht _ hε'] with a ⟨ha, h6⟩ h7 x hx y hy
  have h8 := hK.lip (fun y => φ a y - φ t y) _ _ (fun x hx => h6 x (subset_closure hx)) h7 x hx y hy
  rw [wn_dcsub hK hb (wn_slice hφ ha) (wn_slice hφ ht),
    wn_dcsub hK hb (wn_slice hφ ha) (wn_slice hφ ht)] at h8
  refine (le_of_eq ?_).trans (h8.trans ?_)
  · congr 1
    simp only [wn_kap]
    module
  · gcongr
    linarith

/-- The phase has the full regularity. -/
private theorem phase_reg (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {T : ℝ}
    (hT : 0 < T) {u v φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N} (h : Sl p M ρΩ T u v φ φt m s) :
    ∃ (D : ℝ → (ℝ^N) → ℝ^N) (H : ℝ → (ℝ^N) → (ℝ^N) → ℝ^N),
      ContinuousOn (uncurry D) (Icc 0 T ×ˢ closure M.Ω) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ M.Ω, HasFDerivAt (φ t) (innerSL ℝ (D t x)) x) ∧
      (∀ w, MemLp (fun z : ℝ × ℝ^N => H z.1 z.2 w) (ENNReal.ofReal p) (cylinder M.Ω T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w,
        MemLp (fun x => H t x w) (ENNReal.ofReal p) (volume.restrict M.Ω) ∧
        IsWeakGradientOn M.Ω (fun x => ⟪D t x, w⟫) fun x => H t x w) ∧
      ∀ t ∈ Icc 0 T, IntegrableOn (gagliardo N (2 - 2 / p) p (D t)) (M.Ω ×ˢ M.Ω) ∧
        Tendsto (fun a => ∫⁻ z in M.Ω ×ˢ M.Ω,
          ENNReal.ofReal (gagliardo N (2 - 2 / p) p (D a - D t) z)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  have hΩ := hS.hΩ
  obtain ⟨j, C, hK⟩ := exists_kr M ρΩ hS
  obtain ⟨ha1, ha2, c₀, hc₀, hco⟩ := hS.coer hK
  have hp1 : 1 < p := by linarith [N.cast_nonneg (α := ℝ)]
  have hp0 := zero_lt_one.trans hp1
  have hb := hΩ.2.1
  have hSc := hb.isCompact_closure
  have sc {x} (hx : x ∈ M.Ω) := subset_closure hx
  have hm : MeasurableSet M.Ω := by
    rw [hΩ.2.2.2.1]
    exact (isOpen_lt hΩ.2.2.1.continuous continuous_const).measurableSet
  have hF : ContDiff ℝ 4 M.F := hS.hB2
  obtain ⟨-, hmg, hmd, -, -, hmh, -, hmw⟩ := h.em.props hΩ hp1 hT
  have tr := E1.trace hS.hN hΩ hp hT h.em
  let κ : ℝ → (ℝ^N) → ℝ^N := fun t => wn_kap M j (φ t)
  let α : ℝ → (ℝ^N) → ℝ := fun t x => (wt M (φ t) x)⁻¹
  let E : ℝ → (ℝ^N) → ℝ^N := fun t x => m.grad t x + M.B • κ t x
  let D : ℝ → (ℝ^N) → ℝ^N := fun t x => α t x • E t x
  have hwt (t) {x} (hx : x ∈ closure M.Ω) : wt M (φ t) x ≠ 0 := (hc₀.trans_le (hco x hx _)).ne'
  have cκ : wn_C (closure M.Ω) T κ := wn_kapc hK hb hm h.cφ
  have ca : Continuous M.kernelMass := continuous_iff_continuousAt.2 fun x => (ha1 x).continuousAt
  have cα : wn_C (closure M.Ω) T α :=
    ((continuousOn_const.mul ((hF.continuous_iteratedDeriv 2 (by norm_num)).comp_continuousOn
      h.cφ)).add (continuous_const.mul (ca.comp continuous_snd)).continuousOn).inv₀
      fun z hz => hwt z.1 hz.2
  have cE : wn_C (closure M.Ω) T E := hmg.add (cκ.const_smul M.B)
  have cD : wn_C (closure M.Ω) T D := cα.smul cE
  have dφ : ∀ t ∈ Icc 0 T, ∀ x ∈ M.Ω, HasFDerivAt (φ t) (innerSL ℝ (D t x)) x := fun t ht =>
    phase_grad hS hK (wn_slice h.cφ ht) (hmd t ht) fun x hx => h.pot t ht x (sc hx)
  obtain ⟨⟨Lκ, hLκ, lκ⟩, sκ⟩ := wn_kapl hK hb h.cφ (wn_c1 hΩ h.cφ cD dφ)
  let Gα : ℝ → (ℝ^N) → ℝ^N := fun t x => (-(α t x ^ 2)) •
    ((M.A * iteratedDeriv 3 M.F (φ t x)) • D t x + M.B • dc M j (fun _ => 1) x)
  have cGα : wn_C (closure M.Ω) T Gα :=
    (cα.pow 2).neg.smul (((continuousOn_const.mul ((hF.continuous_iteratedDeriv 3
      (by norm_num)).comp_continuousOn h.cφ)).smul cD).add
        ((ha2.comp continuous_snd).const_smul M.B).continuousOn)
  have dα : ∀ t ∈ Icc 0 T, ∀ x ∈ M.Ω, HasFDerivAt (α t) (innerSL ℝ (Gα t x)) x :=
    fun t ht x hx => by
      have h1 : HasDerivAt (iteratedDeriv 2 M.F) (iteratedDeriv 3 M.F (φ t x)) (φ t x) := by
        rw [iteratedDeriv_succ (n := 2)]
        exact (hF.differentiable_iteratedDeriv 2 (by norm_num) _).hasDerivAt
      have h2 := ((h1.comp_hasFDerivAt x (dφ t ht x hx)).const_mul M.A).add
        ((ha1 x).const_mul M.B)
      refine ((hasDerivAt_inv (hwt t (sc hx))).comp_hasFDerivAt x h2).congr_fderiv ?_
      ext v
      simp only [Gα, α, innerSL_apply_apply, smul_apply, add_apply, real_inner_smul_left,
        inner_add_left, smul_eq_mul, inv_pow]
      ring
  obtain ⟨⟨Lα, hLα, lα⟩, sα⟩ := wn_c1 hΩ cα cGα dα
  obtain ⟨⟨Kα, hKα, bα⟩, tα⟩ := wn_unif hSc cα
  obtain ⟨⟨Kκ, hKκ, bκ⟩, -⟩ := wn_unif hSc cκ
  obtain ⟨⟨KE, hKE, bE⟩, tE⟩ := wn_unif hSc cE
  obtain ⟨⟨Kg, hKg, bg⟩, -⟩ := wn_unif hSc hmg
  let β : (ℝ^N) → ℝ → (ℝ^N) → ℝ := fun w t x => ⟪α t x • κ t x, M.B • w⟫
  obtain ⟨A, hA1, hA2, hA3⟩ := wn_ext hSc hΩ.1.1.closure hT.le hLα cα fun t ht =>
    wn_clos (wn_slice cα ht) (lα t ht)
  have cβ (w) : wn_C (closure M.Ω) T (β w) := (cα.smul cκ).inner continuousOn_const
  have bA : ∀ t ∈ Icc 0 T, ∀ x ∈ closure M.Ω, ‖A t x‖ ≤ Kα := fun t ht x hx =>
    hA3 t ht x hx ▸ bα t ht x hx
  have hβ (w) := wn_ext hSc hΩ.1.1.closure hT.le (L := (Kα * Lκ + Lα * Kκ) * ‖M.B • w‖)
      (by positivity) (cβ w) fun t ht => wn_clos (wn_slice (cβ w) ht) fun x hx y hy => by
    rw [← inner_sub_left, mul_right_comm]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((wn_smul hLα
      (bα t ht x (sc hx)) (lα t ht x hx y hy) (bκ t ht y (sc hy))).trans ?_) (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (lκ t ht x hx y hy) hKα]
  choose Bt hB1 hB2 hB3 using hβ
  have mg {F : ℝ → (ℝ^N) → ℝ} (hF : Continuous (uncurry F)) :
      Measurable fun z : ℝ × ℝ^N => gradient (F z.1) z.2 :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.measurable.comp
      (measurable_fderiv_with_param ℝ hF)
  have fin : IsFiniteMeasure (volume.restrict M.Ω) := ⟨by simpa using hb.measure_lt_top⟩
  have fin' : IsFiniteMeasure (cylinder M.Ω T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (volume.restrict M.Ω)))
  have bi (w : ℝ^N) : ∀ t ∈ Icc 0 T, ∀ x ∈ closure M.Ω, ‖⟪m.grad t x, w⟫‖ ≤ Kg * ‖w‖ :=
    fun t ht x hx => (abs_real_inner_le_norm _ _).trans (by gcongr; exact bg t ht x hx)
  have sb : Ioo 0 T ×ˢ M.Ω ⊆ Icc 0 T ×ˢ closure M.Ω := prod_mono Ioo_subset_Icc_self subset_closure
  have cyl : cylinder M.Ω T = (volume.prod volume).restrict (Ioo 0 T ×ˢ M.Ω) :=
    Measure.prod_restrict _ _
  have hcyl : ∀ᵐ z ∂cylinder M.Ω T, z ∈ Icc 0 T ×ˢ closure M.Ω := by
    rw [cyl]
    exact (ae_restrict_mem (measurableSet_Ioo.prod hm)).mono sb
  refine ⟨D, fun t x w => A t x • m.hess t x w + ⟪m.grad t x, w⟫ • gradient (A t) x +
    gradient (Bt w t) x, cD, dφ, fun w => ?_, ?_, fun t ht => ?_⟩
  · refine wn_mem (Ka := Kα) (Kg := Kg * ‖w‖)
      ((ContinuousLinearMap.apply ℝ (ℝ^N) w).comp_memLp' hmh) hA1.aestronglyMeasurable ?_
      (mg hA1).aestronglyMeasurable (mg (hB1 w)).aestronglyMeasurable ?_ ?_
      (fun z => (wn_grad (hA2 z.1)).2 z.2) fun z => (wn_grad (hB2 w z.1)).2 z.2
    · rw [cyl]
      exact ((hmg.mono sb).inner (𝕜 := ℝ) continuousOn_const).aestronglyMeasurable
        (measurableSet_Ioo.prod hm)
    · exact hcyl.mono fun z hz => bA _ hz.1 _ hz.2
    · exact hcyl.mono fun z hz => bi w _ hz.1 _ hz.2
  · filter_upwards [hmw, ae_restrict_mem measurableSet_Ioo] with t ⟨h1, h2, _⟩ ht w
    replace ht := Ioo_subset_Icc_self ht
    have h3 := (wn_aes hm (wn_slice hmg ht)).inner (𝕜 := ℝ) (aestronglyMeasurable_const (b := w))
    have h4 : ∀ᵐ x ∂volume.restrict M.Ω, ‖⟪m.grad t x, w⟫‖ ≤ Kg * ‖w‖ :=
      ae_restrict_of_forall_mem hm fun x hx => bi w t ht x (sc hx)
    have h5 := (ContinuousLinearMap.apply ℝ (ℝ^N) w).comp_memLp' h1
    have h6 : ∀ x ∈ M.Ω, |A t x| ≤ Kα := fun x hx => bA t ht x (sc hx)
    obtain ⟨K', hK'⟩ := hSc.exists_bound_of_continuousOn (hB2 w t).continuous.continuousOn
    refine ⟨wn_mem h5 (hA2 t).continuous.aestronglyMeasurable h3
      (wn_grad (hA2 t)).1.aestronglyMeasurable (wn_grad (hB2 w t)).1.aestronglyMeasurable
      (ae_restrict_of_forall_mem hm h6) h4 (wn_grad (hA2 t)).2 (wn_grad (hB2 w t)).2,
      wn_prod hm (h2 w) (Integrable.of_bound h3 _ h4)
        (h5.integrable (ENNReal.one_le_ofReal.2 hp1.le)) (hA2 t) (hB2 w t) h6
        (fun x hx => hK' x (sc hx)) fun x hx => ?_⟩
    rw [hA3 _ ht _ (sc hx), hB3 _ _ ht _ (sc hx)]
    simp only [D, E, β, real_inner_smul_left, real_inner_smul_right, inner_add_left]
    ring
  obtain ⟨Cg, g1, g2, g3⟩ := gag_ops hS.hN hp hb hm
  let U : ((ℝ^N) → ℝ^N) → ℝ≥0∞ := fun F =>
    ∫⁻ z in M.Ω ×ˢ M.Ω, ENNReal.ofReal (gagliardo N (2 - 2 / p) p F z)
  have top (a : ℝ) : ENNReal.ofReal a ^ p < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have g4 {G V : (ℝ^N) → ℝ^N} {l : ℝ} (hG : ContinuousOn G (closure M.Ω)) (hl : 0 ≤ l)
      (hV : ∀ x ∈ M.Ω, ∀ y ∈ M.Ω, ‖V x - V y‖ ≤ l * ‖x - y‖) :
      U (G + V) ≤ Cg * (U G + Cg * ENNReal.ofReal l ^ p) :=
    (g2 _ _ (wn_aes hm hG)).trans (by gcongr; exact g1 _ l hl hV)
  have uE : U (E t) < ⊤ := (g4 (V := fun x => M.B • κ t x) (l := |M.B| * Lκ) (wn_slice hmg ht)
    (by positivity) fun x hx y hy => by
      rw [← smul_sub, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lκ t ht x hx y hy) (abs_nonneg _)).trans_lt
    (by have := top (|M.B| * Lκ); have := (tr t ht).1.setLIntegral_lt_top; finiteness)
  constructor
  · have h1 : U (D t) < ⊤ := (g3 (α t) (E t) Kα Lα KE hKα hLα hKE (wn_aes hm (wn_slice cE ht))
      (fun x hx => bα t ht x (sc hx)) (lα t ht)
      fun x hx => bE t ht x (sc hx)).trans_lt
        (by have := top Kα; have := top (Lα * KE); finiteness)
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ (Eventually.of_forall fun z => ?_)).1 h1.ne
    · exact (wn_meas (wn_aes hm (wn_slice cD ht)) _).aestronglyMeasurable
    · simp only [gagliardo, Pi.zero_apply]
      positivity
  · refine wn_lim (c := Cg * Cg * Cg * ENNReal.ofReal Kα ^ p)
      (A := Cg * (Cg * (ENNReal.ofReal Kα ^ p * (Cg * Cg) + ENNReal.ofReal Lα ^ p) +
        Cg * (U (E t) + ENNReal.ofReal KE ^ p))) hp0 (tr t ht).2
      (by have := top Kα; finiteness)
      (by have := top Kα; have := top Lα; have := top KE; finiteness) fun ε hε => ?_
    obtain ⟨hε', h5⟩ := wn_small (abs_nonneg M.B) hε
    filter_upwards [tE t ht ε hε, tα t ht ε hε, sα t ht ε hε, sκ t ht _ hε'] with
      a ⟨ha, e1⟩ ⟨_, e2⟩ e3 e4
    have s1 : U (E a - E t) ≤ Cg * (U (m.grad a - m.grad t) + Cg * ENNReal.ofReal ε ^ p) := by
      rw [show E a - E t = (m.grad a - m.grad t) + fun x => M.B • (κ a x - κ t x) by
        funext x
        simp only [E, Pi.sub_apply, Pi.add_apply]
        module]
      refine g4 ((wn_slice hmg ha).sub (wn_slice hmg ht)) hε.le fun x hx y hy => ?_
      rw [← smul_sub, norm_smul]
      refine (mul_le_mul_of_nonneg_left (e4 x hx y hy) (norm_nonneg _)).trans ?_
      rw [← mul_assoc, Real.norm_eq_abs]
      gcongr
    have s2 := g3 (α a) (E a - E t) Kα Lα ε hKα hLα hε.le
      (wn_aes hm ((wn_slice cE ha).sub (wn_slice cE ht)))
      (fun x hx => bα a ha x (sc hx)) (lα a ha) fun x hx => e1 x (sc hx)
    have s3 := g3 (fun x => α a x - α t x) (E t) ε ε KE hε.le hε.le hKE (wn_aes hm (wn_slice cE ht))
      (fun x hx => e2 x (sc hx)) e3 fun x hx => bE t ht x (sc hx)
    rw [ENNReal.ofReal_mul hLα, ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at s2
    rw [ENNReal.ofReal_mul hε.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at s3
    change U (D a - D t) ≤ _
    rw [show D a - D t = (fun x => α a x • (E a - E t) x) + fun x => (α a x - α t x) • E t x by
      funext x
      simp only [D, Pi.sub_apply, Pi.add_apply]
      module]
    refine ((g2 _ _ (wn_aes hm ((wn_slice cα ha).smul ((wn_slice cE ha).sub
      (wn_slice cE ht))))).trans (mul_le_mul_right (add_le_add (s2.trans (mul_le_mul_right
        (add_le_add_left (mul_le_mul_right s1 _) _) _)) s3) _)).trans_eq ?_
    ring

end

section

/-! An internal solution is a maximal regular solution. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

/-- fields of maximal regularity that are `C¹` in space up to the boundary -/
private structure wz_F (p : ℝ) (Ω : Set (ℝ^N)) (T : ℝ) (f : SpaceTimeField N) : Prop where
  cv : ContinuousOn (uncurry f.val) (Icc 0 T ×ˢ closure Ω)
  cg : ContinuousOn (uncurry f.grad) (Icc 0 T ×ˢ closure Ω)
  dv : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, HasFDerivAt (f.val t) (innerSL ℝ (f.grad t x)) x
  mt : MemLp (uncurry f.dt) (ENNReal.ofReal p) (cylinder Ω T)
  inc : ∀ᵐ x ∂volume.restrict Ω, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    IntervalIntegrable (fun r => f.dt r x) volume a b ∧
      f.val b x - f.val a x = ∫ r in a..b, f.dt r x
  mh : ∀ w, MemLp (fun z : ℝ × ℝ^N => f.hess z.1 z.2 w) (ENNReal.ofReal p) (cylinder Ω T)
  wh : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ w,
    MemLp (fun x => f.hess t x w) (ENNReal.ofReal p) (volume.restrict Ω) ∧
      IsWeakGradientOn Ω (fun x => ⟪f.grad t x, w⟫) fun x => f.hess t x w
  gg : ∀ t ∈ Icc 0 T, IntegrableOn (gagliardo N (2 - 2 / p) p (f.grad t)) (Ω ×ˢ Ω) ∧
    Tendsto (fun a => ∫⁻ z in Ω ×ˢ Ω,
      ENNReal.ofReal (gagliardo N (2 - 2 / p) p (f.grad a - f.grad t) z)) (𝓝[Icc 0 T] t) (𝓝 0)

private theorem wz_F.w1 {T : ℝ} {f : SpaceTimeField N} (h : wz_F p Ω T f) (hΩ : IsC2Domain Ω ρ)
    {t : ℝ}
    (ht : t ∈ Icc 0 T) : IsW1With (ENNReal.ofReal p) Ω (f.val t) (f.grad t) :=
  ⟨wz_slice hΩ (wz_sc h.cv ht) _,
    wz_wg (om_open hΩ) (h.dv t ht) ((wz_sc h.cg ht).mono subset_closure),
    wz_slice hΩ (wz_sc h.cg ht) _⟩

private theorem wz_F.cls {T τ : ℝ} {f : SpaceTimeField N} (h : wz_F p Ω T f) (hΩ : IsC2Domain Ω ρ)
    (hp : 1 ≤ p) (hτ : 0 < τ) (hτT : τ ≤ T) : IsMaxRegClass Ω p 1 τ f := by
  have hle := cyl_mono Ω hτT
  have hw : weightedCylinder Ω p 1 τ = cylinder Ω τ := by simp [weightedCylinder, wz_prod]
  rw [IsMaxRegClass, hw]
  refine ⟨fun θ hθ ζ hζ _ => wz_dt hΩ hp hτ hτT h.cv (h.mt.mono_measure hle) h.inc hθ hζ, ?_,
    wz_cyl hΩ hτT h.cv _, h.mt.mono_measure hle, wz_cyl hΩ hτT h.cg _,
    fun v => (h.mh v).mono_measure hle⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτT) h.wh,
    ae_restrict_mem measurableSet_Ioo] with t h1 ht
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτT⟩
  exact ⟨h.w1 hΩ ht', fun v => ⟨wz_slice hΩ ((wz_sc h.cg ht').inner continuousOn_const) _,
    (h1 v).2, (h1 v).1⟩⟩

private theorem wz_F.cont {T t : ℝ} {f : SpaceTimeField N} (h : wz_F p Ω T f) (hΩ : IsC2Domain Ω ρ)
    (hp : 0 < p) (ht : t ∈ Icc 0 T) : Tendsto (fun a => wspNorm (2 - 2 / p) p Ω
      (f.val a - f.val t) (f.grad a - f.grad t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  have h1 := (((wz_lp hΩ hp h.cv ht).add (wz_lp hΩ hp h.cg ht)).add (h.gg t ht).2).ennrpow_const
    (1 / p)
  rwa [add_zero, add_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h1

/-- An internal solution is a maximal regular solution. -/
private theorem max_of_sl (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {u v φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N} {φ₀ σ₀ : (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    (h : Sl p M ρΩ M.T u v φ φt m s) (h0 : φ 0 =ᵐ[volume.restrict M.Ω] φ₀)
    (h0' : s.val 0 =ᵐ[volume.restrict M.Ω] σ₀) :
    ∃ φs σs : SpaceTimeField N, M.IsMaxRegSolution ρΩ p 1 (2 - 2 / p) M.T u v φ₀ σ₀ φs σs := by
  have _ := And.intro hu hv
  have hT := hS.hT
  have hΩ := hS.hΩ
  have hp1 : 1 < p := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨D, H, d1, d2, d3, d4, d5⟩ := phase_reg M ρΩ hS hp hT h
  obtain ⟨-, m2, m3, m4, -⟩ := h.em.props hΩ hp1 hT
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := h.es.props hΩ hp1 hT
  have A : wz_F p M.Ω M.T ⟨φ, φt, D, H⟩ := ⟨h.cφ, d1, d2, h.mt, h.incr, d3, d4, d5⟩
  have B : wz_F p M.Ω M.T ⟨s.val, s.dt, s.grad, fun t x w => s.hess t x w⟩ :=
    ⟨s1, s2, s3, s5, s7, fun w => (ContinuousLinearMap.apply ℝ (ℝ^N) w).comp_memLp' s6,
      s8.mono fun t ht w => ⟨(ContinuousLinearMap.apply ℝ (ℝ^N) w).comp_memLp' ht.1, ht.2.1 w⟩,
      h.es.trace hS.hN hΩ hp hT⟩
  have hm (t : ℝ) (ht : t ∈ Icc 0 M.T) (x : ℝ^N) (hx : x ∈ M.Ω) :
      M.chemicalPotential (φ t) (s.val t) x = m.val t x := by
    rw [h.pot t ht x (subset_closure hx), Model.chemicalPotential, hS.hχ, zero_mul, sub_zero, pot]
  have wm (t : ℝ) (ht : t ∈ Icc 0 M.T) :
      IsWeakGradientOn M.Ω (M.chemicalPotential (φ t) (s.val t)) (m.grad t) :=
    wz_wg (om_open hΩ) (fun x hx => (m3 t ht x hx).congr_of_eventuallyEq
      (((om_open hΩ).mem_nhds hx |> eventually_of_mem) (hm t ht)))
      ((wz_sc m2 ht).mono subset_closure)
  refine ⟨_, _, ⟨m.grad, fun τ hτ => ⟨A.cls hΩ hp1.le hτ.1 hτ.2.le, B.cls hΩ hp1.le hτ.1 hτ.2.le,
    ?_, ae_of_all _ fun _ => rfl, fun θ hθ ζ hζ => ?_, wz_ini hΩ hT h.cφ h0,
    wz_ini hΩ hT s1 h0'⟩⟩, fun t ht => ?_, fun t ht => ?_, h0, h0'⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Icc 0 M.T := ⟨ht.1.le, ht.2.le.trans hτ.2.le⟩
    exact ⟨(A.w1 hΩ ht').2.1, wm t ht', (B.w1 hΩ ht').2.1⟩
  · obtain ⟨b1, b2⟩ := wz_var hΩ hp1 hτ.1 hτ.2.le h.cφ h.mt h.incr h.em h.eqφ hθ hζ
    obtain ⟨b3, b4⟩ := wz_var (R := fun t x => -(M.P (φ t x) * (s.val t x - m.val t x)) + v t x)
      hΩ hp1 hτ.1 hτ.2.le s1 s5 s7 h.es (h.eqσ.mono fun z hz => by rw [hz]; ring) hθ hζ
    have e : ∀ᵐ z ∂cylinder M.Ω τ, M.flux (φ z.1 z.2) (s.val z.1 z.2)
        (M.chemicalPotential (φ z.1) (s.val z.1) z.2) =
          M.P (φ z.1 z.2) * (s.val z.1 z.2 - m.val z.1 z.2) := by
      rw [wz_prod, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (om_open hΩ).measurableSet)] with z hz
      rw [hm _ ⟨hz.1.1.le, hz.1.2.le.trans hτ.2.le⟩ _ hz.2, Model.flux, hS.hχ, zero_mul, add_zero]
    have e1 := e.mono fun z hz => congrArg (fun r => -(φ z.1 z.2 * ζ z.2 * deriv θ z.1) +
      (fderiv ℝ ζ z.2 (m.grad z.1 z.2) - (r - M.h (φ z.1 z.2) * u z.1 z.2) * ζ z.2) * θ z.1) hz
    have e2 := e.mono fun z hz => congrArg (fun r => -(s.val z.1 z.2 * ζ z.2 * deriv θ z.1) +
      (fderiv ℝ ζ z.2 (s.grad z.1 z.2) - (-r + v z.1 z.2) * ζ z.2) * θ z.1) hz
    simp only [hS.hχ, zero_smul, sub_zero]
    exact ⟨b1.congr (EventuallyEq.symm e1), (integral_congr_ae e1).trans b2,
      b3.congr (EventuallyEq.symm e2), (integral_congr_ae e2).trans b4⟩
  · have ht' := Ico_subset_Icc_self ht
    refine ⟨⟨A.w1 hΩ ht', (d5 t ht').1⟩, ⟨B.w1 hΩ ht', (B.gg t ht').1⟩,
      ⟨m.grad t, wm t ht', m.grad t, wz_sc m2 ht', ae_of_all _ fun _ => rfl, m4 t ht'⟩, ?_⟩
    rw [hS.hχ, zero_smul, sub_zero]
    exact ⟨s.grad t, wz_sc s2 ht', ae_of_all _ fun _ => rfl, s4 t ht'⟩
  · have ht' := Ico_subset_Icc_self ht
    have := (A.cont hΩ (by linarith) ht').add (B.cont hΩ (by linarith) ht')
    rw [add_zero] at this
    exact this.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)

end

section

variable {Ω : Set (ℝ^N)}

private theorem wt_exp {B B' : ℝ → ℝ} {c₀ : ℝ} (hB : ∀ s, HasDerivAt B (B' s) s)
    (hB' : ∀ s, c₀ ≤ B' s)
    (s r : ℝ) : c₀ * |s - r| ≤ |B s - B r| := by
  wlog h : r ≤ s generalizing s r
  · rw [abs_sub_comm s, abs_sub_comm (B s)]
    exact this r s (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 h)]
  exact (mul_sub_le_image_sub_of_le_deriv (fun x => (hB x).differentiableAt)
    (fun x => (hB x).deriv ▸ hB' x) h).trans (le_abs_self _)

/-- Chain rule for absolutely continuous functions. -/
private theorem wt_chain {B B' f ψ : ℝ → ℝ} {c₀ T : ℝ} (hc : 0 < c₀)
    (hB : ∀ s, HasDerivAt B (B' s) s)
    (hB' : ∀ s, c₀ ≤ B' s) (hψ : IntervalIntegrable (fun r => B' (f r) * ψ r) volume 0 T)
    (h : ∀ t ∈ Icc 0 T, B (f t) = B (f 0) + ∫ r in 0..t, B' (f r) * ψ r) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) : f b - f a = ∫ r in a..b, ψ r := by
  have hT := ha.trans (hab.trans hb)
  have hk := hψ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hf : AbsolutelyContinuousOnInterval f 0 T := by
    have h1 := hk.const_mul c₀⁻¹
    refine squeeze_zero' (.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg)
      (eventually_inf_principal.2 (.of_forall fun E hE => Finset.sum_le_sum fun i hi => ?_)) h1
    obtain ⟨h2, h3⟩ := hE.1 i hi
    rw [uIcc_of_le hT] at h2 h3
    have h4 := wt_exp hB hB' (f (E.2 i).1) (f (E.2 i).2)
    rw [h _ h2, h _ h3, add_sub_add_left_eq_sub] at h4
    rwa [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc),
      ← div_eq_inv_mul, le_div_iff₀' hc]
  rw [← (hf.mono (by rw [uIcc_of_le hab, uIcc_of_le hT]; exact Icc_subset_Icc ha hb)
    ).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hf.ae_differentiableAt, hψ.ae_hasDerivAt_integral,
    (measure_singleton T : volume {T} = 0) |> compl_mem_ae_iff.2] with x h1 h2 h3 h4
  rw [uIoc_of_le hab] at h4
  have h5 : x ∈ Ioo 0 T := ⟨ha.trans_lt h4.1, (h4.2.trans hb).lt_of_ne h3⟩
  have h6 : x ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self h5
  have h7 := (hB (f x)).comp x (h1 h6).hasDerivAt
  have h8 := ((h2 h6 0 left_mem_uIcc).const_add (B (f 0))).congr_of_eventuallyEq
    (f₁ := B ∘ f) (by filter_upwards [Ioo_mem_nhds h5.1 h5.2] with t ht
                        using h t (Ioo_subset_Icc_self ht))
  exact mul_left_cancel₀ (hc.trans_le (hB' _)).ne' (h7.unique h8)

private theorem wt_mono {S T : ℝ} (h : S ≤ T) : cylinder Ω S ≤ cylinder Ω T :=
  Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right h) le_rfl) le_rfl

private theorem wt_cont {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω) {T : ℝ}
    {f : ℝ × (ℝ^N) → E} (hf : ContinuousOn f (Icc 0 T ×ˢ closure Ω)) :
    MemLp f ⊤ (cylinder Ω T) := by
  have hs : Ioo 0 T ×ˢ Ω ⊆ Icc 0 T ×ˢ closure Ω := prod_mono Ioo_subset_Icc_self subset_closure
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hb.isCompact_closure).exists_bound_of_continuousOn hf
  rw [cyl_eq]
  exact memLp_top_of_bound ((hf.mono hs).aestronglyMeasurable (measurableSet_Ioo.prod hm)) C
    (ae_restrict_of_forall_mem (measurableSet_Ioo.prod hm) fun z hz => hC z (hs hz))

private theorem wt_slice {T : ℝ} {P : ℝ × (ℝ^N) → Prop} (h : ∀ᵐ z ∂cylinder Ω T, P z) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T), P (t, x) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- For almost every `x` the kernel `J (x - y)` is integrable against `g` on the cylinder. -/
private theorem wt_fub {J : (ℝ^N) → ℝ} (hJ : LocallyIntegrable J) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Ω) {T : ℝ} {g : ℝ × (ℝ^N) → ℝ} (hg : Integrable g (cylinder Ω T)) :
    ∀ᵐ x ∂volume.restrict Ω, Integrable (fun z => J (x - z.2) * g z) (cylinder Ω T) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have : SFinite (cylinder Ω T) := by rw [cyl_eq]; infer_instance
  have h1 : Integrable ((Metric.closedBall 0 (R + R)).indicator J) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (hJ.integrableOn_isCompact (isCompact_closedBall _ _))
  have h2 := ((MeasurePreserving.id (cylinder Ω T)).skew_product
    (g := fun z x => x - z.2) (μc := volume) (μd := volume) (by fun_prop)
    (.of_forall fun z => map_sub_right_eq_self volume z.2)).integrable_comp_of_integrable
    (hg.mul_prod h1)
  filter_upwards [ae_restrict_of_ae h2.prod_left_ae, ae_restrict_mem hm] with x hx hxΩ
  refine hx.congr ?_
  rw [cyl_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hm)] with z hz
  have h3 : x - z.2 ∈ Metric.closedBall 0 (R + R) := by
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 (hR hxΩ))
      (mem_closedBall_zero_iff.1 (hR hz.2)))
  simp [indicator_of_mem h3, mul_comm]

/-- the source is bounded -/
private theorem wt_src {M : Model N} (hP : Continuous M.P) (hh : Continuous M.h)
    (hb : Bornology.IsBounded M.Ω) (hm : MeasurableSet M.Ω) {S T : ℝ} (hST : S ≤ T)
    {u φ : ℝ → (ℝ^N) → ℝ} (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω T)) {m s : Fd N}
    (hφ : ContinuousOn (uncurry φ) (Icc 0 S ×ˢ closure M.Ω))
    (h1 : ContinuousOn (uncurry m.val) (Icc 0 S ×ˢ closure M.Ω))
    (h2 : ContinuousOn (uncurry s.val) (Icc 0 S ×ˢ closure M.Ω)) :
    MemLp (uncurry (src M u φ m s)) ⊤ (cylinder M.Ω S) :=
  (wt_cont hb hm ((hP.comp_continuousOn hφ).mul (h2.sub h1))).sub
    ((wt_cont hb hm (hh.comp_continuousOn hφ)).mul (hu.mono_measure (wt_mono hST)))

/-- the trace is continuous -/
private theorem wt_tr {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
    {f : α → (ℝ^N) →L[ℝ] ℝ^N} (hf : MemLp f q μ) : MemLp (fun a => tr (f a)) q μ := by
  have h := (∑ i : Fin N, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) ∘L
    (ContinuousLinearMap.apply ℝ (ℝ^N) (EuclideanSpace.single i (1 : ℝ)))).comp_memLp' hf
  refine h.ae_eq (.of_forall fun a => ?_)
  simp [tr, real_inner_comm]

end

section

/-! Completeness of `E10` and uniqueness for the linear problem. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

section wh

local notation:max "𝐞 " i:max => EuclideanSpace.single i (1 : ℝ)

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {q : ℝ≥0∞}

private theorem wh_open (hΩ : IsC2Domain Ω ρ) : IsOpen Ω ∧ Bornology.IsBounded Ω := by
  obtain ⟨_, h, hρ, rfl, _⟩ := hΩ
  exact ⟨isOpen_lt hρ.continuous continuous_const, h⟩

private theorem wh_mem (hΩ : IsC2Domain Ω ρ) {T : ℝ}
    {f : ℝ × (ℝ^N) → E} (hf : ContinuousOn f (Icc 0 T ×ˢ Ω)) {C : ℝ}
    (hC : ∀ z ∈ Icc 0 T ×ˢ Ω, ‖f z‖ ≤ C) (q : ℝ≥0∞) : MemLp f q (cylinder Ω T) := by
  have := cyl_fin hΩ T
  have hm := (measurableSet_Ioo (a := 0) (b := T)).prod (wh_open hΩ).1.measurableSet
  rw [cyl_eq'] at *
  exact .of_bound ((hf.mono (prod_mono_left Ioo_subset_Icc_self)).aestronglyMeasurable hm) C
    ((ae_restrict_iff' hm).2 (.of_forall fun z hz => hC z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩))

private theorem wh_dif (T : ℝ) (f g : Fd N) : Nm p Ω T (f.dif g) =
    eLpNorm (uncurry f.dt - uncurry g.dt) (ENNReal.ofReal p) (cylinder Ω T) +
      eLpNorm (uncurry f.hess - uncurry g.hess) (ENNReal.ofReal p) (cylinder Ω T) := by
  unfold Nm
  congr 2 <;> funext z
  · simp [Fd.dif, Fd.lin, uncurry, sub_eq_add_neg]
  · ext v
    simp [Fd.dif, Fd.lin, uncurry, sub_eq_add_neg]

private theorem wh_sub (hq : 1 ≤ q) (f g h : α → E) :
    eLpNorm (f - h) q μ ≤ eLpNorm (f - g) q μ + eLpNorm (g - h) q μ := by
  rw [← sub_add_sub_cancel f g h]
  exact eLpNorm_add_le hq

private theorem wh_self (f : α → E) : eLpNorm (f - f) q μ = 0 := by simp

private theorem wh_tri (hp1 : 1 ≤ ENNReal.ofReal p) {T : ℝ} (f g h : Fd N) :
    Nm p Ω T (f.dif h) ≤ Nm p Ω T (f.dif g) + Nm p Ω T (g.dif h) := by
  rw [wh_dif, wh_dif, wh_dif, add_add_add_comm]
  exact add_le_add (wh_sub hp1 _ _ _) (wh_sub hp1 _ _ _)

private theorem wh_comm (T : ℝ) (f g : Fd N) : Nm p Ω T (f.dif g) = Nm p Ω T (g.dif f) := by
  rw [wh_dif, wh_dif, eLpNorm_sub_comm, eLpNorm_sub_comm (uncurry f.hess)]

private theorem wh_cs [NormedSpace ℝ E] [CompleteSpace E] : CompleteSpace
    (E →L[ℝ] E) := inferInstance

private theorem wh_lim [CompleteSpace E] (hq : 1 ≤ q) {f : ℕ → α → E} (hf : ∀ n, MemLp (f n) q μ)
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ k ≥ K, ∀ l ≥ K, eLpNorm (f k - f l) q μ ≤ ε) :
    ∃ g, MemLp g q μ ∧ Tendsto (fun k => eLpNorm (f k - g) q μ) atTop (𝓝 0) := by
  have := Fact.mk hq
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (u := fun n => (hf n).toLp) <| by
    refine EMetric.cauchySeq_iff.2 fun ε h => ?_
    obtain ⟨δ, h0, hδ⟩ := exists_between h
    obtain ⟨K, hK⟩ := hc δ h0
    exact ⟨K, fun k hk l hl => by rw [Lp.edist_toLp_toLp]; exact (hK k hk l hl).trans_lt hδ⟩
  exact ⟨g, Lp.memLp g, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hf g (Lp.memLp g)).1
    (by simpa using hg)⟩

private theorem wh_unif {X : Type*} [CompleteSpace E] {S : Set X} {f : ℕ → X → E}
    (h : ∀ ε > (0 : ℝ), ∃ K, ∀ k ≥ K, ∀ l ≥ K, ∀ z ∈ S, dist (f k z) (f l z) < ε) :
    ∃ g, TendstoUniformlyOn f g atTop S :=
  have hU := Metric.uniformCauchySeqOn_iff.2 h
  ⟨fun z => limUnder atTop (f · z), hU.tendstoUniformlyOn_of_tendsto fun _ hz =>
    (hU.cauchySeq hz).tendsto_limUnder⟩

/-- `E10` is complete for the size `Nm`. -/
private theorem E10.complete (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) {a : ℕ → Fd N} (ha : ∀ k, E10 p Ω ρ T (a k))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ k ≥ K, ∀ l ≥ K, Nm p Ω T ((a k).dif (a l)) ≤ ε) :
    ∃ y, E10 p Ω ρ T y ∧ Tendsto (fun k => Nm p Ω T ((a k).dif y)) atTop (𝓝 0) := by
  have hp1 : 1 ≤ p := by linarith [N.cast_nonneg (α := ℝ)]
  have hq : 1 ≤ ENNReal.ofReal p := by simpa
  have hb k : ∃ b g', Van b ∧ Nice Ω ρ T b g' ∧ Nm p Ω T ((a k).dif b) ≤ (k : ℝ≥0∞)⁻¹ := by
    obtain ⟨-, -, c, hc, -, -, h⟩ := ha k
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 h) (k : ℝ≥0∞)⁻¹ (by simp)).exists
    obtain ⟨hv, g', hg⟩ := hc n
    exact ⟨_, g', hv, hg, (wh_comm _ _ _).trans_le hn⟩
  choose b g' hv hn hb using hb
  have ht : Tendsto (fun k => Nm p Ω T ((a k).dif (b k))) atTop (𝓝 0) :=
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero hb
  have hL k : MemLp (uncurry (b k).dt) (ENNReal.ofReal p) (cylinder Ω T) ∧
      MemLp (uncurry (b k).hess) (ENNReal.ofReal p) (cylinder Ω T) := by
    obtain ⟨C, hC⟩ := (hn k).bdd
    exact ⟨wh_mem hΩ (hn k).cdt (fun z hz => (hC _ hz.1 _ hz.2).1) _,
      wh_mem hΩ (hn k).chess (fun z hz => (hC _ hz.1 _ hz.2).2.2) _⟩
  have hbc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ k ≥ K, ∀ l ≥ K, Nm p Ω T ((b k).dif (b l)) ≤ ε := by
    intro ε hε
    have h3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
    obtain ⟨K, hK⟩ := hc _ h3
    obtain ⟨L, hL⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 ht _ h3)
    refine ⟨max K L, fun k hk l hl => ?_⟩
    rw [← ENNReal.add_thirds ε]
    refine (wh_tri hq _ (a l) _).trans (add_le_add ((wh_tri hq _ (a k) _).trans
      (add_le_add ?_ (hK k (le_of_max_le_left hk) l (le_of_max_le_left hl))))
      (hL l (le_of_max_le_right hl)))
    exact (wh_comm _ _ _).trans_le (hL k (le_of_max_le_right hk))
  have hE k : E10 p Ω ρ T (b k) :=
    ⟨(hL k).1.aestronglyMeasurable, (hL k).2.aestronglyMeasurable,
      fun _ => b k, fun _ => ⟨hv k, _, hn k⟩,
      fun _ hu => .of_forall fun _ _ _ => refl_mem_uniformity hu,
      fun _ hu => .of_forall fun _ _ _ => refl_mem_uniformity hu, by
        simp only [wh_dif, wh_self, add_zero, tendsto_const_nhds]⟩
  obtain ⟨C, κ, -, hC⟩ := emb_zero hN hΩ hp
  obtain ⟨U, hU⟩ := wh_unif (S := Icc 0 T ×ˢ closure Ω)
      (f := fun k z => (uncurry (b k).val z, uncurry (b k).grad z)) fun ε hε => by
    obtain ⟨δ, h0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt (b := ENNReal.ofReal ε)
      (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := C)) (ENNReal.ofReal_ne_top (r := T ^ κ)))
      (by simpa)
    refine (hbc δ (by simpa)).imp fun K hK k hk l hl z hz => ?_
    rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact (max_le_add_of_nonneg (abs_nonneg _) (norm_nonneg _)).trans_lt <|
      (ENNReal.ofReal_lt_ofReal_iff hε).1 <| lt_of_eq_of_lt
        (by simp [Fd.lin, uncurry, sub_eq_add_neg])
        ((hC T hT hT1 _ ((E1.ops hΩ hp1 hT).2.2.1 (hE k) (hE l) 1 (-1)) z.1 hz.1 z.2 hz.2).trans_lt
          ((mul_le_mul_right (hK k hk l hl) _).trans_lt (mul_comm (δ : ℝ≥0∞) _ ▸ hδ)))
  simp only [wh_dif] at hbc
  obtain ⟨u, hu, hut⟩ := wh_lim hq (fun k => (hL k).1) fun ε hε => (hbc ε hε).imp
    fun K h k hk l hl => le_self_add.trans (h k hk l hl)
  have := wh_cs (E := ℝ^N)
  obtain ⟨H, hH, hHt⟩ := wh_lim hq (fun k => (hL k).2) fun ε hε => (hbc ε hε).imp
    fun K h k hk l hl => le_add_self.trans (h k hk l hl)
  let y : Fd N := ⟨fun t x => (U (t, x)).1, curry u, fun t x => (U (t, x)).2, curry H⟩
  have hy : Tendsto (fun k => Nm p Ω T ((b k).dif y)) atTop (𝓝 0) := by
    have := hut.add hHt
    rw [add_zero] at this
    exact this.congr fun k => (wh_dif T (b k) y).symm
  refine ⟨y, ⟨hu.aestronglyMeasurable, hH.aestronglyMeasurable, b,
    fun k => ⟨hv k, _, hn k⟩, uniformContinuous_fst.comp_tendstoUniformlyOn hU,
    uniformContinuous_snd.comp_tendstoUniformlyOn hU, hy⟩, ?_⟩
  have := ht.add hy
  rw [add_zero] at this
  exact tendsto_nhds_bot_mono' this fun k => wh_tri hq _ _ _

private theorem wh_tr : ∃ L : ((ℝ^N) →L[ℝ] ℝ^N) →L[ℝ] ℝ, ∀ A, tr A = L A :=
  we_tr.imp fun _ h A => (h.1 A).symm

private theorem wh_trs (g : ℝ^N) (a : ℝ) (A : (ℝ^N) →L[ℝ] ℝ^N) :
    tr (a • A + (innerSL ℝ g).smulRight g) = a * tr A + ‖g‖ ^ 2 := by
  obtain ⟨L, hL⟩ := wh_tr (N := N)
  rw [hL, map_add, map_smul, ← hL, ← hL, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
  congr 1
  simp [tr, sq, EuclideanSpace.inner_single_right, inner_smul_left]

private theorem wh_smr {X : Type*} [TopologicalSpace X] [InnerProductSpace ℝ E]
    {g : X → E} {S : Set X} (h : ContinuousOn g S) :
    ContinuousOn (fun x => (innerSL ℝ (g x)).smulRight (g x)) S :=
  (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp_continuousOn
    (((innerSL ℝ).continuous.comp_continuousOn h).prodMk h)

private theorem wh_smn [InnerProductSpace ℝ E] {g : E} {a A C : ℝ} {H : E →L[ℝ] E}
    (h : ‖a‖ ≤ A ∧ ‖g‖ ≤ A) (hH : ‖H‖ ≤ C) :
    ‖a • H + (innerSL ℝ g).smulRight g‖ ≤ A * C + A * A := by
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul]
    exact mul_le_mul h.1 hH (norm_nonneg _) ((norm_nonneg _).trans h.1)
  · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact mul_self_le_mul_self (norm_nonneg _) h.2

private theorem wh_prod {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = 0) :
    ∀ᵐ z ∂μ.prod ν, f z = 0 := by
  refine ((lintegral_eq_zero_iff' hf.eNorm).1 ((lintegral_prod _ hf.eNorm).trans
    ((lintegral_congr_ae (h.mono fun t ht => (lintegral_congr_ae (ht.mono fun x hx => ?_)).trans
      lintegral_zero)).trans lintegral_zero))).mono fun z hz => eNorm_eq_zero.1 hz
  simp only [hx, eNorm_zero]

private theorem wh_z {f : α → E} (h : ∀ᵐ x ∂μ, f x = 0) : eLpNorm f q μ = 0 :=
  eLpNorm_eq_zero_of_ae_zero h

private theorem wh_bas {A : (ℝ^N) →L[ℝ] ℝ^N} (h : ∀ i j, ⟪A 𝐞 i, 𝐞 j⟫ = 0) : A = 0 := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin N) ℝ).toBasis.ext fun i => ?_)
  ext j
  simpa [EuclideanSpace.inner_single_right] using h i j

private theorem wh_ae (hΩ : IsC2Domain Ω ρ) (T : ℝ) : ∀ᵐ z ∂cylinder Ω T, z ∈ Ioo 0 T ×ˢ Ω := by
  rw [cyl_eq']
  exact ae_restrict_mem (measurableSet_Ioo.prod (wh_open hΩ).1.measurableSet)

private theorem wh_swap {T : ℝ} {P : ℝ × (ℝ^N) → Prop} (h : ∀ᵐ z ∂cylinder Ω T, P z) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ᵐ t ∂volume.restrict (Ioo 0 T), P (t, x) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

private theorem wh_ext (hΩ : IsC2Domain Ω ρ) {T : ℝ} (hT : 0 < T)
    {f : ℝ × (ℝ^N) → E} (hf : ContinuousOn f (Icc 0 T ×ˢ closure Ω))
    (h : ∀ᵐ z ∂cylinder Ω T, f z = 0) : ∀ z ∈ Icc 0 T ×ˢ closure Ω, f z = 0 := by
  rw [cyl_eq'] at h
  have hs : Ioo 0 T ×ˢ Ω ⊆ Icc 0 T ×ˢ closure Ω := prod_mono Ioo_subset_Icc_self subset_closure
  exact (Measure.eqOn_open_of_ae_eq (g := fun _ => 0) h (isOpen_Ioo.prod (wh_open hΩ).1)
    (hf.mono hs) continuousOn_const).of_subset_closure hf continuousOn_const hs
      (by rw [closure_prod_eq, closure_Ioo hT.ne])

private theorem wh_ibp {T : ℝ} (hT : 0 ≤ T) {v f : ℝ → ℝ} (h : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
    IntervalIntegrable f volume a b ∧ v b - v a = ∫ r in a..b, f r) (h0 : v 0 = 0) :
    ∫ t in Ioo 0 T, v t * f t = v T ^ 2 / 2 := by
  have hf := (h 0 T le_rfl hT le_rfl).1
  have hv {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ r in 0..t, f r = v t := by
    rw [← (h 0 t le_rfl ht.1 ht.2).2, h0, sub_zero]
  have hA := hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have h1 := hA.integral_deriv_mul_eq_sub hA
  beta_reduce at h1
  rw [hv ⟨hT, le_rfl⟩, intervalIntegral.integral_same,
    intervalIntegral.integral_congr_ae (g := fun t => 2 * (v t * f t)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo] at h1
  · linarith
  · filter_upwards [hf.ae_hasDerivAt_integral] with t ht hm
    have hm' := uIoc_subset_uIcc hm
    rw [(ht hm' 0 (by simp)).deriv, hv (by rwa [uIcc_of_le hT] at hm')]
    ring

/-- The integrand of the energy identity. -/
private noncomputable def wh_F (y : Fd N) (z : ℝ × ℝ^N) : ℝ :=
  y.val z.1 z.2 * tr (y.hess z.1 z.2) + ‖y.grad z.1 z.2‖ ^ 2

private theorem wh_int (hΩ : IsC2Domain Ω ρ) {T : ℝ} {y : Fd N}
    (cv : ContinuousOn (uncurry y.val) (Icc 0 T ×ˢ closure Ω))
    (cg : ContinuousOn (uncurry y.grad) (Icc 0 T ×ˢ closure Ω))
    (hH : Integrable (uncurry y.hess) (cylinder Ω T)) : ∃ A : ℝ,
    (∀ z ∈ Icc 0 T ×ˢ closure Ω, ‖uncurry y.val z‖ ≤ A ∧ ‖uncurry y.grad z‖ ≤ A) ∧
    Integrable (fun z : ℝ × ℝ^N => y.val z.1 z.2 * tr (y.hess z.1 z.2)) (cylinder Ω T) ∧
    Integrable (fun z : ℝ × ℝ^N => ‖y.grad z.1 z.2‖ ^ 2) (cylinder Ω T) := by
  obtain ⟨L, hL⟩ := wh_tr (N := N)
  obtain ⟨A, hA⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (wh_open hΩ).2.isCompact_closure).exists_bound_of_continuousOn (cv.prodMk cg)
  simp only [norm_prod_le_iff] at hA
  have hs : Icc 0 T ×ˢ Ω ⊆ Icc 0 T ×ˢ closure Ω := prod_mono_right subset_closure
  refine ⟨A, hA, ?_, (wh_mem hΩ (cg.mono hs) (fun z hz => (hA z (hs hz)).2)
    (2 : ℕ)).integrable_norm_pow two_ne_zero⟩
  simp only [hL]
  exact (L.integrable_comp hH).bdd_mul (wh_mem hΩ (cv.mono hs)
    (fun z hz => (hA z (hs hz)).1) 1).aestronglyMeasurable
    ((wh_ae hΩ T).mono fun z hz => (hA z (hs ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)).1)

private theorem wh_nice (hΩ : IsC2Domain Ω ρ) {T : ℝ} {y : Fd N} {g' : ℝ → (ℝ^N) → ℝ^N}
    (h : Nice Ω ρ T y g') : Integrable (uncurry y.hess) (cylinder Ω T) ∧
      Integrable (wh_F y) (cylinder Ω T) ∧ ∫ z, wh_F y z ∂cylinder Ω T = 0 := by
  obtain ⟨C, hC⟩ := h.bdd
  have hH := memLp_one_iff_integrable.1 (wh_mem hΩ h.chess (fun z hz => (hC _ hz.1 _ hz.2).2.2) 1)
  obtain ⟨A, hA, h1, h2⟩ := wh_int hΩ h.cval h.cgrad hH
  have hi : Integrable (wh_F y) (cylinder Ω T) := h1.add h2
  refine ⟨hH, hi, (integral_prod _ hi).trans (setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_)⟩
  replace ht := Ioo_subset_Icc_self ht
  have sl {F : Type} [TopologicalSpace F] {f : ℝ → (ℝ^N) → F} {S : Set (ℝ^N)}
      (h : ContinuousOn (uncurry f) (Icc 0 T ×ˢ S)) : ContinuousOn (f t) S :=
    h.comp (Continuous.prodMk_right t).continuousOn fun x hx => ⟨ht, hx⟩
  simpa only [wh_trs, wh_F] using green_zero hΩ (G := fun x => y.val t x • y.grad t x)
    ((sl h.cval).smul (sl h.cgrad)) (fun x hx => (h.dval t ht x hx).fun_smul (h.dgrad t ht x hx))
    ((((sl h.cval).mono subset_closure).smul (sl h.chess)).add
      (wh_smr ((sl h.cgrad).mono subset_closure)))
    (fun x hx => wh_smn (hA (t, x) ⟨ht, subset_closure hx⟩) (hC t ht x hx).2.2)
    fun x hx => by rw [map_smul, h.neu t ht x hx, smul_zero]

private theorem wh_l1 [IsFiniteMeasure μ] {f : ℕ → α → E} (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hp1 : 1 < p)
    (h : Tendsto (fun k => eLpNorm (f k) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ‖f k z‖ ∂μ) atTop (𝓝 0) := by
  have hc : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one, sub_nonneg]
    exact one_div_le_one_div_of_le one_pos hp1.le
  have hm := ENNReal.Tendsto.mul_const h (.inr (ENNReal.rpow_ne_top_of_nonneg hc
    (measure_ne_top μ univ)))
  rw [zero_mul] at hm
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_nhds_bot_mono' hm fun k =>
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by simpa using hp1.le) (hf k))).congr fun k => ?_
  rw [integral_norm_eq_lintegral_eNorm (hf k), comp_apply, eLpNorm_one_eq_lintegral_eNorm (hf k)]

private theorem wh_pt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] ℝ) {v w A ε : ℝ} {g g' : E} (h h' : F) (hε : ε ≤ 1) (e1 : ‖v - w‖ ≤ ε)
    (e2 : ‖g - g'‖ ≤ ε) (e3 : ‖v‖ ≤ A ∧ ‖g‖ ≤ A) :
    ‖v * L h + ‖g‖ ^ 2 - (w * L h' + ‖g'‖ ^ 2)‖ ≤
      ε * ‖L‖ * ‖h‖ + (A + 1) * ‖L‖ * ‖h' - h‖ + ε * (2 * A + 1) := by
  have e5 : ‖w‖ ≤ A + 1 := by linarith [norm_le_norm_add_norm_sub v w, e3.1]
  have e6 := (abs_norm_sub_norm_le g g').trans e2
  rw [show v * L h + ‖g‖ ^ 2 - (w * L h' + ‖g'‖ ^ 2) = (v - w) * L h - w * L (h' - h) +
    (‖g‖ - ‖g'‖) * (‖g‖ + ‖g'‖) by rw [map_sub]; ring, mul_assoc, mul_assoc]
  refine norm_add_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le e1 (L.le_opNorm h))
    (norm_mul_le_of_le e5 (L.le_opNorm _))) (norm_mul_le_of_le e6 ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  linarith [(abs_le.1 e6).1, e3.2]

private theorem wh_lim1 (hΩ : IsC2Domain Ω ρ) (hp1 : 1 < p) {T : ℝ} (hT : 0 < T) {y : Fd N}
    (h : E1 p Ω ρ T y) : ∫ z, wh_F y z ∂cylinder Ω T = 0 := by
  obtain ⟨cv, cg, -, -, -, hH, -, -⟩ := E1.props hΩ hp1 hT h
  obtain ⟨-, -, a, ha, hv, hg, hN⟩ := h
  have := cyl_fin hΩ T
  obtain ⟨L, hL⟩ := wh_tr (N := N)
  replace hH := hH.integrable (by simpa using hp1.le)
  obtain ⟨A, hA, hV, hG⟩ := wh_int hΩ cv cg hH
  have hY : Integrable (wh_F y) (cylinder Ω T) := hV.add hG
  have hD k : Integrable (uncurry (a k).hess - uncurry y.hess) (cylinder Ω T) :=
    let ⟨_, hn⟩ := (ha k).2
    (wh_nice hΩ hn).1.sub hH
  have hJ := wh_l1 (fun k => (hD k).aestronglyMeasurable) hp1
    (tendsto_nhds_bot_mono' hN fun k => le_add_self.trans_eq (wh_dif T (a k) y).symm)
  refine norm_le_zero_iff.1 (ge_of_tendsto (x := 𝓝[>] 0) (((continuous_mul_const
    (‖L‖ * ∫ z, ‖uncurry y.hess z‖ ∂cylinder Ω T + (A + 1) * ‖L‖ + (2 * A + 1) *
      (cylinder Ω T).real univ)).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds) ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
  obtain ⟨k, h1, h2, h3⟩ := ((Metric.tendstoUniformlyOn_iff.1 hv ε hε.1).and
    ((Metric.tendstoUniformlyOn_iff.1 hg ε hε.1).and (hJ.eventually_lt_const hε.1))).exists
  obtain ⟨g', hn⟩ := (ha k).2
  obtain ⟨-, hi, h0⟩ := wh_nice hΩ hn
  rw [← sub_zero (∫ z, wh_F y z ∂cylinder Ω T), ← h0, ← integral_sub hY hi]
  have i1 := hH.norm.const_mul (ε * ‖L‖)
  have i2 := (hD k).norm.const_mul ((A + 1) * ‖L‖)
  have i3 : Integrable (fun z => ε * ‖L‖ * ‖uncurry y.hess z‖ + (A + 1) * ‖L‖ *
    ‖(uncurry (a k).hess - uncurry y.hess) z‖) (cylinder Ω T) := i1.add i2
  refine (norm_integral_le_of_norm_le (i3.add (integrable_const (ε * (2 * A + 1))))
    ((wh_ae hΩ T).mono fun z hz => ?_)).trans ?_
  · replace hz := prod_mono Ioo_subset_Icc_self subset_closure hz
    simp only [wh_F, hL]
    exact wh_pt L _ _ hε.2 (h1 z hz).le ((dist_eq_norm _ _).symm.trans_le (h2 z hz).le) (hA z hz)
  · simp only [Pi.add_apply]
    rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const, smul_eq_mul]
    have := (norm_nonneg _).trans (hA (0, _) ⟨⟨le_rfl, hT.le⟩, subset_closure hΩ.1.1.some_mem⟩).1
    nlinarith [mul_le_mul_of_nonneg_left h3.le (show 0 ≤ (A + 1) * ‖L‖ by positivity)]

/-- Uniqueness for the linear problem. -/
private theorem lin_unique (hΩ : IsC2Domain Ω ρ) (hp2 : 2 < p) {T : ℝ} (hT : 0 < T) {y : Fd N}
    (h : E1 p Ω ρ T y) (h0 : ∀ x ∈ closure Ω, y.val 0 x = 0 ∧ y.grad 0 x = 0)
    {b : (ℝ^N) → ℝ} (hb : ∀ x ∈ Ω, 0 < b x)
    (he : ∀ᵐ z ∂cylinder Ω T, y.dt z.1 z.2 = b z.2 * tr (y.hess z.1 z.2)) :
    Nm p Ω T y = 0 ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, y.val t x = 0 ∧ y.grad t x = 0 := by
  have hp1 : 1 < p := by linarith
  obtain ⟨cv, cg, -, -, -, hH, hinc, hw⟩ := E1.props hΩ hp1 hT h
  have hI := wh_lim1 hΩ hp1 hT h
  have := cyl_fin hΩ T
  obtain ⟨-, -, hV, hG⟩ := wh_int hΩ cv cg (hH.integrable (by simpa using hp1.le))
  have ho := (wh_open hΩ).1
  have hpos : 0 ≤ ∫ z : ℝ × ℝ^N, y.val z.1 z.2 * tr (y.hess z.1 z.2) ∂cylinder Ω T := by
    refine (integral_nonneg_of_ae ?_).trans_eq (integral_prod_symm _ hV).symm
    filter_upwards [wh_swap he, hinc, ae_restrict_mem ho.measurableSet] with x h1 h2 hx
    have h3 : ∫ t in Ioo 0 T, y.val t x * y.dt t x =
        b x * ∫ t in Ioo 0 T, y.val t x * tr (y.hess t x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (h1.mono fun t ht => by simp only [ht]; ring)
    rw [wh_ibp hT.le h2 (h0 x (subset_closure hx)).1] at h3
    exact (mul_nonneg_iff_of_pos_left (hb x hx)).1 (h3 ▸ by positivity)
  have hg : ∀ z ∈ Icc 0 T ×ˢ closure Ω, uncurry y.grad z = 0 := by
    refine wh_ext hΩ hT cg ?_
    have h1 : ∫ z : ℝ × ℝ^N, ‖y.grad z.1 z.2‖ ^ 2 ∂cylinder Ω T = 0 := by
      have := (integral_add hV hG).symm.trans hI
      exact le_antisymm (by linarith) (integral_nonneg fun _ => by positivity)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hG).1 h1] with z hz
    simpa [uncurry] using hz
  have hh : ∀ᵐ z ∂cylinder Ω T, uncurry y.hess z = 0 := by
    refine wh_prod hH.aestronglyMeasurable ?_
    filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t ⟨_, hw, _⟩ ht
    have h2 (i j : Fin N) : ∀ᵐ x ∂volume.restrict Ω, ⟪y.hess t x 𝐞 i, 𝐞 j⟫ = 0 := by
      filter_upwards [ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume.restrict Ω)
        (f := fun x => ⟪y.hess t x 𝐞 i, 𝐞 j⟫) (fun x hx =>
          let ⟨s, hs, hi⟩ := (hw 𝐞 i).2.1 x hx
          ⟨s, hs, (Integrable.inner_const (𝕜 := ℝ) hi 𝐞 j).mono_measure
            (Measure.restrict_mono_measure Measure.restrict_le_self s)⟩) fun ψ h1 h2 h3 => by
        have h4 := (hw 𝐞 i).2.2 ψ ⟨h1, h2⟩ h3 𝐞 j
        rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
          simp only [show y.grad t x = 0 from hg (t, x) ⟨Ioo_subset_Icc_self ht,
            subset_closure hx⟩, inner_zero_left, zero_mul], zero_eq_neg] at h4
        exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans h4,
        ae_restrict_mem ho.measurableSet] with x h hx using h hx
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h2 i)] with x hx using wh_bas hx
  have hd : ∀ᵐ z ∂cylinder Ω T, uncurry y.dt z = 0 := by
    filter_upwards [he, hh] with z h1 h2
    exact h1.trans (by rw [show y.hess z.1 z.2 = 0 from h2]; simp [tr])
  have hv : ∀ z ∈ Icc 0 T ×ˢ closure Ω, uncurry y.val z = 0 := by
    refine wh_ext hΩ hT cv ?_
    have h1 : ∀ᵐ x ∂volume.restrict Ω, ∀ t ∈ Icc 0 T, y.val t x = 0 := by
      filter_upwards [wh_swap hd, hinc, ae_restrict_mem ho.measurableSet] with x h1 h2 hx t ht
      have h3 := (h2 0 t le_rfl ht.1 ht.2).2
      rw [(h0 x (subset_closure hx)).1, sub_zero] at h3
      rw [h3]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioc] at h1
      refine intervalIntegral.integral_zero_ae (h1.mono fun r hr hm => hr ?_)
      rw [uIoc_of_le ht.1] at hm
      exact ⟨hm.1, hm.2.trans ht.2⟩
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h1, wh_ae hΩ T] with z h1 h2
    exact h1 _ (Ioo_subset_Icc_self h2.1)
  refine ⟨?_, fun t ht x hx => ⟨hv (t, x) ⟨ht, hx⟩, hg (t, x) ⟨ht, hx⟩⟩⟩
  rw [Nm, wh_z hd, wh_z hh, add_zero]

end wh

end

section

/-! Heat potentials. -/

variable {p : ℝ}

local notation "waₑ" i:max => ((0 : ℝ), (EuclideanSpace.single i 1 : ℝ^N))

private theorem wa_exp {b : ℝ} (hb : 0 < b) : Integrable fun u : ℝ^N => Real.exp (-b * ‖u‖ ^ 2) :=
  Integrable.of_integral_ne_zero (by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]; positivity)

private theorem wa_hk1 (u : ℝ^N) :
    hk 1 u = (4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-(1 / 4) * ‖u‖ ^ 2) := by
  simp only [hk, one_pos, ite_true, mul_one]
  congr 2; ring

private theorem wa_hk1_int : Integrable fun u : ℝ^N => hk 1 u := by
  simp only [wa_hk1]; exact (wa_exp (by norm_num)).const_mul _

private theorem wa_hk1_one : ∫ u : ℝ^N, hk 1 u = 1 := by
  simp only [wa_hk1]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
    finrank_euclideanSpace_fin, show Real.pi / (1 / 4) = 4 * Real.pi by ring,
    ← Real.rpow_add (by positivity)]
  ring_nf; simp

private theorem wa_hk1_smooth : ContDiff ℝ ∞ fun u : ℝ^N => hk 1 u := by
  simp only [wa_hk1]
  exact contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

private theorem wa_hk1_int' : Integrable fun u : ℝ^N => ‖u‖ * hk 1 u := by
  refine (((wa_exp (N := N) (b := 1 / 8) (by norm_num)).const_mul 2).const_mul
    ((4 * Real.pi) ^ (-(N : ℝ) / 2))).mono'
    (continuous_norm.mul wa_hk1_smooth.continuous).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hk_nonneg 1 u)), wa_hk1, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show -(1 / 4) * ‖u‖ ^ 2 = -(1 / 8) * ‖u‖ ^ 2 + -(1 / 8) * ‖u‖ ^ 2 by ring, Real.exp_add,
    ← mul_assoc]
  gcongr
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (1 / 8 * ‖u‖ ^ 2), sq_nonneg (‖u‖ / 2 - 1)]

private theorem wa_hk1_fderiv (u v : ℝ^N) :
    fderiv ℝ (fun u : ℝ^N => hk 1 u) u v = -(⟪u, v⟫ / 2 * hk 1 u) := by
  have h := (((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (-(1 / 4))).exp).const_mul
    ((4 * Real.pi) ^ (-(N : ℝ) / 2))
  simp only [wa_hk1]
  rw [h.fderiv]
  simp; ring

private theorem wa_scale {s : ℝ} (hs : 0 < s) (u : ℝ^N) : (√s) ^ N * hk s (√s • u) = hk 1 u := by
  have h1 : (√s) ^ N * s ^ (-(N : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    ring_nf; simp
  rw [wa_hk1, hk, ite_eq_left hs, Real.mul_rpow (by positivity) hs.le, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg s), Real.sq_sqrt hs.le,
    show -(s * ‖u‖ ^ 2) / (4 * s) = -(1 / 4) * ‖u‖ ^ 2 by field_simp]
  linear_combination (4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-(1 / 4) * ‖u‖ ^ 2) * h1

private theorem wa_subst {s : ℝ} (hs : 0 < s) (h : (ℝ^N) → ℝ) :
    ∫ y, hk s y * h y = ∫ u, hk 1 u * h (√s • u) := by
  have hs' : 0 < √s ^ N := pow_pos (Real.sqrt_pos.2 hs) N
  have := Measure.integral_comp_smul (μ := volume) (fun y => hk s y * h y) (√s)
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 hs'), smul_eq_mul,
    eq_inv_mul_iff_mul_eq₀ hs'.ne', ← integral_const_mul] at this
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [← wa_scale hs u]; ring

private theorem wa_meas : Measurable fun w : ℝ × ℝ^N => hk w.1 w.2 := by
  unfold hk
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  fun_prop

private theorem wa_loc : LocallyIntegrable fun w : ℝ × ℝ^N => hk w.1 w.2 := by
  intro z
  have ho : IsOpen (Ioo (-(|z.1| + 1)) (|z.1| + 1) ×ˢ (univ : Set (ℝ^N))) :=
    isOpen_Ioo.prod isOpen_univ
  refine ⟨_, ho.mem_nhds ⟨abs_lt.1 (by linarith), trivial⟩, ?_⟩
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    integrable_prod_iff wa_meas.aestronglyMeasurable]
  have key (t : ℝ) : Integrable (fun x : ℝ^N => hk t x) ∧ ‖∫ x : ℝ^N, ‖hk t x‖‖ ≤ 1 := by
    by_cases ht : 0 < t
    · constructor
      · refine (integrable_comp_smul_iff volume _ (Real.sqrt_pos.2 ht).ne').1 ?_
        refine (wa_hk1_int.const_mul ((√t ^ N)⁻¹)).congr (ae_of_all _ fun u => ?_)
        have : √t ^ N ≠ 0 := (pow_pos (Real.sqrt_pos.2 ht) N).ne'
        simp only [← wa_scale ht u]; field_simp
      · have := wa_subst ht (fun _ : ℝ^N => 1)
        simp only [mul_one, wa_hk1_one] at this
        simp [Real.norm_of_nonneg (hk_nonneg _ _), this]
    · simp [hk, ht]
  exact ⟨ae_of_all _ fun t => (key t).1, (integrable_const (1 : ℝ)).mono'
    wa_meas.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun t => (key t).2)⟩

/-- the directional derivative -/
private noncomputable def wa_d (v : ℝ × ℝ^N) (f : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) : ℝ := fderiv ℝ f z v

variable {f : ℝ × (ℝ^N) → ℝ}

private theorem wa_d_smooth (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ^N) : ContDiff ℝ ∞ (wa_d v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem wa_d_supp (hc : HasCompactSupport f) (v : ℝ × ℝ^N) : HasCompactSupport (wa_d v f) :=
  hc.fderiv_apply ℝ v

private theorem wa_gx {v : ℝ × (ℝ^N) → ℝ} (hv : ContDiff ℝ ∞ v) (z : ℝ × ℝ^N) (a : ℝ^N) :
    ⟪gx v z, a⟫ = wa_d (0, a) v z := by
  have h := HasFDerivAt.comp (g := v) (f := fun x => (z.1, x)) z.2
    (hv.differentiable (by simp) z).hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
  rw [gx, gradient, InnerProductSpace.toDual_symm_apply]
  exact congrArg (· a) h.fderiv

private theorem wa_gx_smooth {v : ℝ × (ℝ^N) → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (gx v) := by
  have : gx v = fun z => (InnerProductSpace.toDual ℝ (ℝ^N)).symm
      ((fderiv ℝ v z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^N))) := by
    funext z
    refine ext_inner_right ℝ fun a => ?_
    rw [wa_gx hv, InnerProductSpace.toDual_symm_apply]; simp [wa_d]
  rw [this]
  exact (LinearIsometryEquiv.contDiff _).comp ((hv.fderiv_right (by simp)).clm_comp contDiff_const)

private theorem wa_hx {v : ℝ × (ℝ^N) → ℝ} (hv : ContDiff ℝ ∞ v) (z : ℝ × ℝ^N) (a b : ℝ^N) :
    ⟪hx v z a, b⟫ = wa_d (0, a) (wa_d (0, b) v) z := by
  have h1 : ContDiff ℝ ∞ fun x => gx v (z.1, x) :=
    (wa_gx_smooth hv).comp (contDiff_const.prodMk contDiff_id)
  have h2 := ((h1.differentiable (by simp) z.2).hasFDerivAt.inner ℝ (hasFDerivAt_const b z.2))
  have h3 := HasFDerivAt.comp (g := wa_d (0, b) v) (f := fun x => (z.1, x)) z.2
    ((wa_d_smooth hv (0, b)).differentiable (by simp) z).hasFDerivAt
    (hasFDerivAt_prodMk_right z.1 z.2)
  have h4 : (fun x => ⟪gx v (z.1, x), b⟫) = wa_d (0, b) v ∘ fun x => (z.1, x) := by
    funext x; exact wa_gx hv _ _
  rw [h4] at h2
  simpa [hx, wa_d] using congrArg (· a) (h2.unique h3)

/-- the operator `Δ - ∂ₜ` -/
private noncomputable def wa_L (f : ℝ × (ℝ^N) → ℝ) (z : ℝ × ℝ^N) : ℝ :=
  ∑ i, wa_d (waₑ i) (wa_d (waₑ i) f) z - wa_d (1, 0) f z

section

variable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
include hf hc

private theorem wa_int (z : ℝ × ℝ^N) : Integrable fun w : ℝ × ℝ^N => hk w.1 w.2 * f (z - w) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) wa_loc hf.continuous z

private theorem wa_smooth : ContDiff ℝ ∞ (hp f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) wa_loc hf

private theorem wa_comm (v : ℝ × ℝ^N) : wa_d v (hp f) = hp (wa_d v f) := by
  have : (volume : Measure (ℝ × ℝ^N)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  funext z
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (wa_loc (N := N)) (hf.of_le (by simp)) z
  have h2 := convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) (wa_loc (N := N))
    (hc.fderiv ℝ) (hf.continuous_fderiv (by simp)) z v
  exact (congrArg (· v) h.fderiv).trans h2

private theorem wa_int1 (z : ℝ × ℝ^N) (s : ℝ) (v : ℝ^N) :
    Integrable (fun u : ℝ^N => hk 1 u * f (z - (s, √s • u))) ∧
      Integrable fun u : ℝ^N => ⟪u, v⟫ / 2 * hk 1 u * f (z - (s, √s • u)) := by
  have hm : AEStronglyMeasurable fun u : ℝ^N => f (z - (s, √s • u)) :=
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  have hb := ae_of_all volume fun u : ℝ^N => hM (z - (s, √s • u))
  refine ⟨wa_hk1_int.mul_bdd hm hb, Integrable.mul_bdd (c := M) ?_ hm hb⟩
  refine (wa_hk1_int'.const_mul ‖v‖).mono' (Continuous.aestronglyMeasurable
    (((continuous_id.inner continuous_const).div_const 2).mul wa_hk1_smooth.continuous))
    (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_of_nonneg (hk_nonneg 1 u), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hk_nonneg 1 u)
  rw [norm_div, Real.norm_two]
  nlinarith [norm_inner_le_norm (𝕜 := ℝ) u v, norm_nonneg (⟪u, v⟫ : ℝ)]

private theorem wa_parts (z : ℝ × ℝ^N) (s : ℝ) (v : ℝ^N) :
    ∫ u : ℝ^N, ⟪u, v⟫ / 2 * hk 1 u * f (z - (s, √s • u)) =
      -√s * ∫ u : ℝ^N, hk 1 u * wa_d (0, v) f (z - (s, √s • u)) := by
  have hP : ContDiff ℝ ∞ fun u : ℝ^N => z - (s, √s • u) := by fun_prop
  have hd (u : ℝ^N) : fderiv ℝ (fun u : ℝ^N => f (z - (s, √s • u))) u v =
      -√s * wa_d (0, v) f (z - (s, √s • u)) := by
    have h1 : HasFDerivAt (fun u : ℝ^N => z - (s, √s • u))
        (-(ContinuousLinearMap.inr ℝ ℝ (ℝ^N) ∘L (√s • ContinuousLinearMap.id ℝ (ℝ^N)))) u :=
      ((hasFDerivAt_prodMk_right s _).comp u ((hasFDerivAt_id u).const_smul √s)).const_sub z
    have h2 := HasFDerivAt.comp (g := f) u (hf.differentiable (by simp) _).hasFDerivAt h1
    have h3 := congrArg (· v) h2.fderiv
    have h4 : (-(0, √s • v) : ℝ × ℝ^N) = (-√s) • (0, v) := by simp
    simp only [Function.comp_def] at h3
    rw [h3, wa_d, ← smul_eq_mul, ← map_smul, ← h4]
    rfl
  have i1 := wa_int1 hf hc z s v
  have i2 := (wa_int1 (wa_d_smooth hf (0, v)) (wa_d_supp hc _) z s v).1
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun u : ℝ^N => hk 1 u) (g := fun u => f (z - (s, √s • u)))
    (by simpa only [wa_hk1_fderiv, neg_mul] using! i1.2.neg)
    (by simpa only [hd, mul_left_comm] using! i2.const_mul (-√s)) i1.1
    (fun u _ => (wa_hk1_smooth.differentiable (by simp)) u)
    (fun u _ => ((hf.comp hP).differentiable (by simp)) u)
  simp only [wa_hk1_fderiv, neg_mul, integral_neg, neg_neg] at this
  rw [← this, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [hd]; ring

private theorem wa_rep (z : ℝ × ℝ^N) :
    hp f z = ∫ s in Ioi (0 : ℝ), ∫ u : ℝ^N, hk 1 u * f (z - (s, √s • u)) := by
  have h := wa_int hf hc z
  rw [Measure.volume_eq_prod] at h
  rw [hp, Measure.volume_eq_prod, integral_prod _ h,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))]
  · exact setIntegral_congr_fun measurableSet_Ioi fun s hs => wa_subst hs fun y => f (z - (s, y))
  · intro s hs
    simp only [mem_Ioi] at hs
    simp [hk, hs]

private theorem wa_deriv (z : ℝ × ℝ^N) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => ∫ u : ℝ^N, hk 1 u * f (z - (s, √s • u)))
      (∫ u : ℝ^N, hk 1 u * wa_L f (z - (s, √s • u))) s := by
  have hP (s : ℝ) : Continuous fun u : ℝ^N => z - (s, √s • u) := by fun_prop
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hM0 := (norm_nonneg _).trans (hM 0)
  let F' : ℝ → (ℝ^N) → ℝ := fun s u =>
    hk 1 u * fderiv ℝ f (z - (s, √s • u)) (-(1, (1 / (2 * √s)) • u))
  have hF' (s : ℝ) : Continuous (F' s) := wa_hk1_smooth.continuous.mul
    (((hf.continuous_fderiv (by simp)).comp (hP s)).clm_apply (by fun_prop))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s u => hk 1 u * f (z - (s, √s • u))) (F' := F') (x₀ := s) (s := Ioi (s / 4))
    (bound := fun u => M * (hk 1 u + 1 / √s * (‖u‖ * hk 1 u)))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun s =>
      (wa_hk1_smooth.continuous.mul (hf.continuous.comp (hP s))).aestronglyMeasurable)
    (wa_int1 hf hc z s 0).1 (hF' s).aestronglyMeasurable
    (ae_of_all _ fun u r hr => ?_)
    ((wa_hk1_int.add (wa_hk1_int'.const_mul _)).const_mul M) (ae_of_all _ fun u r hr => ?_)
  · convert key.2 using 1
    have hS (i : Fin N) := wa_d_smooth hf (waₑ i)
    have hC (i : Fin N) := wa_d_supp hc (waₑ i)
    have hI (i : Fin N) := wa_parts (hS i) (hC i) z s (EuclideanSpace.single i 1)
    have e (u : ℝ^N) : F' s u = -(hk 1 u * wa_d (1, 0) f (z - (s, √s • u))) +
        ∑ i, -(1 / √s) * (⟪u, EuclideanSpace.single i 1⟫ / 2 * hk 1 u *
          wa_d (waₑ i) f (z - (s, √s • u))) := by
      have h0 : (-(1, (1 / (2 * √s)) • u) : ℝ × ℝ^N) =
          -(1, 0) + ∑ i, (-(1 / (2 * √s)) * u i) • (waₑ i) := by
        refine Prod.ext (by simp [Prod.fst_sum]) (PiLp.ext fun j => ?_)
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      simp only [F']
      rw [h0]
      simp only [map_add, map_neg, map_sum, map_smul, mul_add, Finset.mul_sum, wa_d]
      refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun i _ => ?_)
      simp [EuclideanSpace.inner_single_right]; ring
    have b v := wa_int1 (wa_d_smooth hf v) (wa_d_supp hc v) z s
    have b' i := (wa_int1 (wa_d_smooth (hS i) (waₑ i)) (wa_d_supp (hC i) _) z s 0).1
    symm
    simp only [e, wa_L, mul_sub, Finset.mul_sum]
    rw [integral_add (b _ 0).1.fun_neg (integrable_finsetSum _ fun i _ => (b _ _).2.const_mul _),
      integral_finsetSum _ fun i _ => (b _ _).2.const_mul _,
      integral_sub (integrable_finsetSum _ fun i _ => b' i) (b _ 0).1,
      integral_finsetSum _ fun i _ => b' i, integral_neg, neg_add_eq_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, hI]
    have := (Real.sqrt_pos.2 hs).ne'
    field_simp
  · rw [mem_Ioi] at hr
    have hr' : 1 / (2 * √r) ≤ 1 / √s := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 hs) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    rw [norm_mul, Real.norm_of_nonneg (hk_nonneg 1 u)]
    have h1 : ‖(-(1, (1 / (2 * √r)) • u) : ℝ × ℝ^N)‖ ≤ 1 + 1 / √s * ‖u‖ := by
      rw [norm_neg, Prod.norm_mk, norm_one, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : 0 ≤ 1 / √s * ‖u‖ := by positivity
      refine max_le (by linarith) ?_
      have := mul_le_mul_of_nonneg_right hr' (norm_nonneg u)
      linarith
    have h2 := ((fderiv ℝ f (z - (r, √r • u))).le_opNorm (-(1, (1 / (2 * √r)) • u))).trans
      (mul_le_mul (hM _) h1 (norm_nonneg _) hM0)
    exact (mul_le_mul_of_nonneg_left h2 (hk_nonneg 1 u)).trans_eq (by ring)
  · have hr0 : 0 < r := by linarith [mem_Ioi.1 hr]
    have h1 : HasDerivAt (fun r : ℝ => z - (r, √r • u)) (-(1, (1 / (2 * √r)) • u)) r :=
      ((hasDerivAt_id r).prodMk ((Real.hasDerivAt_sqrt hr0.ne').smul_const u)).const_sub z
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h1).const_mul _

private theorem wa_heat (z : ℝ × ℝ^N) :
    hp (wa_d (1, 0) f) z = ∑ i, hp (wa_d (waₑ i) (wa_d (waₑ i) f)) z + f z := by
  have hS (i : Fin N) := wa_d_smooth hf (waₑ i)
  have hC (i : Fin N) := wa_d_supp hc (waₑ i)
  have h1 : hp (wa_L f) z =
      ∑ i, hp (wa_d (waₑ i) (wa_d (waₑ i) f)) z - hp (wa_d (1, 0) f) z := by
    have a (i : Fin N) := wa_int (wa_d_smooth (hS i) (waₑ i)) (wa_d_supp (hC i) _) z
    simp only [hp, wa_L, mul_sub, Finset.mul_sum]
    rw [integral_sub (integrable_finsetSum _ fun i _ => a i)
      (wa_int (wa_d_smooth hf _) (wa_d_supp hc _) z), integral_finsetSum _ fun i _ => a i]
  have hh : ContDiff ℝ ∞ (wa_L f) :=
    (ContDiff.sum fun i _ => wa_d_smooth (hS i) _).sub (wa_d_smooth hf _)
  have hz {v} {g : ℝ × (ℝ^N) → ℝ} (hg : tsupport g ⊆ tsupport f) :
      tsupport (wa_d v g) ⊆ tsupport f := (tsupport_fderiv_apply_subset ℝ v).trans hg
  have hch : HasCompactSupport (wa_L f) := .intro hc.isCompact fun w hw => by
    have h0 {g : ℝ × (ℝ^N) → ℝ} (hg : tsupport g ⊆ tsupport f) : g w = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hw (hg h)
    simp [wa_L, h0 (hz (hz subset_rfl)), h0 (hz subset_rfl)]
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hv (s : ℝ) (hs : |z.1| + R + 1 ≤ s) (u : ℝ^N) : f (z - (s, u)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h2 := (norm_fst_le _).trans (mem_closedBall_zero_iff.1 (hR h))
    simp only [Prod.fst_sub, Real.norm_eq_abs] at h2
    linarith [abs_le.1 h2, le_abs_self z.1]
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  have hcont : Continuous fun s : ℝ => ∫ u : ℝ^N, hk 1 u * f (z - (s, √s • u)) := by
    refine continuous_of_dominated (bound := fun u => hk 1 u * M) (fun s =>
      (wa_int1 hf hc z s 0).1.aestronglyMeasurable) (fun s => ae_of_all _ fun u => ?_)
      (wa_hk1_int.mul_const M) (ae_of_all _ fun u =>
        continuous_const.mul (hf.continuous.comp (by fun_prop)))
    rw [norm_mul, Real.norm_of_nonneg (hk_nonneg 1 u)]
    exact mul_le_mul_of_nonneg_left (hM _) (hk_nonneg 1 u)
  have hi : IntegrableOn (fun s : ℝ => ∫ u : ℝ^N, hk 1 u * wa_L f (z - (s, √s • u))) (Ioi 0) := by
    have := wa_int hh hch z
    rw [Measure.volume_eq_prod] at this
    exact this.integral_prod_left.integrableOn.congr_fun
      (fun s hs => wa_subst hs fun y => wa_L f (z - (s, y))) measurableSet_Ioi
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt
    (fun s hs => wa_deriv hf hc z hs) hi (m := 0) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (|z.1| + R + 1)).mono fun s hs => by
        simp [hv s hs]))
  rw [← wa_rep hh hch, h1] at key
  have h0 : z - ((0 : ℝ), (0 : ℝ^N)) = z := sub_zero z
  simp only [Real.sqrt_zero, zero_smul, h0, integral_mul_const, wa_hk1_one] at key
  linarith

end

private theorem wa_refl (e : ℝ^N) (he : ‖e‖ = 1) (hf : ∀ t y, f (t, rfl' e y) = f (t, y)) (t : ℝ)
    (y : ℝ^N) : hp f (t, rfl' e y) = hp f (t, y) := by
  let R : (ℝ^N) ≃ₗᵢ[ℝ] ℝ^N := (Submodule.span ℝ {e})ᗮ.reflection
  have hR (y : ℝ^N) : rfl' e y = R y := by
    simp only [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, rfl',
      he, real_inner_comm y e]
    simp [two_smul, add_smul, two_mul]
  have hm : MeasurePreserving (Prod.map id R : ℝ × (ℝ^N) → ℝ × ℝ^N) :=
    (MeasurePreserving.id volume).prod R.measurePreserving
  have h := hm.integral_comp ((MeasurableEquiv.refl ℝ).prodCongr
    R.toHomeomorph.toMeasurableEquiv).measurableEmbedding
      (fun w => hk w.1 w.2 * f ((t, rfl' e y) - w))
  rw [hp, ← h, hp]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h1 : (t, rfl' e y) - Prod.map id R w = (t - w.1, rfl' e (y - w.2)) := by
    ext1 <;> simp [hR]
  simp only [h1, hf]
  change _ = hk w.1 w.2 * f (t - w.1, y - w.2)
  simp [hk]

/-- Heat potentials of test functions are smooth and solve the heat equation. -/
private theorem hp_smooth (hN : 0 < N) {f : ℝ × (ℝ^N) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (hp f) ∧ (∀ z, dx (hp f) z = tr (hx (hp f) z) + f z) ∧
    (∀ a, (∀ z : ℝ × ℝ^N, z.1 ≤ a → f z = 0) → ∀ z : ℝ × ℝ^N, z.1 ≤ a → hp f z = 0) ∧
    ∀ e : ℝ^N, ‖e‖ = 1 → (∀ t y, f (t, rfl' e y) = f (t, y)) →
      ∀ t y, hp f (t, rfl' e y) = hp f (t, y) := by
  have _ := hN
  have hs := wa_smooth hf hc
  refine ⟨hs, fun z => ?_, fun a ha z hz => ?_, fun e he => wa_refl e he⟩
  · have h := HasFDerivAt.comp_hasDerivAt (l := hp f) (f := fun t => (t, z.2)) z.1
      (hs.differentiable (by simp) z).hasFDerivAt
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _))
    have h1 : dx (hp f) z = wa_d (1, 0) (hp f) z := h.deriv
    have h2 (i : Fin N) := wa_comm (wa_d_smooth hf (waₑ i))
      (wa_d_supp hc _) (waₑ i)
    simp only [h1, tr, wa_hx hs, wa_comm hf hc, h2, wa_heat hf hc]
  · refine integral_eq_zero_of_ae (ae_of_all _ fun w => ?_)
    by_cases hw : 0 < w.1
    · simp [ha (z - w) (by rw [Prod.fst_sub]; linarith)]
    · simp [hk, hw]

private theorem wa_young {Y X : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    [NormedAddCommGroup X] (hp1 : 1 ≤ p) {K : Y → ℝ≥0∞} (hK : Measurable K)
    (hA : ∫⁻ y, K y ∂μ ≠ ⊤) {φ : Y → ℝ × ℝ^N} (hφ : Measurable φ) (hf : Measurable f)
    {S : Set (ℝ × ℝ^N)} (hS : MeasurableSet S) {F : ℝ × (ℝ^N) → X}
    (hFm : AEStronglyMeasurable F (volume.restrict S))
    (hF : ∀ z ∈ S, ‖F z‖ₑ ≤ ∫⁻ y, K y * ‖f (z - φ y)‖ₑ ∂μ) :
    eLpNorm F (ENNReal.ofReal p) (volume.restrict S) ≤
      (∫⁻ y, K y ∂μ) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set A := ∫⁻ y, K y ∂μ with hA'
  let ν := μ.withDensity K
  have hν : ν univ = A := by simp [ν, A]
  have : IsFiniteMeasure ν := ⟨by rw [hν]; exact hA.lt_top⟩
  have hm : Measurable fun q : (ℝ × ℝ^N) × Y => ‖f (q.1 - φ q.2)‖ₑ :=
    (hf.comp (measurable_fst.sub (hφ.comp measurable_snd))).eNorm
  have h1 (z : ℝ × ℝ^N) : (∫⁻ y, ‖f (z - φ y)‖ₑ ∂ν) ^ p ≤
      A ^ (p - 1) * ∫⁻ y, ‖f (z - φ y)‖ₑ ^ p ∂ν := by
    have h := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ one_pos hp1 (μ := ν)
      (f := fun y => f (z - φ y))
      (hf.comp (measurable_const.sub hφ)).aestronglyMeasurable
    simp only [eLpNorm', ENNReal.rpow_one, div_one, hν] at h
    refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
    congr 2; field_simp
  have h2 : ∫⁻ z in S, ‖F z‖ₑ ^ p ≤ A ^ p * ∫⁻ z, ‖f z‖ₑ ^ p := by
    calc ∫⁻ z in S, ‖F z‖ₑ ^ p
        ≤ ∫⁻ z in S, A ^ (p - 1) * ∫⁻ y, ‖f (z - φ y)‖ₑ ^ p ∂ν := by
          refine setLIntegral_mono' hS fun z hz => (ENNReal.rpow_le_rpow ?_ hp0.le).trans (h1 z)
          refine (hF z hz).trans_eq ?_
          have hm' : Measurable fun y => ‖f (z - φ y)‖ₑ := (hf.comp (measurable_const.sub hφ)).eNorm
          rw [lintegral_withDensity_eq_lintegral_mul _ hK hm']
          rfl
      _ ≤ ∫⁻ z, A ^ (p - 1) * ∫⁻ y, ‖f (z - φ y)‖ₑ ^ p ∂ν := setLIntegral_le_lintegral _ _
      _ = A ^ (p - 1) * ∫⁻ y, (∫⁻ z, ‖f (z - φ y)‖ₑ ^ p) ∂ν := by
          rw [lintegral_const_mul _ (hm.pow_const p).lintegral_prod_right',
            lintegral_lintegral_swap (hm.pow_const p).aemeasurable]
      _ = A ^ p * ∫⁻ z, ‖f z‖ₑ ^ p := by
          have : (volume : Measure (ℝ × ℝ^N)).IsAddRightInvariant := by
            rw [Measure.volume_eq_prod]; infer_instance
          simp only [lintegral_sub_right_eq_self (fun z => ‖f z‖ₑ ^ p), lintegral_const, hν]
          rw [mul_comm (∫⁻ z, ‖f z‖ₑ ^ p), ← mul_assoc]
          congr 1
          nth_rw 2 [← ENNReal.rpow_one A]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ENNReal.ofReal_ne_top hFm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow h2 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

private theorem wa_ptw {τ : ℝ} (hf : Continuous f) (ht : tsupport f ⊆ Ioo 0 τ ×ˢ univ)
    {G : ℝ × (ℝ^N) → ℝ}
    (hG : Measurable G) {z : ℝ × ℝ^N} (hz : z.1 < τ) :
    ‖∫ s in Ioi (0 : ℝ), ∫ u : ℝ^N, G (s, u) * f (z - (s, √s • u))‖ₑ ≤
      ∫⁻ y, ‖G y‖ₑ * ‖f (z - (y.1, √y.1 • y.2))‖ₑ ∂(volume.restrict (Ioo 0 τ)).prod volume := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioo_subset_Ioi_self : Ioo 0 τ ⊆ Ioi (0 : ℝ)) fun s hs => ?_, lintegral_prod _ (by fun_prop)]
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp only [eNorm_mul])
  · have h0 (u : ℝ^N) : f (z - (s, √s • u)) = 0 := by
      by_contra h
      have h1 := (ht (subset_tsupport f h)).1.1
      have h2 : τ ≤ s := not_lt.1 fun h => hs.2 ⟨hs.1, h⟩
      simp only [Prod.fst_sub] at h1
      linarith
    simp [h0]

private theorem wa_sqrt {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ s in Ioo 0 τ, ‖1 / (2 * √s)‖ₑ = ENNReal.ofReal √τ := by
  have hd : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun s => √s) (1 / (2 * √s)) s := fun s hs =>
    Real.hasDerivAt_sqrt hs.1.ne'
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_sqrt.continuousOn hd
    fun s _ => by positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le
    Real.continuous_sqrt.continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).2 hi)
  rw [Real.sqrt_zero, sub_zero, intervalIntegral.integral_of_le hτ.le] at h
  rw [restrict_Ioo_eq_restrict_Ioc, ← h, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun s => by positivity)]
  exact lintegral_congr fun s => Real.eNorm_of_nonneg (by positivity)

/-- Lower order bounds of heat potentials on short time intervals. -/
private theorem hp_low (hN : 0 < N) (hp1 : 1 ≤ p) : ∃ C : ℝ≥0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ f : ℝ × (ℝ^N) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioo 0 τ ×ˢ univ →
    eLpNorm (hp f) (ENNReal.ofReal p) (volume.restrict (Ioo 0 τ ×ˢ univ)) +
      eLpNorm (gx (hp f)) (ENNReal.ofReal p) (volume.restrict (Ioo 0 τ ×ˢ univ)) ≤
      C * ENNReal.ofReal (√τ) * eLpNorm f (ENNReal.ofReal p) volume := by
  have _ := hN
  set c₀ := ∫⁻ u : ℝ^N, ‖hk 1 u‖ₑ
  set c₁ := ∫⁻ u : ℝ^N, ‖‖u‖ * hk 1 u‖ₑ
  have hc₀ : c₀ ≠ ⊤ := wa_hk1_int.2.ne
  have hc₁ : c₁ ≠ ⊤ := wa_hk1_int'.2.ne
  refine ⟨(c₀ + c₁).toNNReal, fun τ hτ hτ1 f hf hc ht => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hc₀, hc₁⟩), add_mul, add_mul]
  have hs := wa_smooth hf hc
  have hφ : Measurable fun y : ℝ × ℝ^N => (y.1, √y.1 • y.2) := by fun_prop
  have hS : MeasurableSet (Ioo 0 τ ×ˢ (univ : Set (ℝ^N))) := measurableSet_Ioo.prod .univ
  have hk1 : Measurable fun u : ℝ^N => hk 1 u := wa_hk1_smooth.continuous.measurable
  gcongr
  · have hK : ∫⁻ y : ℝ × ℝ^N, ‖hk 1 y.2‖ₑ ∂(volume.restrict (Ioo 0 τ)).prod volume =
        ENNReal.ofReal τ * c₀ := by
      rw [lintegral_prod _ (by fun_prop)]
      simp [c₀, mul_comm]
    refine (wa_young hp1 (K := fun y => ‖hk 1 y.2‖ₑ) (by fun_prop) (by rw [hK]; finiteness) hφ
      hf.continuous.measurable hS hs.continuous.aestronglyMeasurable fun z hz => ?_).trans ?_
    · rw [wa_rep hf hc]
      exact wa_ptw hf.continuous ht (G := fun y => hk 1 y.2) (by fun_prop) hz.1.2
    · rw [hK, mul_comm c₀]
      gcongr
      exact Real.le_sqrt_of_sq_le (by nlinarith)
  · let K : ℝ × (ℝ^N) → ℝ≥0∞ := fun y => ‖1 / (2 * √y.1)‖ₑ * ‖‖y.2‖ * hk 1 y.2‖ₑ
    have hK : ∫⁻ y, K y ∂(volume.restrict (Ioo 0 τ)).prod volume = ENNReal.ofReal √τ * c₁ :=
      (lintegral_prod_mul (f := fun s : ℝ => ‖1 / (2 * √s)‖ₑ) (g := fun u : ℝ^N => ‖‖u‖ * hk 1 u‖ₑ)
        (by fun_prop) (by fun_prop)).trans (by rw [wa_sqrt hτ])
    refine (wa_young hp1 (K := K) (by fun_prop) (by rw [hK]; finiteness) hφ
      hf.continuous.measurable hS (wa_gx_smooth hs).continuous.aestronglyMeasurable
      fun z hz => ?_).trans_eq (by rw [hK, mul_comm c₁])
    set v := gx (hp f) z with hv
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    refine (ENNReal.mul_le_mul_iff_right (eNorm_ne_zero.2 h0) eNorm_ne_top).1 ?_
    have h1 : ‖v‖ * ‖v‖ = ∫ s in Ioi (0 : ℝ), ∫ u : ℝ^N,
        (-(1 / √s) * (⟪u, v⟫ / 2 * hk 1 u)) * f (z - (s, √s • u)) := by
      rw [← real_inner_self_eq_norm_mul_norm]
      nth_rw 1 [hv]
      rw [wa_gx hs, wa_comm hf hc, wa_rep (wa_d_smooth hf _) (wa_d_supp hc _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have h2 := (Real.sqrt_pos.2 hs).ne'
      simp only [mul_assoc (-(1 / √s))]
      rw [integral_const_mul, wa_parts hf hc]
      field_simp
    rw [← eNorm_norm v, ← eNorm_mul, h1, eNorm_norm, ← lintegral_const_mul' _ _ eNorm_ne_top]
    refine (wa_ptw hf.continuous ht (G := fun y => -(1 / √y.1) * (⟪y.2, v⟫ / 2 * hk 1 y.2))
      (by fun_prop) hz.1.2).trans (lintegral_mono fun y => ?_)
    refine (mul_le_mul' ?_ le_rfl).trans_eq (mul_assoc ‖v‖ₑ (K y) _)
    simp only [K]
    rw [← eNorm_norm v, ← eNorm_mul, ← eNorm_mul]
    refine eNorm_le_iff_norm_le.2 ?_
    have h3 := norm_inner_le_norm (𝕜 := ℝ) y.2 v
    simp only [norm_mul, norm_neg, norm_div, norm_norm, Real.norm_two, norm_one]
    calc 1 / ‖√y.1‖ * (‖⟪y.2, v⟫‖ / 2 * ‖hk 1 y.2‖)
        ≤ 1 / ‖√y.1‖ * (‖y.2‖ * ‖v‖ / 2 * ‖hk 1 y.2‖) := by gcongr
      _ = _ := by ring

end

section

/-! Second derivatives of heat potentials, by Calderón–Zygmund theory. -/

section wb

local notation "𝕏" N:max => ℝ × EuclideanSpace ℝ (Fin N)
local notation "𝐞" i:max => EuclideanSpace.single i (1 : ℝ)
local notation "𝐜" n:max => Real.exp (((n : ℕ) : ℝ) ^ 2)
local notation "𝐮" i:max => ((0, 𝐞 i) : ℝ × EuclideanSpace ℝ (Fin _))
local notation:max "∂[" i ", " j "] " f:max => wa_d (𝐮 i) (wa_d (𝐮 j) f)

variable {k f : 𝕏 N → ℝ} {A : ℝ} {m : ℝ → ℝ} {a b : ℝ^N}

private instance wb_haar : (volume : Measure (𝕏 N)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ^N))).IsAddHaarMeasure

/-- convolution on space-time -/
private noncomputable def wb_W (k f : 𝕏 N → ℝ) (z : 𝕏 N) : ℝ := ∫ w, k w * f (z - w)

/-- test functions -/
private def wb_T (f : 𝕏 N → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

private theorem wb_T.d (hf : wb_T f) (v : 𝕏 N) : wb_T
    (wa_d v f) := ⟨wa_d_smooth hf.1 v, wa_d_supp hf.2 v⟩

private theorem wb_comm (hf : ContDiff ℝ ∞ f) (u v : 𝕏 N) : wa_d u (wa_d v f) = wa_d v
    (wa_d u f) := by
  funext z
  have h (a b : 𝕏 N) : wa_d a (wa_d b f) z = fderiv ℝ (fderiv ℝ f) z a b :=
    (DFunLike.congr_fun (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
      z).hasFDerivAt.clm_apply (hasFDerivAt_const b z)).fderiv a).trans (by simp)
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v

private theorem wb_W_d (hk : LocallyIntegrable k) (hf : wb_T f) :
    ContDiff ℝ ∞ (wb_W k f) ∧ ∀ v, wa_d v (wb_W k f) = wb_W k (wa_d v f) := by
  refine ⟨hf.2.contDiff_convolution_right (.lsmul ℝ ℝ) hk hf.1, fun v => funext fun z => ?_⟩
  have h := (hf.2.hasFDerivAt_convolution_right (.lsmul ℝ ℝ) hk (hf.1.of_le (by simp)) z).fderiv
  exact (DFunLike.congr_fun h v).trans
    (convolution_precompR_apply _ hk (hf.2.fderiv ℝ) (hf.1.continuous_fderiv (by simp)) z v)

private theorem wb_sm (hk : LocallyIntegrable k) (hf : wb_T f) {μ : Measure (𝕏 N)} :
    AEStronglyMeasurable (wb_W k f) μ := (wb_W_d hk hf).1.continuous.aestronglyMeasurable

private theorem wb_int (hk : Continuous k) (hf : wb_T f) (z : 𝕏 N) :
    Integrable fun w => k w * f (z - w) :=
  (hk.mul (hf.1.continuous.comp (continuous_const.sub
    continuous_id))).integrable_of_hasCompactSupport
    (hf.2.comp_homeomorph (Homeomorph.subLeft z)).mul_left

private theorem wb_ibp (hk : ContDiff ℝ ∞ k) (hf : wb_T f) (v : 𝕏 N) :
    wb_W k (wa_d v f) = wb_W (wa_d v k) f := by
  funext z
  have hg (w : 𝕏 N) : HasFDerivAt (fun w => f (z - w)) (-fderiv ℝ f (z - w)) w := by
    have := (hf.1.differentiable (by simp) (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).const_sub z)
    rwa [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at this
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := k) (g := fun w => f (z - w)) (v := v) (wb_int (wa_d_smooth hk v).continuous hf z) ?_
    (wb_int hk.continuous hf z) (fun w _ => hk.differentiable (by simp) w)
    (fun w _ => (hg w).differentiableAt)
  all_goals simp only [(hg _).fderiv, neg_apply, mul_neg, integral_neg, neg_inj] at *
  · exact h1
  · exact (wb_int hk.continuous (hf.d v) z).neg

/-- Young's inequality in `L²` -/
private theorem wb_young (hk : AEStronglyMeasurable k) (hf : wb_T f) :
    eLpNorm (wb_W k f) 2 ≤ (∫⁻ w, ‖k w‖ₑ) * eLpNorm f 2 := by
  have h := YoungConvolution.eLpNorm_convolution_le (μ := volume) hk
    hf.1.continuous.aestronglyMeasurable (p := 1) (q := 2) (r := 2) le_rfl one_le_two one_le_two
    (by norm_num)
  rwa [ENNReal.ofReal_ofNat, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hk] at h

private theorem wb_W2 (hk : Integrable k) (hf : wb_T f) : MemLp (wb_W k f) 2 :=
  (wb_young hk.1 hf).trans_lt (ENNReal.mul_lt_top hk.2
    (hf.1.continuous.memLp_of_hasCompactSupport hf.2))

/-- the terms of the backward heat operator -/
private noncomputable def wb_L (f : 𝕏 N → ℝ) (o : Option (Fin N)) : 𝕏 N → ℝ :=
  o.elim (wa_d (-1, 0) f) fun a => ∂[a, a] f

private theorem wb_T.L (hf : wb_T f) : ∀ o, wb_T (wb_L f o)
  | none => hf.d _
  | some _ => (hf.d _).d _

private theorem wb_energy (hk : Integrable k) (hf : wb_T f) (i j : Fin N) :
    ∫ z, wb_W k (∂[i, j] f) z ^ 2 ≤ ∫ z, (∑ o, wb_W k (wb_L f o) z) ^ 2 := by
  let B (g h : 𝕏 N → ℝ) : ℝ := ∫ z, wb_W k g z * wb_W k h z
  have hI {g h : 𝕏 N → ℝ} (hg : wb_T g) (hh : wb_T h) :
      Integrable fun z => wb_W k g z * wb_W k h z := (wb_W2 hk hg).integrable_mul (wb_W2 hk hh)
  have hS (g h : 𝕏 N → ℝ) : B g h = B h g := by simp only [B, mul_comm]
  have hB {g h : 𝕏 N → ℝ} (hg : wb_T g) (hh : wb_T h) (v : 𝕏 N) :
      B g (wa_d v h) = -B (wa_d v g) h := by
    have h1 := wb_W_d hk.locallyIntegrable hg
    have h2 := wb_W_d hk.locallyIntegrable hh
    simp only [B, ← h1.2, ← h2.2]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h1.2 v ▸ hI (hg.d v) hh :)
      (h2.2 v ▸ hI hg (hh.d v) :) (hI hg hh) (fun w _ => h1.1.differentiable (by simp) w)
      (fun w _ => h2.1.differentiable (by simp) w)
  have h1 (a : Fin N) : B (wa_d (-1, 0) f) (∂[a, a] f) = 0 := by
    have h := hB (hf.d (𝐮 a)) (hf.d (𝐮 a)) (-1, 0)
    rw [hB (hf.d _) (hf.d _), wb_comm hf.1]
    linarith [hS (wa_d (𝐮 a) f) (wa_d (-1, 0) (wa_d (𝐮 a) f))]
  have h2 (a b : Fin N) : B (∂[a, a] f) (∂[b, b] f) = B (∂[a, b] f) (∂[a, b] f) := by
    rw [hB ((hf.d _).d _) (hf.d _) (𝐮 a), hB ((hf.d _).d _) (hf.d _) (𝐮 b),
      wb_comm (hf.d _).1 (𝐮 b) (𝐮 a), wb_comm hf.1 (𝐮 b) (𝐮 a)]
  have i1 (o o' : Option (Fin N)) := hI (hf.L o) (hf.L o')
  have hn (g : 𝕏 N → ℝ) : 0 ≤ B g g := integral_nonneg fun z => mul_self_nonneg _
  have e : ∫ z, (∑ o, wb_W k (wb_L f o) z) ^ 2 = ∑ o, ∑ o', B (wb_L f o) (wb_L f o') := by
    simp only [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun o _ => integrable_finsetSum _ fun o' _ => i1 o o']
    simp only [integral_finsetSum _ fun o' _ => i1 _ o', B]
  rw [e]
  simp only [Fintype.sum_option, wb_L, Option.elim_none, Option.elim_some, h1, h2,
    hS (∂[_, _] f) (wa_d _ f), Finset.sum_const_zero, add_zero, zero_add, sq]
  exact ((Finset.single_le_sum (fun b _ => hn (∂[i, b] f)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, B (∂[a, b] f) (∂[a, b] f))
      (fun a _ => Finset.sum_nonneg fun b _ => hn _) (Finset.mem_univ i))).trans
    (le_add_of_nonneg_left (hn _))

private theorem wb_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : AEStronglyMeasurable g μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = eLpNorm g (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]

/-- admissible time cutoffs -/
private structure wb_M (A : ℝ) (m : ℝ → ℝ) : Prop where
  s : ContDiff ℝ ∞ m
  z : ∃ ε > 0, ∀ t, 0 < t → t ≤ ε → m t = 0
  b : ∀ t, |m t| ≤ 1
  c : HasCompactSupport m
  d : ∀ t, |deriv m t * t| ≤ A
  i : ∫⁻ t, ‖-deriv m t‖ₑ ≤ ENNReal.ofReal A

/-- `q` times the heat kernel with a time cutoff -/
private noncomputable def wb_G (m : ℝ → ℝ) (q : 𝕏 N → ℝ) (z : 𝕏 N) : ℝ :=
  m z.1 * (q z * hk z.1 z.2)

/-- the factor in the second derivatives of the heat kernel -/
private noncomputable def wb_Q (a b : ℝ^N) (z : 𝕏 N) : ℝ :=
  ⟪z.2, a⟫ * ⟪z.2, b⟫ / (4 * z.1 ^ 2) - ⟪a, b⟫ / (2 * z.1)

/-- the factor in the time derivative of the heat kernel -/
private noncomputable def wb_R (z : 𝕏 N) : ℝ := ‖z.2‖ ^ 2 / (4 * z.1 ^ 2) - N / (2 * z.1)

private theorem wb_li (t τ : ℝ) : HasDerivAt (fun l : ℝ => t + l * τ) τ 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const τ).const_add t

private theorem wb_hkl {t : ℝ} (ht : 0 < t) (x v : ℝ^N) (τ : ℝ) :
    HasDerivAt (fun l : ℝ => hk (t + l * τ) (x + l • v))
      ((τ * wb_R (t, x) - ⟪x, v⟫ / (2 * t)) * hk t x) 0 := by
  have h0 : 4 * Real.pi * t ≠ 0 := by positivity
  have h1 := wb_li t τ
  have h2 := (h1.const_mul (4 * Real.pi)).rpow_const (p := -(N : ℝ) / 2)
    (Or.inl (by simpa using h0))
  have h3 : HasDerivAt (fun l : ℝ => x + l • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h4 := h2.mul (h3.norm_sq.neg.div (h1.const_mul 4) (by simpa using ht.ne')).exp
  refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h1.continuousAt.eventually_mem (Ioi_mem_nhds (by simpa using ht))] with l hl
    simp [hk, ite_eq_left (mem_Ioi.1 hl)]
  · simp only [zero_mul, zero_smul, add_zero, Pi.neg_apply, Pi.div_apply, Real.rpow_sub_one h0, hk,
      ite_eq_left ht, wb_R]
    field_simp
    ring

private theorem wb_z (hm : wb_M A m) (q : 𝕏 N → ℝ) {z : 𝕏 N} (hz : z.1 ≤ 0) :
    wb_G m q =ᶠ[𝓝 z] fun _ => 0 := by
  obtain ⟨ε, hε, h0⟩ := hm.z
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (hz.trans_lt hε))] with w hw
  rcases le_or_gt w.1 0 with h | h
  · simp [wb_G, hk, not_lt.2 h]
  · simp [wb_G, h0 w.1 h (le_of_lt hw)]

private theorem wb_ks (hm : wb_M A m) : ContDiff ℝ ∞ (wb_G (N := N) m 1) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases le_or_gt z.1 0 with hz | hz
  · exact contDiffAt_const.congr_of_eventuallyEq (wb_z hm 1 hz)
  have h (c : ℝ) : ContDiffAt ℝ ∞ (fun z : 𝕏 N => c * z.1) z := contDiffAt_const.mul contDiffAt_fst
  refine ((hm.s.contDiffAt.comp z contDiffAt_fst).mul (((h (4 * Real.pi)).rpow_const_of_ne
    (p := -(N : ℝ) / 2) (by positivity)).mul ((contDiffAt_snd.norm_sq ℝ).neg.div (h 4)
    (by positivity)).exp)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)] with w hw
  simp [wb_G, hk, ite_eq_left (mem_Ioi.1 hw)]

private theorem wb_dG (hm : wb_M A m) {q : 𝕏 N → ℝ} {q' : ℝ}
    (hG : ContDiff ℝ ∞ (wb_G m q)) (z v : 𝕏 N) (hq : 0 < z.1 →
      HasDerivAt (fun l : ℝ => q (z.1 + l * v.1, z.2 + l • v.2)) q' 0) :
    wa_d v (wb_G m q) z = (v.1 * (deriv m z.1 * q z) + m z.1 * (q' + q z *
      (v.1 * wb_R z - ⟪z.2, v.2⟫ / (2 * z.1)))) * hk z.1 z.2 := by
  rcases le_or_gt z.1 0 with hz | hz
  · simp [wa_d, (wb_z hm q hz).fderiv_eq, hk, not_lt.2 hz]
  have h2 := (hm.s.differentiable (by simp) z.1).hasDerivAt.comp_of_eq 0 (wb_li z.1 v.1) (by simp)
  refine HasDerivAt.unique ((hG.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v)
    ((h2.mul ((hq hz).mul (wb_hkl hz z.2 v.2 v.1))).congr_deriv ?_)
  simp only [comp_apply, Pi.mul_apply, zero_mul, zero_smul, add_zero]
  ring

private theorem wb_in (x v b : ℝ^N) : HasDerivAt (fun l : ℝ => ⟪x + l • v, b⟫) ⟪v, b⟫ 0 := by
  simpa only [inner_add_left, real_inner_smul_left] using wb_li ⟪x, b⟫ ⟪v, b⟫

private theorem wb_dxx (hm : wb_M A m) (a b : ℝ^N) :
    wa_d (0, a) (wa_d (0, b) (wb_G m 1)) = wb_G m (wb_Q a b) := by
  have h1 : wa_d (0, b) (wb_G m 1) = wb_G m fun w => -(⟪w.2, b⟫ / (2 * w.1)) := by
    funext z
    rw [wb_dG hm (wb_ks hm) z (0, b) (q' := 0) fun _ => hasDerivAt_const _ _]
    simp only [wb_G, Pi.one_apply]
    ring
  have hd := wa_d_smooth (wb_ks (N := N) hm) (0, b)
  rw [h1] at hd ⊢
  funext z
  rw [wb_dG hm hd z (0, a) (q' := -(⟪a, b⟫ / (2 * z.1))) fun _ => ?_]
  · simp only [wb_G, wb_Q]
    ring
  · simp only [mul_zero, add_zero]
    exact ((wb_in z.2 a b).div_const (2 * z.1)).neg

private theorem wb_heat (hm : wb_M A m) (z : 𝕏 N) :
    ∑ o, wb_L (wb_G m 1) o z = -deriv m z.1 * hk z.1 z.2 := by
  have h2 : ∑ a, ⟪z.2, 𝐞 a⟫ * ⟪z.2, 𝐞 a⟫ = ‖z.2‖ ^ 2 := by
    simp [EuclideanSpace.inner_single_right, ← sq, EuclideanSpace.real_norm_sq_eq]
  have h3 (a : Fin N) : ⟪𝐞 a, 𝐞 a⟫ = (1 : ℝ) := by simp
  simp only [Fintype.sum_option, wb_L, Option.elim_none, Option.elim_some]
  rw [wb_dG hm (wb_ks hm) z (-1, 0) (q' := 0) fun _ => hasDerivAt_const _ _]
  simp only [wb_dxx hm, wb_G, wb_Q, wb_R, h3, Pi.one_apply, inner_zero_right]
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem wb_lint {h : ℝ → ℝ} (hm : Measurable h) :
    ∫⁻ z : 𝕏 N, ‖h z.1 * hk z.1 z.2‖ₑ ≤ ∫⁻ t, ‖h t‖ₑ := by
  have hF : Measurable fun z : 𝕏 N => ‖h z.1 * hk z.1 z.2‖ₑ :=
    ((hm.comp measurable_fst).mul wa_meas).eNorm
  rw [Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]
  refine lintegral_mono fun t => ?_
  have hx : Measurable fun x : ℝ^N => ‖hk t x‖ₑ := (wa_meas.comp measurable_prodMk_left).eNorm
  simp only [eNorm_mul]
  rw [lintegral_const_mul _ hx]
  refine mul_le_of_le_one_right' ?_
  rcases le_or_gt t 0 with ht | ht
  · simp [hk, not_lt.2 ht]
  have h : ∫ x : ℝ^N, hk t x = 1 := by simpa [wa_hk1_one] using wa_subst (N := N) ht fun _ => 1
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (.of_integral_ne_zero (by simp [h]))]
  simp [abs_of_nonneg (hk_nonneg _ _), h]

private theorem wb_ki (hm : wb_M A m) : Integrable (wb_G (N := N) m 1) := by
  have h := hm.s.continuous.measurable
  exact Integrable.congr ⟨((h.comp measurable_fst).mul wa_meas).aestronglyMeasurable,
    (wb_lint h).trans_lt (hm.s.continuous.integrable_of_hasCompactSupport hm.c).2⟩
    (ae_of_all _ fun z => by simp [wb_G])

private theorem wb_core {j q : ℕ} {c P s r : ℝ} (hs : 0 < s) {x : ℝ^N} (hc : 0 ≤ c)
    (hP : |P| ≤ c * (1 + ‖x‖ / s) ^ j / s ^ q) (hr : 0 < r) (hrs : r ≤ s + ‖x‖) :
    |P * hk (s ^ 2) x| ≤ c * 𝐜 (N + q + j) / r ^ (N + q) := by
  set u := ‖x‖ / s with hu
  have h1 : hk (s ^ 2) x ≤ (s ^ N)⁻¹ * Real.exp (-(u ^ 2 / 4)) := by
    have h := wa_scale (by positivity : 0 < s ^ 2) (s⁻¹ • x)
    rw [Real.sqrt_sq hs.le, smul_inv_smul₀ hs.ne', wa_hk1, norm_smul, norm_inv,
      Real.norm_of_nonneg hs.le, inv_mul_eq_div, ← hu] at h
    rw [← div_eq_inv_mul, le_div_iff₀' (by positivity), h, show -(1 / 4) * u ^ 2 = -(u ^ 2 / 4) by
      ring]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [Real.pi_gt_three]) (by linarith [N.cast_nonneg (α := ℝ)]))
  have h2 : r ≤ s * (1 + u) := hrs.trans_eq (by rw [hu]; field_simp)
  rw [abs_mul, abs_of_nonneg (hk_nonneg _ _), le_div_iff₀ (by positivity)]
  calc _ ≤ c * (1 + u) ^ j / s ^ q * ((s ^ N)⁻¹ * Real.exp (-(u ^ 2 / 4))) *
        (s * (1 + u)) ^ (N + q) := by
        gcongr
        exact hk_nonneg _ _
    _ = c * ((1 + u) ^ (N + q + j) * Real.exp (-(u ^ 2 / 4))) := by
        rw [mul_pow, pow_add _ (N + q) j, pow_add s N q]
        field_simp
    _ ≤ _ := by
        gcongr
        have hu0 : 0 ≤ u := by positivity
        calc _ ≤ Real.exp u ^ (N + q + j) * Real.exp (-(u ^ 2 / 4)) := by
              gcongr
              linarith [Real.add_one_le_exp u]
          _ ≤ _ := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]
              gcongr
              nlinarith [sq_nonneg (((N + q + j : ℕ) : ℝ) - u / 2)]

private theorem wb_inner {x : ℝ^N} (ha : ‖a‖ = 1) : |⟪x, a⟫| ≤ ‖x‖ := by
  simpa [ha] using abs_real_inner_le_norm x a

private theorem wb_Qb (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {s : ℝ} (hs : 0 < s) (x : ℝ^N) :
    |wb_Q a b (s ^ 2, x)| ≤ (1 + ‖x‖ / s) ^ 2 / s ^ 2 := by
  have h0 : 0 ≤ ‖x‖ / s := by positivity
  calc _ ≤ |⟪x, a⟫| * |⟪x, b⟫| / (4 * (s ^ 2) ^ 2) + |⟪a, b⟫| / (2 * s ^ 2) :=
        (abs_sub _ _).trans_eq (by simp [abs_div, abs_mul])
    _ ≤ ‖x‖ * ‖x‖ / (4 * (s ^ 2) ^ 2) + 1 / (2 * s ^ 2) := by
        gcongr
        exacts [wb_inner ha, wb_inner hb, ha ▸ wb_inner hb]
    _ = ((‖x‖ / s) ^ 2 / 4 + 1 / 2) / s ^ 2 := by field_simp
    _ ≤ _ := by gcongr; nlinarith

/-- the factor in the third derivatives of the heat kernel -/
private noncomputable def wb_P (a b v : ℝ^N) (z : 𝕏 N) : ℝ :=
  (⟪v, a⟫ * ⟪z.2, b⟫ + ⟪z.2, a⟫ * ⟪v, b⟫) / (4 * z.1 ^ 2) - wb_Q a b z * (⟪z.2, v⟫ / (2 * z.1))

private theorem wb_Pb (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {s : ℝ} (hs : 0 < s) (x v : ℝ^N) :
    |wb_P a b v (s ^ 2, x)| ≤ ‖v‖ * (1 + ‖x‖ / s) ^ 3 / s ^ 3 := by
  have h2 := wb_Qb ha hb hs x
  have h0 : 0 ≤ ‖x‖ / s := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + ‖x‖ / s := ⟨_, rfl⟩
  have hx : ‖x‖ = (u - 1) * s := by rw [hu]; field_simp; ring
  rw [← hu] at h2 ⊢
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_mul (wb_Q a b _), abs_div, abs_of_pos (by positivity : 0 < 4 * (s ^ 2) ^ 2),
    abs_of_pos (by positivity : 0 < 2 * s ^ 2)]
  calc _ ≤ (‖v‖ * ‖x‖ + ‖x‖ * ‖v‖) / (4 * (s ^ 2) ^ 2) +
        u ^ 2 / s ^ 2 * (‖x‖ * ‖v‖ / (2 * s ^ 2)) := by
        gcongr
        · refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          gcongr <;> exact wb_inner ‹_›
        · exact abs_real_inner_le_norm x v
    _ = ‖v‖ * ((u - 1) * (1 + u ^ 2) / 2) / s ^ 3 := by rw [hx]; field_simp; ring
    _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg h0 (sq_nonneg u), sq_nonneg u]

private theorem wb_sG (hm : wb_M A m) (a b : ℝ^N) : ContDiff ℝ ∞ (wb_G m (wb_Q a b)) :=
  wb_dxx hm a b ▸ wa_d_smooth (wa_d_smooth (wb_ks hm) _) _

private theorem wb_bd (hA : 0 ≤ A) (hm : wb_M A m) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z v : 𝕏 N) {r : ℝ}
    (hr : 0 < r) (hrz : r ≤ √|z.1| + ‖z.2‖) : |wa_d v (wb_G m (wb_Q a b)) z| ≤
      |v.1| * (A + N + 3) * 𝐜 (N + 4 + 4) / r ^ (N + 4) +
      ‖v.2‖ * 𝐜 (N + 3 + 3) / r ^ (N + 3) := by
  obtain ⟨t, x⟩ := z
  obtain ⟨τ, v⟩ := v
  have h1 := wb_li t τ
  rw [wb_dG hm (wb_sG hm a b) (t, x) (τ, v) fun ht => ((((wb_in x v a).mul (wb_in x v b)).div
    ((h1.pow 2).const_mul 4) (by simpa using ne_of_gt ht)).sub ((hasDerivAt_const 0 ⟪a, b⟫).div
    (h1.const_mul 2) (by simpa using ne_of_gt ht)))]
  rcases le_or_gt t 0 with ht | ht
  · simp only [hk, not_lt.2 ht, ite_false, mul_zero, abs_zero]
    positivity
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  simp only [abs_of_pos ht, Real.sqrt_sq hs.le] at hrz ⊢
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have b1 := hm.d (s ^ 2)
  rw [abs_mul, abs_of_pos ht, ← le_div_iff₀ ht] at b1
  have b2 := wb_Qb ha hb hs x
  have b3 := wb_Pb ha hb hs x x
  calc _ = |τ * (deriv m (s ^ 2) * wb_Q a b (s ^ 2, x) - m (s ^ 2) *
        (((N + 2) * wb_Q a b (s ^ 2, x) + wb_P a b x (s ^ 2, x)) / (2 * s ^ 2))) * hk (s ^ 2) x +
        m (s ^ 2) * wb_P a b v (s ^ 2, x) * hk (s ^ 2) x| := by
        congr 1
        simp only [wb_P, wb_R, wb_Q, real_inner_self_eq_norm_sq, Pi.mul_apply, Pi.pow_apply,
          zero_mul, zero_smul, add_zero]
        field_simp
        ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (wb_core hs (by positivity) ?_ hr hrz)
      (wb_core hs (norm_nonneg v) ?_ hr hrz))
  · obtain ⟨u, hu⟩ : ∃ u, u = 1 + ‖x‖ / s := ⟨_, rfl⟩
    have hx : ‖x‖ = (u - 1) * s := by rw [hu]; field_simp; ring
    have hu1 : 1 ≤ u := by linarith [show 0 ≤ ‖x‖ / s by positivity]
    rw [← hu] at b2 b3 ⊢
    rw [abs_mul, mul_assoc, mul_div_assoc]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * s ^ 2)]
    calc _ ≤ A / s ^ 2 * (u ^ 2 / s ^ 2) + 1 * (((N + 2) * (u ^ 2 / s ^ 2) +
          ‖x‖ * u ^ 3 / s ^ 3) / (2 * s ^ 2)) := by
          gcongr
          · exact hm.b _
          · refine (abs_add_le _ _).trans (add_le_add ?_ b3)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            gcongr
      _ = (A * u ^ 2 + ((N + 2) * u ^ 2 + (u - 1) * u ^ 3) / 2) / s ^ 4 := by
          rw [hx]
          field_simp
      _ ≤ _ := by
          gcongr
          have h := pow_le_pow_right₀ hu1 (show 2 ≤ 4 by norm_num)
          nlinarith [mul_le_mul_of_nonneg_left h hA, mul_le_mul_of_nonneg_left h hN,
            pow_nonneg (zero_le_one.trans hu1) 3]
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm.b _)).trans (wb_Pb ha hb hs x v)

private theorem wb_ker (hA : 0 ≤ A) : ∃ B : ℝ≥0, ∀ m, wb_M A m → ∀ a b : ℝ^N, ‖a‖ = 1 →
    ‖b‖ = 1 → LpExtrap.KerSmooth (LpExtrap.Para.vol (volume : Measure (ℝ^N))) B
      (wb_G m (wb_Q a b)) := by
  have hv1 : volume (Metric.ball (0 : ℝ^N) 1) ≠ ⊤ := measure_ball_lt_top.ne
  set V := (volume (Metric.ball (0 : ℝ^N) 1)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' hv1
  set C₁ := (A + N + 3) * 𝐜 (N + 4 + 4) with hC₁
  set C₂ := 𝐜 (N + 3 + 3)
  have h1 : 0 ≤ C₁ := by positivity
  have h2 : 0 ≤ C₂ := by positivity
  refine ⟨((C₁ + C₂) * 2 ^ (N + 3) * (2 * V)).toNNReal, fun m hm a b ha hb z h hz hh => ?_⟩
  have hG := wb_sG hm a b
  let z' : 𝕏 N := z
  let h' : 𝕏 N := h
  have ht : |h'.1| ≤ ‖h‖ * (‖z‖ / 2) := by
    calc |h'.1| = √|h'.1| ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ ‖h‖ ^ 2 := by gcongr; exact le_max_left _ _
      _ ≤ _ := by nlinarith [norm_nonneg h]
  have hx : ‖h'.2‖ ≤ ‖h‖ := le_max_right _ _
  have hd (l : ℝ) : HasDerivAt (fun l : ℝ => wb_G m (wb_Q a b) (z' + l • h'))
      (wa_d h' (wb_G m (wb_Q a b)) (z' + l • h')) l := by
    have h3 := ((hasDerivAt_id l).smul_const h').const_add z'
    rw [one_smul] at h3
    exact (hG.differentiable (by simp) (z' + l • h')).hasFDerivAt.comp_hasDerivAt l h3
  have e := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (C := (C₁ + C₂) * ‖h‖ / (‖z‖ / 2) ^ (N + 3)) (fun l _ => (hd l).hasDerivWithinAt)
    (fun l hl => ?_)
  · rw [LpExtrap.Para.vol_closedBall _ hz.le, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal hv1, ← hV, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [one_smul, zero_smul, add_zero] at e
    change ‖wb_G m (wb_Q a b) (z' + h') - wb_G m (wb_Q a b) z'‖ₑ ≤ ENNReal.ofReal _ * _ / _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (e.trans (le_of_eq ?_))
    simp only [div_pow, pow_add]
    field_simp
  · have h3 : ‖z‖ ≤ √|(z' + l • h').1| + ‖(z' + l • h').2‖ + ‖h‖ := by
      have h4 := LpExtrap.Para.pn_add (z' + l • h') (-(l • h'))
      rw [add_neg_cancel_right] at h4
      refine h4.trans (add_le_add (max_le_add_of_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (max_le_max ?_ ?_))
      · refine Real.sqrt_le_sqrt ?_
        rw [Prod.fst_neg, abs_neg, Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg hl.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hl.2.le
      · rw [Prod.snd_neg, norm_neg, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hl.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hl.2.le
    refine (wb_bd hA hm ha hb (z' + l • h') h' (half_pos hz) (by linarith)).trans ?_
    rw [mul_assoc |h'.1|, ← hC₁]
    calc _ ≤ ‖h‖ * (‖z‖ / 2) * C₁ / (‖z‖ / 2) ^ (N + 4) + ‖h‖ * C₂ / (‖z‖ / 2) ^ (N + 3) := by
          gcongr
      _ = _ := by rw [pow_succ _ (N + 3)]; field_simp

private theorem wb_L2 (hm : wb_M A m) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    MemLp (wb_G m (wb_Q a b)) 2 := by
  have hc := (wb_sG hm a b).continuous
  obtain ⟨ε, hε, h0⟩ := hm.z
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  refine ((wb_ki hm).abs.const_mul (1 * 𝐜 (N + 4 + 4) /
    √ε ^ (N + 4))).mono' (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rcases le_or_gt z.1 0 with ht | ht
  · simp [wb_G, hk, not_lt.2 ht]
  rcases le_or_gt z.1 ε with hz | hz
  · simp [wb_G, h0 _ ht hz]
  have h1 := wb_core (j := 4) (q := 4) (c := 1) (x := z.2) (P := wb_Q a b (√z.1 ^ 2, z.2) ^ 2)
    (Real.sqrt_pos.2 ht) one_pos.le ?_ (Real.sqrt_pos.2 hε)
    ((Real.sqrt_le_sqrt hz.le).trans (by linarith [norm_nonneg z.2]))
  · rw [Real.sq_sqrt ht.le] at h1
    rw [show wb_G m 1 z = m z.1 * hk z.1 z.2 by simp [wb_G],
      show wb_G m (wb_Q a b) z ^ 2 = m z.1 * (m z.1 * hk z.1 z.2 * (wb_Q a b z ^ 2 *
      hk z.1 z.2)) by unfold wb_G; ring, Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (_ / _)]
    exact (mul_le_of_le_one_left (by positivity) (hm.b _)).trans (by gcongr)
  · rw [abs_pow, one_mul]
    refine (pow_le_pow_left₀ (abs_nonneg _) (wb_Qb ha hb (Real.sqrt_pos.2 ht) z.2) 2).trans_eq ?_
    rw [div_pow, ← pow_mul, ← pow_mul]

private theorem wb_two (hm : wb_M A m) (i j : Fin N) (hf : MemLp f 2) :
    eLpNorm (wb_W (wb_G m (wb_Q (𝐞 i) (𝐞 j))) f) 2 volume ≤
      ENNReal.ofReal A * eLpNorm f 2 volume := by
  have hs := wb_ks (N := N) hm
  have hi := wb_ki (N := N) hm
  have hT {f : 𝕏 N → ℝ} (hf : wb_T f) : eLpNorm (wb_W (wb_G m (wb_Q (𝐞 i) (𝐞 j))) f) 2 volume ≤
      ENNReal.ofReal A * eLpNorm f 2 volume := by
    have h1 (a b : Fin N) : wb_W (∂[a, b] (wb_G m 1)) f = wb_W (wb_G m 1) (∂[a, b] f) := by
      rw [wb_comm hf.1, wb_ibp hs (hf.d _), wb_ibp (wa_d_smooth hs _) hf]
    have h2 : ∀ o, wb_W (wb_G m 1) (wb_L f o) = wb_W (wb_L (wb_G m 1) o) f
      | none => wb_ibp hs hf _
      | some a => (h1 a a).symm
    have hc : ∀ o, Continuous (wb_L (wb_G (N := N) m 1) o)
      | none => (wa_d_smooth hs _).continuous
      | some a => (wa_d_smooth (wa_d_smooth hs _) _).continuous
    have h3 : (fun z => ∑ o, wb_W (wb_G m 1) (wb_L f o) z) =
        wb_W (fun z => -deriv m z.1 * hk z.1 z.2) f := by
      funext z
      simp only [h2, ← wb_heat hm]
      simp only [wb_W, Finset.sum_mul]
      rw [integral_finsetSum _ fun o _ => wb_int (hc o) hf z]
    have h4 := memLp_finsetSum Finset.univ fun o _ => wb_W2 hi (hf.L o)
    have h5 := wb_W2 hi ((hf.d (𝐮 j)).d (𝐮 i))
    have hd : Measurable fun t => -deriv m t := (hm.s.continuous_deriv (by simp)).measurable.neg
    rw [← wb_dxx hm, h1]
    refine le_trans ?_ ((h3 ▸ wb_young ((hd.comp measurable_fst).mul wa_meas).aestronglyMeasurable
      hf).trans (mul_le_mul_left ((wb_lint hd).trans hm.i) _))
    rw [h5.eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp),
      h4.eLpNorm_eq_integral_rpow_norm two_ne_zero (by simp)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun z => by positivity)
      ?_ (by positivity))
    simpa using wb_energy hi hf i j
  have hK := wb_L2 hm (a := 𝐞 i) (b := 𝐞 j) (by simp) (by simp)
  have hc := (wb_sG hm (𝐞 i) (𝐞 j)).continuous.locallyIntegrable (μ := volume)
  choose q hqc hqs hqa using fun n : ℕ => hf.exist_eLpNorm_sub_le (by simp) (by norm_num)
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hq2 (n : ℕ) : MemLp (q n) 2 := (hqs n).continuous.memLp_of_hasCompactSupport (hqc n)
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpt (y : 𝕏 N) : Tendsto (fun n => wb_W (wb_G m (wb_Q (𝐞 i) (𝐞 j))) (q n) y) atTop
      (𝓝 (wb_W (wb_G m (wb_Q (𝐞 i) (𝐞 j))) f y)) := by
    have hs := Measure.measurePreserving_sub_left (volume : Measure (𝕏 N)) y
    refine ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => hK)
      (fun n => (hq2 n).comp_measurePreserving hs) hK (hf.comp_measurePreserving hs) (by simp)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
        fun n => ?_)
    exact (eLpNorm_comp_measurePreserving ((hq2 n).sub hf).aestronglyMeasurable hs).trans_le
      ((eLpNorm_sub_comm _ _ _ _).trans_le (hqa n))
  have hw (n : ℕ) := wb_sm hc ⟨hqs n, hqc n⟩ (μ := volume)
  have h6 := ENNReal.Tendsto.const_mul (h0.add_const (eLpNorm f 2 volume))
    (Or.inr (ENNReal.ofReal_ne_top (r := A)))
  rw [zero_add] at h6
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hw _ (aestronglyMeasurable_of_tendsto_ae atTop hw
    (ae_of_all _ hpt)) (ae_of_all _ hpt)).trans ?_
  rw [← h6.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n =>
    (hT ⟨hqs n, hqc n⟩).trans ?_)
  gcongr
  calc eLpNorm (q n) 2 volume = eLpNorm ((q n - f) + f) 2 volume := by rw [sub_add_cancel]
    _ ≤ _ := (eLpNorm_add_le (by norm_num)).trans
      (add_le_add_left ((eLpNorm_sub_comm _ _ _ _).trans_le (hqa n)) _)

private theorem wb_cz (hN : 0 < N) {p : ℝ} (hp : 2 < p) (hA : 0 ≤ A) : ∃ C : ℝ≥0, ∀ m, wb_M A m →
    ∀ (i j : Fin N) (f : 𝕏 N → ℝ), wb_T f →
    eLpNorm (wb_W (wb_G m 1) (∂[i, j] f)) (ENNReal.ofReal p) ≤
      C * eLpNorm f (ENNReal.ofReal p) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (ℝ^N) := inferInstance
  have h0 : 0 < p := by linarith
  obtain ⟨B, hB⟩ := wb_ker (N := N) hA
  obtain ⟨C, hC⟩ := LpExtrap.conv_cz (LpExtrap.Para.dbl (volume : Measure (ℝ^N)))
    (A.toNNReal ^ 2) B hp
  refine ⟨C ^ (1 / p), fun m hm i j f hf => ?_⟩
  have h2 := fun f hf => wb_two (f := f) hm i j hf
  have hK := wb_L2 hm (a := 𝐞 i) (b := 𝐞 j) (by simp) (by simp)
  have hs := hB m hm (𝐞 i) (𝐞 j) (by simp) (by simp)
  have hc := (wb_sG hm (𝐞 i) (𝐞 j)).continuous.locallyIntegrable (μ := volume)
  rw [wb_comm hf.1, wb_ibp (wb_ks hm) (hf.d _), wb_ibp (wa_d_smooth (wb_ks hm) _) hf, wb_dxx hm]
  generalize wb_G m (wb_Q (𝐞 i) (𝐞 j)) = K at *
  have e (f : 𝕏 N → ℝ) (y : 𝕏 N) : LpExtrap.cv (G := LpExtrap.Para (ℝ^N))
      (LpExtrap.Para.vol volume) K f y = wb_W K f y := by
    have h := integral_sub_left_eq_self (fun w => K w * f (y - w)) volume y
    simp only [sub_sub_cancel] at h
    exact h
  have H (f : 𝕏 N → ℝ) (hf : MemLp f 2) :
      ∫⁻ y, ‖wb_W K f y‖ₑ ^ 2 ≤ (A.toNNReal ^ 2 : ℝ≥0) * ∫⁻ y, ‖f y‖ₑ ^ 2 := by
    have hm : MemLp (wb_W K f) 2 := (h2 f hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
    have h3 := wb_pow hm.aestronglyMeasurable two_pos
    have h4 := wb_pow hf.aestronglyMeasurable two_pos
    simp only [ENNReal.rpow_two, ENNReal.ofReal_ofNat] at h3 h4
    rw [h3, h4, ENNReal.coe_pow, ← mul_pow]
    gcongr
    exact h2 f hf
  have hf2 : MemLp f 2 := hf.1.continuous.memLp_of_hasCompactSupport hf.2
  have h3 : ∫⁻ y, ‖wb_W K f y‖ₑ ^ p ≤ C * ∫⁻ y, ‖f y‖ₑ ^ p :=
    (lintegral_congr fun y => congrArg (‖·‖ₑ ^ p) (e f y).symm).trans_le (hC _ hK hs
      (fun f hf => (lintegral_congr fun y => congrArg (‖·‖ₑ ^ 2) (e f y)).trans_le (H f hf)) f hf2)
  rw [wb_pow (wb_sm hc hf) h0, wb_pow hf2.aestronglyMeasurable h0,
    ← ENNReal.le_rpow_inv_iff h0] at h3
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 h0.le), ENNReal.rpow_rpow_inv h0.ne', ← one_div,
    ← ENNReal.coe_rpow_of_nonneg _ (one_div_nonneg.2 h0.le)] at h3

/-- a smooth function that is `1` on `[-1, 1]` and `0` outside `(-2, 2)` -/
private noncomputable def wb_χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- a smooth difference of bumps; for `1 ≤ c` and `t > 0`, it acts as a cutoff to `[1 / c, 2]` -/
private noncomputable def wb_m (c t : ℝ) : ℝ := wb_χ t - wb_χ (c * t)

private theorem wb_cut : ∃ A : ℝ, 0 ≤ A ∧ ∀ c, 1 ≤ c → wb_M A (wb_m c) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, wb_χ = S := ⟨_, rfl⟩
  have hs : ContDiff ℝ ∞ S := hS ▸ wb_χ.contDiff
  have hc : HasCompactSupport (deriv S) := hS ▸ wb_χ.hasCompactSupport.deriv
  have hd := hs.continuous_deriv (by simp)
  have hi := hd.integrable_of_hasCompactSupport (μ := volume) hc
  obtain ⟨C, hC⟩ := (hc.mul_left (f := id)).exists_bound_of_continuous (continuous_id.mul hd)
  replace hC (t : ℝ) : |t * deriv S t| ≤ C := hC t
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hI : 0 ≤ ∫ t, ‖deriv S t‖ := integral_nonneg fun t => norm_nonneg _
  refine ⟨2 * C + 2 * ∫ t, ‖deriv S t‖, by positivity, fun c hc => ?_⟩
  have hc0 : 0 < c := by linarith
  have h1 (t : ℝ) (h : 0 < t) (h' : t ≤ 1) : wb_χ t = 1 :=
    wb_χ.one_of_mem_closedBall (by simpa [wb_χ, abs_of_pos h] using h')
  have he : wb_m c = fun t => S t - S (c * t) := by rw [← hS]; rfl
  have hm (t : ℝ) : deriv (wb_m c) t = deriv S t - c * deriv S (c * t) := by
    have h2 := (hs.differentiable (by simp) (c * t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul c)
    rw [mul_one, mul_comm] at h2
    rw [he]
    exact ((hs.differentiable (by simp) t).hasDerivAt.sub h2).deriv
  have hcm : HasCompactSupport (wb_m c) := by
    rw [he]
    have h := hS ▸ wb_χ.hasCompactSupport
    exact h.sub (by simpa only [smul_eq_mul] using h.comp_smul hc0.ne')
  refine ⟨he ▸ hs.sub (hs.comp (contDiff_const.mul contDiff_id)),
    ⟨1 / c, by positivity, fun t h ht => ?_⟩,
    fun t => abs_sub_le_of_nonneg_of_le wb_χ.nonneg wb_χ.le_one wb_χ.nonneg wb_χ.le_one,
    hcm, fun t => ?_, ?_⟩
  · rw [le_div_iff₀' hc0] at ht
    rw [wb_m, h1 t h (by nlinarith), h1 _ (by positivity) ht, sub_self]
  · rw [hm, show (deriv S t - c * deriv S (c * t)) * t = t * deriv S t - c * t * deriv S (c * t) by
      ring]
    exact (abs_sub _ _).trans (by linarith [hC (c * t), hC t])
  · have h2 := hd.measurable.eNorm
    have h4 : Measurable fun t => ‖deriv S (c * t)‖ₑ := h2.comp (measurable_const_mul c)
    have h3 : ‖c‖ₑ * ∫⁻ t, ‖deriv S (c * t)‖ₑ = ∫⁻ t, ‖deriv S t‖ₑ := by
      conv_rhs => rw [← Real.smul_map_volume_mul_left hc0.ne', lintegral_smul_measure,
        lintegral_map h2 (measurable_const_mul c)]
      rw [Real.eNorm_eq_ofReal_abs, smul_eq_mul]
    calc _ ≤ ∫⁻ t, (‖deriv S t‖ₑ + ‖c‖ₑ * ‖deriv S (c * t)‖ₑ) := lintegral_mono fun t => by
          rw [hm, eNorm_neg, ← eNorm_mul]
          exact eNorm_sub_le (E := ℝ)
      _ = ENNReal.ofReal (2 * ∫ t, ‖deriv S t‖) := by
          rw [lintegral_add_left h2, lintegral_const_mul _ h4, h3, ← two_mul,
            ENNReal.ofReal_mul two_pos.le, ofReal_integral_norm_eq_lintegral_eNorm hi,
            ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- the constant matrices with a single entry -/
private noncomputable def wb_E (j i : Fin N) : (ℝ^N) →L[ℝ] ℝ^N :=
  (EuclideanSpace.proj j : (ℝ^N) →L[ℝ] ℝ).smulRight (𝐞 i)

private theorem wb_hx (hf : ContDiff ℝ ∞ f) : hx f = ∑ j, ∑ i, fun z => ∂[j, i] f z • wb_E j i := by
  funext z
  ext v k
  have h := wa_hx hf z v (𝐞 k)
  have h4 : ((0, v) : 𝕏 N) = ∑ j, v j • 𝐮 j := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    ext k
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [EuclideanSpace.inner_single_right, h4, wa_d] at h
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simpa [wb_E, wa_d, Finset.sum_apply, Pi.single_apply, mul_comm] using h

private theorem wb_sup (v : 𝕏 N) : tsupport (wa_d v f) ⊆ tsupport f :=
  (closure_mono (show support (wa_d v f) ⊆ support (fderiv ℝ f) from fun z hz h =>
    hz (by rw [wa_d, h]; rfl))).trans (tsupport_fderiv_subset ℝ)

private theorem wb_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (𝕏 N)} {q B : ℝ≥0∞} (hq : 1 ≤ q) (E : Fin N → Fin N → F)
    {c : Fin N → Fin N → 𝕏 N → ℝ} (hc : ∀ i j, Continuous (c i j))
    (hB : ∀ i j, eLpNorm (c i j) q μ ≤ B) :
    eLpNorm (∑ i, ∑ j, fun z => c i j z • E i j) q μ ≤ (∑ i, ∑ j, ‖E i j‖₊ : ℝ≥0) * B := by
  push_cast
  simp only [Finset.sum_mul]
  refine (eLpNorm_sum_le hq).trans (Finset.sum_le_sum fun i _ => (eLpNorm_sum_le hq).trans
    (Finset.sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_right (hB i j) _)))
  refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    ((hc i j).smul continuous_const).aestronglyMeasurable (ae_of_all _ fun z => ?_) _
  exact (nnNorm_smul _ _).trans_le (mul_comm _ _).le

/-- Calderón–Zygmund estimate for the Hessian of heat potentials. -/
private theorem hp_hess {p : ℝ} (hN : 0 < N) (hp2 : 2 < p) : ∃ C : ℝ≥0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ f : ℝ × (ℝ^N) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioo 0 τ ×ˢ univ →
    eLpNorm (hx (hp f)) (ENNReal.ofReal p) (volume.restrict (Ioo 0 τ ×ˢ univ)) ≤
      C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hm⟩ := wb_cut
  obtain ⟨C, hC⟩ := wb_cz hN hp2 hA
  refine ⟨(∑ j : Fin N, ∑ i : Fin N, ‖wb_E j i‖₊) * C, fun τ _ hτ f hf hc hs => ?_⟩
  have hT : wb_T f := ⟨hf, hc⟩
  have hg := wa_smooth hf hc
  rw [ENNReal.coe_mul, mul_assoc, wb_hx hg]
  refine wb_sum (by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ p)) wb_E
    (fun _ _ => (wa_d_smooth (wa_d_smooth hg _) _).continuous) fun j i => ?_
  have hu := (hT.d (𝐮 i)).d (𝐮 j)
  have hd (n : ℕ) : wb_M A (wb_m (n + 1)) := hm _ (by linarith [n.cast_nonneg (α := ℝ)])
  rw [wa_comm hT.1 hT.2, wa_comm (hT.d _).1 (hT.d _).2]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => wb_sm (wb_ki (hd n)).locallyIntegrable hu) _
    (wa_smooth hu.1 hu.2).continuous.aestronglyMeasurable ?_).trans
    ((liminf_le_liminf (Eventually.of_forall fun n => (eLpNorm_mono_measure _
      Measure.restrict_le_self).trans (hC _ (hd n) j i f hT))).trans (liminf_const _).le)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (wb_int (wb_ks (hd n)).continuous hu z).1) (wa_int hu.1 hu.2 z).norm
    (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · rw [wb_G, Pi.one_apply, one_mul, mul_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hd n).b _)
  · rcases le_or_gt w.1 0 with hw | hw
    · simp [wb_G, hk, not_lt.2 hw]
    rcases le_or_gt w.1 1 with hw1 | hw1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈2 / w.1⌉₊] with n hn
      have h1 : 2 / w.1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      rw [div_le_iff₀ hw] at h1
      rw [wb_G, wb_m, wb_χ.one_of_mem_closedBall (by simpa [wb_χ, abs_of_pos hw] using hw1),
        wb_χ.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_of_nonneg (by positivity), wb_χ]
          change 2 ≤ _
          nlinarith)]
      simp
    · rw [image_eq_zero_of_notMem_tsupport (f := ∂[j, i] f) fun h => not_lt.2 (?_ : (z - w).1 ≤ 0)
        (hs (wb_sup _ (wb_sup _ h))).1.1]
      · simp
      · rw [Prod.fst_sub]
        linarith [hz.1.2]

end wb

end

section

/-! The linear problem in one coordinate patch. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

local notation "𝔠" =>
  Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.cylinder
local notation "𝔫(" f ", " m ")" => eLpNorm f (ENNReal.ofReal p) m
local notation "𝔭" => ENNReal.ofReal p
local notation "𝔉" => ℝ × (ℝ^N) → ℝ
local notation "𝔏" => (ℝ^N) →L[ℝ] ℝ^N

private theorem wi_d {v : 𝔉} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (gx v) ∧ ContDiff ℝ ∞ (hx v) ∧
    ∀ z : ℝ × ℝ^N, HasFDerivAt (fun x => v (z.1, x)) (innerSL ℝ (gx v z)) z.2 ∧
      HasFDerivAt (fun x => gx v (z.1, x)) (hx v z) z.2 ∧
      HasDerivAt (fun t => v (t, z.2)) (dx v z) z.1 :=
  have h := wd_smooth isOpen_univ hv.contDiffOn
  ⟨contDiffOn_univ.1 h.1, contDiffOn_univ.1 h.2.1, fun z =>
    have h := wd_deriv (t := z.1) (x := z.2) isOpen_univ hv.contDiffOn (mem_univ _)
    ⟨h.1, h.2.1, h.2.2.1⟩⟩

private theorem wi_lin {u v : 𝔉} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (s : ℝ) (z : ℝ × ℝ^N) :
    dx (fun z => u z + s * v z) z = dx u z + s * dx v z ∧
      gx (fun z => u z + s * v z) z = gx u z + s • gx v z ∧
      hx (fun z => u z + s * v z) z = hx u z + s • hx v z := by
  obtain ⟨-, -, hu⟩ := wi_d hu
  obtain ⟨-, -, hv⟩ := wi_d hv
  have h (z : ℝ × ℝ^N) : gx (fun z => u z + s * v z) z = gx u z + s • gx v z :=
    HasGradientAt.gradient (((hu z).1.add ((hv z).1.const_mul s)).congr_fderiv (by ext w; simp))
  refine ⟨((hu z).2.2.add ((hv z).2.2.const_mul s)).deriv, h z, ?_⟩
  simp only [hx, h]
  exact ((hu z).2.1.add ((hv z).2.1.const_smul s)).fderiv

private theorem wi_mul {θ : (ℝ^N) → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : 𝔉, ContDiff ℝ ∞ v → ∀ z,
      dx (fun z => θ z.2 * v z) z = θ z.2 * dx v z ∧
      ‖gx (fun z => θ z.2 * v z) z - θ z.2 • gx v z‖ ≤ C * |v z| ∧
      ‖hx (fun z => θ z.2 * v z) z - θ z.2 • hx v z‖ ≤ C * (|v z| + ‖gx v z‖) := by
  obtain ⟨h1, -, h2⟩ := wi_d (hθ.comp contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × ℝ^N => θ z.2)
  have hg : ContDiff ℝ ∞ (gradient θ) :=
    h1.comp (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)
  have h2 (y) : HasFDerivAt θ (innerSL ℝ (gradient θ y)) y := (h2 (0, y)).1
  have hgc : HasCompactSupport (gradient θ) :=
    (hc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (ℝ^N)).symm) (map_zero _)
  obtain ⟨A, hA⟩ := hgc.exists_bound_of_continuous hg.continuous
  obtain ⟨B, hB⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hB0 := (norm_nonneg _).trans (hB 0)
  refine ⟨2 * A + B, by positivity, fun v hv z => ?_⟩
  obtain ⟨-, -, hv⟩ := wi_d hv
  have h (z : ℝ × ℝ^N) : gx (fun z => θ z.2 * v z) z = θ z.2 • gx v z + v z • gradient θ z.2 :=
    HasGradientAt.gradient (((h2 z.2).mul (hv z).1).congr_fderiv (by ext w; simp))
  refine ⟨((hv z).2.2.const_mul (θ z.2)).deriv, ?_, ?_⟩
  · rw [h, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm]
    nlinarith [hA z.2, abs_nonneg (v z)]
  · have h3 : hx (fun z => θ z.2 * v z) z - θ z.2 • hx v z =
        (innerSL ℝ (gradient θ z.2)).smulRight (gx v z) + (v z • fderiv ℝ (gradient θ) z.2 +
          (innerSL ℝ (gx v z)).smulRight (gradient θ z.2)) := by
      rw [sub_eq_iff_eq_add']
      simp only [hx, h, ← add_assoc]
      exact (((h2 z.2).smul (hv z).2.1).add
        ((hv z).1.smul (hg.differentiable (by simp) z.2).hasFDerivAt)).fderiv.trans
          (by rw [← add_assoc]; rfl)
    have h4 := norm_add₃_le (a := (innerSL ℝ (gradient θ z.2)).smulRight (gx v z))
      (b := v z • fderiv ℝ (gradient θ) z.2) (c := (innerSL ℝ (gx v z)).smulRight (gradient θ z.2))
    rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
      innerSL_apply_norm, innerSL_apply_norm, norm_smul, Real.norm_eq_abs, add_assoc] at h4
    rw [h3]
    nlinarith [mul_nonneg hA0 (abs_nonneg (v z)), mul_nonneg hB0 (norm_nonneg (gx v z)),
      mul_le_mul_of_nonneg_right (hA z.2) (norm_nonneg (gx v z)),
      mul_le_mul_of_nonneg_left (hB z.2) (abs_nonneg (v z))]

private theorem wi_hp {f g : 𝔉} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (s : ℝ) :
    hp (fun z => f z + s * g z) = fun z => hp f z + s * hp g z := by
  funext z
  simp only [hp, mul_add, mul_left_comm _ s]
  rw [integral_add (wa_int hf hfc z) ((wa_int hg hgc z).const_mul s), integral_const_mul]

private theorem wi_tr_lin (a : ℝ) (A B : 𝔏) : tr (a • A + B) = a * tr A + tr B := by
  simp [tr, inner_add_left, inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]

private theorem wi_tr_c : Continuous (tr (N := N)) := by
  unfold tr
  fun_prop

private theorem wi_cj (D H : 𝔏) : ‖D.adjoint ∘L H ∘L D‖ ≤ ‖D‖ * (‖H‖ * ‖D‖) :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (LinearIsometryEquiv.norm_map _ D).le
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (norm_nonneg _))

private theorem wi_conj {D H : 𝔏} {lam δ b : ℝ} (hl : 0 < lam) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hD : ‖D - lam • ContinuousLinearMap.id ℝ (ℝ^N)‖ ≤ δ * lam) (hb : 0 ≤ b)
    (hbl : |b * lam ^ 2 - 1| ≤ δ) :
    |tr H - b * tr (D.adjoint ∘L H ∘L D)| ≤ 7 * N * δ * ‖H‖ := by
  set E := D - lam • ContinuousLinearMap.id ℝ (ℝ^N) with hE
  have h1 : D.adjoint ∘L H ∘L D = lam ^ 2 • H + (lam • (E.adjoint ∘L H + H ∘L E) +
      E.adjoint ∘L H ∘L E) := by
    ext1 x
    simp only [hE, map_sub, map_smul, ContinuousLinearMap.adjoint_id, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
    module
  set F := lam • (E.adjoint ∘L H + H ∘L E) + E.adjoint ∘L H ∘L E
  have hF : ‖F‖ ≤ 3 * δ * lam ^ 2 * ‖H‖ := by
    have h3 : ‖E.adjoint‖ ≤ δ * lam := (LinearIsometryEquiv.norm_map _ E).le.trans hD
    have h4 : ‖E‖ ≤ 1 * lam := hD.trans (by gcongr)
    calc _ ≤ lam * (‖E.adjoint‖ * ‖H‖ + ‖H‖ * ‖E‖) + ‖E‖ * (‖H‖ * ‖E‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (wi_cj E H))
          rw [norm_smul, Real.norm_of_nonneg hl.le]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (E.adjoint.opNorm_comp_le H)
            (H.opNorm_comp_le E))
      _ ≤ lam * (δ * lam * ‖H‖ + ‖H‖ * (δ * lam)) + δ * lam * (‖H‖ * (1 * lam)) := by gcongr
      _ = _ := by ring
  rw [h1, wi_tr_lin]
  calc _ = |(b * lam ^ 2 - 1) * tr H + b * tr F| := by rw [← abs_neg]; congr 1; ring
    _ ≤ δ * (N * ‖H‖) + b * (N * (3 * δ * lam ^ 2 * ‖H‖)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hb]
        gcongr
        exacts [tr_le H, (tr_le F).trans (by gcongr)]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hbl).2] :
        b * lam ^ 2 ≤ 2) (by positivity : (0 : ℝ) ≤ N * (3 * δ * ‖H‖))]

private theorem wi_cyl {s : Set (ℝ^N)} (τ : ℝ) : 𝔠 s τ = volume.restrict (Ioo 0 τ ×ˢ s) :=
  Measure.prod_restrict _ _

private theorem wi_ae {s : Set (ℝ^N)} (hs : MeasurableSet s) (τ : ℝ) : ∀ᵐ z ∂𝔠 s τ, z.2 ∈ s :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hs)

private theorem wi_ms {F : Type*} [NormedAddCommGroup F] {f : (ℝ^N) → F} {s : Set (ℝ^N)}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (τ : ℝ) :
    AEStronglyMeasurable (fun z => f z.2) (𝔠 s τ) :=
  (hf.aestronglyMeasurable hs).comp_snd

/-- the constant of a change of variables with Lipschitz constant `K` -/
private noncomputable def wi_k (N : ℕ) (p K : ℝ) : ℝ≥0∞ :=
  ((wm_map (volume : Measure (ℝ^N)) K.toNNReal).choose : ℝ≥0∞) ^ (1 / ENNReal.ofReal p).toReal

private theorem wi_inv {f : (ℝ^N) → ℝ^N} {s : Set (ℝ^N)} {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ K * ‖f x - f y‖) :
    LeftInvOn (invFunOn f s) f s ∧ LipschitzOnWith K (invFunOn f s) (f '' s) := by
  have hi : InjOn f s := fun x hx y hy hxy => by simpa [hxy, sub_eq_zero] using h x hx y hy
  refine ⟨hi.leftInvOn_invFunOn, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy, dist_eq_norm, dist_eq_norm]
  exact h x hx y hy

private theorem wi_comp {F : Type*} [NormedAddCommGroup F] {f : (ℝ^N) → ℝ^N} {s : Set (ℝ^N)}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) {K : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ K.toNNReal * ‖f x - f y‖) {τ : ℝ} {u : ℝ × (ℝ^N) → F}
    (hu : AEStronglyMeasurable u (𝔠 (f '' s) τ)) :
    AEStronglyMeasurable (fun z => u (z.1, f z.2)) (𝔠 s τ) ∧
      𝔫(fun z => u (z.1, f z.2), 𝔠 s τ) ≤ wi_k N p K * 𝔫(u, 𝔠 (f '' s) τ) := by
  have hm := hf.aemeasurable (μ := volume) hs
  have h0 := (wm_map (volume : Measure (ℝ^N)) K.toNNReal).choose_spec f s _ hs hf (mapsTo_image f s)
    (hs.image_of_continuousOn_injOn hf (wi_inv h).1.injOn)
      (by simpa only [dist_eq_norm] using h)
  have h1 := Measure.map_prod_map_of_aemeasurable (volume.restrict (Ioo 0 τ)) _ aemeasurable_id hm
  have h2 : AEMeasurable (Prod.map id f) ((volume.restrict (Ioo 0 τ)).prod (volume.restrict s)) :=
    by fun_prop
  rw [Measure.map_id] at h1
  have h1 := h1.symm.trans_le ((Measure.prod_mono le_rfl h0).trans_eq (Measure.prod_smul_right
    (_ : ℝ≥0∞)))
  have h3 := (hu.smul_measure _).mono_measure h1
  exact ⟨h3.comp_aemeasurable h2, (eLpNorm_map_measure h3 h2).symm.le.trans
    ((eLpNorm_mono_measure _ h1).trans
      (eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top _ _ hu).le)⟩

private theorem wi_dom {α E F G H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedAddCommGroup H] {m : MeasurableSpace α} {μ : Measure α}
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : α → E} {u : α → F} {v : α → G} {w : α → H}
    (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u μ)
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ) {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (‖u x‖ + ‖v x‖ + ‖w x‖)) :
    eLpNorm f q μ ≤ ENNReal.ofReal C * (eLpNorm u q μ + eLpNorm v q μ + eLpNorm w q μ) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (c := C) (g := fun x => ‖u x‖ + ‖v x‖ + ‖w x‖)
    (h.mono fun x hx => ?_) q).trans ?_
  · rwa [Real.norm_of_nonneg (by positivity)]
  · gcongr
    refine (eLpNorm_add_le hq).trans ((add_le_add (eLpNorm_add_le hq) le_rfl).trans ?_)
    rw [eLpNorm_norm _ hu, eLpNorm_norm _ hv, eLpNorm_norm _ hw]

/-- even test functions supported in `0 < t < τ` -/
private structure wi_T (τ : ℝ) (e : ℝ^N) (g : 𝔉) : Prop where
  sm : ContDiff ℝ ∞ g
  cs : HasCompactSupport g
  sp : tsupport g ⊆ Ioo 0 τ ×ˢ univ
  ev : ∀ t y, g (t, rfl' e y) = g (t, y)

private theorem wi_T.zero (τ : ℝ) (e : ℝ^N) : wi_T τ e fun _ => 0 :=
  ⟨contDiff_const, .zero, by simp [tsupport], fun _ _ => rfl⟩

private theorem wi_T.add {τ : ℝ} {e : ℝ^N} {u v : 𝔉} (hu : wi_T τ e u) (hv : wi_T τ e v) (s : ℝ) :
    wi_T τ e fun z => u z + s * v z where
  sm := hu.sm.add (contDiff_const.mul hv.sm)
  cs := hu.cs.add (hv.cs.mul_left (f := fun _ => s))
  sp := (tsupport_add u fun z => s * v z).trans
    (union_subset hu.sp ((tsupport_mul_subset_right (f := fun _ => s)).trans hv.sp))
  ev t y := by rw [hu.ev, hv.ev]

private theorem wi_refl {e : ℝ^N} (he : ‖e‖ = 1) : MeasurePreserving (rfl' e) ∧ ContDiff ℝ ∞
    (rfl' e) := by
  have h : rfl' e = (ℝ ∙ e)ᗮ.reflection := by
    funext y
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, rfl',
      real_inner_comm]
    simp [he, two_smul, add_smul, two_mul]
  exact ⟨h ▸ LinearIsometryEquiv.measurePreserving _, h ▸ LinearIsometryEquiv.contDiff _⟩

private theorem wi_dens (hp' : 1 ≤ 𝔭) {τ : ℝ} {P : Set (ℝ^N)} (hP : MeasurableSet P)
    (hb : Bornology.IsBounded P) {h : 𝔉} (hh : MemLp h 𝔭 (𝔠 P τ)) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ g : 𝔉, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 τ ×ˢ univ ∧
      𝔫(g - (Ioo 0 τ ×ˢ P).indicator h, volume) ≤ ε := by
  have hms := (measurableSet_Ioo (a := (0 : ℝ)) (b := τ)).prod hP
  have hm := hms.nullMeasurableSet (μ := volume)
  have hc := wi_cyl (s := P) τ
  have hh₀ : MemLp ((Ioo 0 τ ×ˢ P).indicator h) 𝔭 volume :=
    (memLp_indicator_iff_restrict hm).2 (hc ▸ hh)
  obtain ⟨d, hd, hd'⟩ := hh.eLpNorm_indicator_le hp' ENNReal.ofReal_ne_top (ENNReal.half_pos hε.ne')
  obtain ⟨K, hK, hKc, hKd⟩ := hms.exists_isCompact_sdiff_lt (μ := volume)
    ((Metric.isBounded_Ioo 0 τ).prod hb).measure_lt_top.ne hd.ne'
  obtain ⟨K', hKc', h1, h2⟩ := exists_compact_between hKc (isOpen_Ioo.prod isOpen_univ)
    (hK.trans (prod_mono_right (subset_univ P)))
  obtain ⟨a, ha, har, has, ha1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (modelWithCornersSelf ℝ (ℝ × ℝ^N)) isOpen_interior hKc.isClosed h1
  have ha := contMDiff_iff_contDiff.1 ha
  have har (z) : 0 ≤ a z ∧ a z ≤ 1 := har (mem_range_self z)
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
  obtain ⟨g₀, h3, h4, h5⟩ := hh₀.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hp'
    (ε := r) (by exact_mod_cast hr0)
  have hs : tsupport (fun z => a z * g₀ z) ⊆ K' := closure_minimal
    (fun z hz => interior_subset (has.subset (left_ne_zero_of_mul hz))) hKc'.isClosed
  refine ⟨fun z => a z * g₀ z, ha.mul h4, h3.mul_left, hs.trans h2, ?_⟩
  set h₀ := (Ioo 0 τ ×ˢ P).indicator h with hh₀'
  have hm₀ := hh₀.aestronglyMeasurable
  rw [show (fun z => a z * g₀ z) - h₀ = (fun z => a z * (g₀ - h₀) z) +
    fun z => (a z - 1) * h₀ z by funext z; simp; ring, ← ENNReal.add_halves ε]
  refine (eLpNorm_add_le hp').trans (add_le_add ?_ (le_trans ?_ (hd' _ (hms.diff
    hKc.measurableSet).nullMeasurableSet (((hc ▸ Measure.restrict_le_self) _).trans hKd.le))))
  · refine (eLpNorm_mono (g := h₀ - g₀) (ha.continuous.aestronglyMeasurable.mul
      (h4.continuous.aestronglyMeasurable.sub hm₀)) fun z => ?_).trans
        (h5.trans (by simpa using hr.le))
    change ‖a z * (g₀ z - h₀ z)‖ ≤ ‖h₀ z - g₀ z‖
    rw [norm_mul, Real.norm_of_nonneg (har z).1, norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) (har z).2
  · rw [hc, ← eLpNorm_indicator_eq_eLpNorm_restrict hm]
    refine eLpNorm_mono ((ha.continuous.sub continuous_const).aestronglyMeasurable.mul hm₀)
      fun z => ?_
    change ‖(a z - 1) * h₀ z‖ ≤ _
    by_cases h6 : z ∈ Ioo 0 τ ×ˢ P
    · by_cases h7 : z ∈ K
      · simp [(ha1 z).1 h7]
      · rw [hh₀', indicator_of_mem h6, indicator_of_mem h6, indicator_of_mem
          (show z ∈ (Ioo 0 τ ×ˢ P) \ K from ⟨h6, h7⟩), norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2
          ⟨by linarith [(har z).1], by linarith [(har z).2]⟩)
    · simp [hh₀', h6]

private theorem wi_even (hp' : 1 ≤ 𝔭) {τ : ℝ} {P : Set (ℝ^N)} (hP : MeasurableSet P)
    (hb : Bornology.IsBounded P) {e : ℝ^N} (he : ‖e‖ = 1) (hPe : ∀ y ∈ P, 0 < ⟪y, e⟫) {h : 𝔉}
    (hh : MemLp h 𝔭 (𝔠 P τ)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g, wi_T τ e g ∧ 𝔫(g, volume) ≤ 4 * 𝔫(h, 𝔠 P τ) ∧
      𝔫(fun z => h z - g z, 𝔠 P τ) ≤ ε * 𝔫(h, 𝔠 P τ) := by
  have hc := wi_cyl (s := P) τ
  have hms := measurableSet_Ioo (a := (0 : ℝ)) (b := τ) |>.prod hP
  rcases eq_or_ne 𝔫(h, 𝔠 P τ) 0 with h0 | h0
  · exact ⟨_, wi_T.zero τ e, by simp, by simp [h0]⟩
  set A := 𝔫(h, 𝔠 P τ)
  obtain ⟨g₀, h1, h2, h3, h4⟩ := wi_dens hp' hP hb hh (ε := min A (ε * A / 2))
    (lt_min (pos_iff_ne_zero.2 h0) (ENNReal.half_pos (mul_ne_zero hε.ne' h0)))
  obtain ⟨hr, hrc⟩ := wi_refl he
  set R : ℝ × (ℝ^N) → ℝ × ℝ^N := Prod.map id (rfl' e) with hRd
  have hR : MeasurePreserving R volume volume := (MeasurePreserving.id _).prod hr
  have hRc : ContDiff ℝ ∞ R := contDiff_id.prodMap hrc
  have hRR (z) : R (R z) = z := Prod.ext rfl (wm_rfl he z.2).2.1
  set F := g₀ - (Ioo 0 τ ×ˢ P).indicator h with hF
  have hFm : AEStronglyMeasurable F volume := aestronglyMeasurable_of_eLpNorm_ne_top
    (ne_top_of_le_ne_top hh.ne (h4.trans (min_le_left _ _)))
  have h5 : 𝔫(g₀, volume) ≤ 2 * A := by
    rw [← sub_add_cancel g₀ ((Ioo 0 τ ×ˢ P).indicator h), two_mul]
    refine (eLpNorm_add_le hp').trans (add_le_add (h4.trans (min_le_left _ _)) ?_)
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hms.nullMeasurableSet, ← hc]
  have hK := (h2.isCompact.union (h2.isCompact.image hRc.continuous))
  have hs : support (fun z => g₀ z + g₀ (R z)) ⊆ tsupport g₀ ∪ R '' tsupport g₀ := by
    intro z hz
    by_contra h6
    rw [mem_union, not_or] at h6
    have h7 : R z ∉ tsupport g₀ := fun h8 => h6.2 ⟨_, h8, hRR z⟩
    exact hz (by simp [image_eq_zero_of_notMem_tsupport h6.1, image_eq_zero_of_notMem_tsupport h7])
  refine ⟨fun z => g₀ z + g₀ (R z), ⟨h1.add (h1.comp hRc), .of_support_subset_isCompact hK hs,
    (closure_minimal hs hK.isClosed).trans (union_subset h3 ?_), fun t y => ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(h3 hz).1, mem_univ _⟩
  · rw [show R (t, rfl' e y) = (t, y) from hRR (t, y), add_comm]
    rfl
  · refine (eLpNorm_add_le (g := g₀ ∘ R) hp').trans ?_
    rw [eLpNorm_comp_measurePreserving h1.continuous.aestronglyMeasurable hR]
    exact (add_le_add h5 h5).trans (by rw [← add_mul]; norm_num)
  · have h6 : (fun z => h z - (g₀ z + g₀ (R z))) =ᵐ[𝔠 P τ] -F - F ∘ R := by
      rw [hc]
      filter_upwards [ae_restrict_mem hms] with z hz
      have h7 : R z ∉ Ioo 0 τ ×ˢ P := fun h8 => by
        have h9 := hPe _ h8.2
        rw [hRd, Prod.map_snd, (wm_rfl he _).1] at h9
        linarith [hPe _ hz.2]
      simp only [hF, Pi.sub_apply, Pi.neg_apply, comp_apply, indicator_of_mem hz,
        indicator_of_notMem h7]
      ring
    have h7 := h4.trans (min_le_right _ _)
    have h8 (F : 𝔉) : 𝔫(F, 𝔠 P τ) ≤ 𝔫(F, volume) :=
      hc ▸ eLpNorm_mono_measure F Measure.restrict_le_self
    rw [eLpNorm_congr_ae h6, ← ENNReal.add_halves (ε * A)]
    refine (eLpNorm_sub_le hp').trans (add_le_add ?_ ((h8 _).trans ?_))
    · rw [eLpNorm_neg]
      exact (h8 F).trans h7
    · rwa [eLpNorm_comp_measurePreserving hFm hR]

variable {x₀ : ℝ^N} {lam δ τ : ℝ} {c : Ch Ω ρ x₀ lam δ} {b : (ℝ^N) → ℝ} {M : ℝ} {C : ℝ≥0}

local notation "𝔅" => Metric.ball x₀ (Ch.r c)
set_option quotPrecheck false in
local notation "𝔘" => Ω ∩ 𝔅
local notation "k₁" => wi_k N p (2 / lam)
local notation "k₂" => wi_k N p (2 * lam)

variable (p c b M C) in
/-- coordinates with small distortion, and the constant `C` of the estimate for Hessians -/
private structure wi_S : Prop where
  N0 : 0 < N
  p2 : 2 < p
  hΩ : IsC2Domain Ω ρ
  hl : 0 < lam
  δ0 : 0 ≤ δ
  δ1 : δ ≤ 1 / 2
  hb : ContinuousOn b (closure Ω)
  hM : ∀ x ∈ closure Ω, |b x| ≤ M
  hbl : ∀ x ∈ 𝔘, 0 ≤ b x ∧ |b x * lam ^ 2 - 1| ≤ δ
  hC : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ f, wi_T τ c.e f →
    𝔫(hx (hp f), volume.restrict (Ioo 0 τ ×ˢ univ)) ≤ C * 𝔫(f, volume)
  hs : ENNReal.ofReal (7 * N * δ) * (C * 4 * (k₁ * k₂)) ≤ 4⁻¹

private theorem wi_k_top (N : ℕ) (p K : ℝ) : wi_k N p K ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top

private theorem wi_S.p1 (S : wi_S p c b M C) : 1 ≤ 𝔭 :=
  ENNReal.one_le_ofReal.2 (by linarith [S.p2])

private theorem wi_S.geo (S : wi_S p c b M C) : MeasurableSet 𝔘 ∧ ContinuousOn c.Ψ 𝔘 ∧
      (∀ x ∈ 𝔘, ∀ y ∈ 𝔘, ‖x - y‖ ≤ (2 / lam).toNNReal * ‖c.Ψ x - c.Ψ y‖) ∧
      (∀ x ∈ 𝔘, ∀ y ∈ 𝔘, ‖c.Ψ x - c.Ψ y‖ ≤ (2 * lam).toNNReal * ‖x - y‖) ∧
      Bornology.IsBounded (c.Ψ '' 𝔘) := by
  have hl := S.hl
  have hs : 𝔘 ⊆ closure Ω ∩ 𝔅 := inter_subset_inter_left _ subset_closure
  have h1 {x y} (hx : x ∈ 𝔘) (hy : y ∈ 𝔘) : ‖c.Ψ x - c.Ψ y - lam • (x - y)‖ ≤ lam / 2 * ‖x - y‖ :=
    (c.inj x (hs hx) y (hs hy)).trans (by gcongr; nlinarith [S.δ1])
  have h2 (x y : ℝ^N) : ‖lam • (x - y)‖ = lam * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
  have h4 : ∀ x ∈ 𝔘, ∀ y ∈ 𝔘, ‖c.Ψ x - c.Ψ y‖ ≤ (2 * lam).toNNReal * ‖x - y‖ :=
    fun x hx y hy => by
      have h4 := norm_sub_norm_le (c.Ψ x - c.Ψ y) (lam • (x - y))
      rw [h2] at h4
      rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith [h1 hx hy, norm_nonneg (x - y)]
  refine ⟨((om_open S.hΩ).inter Metric.isOpen_ball).measurableSet, c.cΨ.mono hs,
    fun x hx y hy => ?_, h4, ?_⟩
  · have h4 := norm_sub_norm_le (lam • (x - y)) (c.Ψ x - c.Ψ y)
    rw [h2, norm_sub_rev (lam • _)] at h4
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith [h1 hx hy]
  · obtain ⟨B, hB⟩ := Metric.isBounded_iff.1 (S.hΩ.2.1.subset (inter_subset_left (t :=
      𝔅)))
    refine Metric.isBounded_iff.2 ⟨(2 * lam).toNNReal * B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    exact (h4 x hx y hy).trans (mul_le_mul_of_nonneg_left (dist_eq_norm x y ▸ hB hx hy)
      NNReal.zero_le_coe)

private theorem wi_S.key (S : wi_S p c b M C) {F : Type*} [NormedAddCommGroup F] {f : ℝ × (ℝ^N) → F}
    (hf : Continuous f) (τ : ℝ) : AEStronglyMeasurable (fun z => f (z.1, c.Ψ z.2)) (𝔠 𝔘 τ) ∧
      𝔫(fun z => f (z.1, c.Ψ z.2), 𝔠 𝔘 τ) ≤
        k₁ * 𝔫(f, volume.restrict (Ioo 0 τ ×ˢ univ)) := by
  obtain ⟨h1, h2, h3, -⟩ := S.geo
  obtain ⟨h4, h5⟩ := wi_comp (p := p) (τ := τ) h1 h2 h3 hf.aestronglyMeasurable
  exact ⟨h4, h5.trans (mul_le_mul_right (eLpNorm_mono_measure _ ((Measure.prod_restrict _
    _).trans_le (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl))) _)⟩

attribute [local irreducible] wi_k

/-- the right side of the equation in the patch, for a source `g` in the new coordinates -/
private noncomputable def wi_q (c : Ch Ω ρ x₀ lam δ) (b : (ℝ^N) → ℝ) (g : 𝔉) (z : ℝ × ℝ^N) : ℝ :=
  g (z.1, c.Ψ z.2) + (tr (hx (hp g) (z.1, c.Ψ z.2)) -
    b z.2 * tr ((c.D z.2).adjoint ∘L hx (hp g) (z.1, c.Ψ z.2) ∘L c.D z.2))

private theorem wi_q_lin (hN : 0 < N) {u v : 𝔉} (hu : wi_T τ c.e u) (hv : wi_T τ c.e v) (s : ℝ)
    (z : ℝ × ℝ^N) : wi_q c b (fun z => u z + s * v z) z = wi_q c b u z + s * wi_q c b v z := by
  have h (A B D : 𝔏) : D.adjoint ∘L (s • B + A) ∘L D =
      s • (D.adjoint ∘L B ∘L D) + D.adjoint ∘L A ∘L D := by
    ext1 x
    simp
  rw [wi_q, wi_hp hu.sm hu.cs hv.sm hv.cs, (wi_lin (hp_smooth hN hu.sm hu.cs).1
    (hp_smooth hN hv.sm hv.cs).1 s _).2.2, add_comm (hx _ _), h, wi_tr_lin, wi_tr_lin, wi_q, wi_q]
  ring

private theorem wi_q_zero (z : ℝ × ℝ^N) : wi_q c b (fun _ => 0) z = 0 := by
  have h1 : hp (N := N) (fun _ => 0) = fun _ => 0 := by funext z; simp [hp]
  have h2 : hx (N := N) (fun _ => 0) = fun _ => 0 := by funext z; simp [hx, gx, gradient]
  simp [wi_q, h1, h2, tr]

private theorem wi_S.meas (S : wi_S p c b M C) {g : 𝔉} (hg : wi_T τ c.e g) :
    AEStronglyMeasurable (wi_q c b g) (𝔠 𝔘 τ) := by
  have hU := S.geo.1
  have h1 := (S.key (wi_d (hp_smooth S.N0 hg.sm hg.cs).1).2.1.continuous τ).1
  have h2 := wi_ms hU (c.cD.mono (inter_subset_inter_left _ subset_closure)) τ
  have h3 : Continuous fun q : 𝔏 × 𝔏 => q.1.adjoint ∘L q.2 ∘L q.1 :=
    ((wd_adj N).continuous.comp continuous_fst).clm_comp (continuous_snd.clm_comp continuous_fst)
  exact (S.key hg.sm.continuous τ).1.add ((wi_tr_c.comp_aestronglyMeasurable h1).sub
    ((wi_ms hU (S.hb.mono (inter_subset_left.trans subset_closure)) τ).mul
      (wi_tr_c.comp_aestronglyMeasurable (h3.comp_aestronglyMeasurable (h2.prodMk h1)))))

private theorem wi_S.rhs (S : wi_S p c b M C) {h : 𝔉}
    (hh : MemLp h 𝔭 (𝔠 𝔘 τ)) : ∃ g, wi_T τ c.e g ∧
      𝔫(g, volume) ≤ 4 * k₂ * 𝔫(h, 𝔠 𝔘 τ) ∧
      𝔫(fun z => h z - g (z.1, c.Ψ z.2), 𝔠 𝔘 τ) ≤ 4⁻¹ * 𝔫(h, 𝔠 𝔘 τ) := by
  obtain ⟨hU, h1, h2, h3, hPb⟩ := S.geo
  obtain ⟨h4, h5⟩ := wi_inv h2
  have h6 : invFunOn c.Ψ 𝔘 '' (c.Ψ '' 𝔘) = 𝔘 := h4.image_image
  have hP := hU.image_of_continuousOn_injOn h1 h4.injOn
  set A := 𝔫(h, 𝔠 𝔘 τ)
  have h7 := wi_comp (p := p) (u := h) (τ := τ) (K := 2 * lam) hP h5.continuousOn (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [h4 hx, h4 hy]
    exact h3 x hx y hy) (by rw [h6]; exact hh.aestronglyMeasurable)
  rw [h6] at h7
  have h8 : MemLp (fun z : ℝ × ℝ^N => h (z.1, invFunOn c.Ψ 𝔘 z.2)) 𝔭
      (𝔠 (c.Ψ '' 𝔘) τ) := h7.2.trans_lt (ENNReal.mul_lt_top (wi_k_top N p _).lt_top hh)
  obtain ⟨g, hg, hg1, hg2⟩ := wi_even S.p1 hP hPb c.he (by
    rintro _ ⟨x, hx, rfl⟩
    exact c.pos x hx) h8 (ε := 4⁻¹ * (k₁ * k₂)⁻¹) (by
        have := wi_k_top N p
        simp [ENNReal.mul_eq_top, this])
  refine ⟨g, hg, ?_, ?_⟩
  · rw [mul_assoc]
    exact hg1.trans (mul_le_mul_right h7.2 _)
  have h9 := wi_comp (p := p) hU h1 h2
    (h8.aestronglyMeasurable.sub hg.sm.continuous.aestronglyMeasurable)
  calc _ ≤ k₁ * (4⁻¹ * (k₁ * k₂)⁻¹ * (k₂ * A)) := by
        refine (eLpNorm_congr_ae ((wi_ae hU τ).mono fun z hz => ?_)).trans_le (h9.2.trans
          (mul_le_mul_right (hg2.trans (mul_le_mul_right h7.2 _)) _))
        simp [h4 hz]
    _ = 4⁻¹ * ((k₁ * k₂)⁻¹ * (k₁ * k₂)) * A := by ring
    _ ≤ 4⁻¹ * 1 * A := by gcongr; exact ENNReal.inv_mul_le_one _
    _ = _ := by rw [mul_one]

private theorem wi_S.step (S : wi_S p c b M C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {h : 𝔉}
    (hh : MemLp h 𝔭 (𝔠 𝔘 τ)) : ∃ g, wi_T τ c.e g ∧
      𝔫(g, volume) ≤ 4 * k₂ * 𝔫(h, 𝔠 𝔘 τ) ∧
      𝔫(fun z => h z - wi_q c b g z, 𝔠 𝔘 τ) ≤ 2⁻¹ * 𝔫(h, 𝔠 𝔘 τ) := by
  obtain ⟨g, hg, hg1, t1⟩ := S.rhs hh
  refine ⟨g, hg, hg1, ?_⟩
  set A := 𝔫(h, 𝔠 𝔘 τ)
  have hH : 𝔫(fun z => hx (hp g) (z.1, c.Ψ z.2), 𝔠 𝔘 τ) ≤ k₁ * (C * (4 * k₂ * A)) :=
    (S.key (wi_d (hp_smooth S.N0 hg.sm hg.cs).1).2.1.continuous τ).2.trans
      (mul_le_mul_right ((S.hC τ hτ hτ1 g hg).trans (mul_le_mul_right hg1 _)) _)
  have hm := (S.meas hg).sub (S.key hg.sm.continuous τ).1
  have t2 : 𝔫(wi_q c b g - fun z => g (z.1, c.Ψ z.2), 𝔠 𝔘 τ) ≤
      ENNReal.ofReal (7 * N * δ) * (k₁ * (C * (4 * k₂ * A))) := by
    have h1 : ∀ᵐ z ∂𝔠 𝔘 τ, ‖(wi_q c b g - fun z : ℝ × ℝ^N => g (z.1, c.Ψ z.2)) z‖ ≤
        7 * N * δ * ‖hx (hp g) (z.1, c.Ψ z.2)‖ := by
      filter_upwards [wi_ae S.geo.1 τ] with z hz
      rw [Pi.sub_apply, wi_q, add_sub_cancel_left]
      exact wi_conj S.hl S.δ0 (by linarith [S.δ1]) (c.bD _ ⟨subset_closure hz.1, hz.2⟩)
        (S.hbl _ hz).1 (S.hbl _ hz).2
    have h2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm h1 𝔭
    generalize 𝔫(wi_q c b g - fun z => g (z.1, c.Ψ z.2), 𝔠 𝔘 τ) = a at h2 ⊢
    generalize 𝔫(fun z => hx (hp g) (z.1, c.Ψ z.2), 𝔠 𝔘 τ) = a' at h2 hH
    exact h2.trans (by gcongr)
  have t3 : ENNReal.ofReal (7 * N * δ) * (k₁ * (C * (4 * k₂ * A))) ≤ 4⁻¹ * A := by
    rw [show ENNReal.ofReal (7 * N * δ) * (k₁ * (C * (4 * k₂ * A))) =
      ENNReal.ofReal (7 * N * δ) * (C * 4 * (k₁ * k₂)) * A by ring]
    exact mul_le_mul_left S.hs _
  rw [show (fun z => h z - wi_q c b g z) = (fun z => h z - g (z.1, c.Ψ z.2)) -
    (wi_q c b g - fun z => g (z.1, c.Ψ z.2)) by funext z; simp]
  refine (eLpNorm_sub_le S.p1).trans ((add_le_add t1 (t2.trans t3)).trans (le_of_eq ?_))
  rw [← add_mul, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp)
    (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

private theorem wi_S.iter (S : wi_S p c b M C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {f : 𝔉}
    (hf : MemLp f 𝔭 (𝔠 𝔘 τ)) : ∃ G : ℕ → 𝔉, (∀ k, wi_T τ c.e (G k)) ∧
      (∀ k, 𝔫(fun z => f z - wi_q c b (G k) z, 𝔠 𝔘 τ) ≤ 2⁻¹ ^ k * 𝔫(f, 𝔠 𝔘 τ)) ∧
      (∀ k j, 𝔫(fun z => G (k + j) z - G k z, volume) ≤
        2 * (4 * k₂) * (2⁻¹ ^ k * 𝔫(f, 𝔠 𝔘 τ))) ∧ G 0 = fun _ => 0 := by
  let Z := {g : 𝔉 // wi_T τ c.e g ∧ MemLp (fun z => f z - wi_q c b g z) 𝔭 (𝔠 𝔘 τ)}
  have h1 (u : Z) : ∃ v : Z, 𝔫(fun z => v.1 z - u.1 z, volume) ≤
        4 * k₂ * 𝔫(fun z => f z - wi_q c b u.1 z, 𝔠 𝔘 τ) ∧
      𝔫(fun z => f z - wi_q c b v.1 z, 𝔠 𝔘 τ) ≤
        2⁻¹ * 𝔫(fun z => f z - wi_q c b u.1 z, 𝔠 𝔘 τ) := by
    obtain ⟨g, hg, h2, h3⟩ := S.step hτ hτ1 u.2.2
    have h4 : (fun z => f z - wi_q c b u.1 z - wi_q c b g z) =
        fun z => f z - wi_q c b (fun z => u.1 z + 1 * g z) z := by
      funext z
      rw [wi_q_lin S.N0 u.2.1 hg]
      ring
    rw [h4] at h3
    exact ⟨⟨fun z => u.1 z + 1 * g z, u.2.1.add hg 1,
      h3.trans_lt (ENNReal.mul_lt_top (by simp) u.2.2)⟩, by simpa using h2, h3⟩
  choose F hF1 hF2 using h1
  let u₀ : Z := ⟨fun _ => 0, wi_T.zero τ c.e, by simpa [wi_q_zero] using hf⟩
  have h2 (k : ℕ) : 𝔫(fun z => f z - wi_q c b (F^[k] u₀).1 z, 𝔠 𝔘 τ) ≤
      2⁻¹ ^ k * 𝔫(f, 𝔠 𝔘 τ) := by
    induction k with
    | zero => simp [u₀, wi_q_zero]
    | succ k ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (hF2 _).trans (mul_le_mul_right ih _)
  refine ⟨fun k => (F^[k] u₀).1, fun k => (F^[k] u₀).2.1, h2, fun k j => ?_, rfl⟩
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    have h4 := (hF1 (F^[k] u₀)).trans (mul_le_mul_right (h2 k) _)
    rw [← iterate_succ_apply' F k u₀] at h4
    rw [show (fun z => (F^[k + (j + 1)] u₀).1 z - (F^[k] u₀).1 z) =
        (fun z => (F^[k + 1 + j] u₀).1 z - (F^[k + 1] u₀).1 z) +
          fun z => (F^[k + 1] u₀).1 z - (F^[k] u₀).1 z by
      funext z
      rw [show k + (j + 1) = k + 1 + j by ring]
      simp]
    refine (eLpNorm_add_le S.p1).trans ((add_le_add (ih (k + 1)) h4).trans (le_of_eq ?_))
    rw [pow_succ', show 2 * (4 * k₂) * (2⁻¹ * 2⁻¹ ^ k * 𝔫(f, 𝔠 𝔘 τ)) =
      2 * 2⁻¹ * (4 * k₂ * (2⁻¹ ^ k * 𝔫(f, 𝔠 𝔘 τ))) by ring,
      ENNReal.mul_inv_cancel (by simp) (by simp)]
    ring

private theorem wi_S.pb (S : wi_S p c b M C) : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : 𝔉, ContDiff ℝ ∞ v → ∀ t,
    ∀ x ∈ 𝔘,
    (c.pb v).dt t x = c.θ (c.Ψ x) * dx v (t, c.Ψ x) ∧
    ‖c.θ (c.Ψ x) • ((c.D x).adjoint ∘L hx v (t, c.Ψ x) ∘L c.D x)‖ ≤
      4 * lam ^ 2 * ‖hx v (t, c.Ψ x)‖ ∧
    ‖(c.pb v).hess t x - c.θ (c.Ψ x) • ((c.D x).adjoint ∘L hx v (t, c.Ψ x) ∘L c.D x)‖ ≤
      B * (‖v (t, c.Ψ x)‖ + ‖gx v (t, c.Ψ x)‖) := by
  have hl := S.hl
  obtain ⟨A, hA0, hA⟩ := wi_mul c.sθ.1 c.sθ.2.1
  refine ⟨4 * lam ^ 2 * A + |c.K| * (A + 1), by positivity, fun v hv t x hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hA v hv (t, c.Ψ x)
  have h4 : ‖c.D x‖ ≤ 2 * lam := (c.wd_D ⟨subset_closure hm.1, hm.2⟩).trans (by
    rw [abs_of_pos hl]
    nlinarith [S.δ1])
  have hcj (H : 𝔏) : ‖(c.D x).adjoint ∘L H ∘L c.D x‖ ≤ 4 * lam ^ 2 * ‖H‖ :=
    (wi_cj _ H).trans (by
      calc _ ≤ 2 * lam * (‖H‖ * (2 * lam)) := by gcongr
        _ = _ := by ring)
  have hθ := c.sθ.2.2 (c.Ψ x)
  have hs {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) :
      ‖c.θ (c.Ψ x) • a‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  refine ⟨by simpa [Ch.pb, hm.2] using h1, (hs _).trans (hcj _), ?_⟩
  set w : 𝔉 := fun z => c.θ z.2 * v z
  set L := wd_adj N ∘L c.H x with hL
  set B := ‖v (t, c.Ψ x)‖ + ‖gx v (t, c.Ψ x)‖ with hB
  have h5 : ‖L‖ ≤ |c.K| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun h =>
    (LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := ℝ^N)
      (F := ℝ^N)) (c.H x h)).le.trans (((c.H x).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right ((c.bH x hm).trans (le_abs_self _)) (norm_nonneg _)))
  have h6 : ‖gx w (t, c.Ψ x)‖ ≤ (A + 1) * B := by
    have h7 := norm_sub_norm_le (gx w (t, c.Ψ x)) (c.θ (c.Ψ x) • gx v (t, c.Ψ x))
    rw [← Real.norm_eq_abs] at h2
    nlinarith [mul_nonneg hA0 (norm_nonneg (gx v (t, c.Ψ x))), norm_nonneg (v (t, c.Ψ x)),
      hs (gx v (t, c.Ψ x))]
  have h8 : (c.pb v).hess t x - c.θ (c.Ψ x) • ((c.D x).adjoint ∘L hx v (t, c.Ψ x) ∘L c.D x) =
      (c.D x).adjoint ∘L (hx w (t, c.Ψ x) - c.θ (c.Ψ x) • hx v (t, c.Ψ x)) ∘L c.D x +
        L.flip (gx w (t, c.Ψ x)) := by
    simp only [Ch.pb, indicator_of_mem hm.2]
    ext1 h
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, map_sub,
      map_smul, w, hL, wd_adj]
    abel
  rw [h8, add_mul, mul_assoc, mul_assoc |c.K|]
  exact (norm_add_le _ _).trans (add_le_add ((hcj _).trans (mul_le_mul_of_nonneg_left h3
    (by positivity))) (((L.flip).le_opNorm _).trans (by
      rw [ContinuousLinearMap.opNorm_flip]
      gcongr)))

private theorem wi_pb_sub {u v : 𝔉} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (c.pb u).dif (c.pb v) = c.pb fun z => u z + -1 * v z := by
  have h0 {u : 𝔉} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ fun z : ℝ × ℝ^N => c.θ z.2 * u z :=
    (c.sθ.1.comp contDiff_snd).mul hu
  have h1 : (fun z : ℝ × ℝ^N => c.θ z.2 * (u z + -1 * v z)) =
      fun z => c.θ z.2 * u z + -1 * (c.θ z.2 * v z) := by
    funext z
    ring
  have h2 := wi_lin (h0 hu) (h0 hv) (-1)
  simp only [Fd.dif, Fd.lin, Ch.pb, Fd.mk.injEq, h1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext t x <;> by_cases hx : x ∈ 𝔅 <;>
    simp only [indicator_of_mem, indicator_of_notMem, hx, not_false_eq_true, h2, map_add,
      map_smul] <;> try first | ring1 | module
  ext1 h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, map_add, map_smul]
  module

private theorem wi_van {v : 𝔉} {a : ℝ} (ha : 0 < a) (h : ∀ z : ℝ × ℝ^N, z.1 ≤ a → v z = 0) :
    Van (c.pb v) := by
  refine ⟨a / 2, by positivity, fun t ht x => ?_⟩
  set w : 𝔉 := fun z => c.θ z.2 * v z with hw
  have h1 (s : ℝ) (hs : s ≤ a) (y) : w (s, y) = 0 := by simp [hw, h (s, y) hs]
  have h2 (y) : gx w (t, y) = 0 := by simp [gx, gradient, funext (h1 t (by linarith))]
  have h3 (y) : hx w (t, y) = 0 := by simp [hx, funext h2]
  have h4 (y) : dx w (t, y) = 0 := by
    have : (fun s => w (s, y)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show t < a by linarith)] with s hs using h1 s (le_of_lt hs) y
    rw [dx, this.deriv_eq]
    simp
  have h5 (y) : c.θ y * v (t, y) = 0 := h1 t (by linarith) y
  by_cases hm : x ∈ 𝔅
  · simp only [Ch.pb, indicator_of_mem hm]
    change _ = _ ∧ dx w _ = _ ∧ (c.D x).adjoint (gx w _) = _ ∧
      (c.D x).adjoint ∘L hx w _ ∘L c.D x + ContinuousLinearMap.flip _ (gx w _) = _
    simp [h2, h3, h4, h5]
  · simp [Ch.pb, hm]

private theorem wi_ind {F : Type*} [NormedAddCommGroup F] {B : Set (ℝ^N)} (hB : MeasurableSet B)
    {f : ℝ × (ℝ^N) → F} (h : ∀ z : ℝ × ℝ^N, z.2 ∉ B → f z = 0) :
    𝔫(f, 𝔠 Ω τ) = 𝔫(f, 𝔠 (Ω ∩ B) τ) := by
  have h1 : (univ ×ˢ B).indicator f = f := indicator_eq_self.2 fun z hz =>
    ⟨mem_univ _, by_contra fun h2 => hz (h z h2)⟩
  conv_lhs => rw [← h1]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (MeasurableSet.univ.prod hB).nullMeasurableSet]
  unfold Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.cylinder
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hB, inter_comm]

private theorem wi_le {s : Set (ℝ^N)} : 𝔠 (Ω ∩ s) τ ≤ 𝔠 Ω τ :=
  Measure.prod_mono le_rfl (Measure.restrict_mono inter_subset_left le_rfl)

private theorem wi_dif_self (y : Fd N) : Nm p Ω τ (y.dif y) = 0 := by
  have h {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : ℝ × (ℝ^N) → V) :
      𝔫(fun z => (1 : ℝ) • u z + (-1 : ℝ) • u z, 𝔠 Ω τ) = 0 := by
    rw [show (fun z => (1 : ℝ) • u z + (-1 : ℝ) • u z) = 0 by funext z; simp]
    exact eLpNorm_zero
  exact (congrArg₂ (· + ·) (h (uncurry y.dt)) (h (uncurry y.hess))).trans (add_zero 0)

private theorem wi_S.e10 (S : wi_S p c b M C) (hτ : 0 < τ) {g : 𝔉} (hg : wi_T τ c.e g) :
    E10 p Ω ρ τ (c.pb (hp g)) := by
  obtain ⟨h1, -, h2, h3⟩ := hp_smooth S.N0 hg.sm hg.cs
  obtain ⟨g', hn⟩ := c.pb_nice S.N0 S.hΩ S.hl S.δ1 one_pos hτ h1.contDiffOn (h3 c.e c.he hg.ev)
  have hv : Van (c.pb (hp g)) := by
    rcases (tsupport g).eq_empty_or_nonempty with h | h
    · exact wi_van one_pos (h2 1 fun z _ => image_eq_zero_of_notMem_tsupport (by simp [h]))
    · obtain ⟨z₀, hz₀, h5⟩ := hg.cs.isCompact.exists_isMinOn h continuous_fst.continuousOn
      have h6 := (hg.sp hz₀).1.1
      refine wi_van (half_pos h6) (h2 _ fun z hz => image_eq_zero_of_notMem_tsupport fun h7 => ?_)
      linarith [isMinOn_iff.1 h5 z h7]
  have hc := wi_cyl (s := Ω) τ
  have hms := (measurableSet_Ioo (a := (0 : ℝ)) (b := τ)).prod (om_open S.hΩ).measurableSet
  refine ⟨hc ▸ (hn.cdt.mono (prod_mono_left Ioo_subset_Icc_self)).aestronglyMeasurable hms,
    hc ▸ (hn.chess.mono (prod_mono_left Ioo_subset_Icc_self)).aestronglyMeasurable hms,
    fun _ => c.pb (hp g), fun _ => ⟨hv, g', hn⟩, ?_, ?_, ?_⟩
  · exact fun u hu => .of_forall fun _ _ _ => refl_mem_uniformity hu
  · exact fun u hu => .of_forall fun _ _ _ => refl_mem_uniformity hu
  · simp only [wi_dif_self, tendsto_const_nhds]

/-- the function `y.dt - b tr y.hess` -/
private noncomputable def wi_L (b : (ℝ^N) → ℝ) (y : Fd N) (z : ℝ × ℝ^N) : ℝ :=
  y.dt z.1 z.2 - b z.2 * tr (y.hess z.1 z.2)

private theorem wi_S.L (S : wi_S p c b M C) {y : Fd N} (hy : E10 p Ω ρ τ y) :
    AEStronglyMeasurable (wi_L b y) (𝔠 Ω τ) :=
  hy.1.sub ((wi_ms (om_open S.hΩ).measurableSet (S.hb.mono subset_closure) τ).mul
    (wi_tr_c.comp_aestronglyMeasurable hy.2.1))

private theorem wi_S.nm (S : wi_S p c b M C) : ∃ B : ℝ≥0, ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
    ∀ g, wi_T τ c.e g →
    Nm p Ω τ (c.pb (hp g)) ≤ B * 𝔫(g, volume) ∧
    𝔫(fun z => wi_L b (c.pb (hp g)) z - c.θ (c.Ψ z.2) * wi_q c b g z, 𝔠 𝔘 τ) ≤
      B * ENNReal.ofReal (√τ) * 𝔫(g, volume) := by
  have hp' := S.p1
  have hM0 := (abs_nonneg _).trans (S.hM _ (subset_closure S.hΩ.1.nonempty.some_mem))
  obtain ⟨C₁, h1⟩ := hp_low S.N0 (p := p) (by linarith [S.p2])
  obtain ⟨C₃, h30, h3⟩ := S.pb
  have hUm := S.geo.1
  set k := (k₁).toNNReal
  have hk : k₁ = k := (ENNReal.coe_toNNReal (wi_k_top N p _)).symm
  refine ⟨(N + 1 : ℝ).toNNReal * (k * C + k) + (4 * lam ^ 2 + C₃).toNNReal * (k * C + k * C₁) +
    (M * N * C₃).toNNReal * (k * C₁), fun τ hτ hτ1 g hg => ?_⟩
  obtain ⟨hv, heq, -⟩ := hp_smooth S.N0 hg.sm hg.cs
  have hE := S.e10 hτ hg
  set y := c.pb (hp g) with hy
  set A := 𝔫(g, volume)
  have hae := wi_ae hUm τ
  have hdt := hE.1.mono_measure (wi_le (s := 𝔅))
  have hhs := hE.2.1.mono_measure (wi_le (s := 𝔅))
  have m0 : AEStronglyMeasurable (fun _ => (0 : ℝ)) (𝔠 𝔘 τ) := aestronglyMeasurable_const
  have hz : 𝔫(fun _ : ℝ × ℝ^N => (0 : ℝ), 𝔠 𝔘 τ) = 0 := by simp
  obtain ⟨m1, n1⟩ := S.key hv.continuous τ
  obtain ⟨m2, n2⟩ := S.key (wi_d hv).1.continuous τ
  obtain ⟨m3, n3⟩ := S.key (wi_d hv).2.1.continuous τ
  obtain ⟨m4, n4⟩ := S.key hg.sm.continuous τ
  rw [hk] at n1 n2 n3 n4
  have e12 : 𝔫(fun z : ℝ × ℝ^N => hp g (z.1, c.Ψ z.2), 𝔠 𝔘 τ) +
      𝔫(fun z : ℝ × ℝ^N => gx (hp g) (z.1, c.Ψ z.2), 𝔠 𝔘 τ) ≤
        k * (C₁ * ENNReal.ofReal (√τ) * A) := by
    refine (add_le_add n1 n2).trans ?_
    rw [← mul_add]
    exact mul_le_mul_right (h1 τ hτ hτ1 g hg.sm hg.cs hg.sp) _
  have e3 := n3.trans (mul_le_mul_right (S.hC τ hτ hτ1 g hg) _)
  have e4 := n4.trans (mul_le_mul_right (eLpNorm_mono_measure g Measure.restrict_le_self) _)
  have b1 : 𝔫(uncurry y.dt, 𝔠 Ω τ) ≤ ENNReal.ofReal (N + 1) * (k * (C * A) + k * A) := by
    rw [wi_ind Metric.isOpen_ball.measurableSet (B := 𝔅)
      (fun z hz => by simp [uncurry, hy, Ch.pb, hz])]
    refine (wi_dom hp' hdt m3 m4 m0 (C := N + 1) (hae.mono fun z hz => ?_)).trans ?_
    · have hθ := c.sθ.2.2 (c.Ψ z.2)
      rw [uncurry, (h3 _ hv z.1 z.2 hz).1, heq, norm_mul, Real.norm_of_nonneg hθ.1, norm_zero,
        add_zero]
      refine (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ((norm_add_le _ _).trans ?_)
      have h7 := tr_le (hx (hp g) (z.1, c.Ψ z.2))
      rw [← Real.norm_eq_abs] at h7
      nlinarith [norm_nonneg (hx (hp g) (z.1, c.Ψ z.2)),
        mul_nonneg N.cast_nonneg (norm_nonneg (g (z.1, c.Ψ z.2)))]
    · rw [hz, add_zero]
      gcongr
  have b2 : 𝔫(uncurry y.hess, 𝔠 Ω τ) ≤
      ENNReal.ofReal (4 * lam ^ 2 + C₃) * (k * (C * A) + k * (C₁ * 1 * A)) := by
    rw [wi_ind Metric.isOpen_ball.measurableSet (B := 𝔅)
      (fun z hz => by simp [uncurry, hy, Ch.pb, hz])]
    refine (wi_dom hp' hhs m3 m1 m2 (C := 4 * lam ^ 2 + C₃) (hae.mono fun z hz => ?_)).trans ?_
    · obtain ⟨-, h6, h7⟩ := h3 _ hv z.1 z.2 hz
      have h9 := norm_sub_norm_le (y.hess z.1 z.2) (c.θ (c.Ψ z.2) •
        ((c.D z.2).adjoint ∘L hx (hp g) (z.1, c.Ψ z.2) ∘L c.D z.2))
      rw [uncurry]
      have := norm_nonneg (hp g (z.1, c.Ψ z.2))
      have := norm_nonneg (gx (hp g) (z.1, c.Ψ z.2))
      nlinarith [mul_nonneg h30 (norm_nonneg (hx (hp g) (z.1, c.Ψ z.2))),
        (by positivity : 0 ≤ lam ^ 2 * (‖hp g (z.1, c.Ψ z.2)‖ + ‖gx (hp g) (z.1, c.Ψ z.2)‖))]
    · rw [add_assoc]
      gcongr
      exact e12.trans (by gcongr; exact ENNReal.ofReal_le_one.2 (Real.sqrt_le_one.2 hτ1))
  have b3 : 𝔫(fun z => wi_L b y z - c.θ (c.Ψ z.2) * wi_q c b g z, 𝔠 𝔘 τ) ≤
      ENNReal.ofReal (M * N * C₃) * (k * (C₁ * ENNReal.ofReal (√τ) * A)) := by
    refine (wi_dom hp' (((S.L hE).mono_measure wi_le).sub
        ((S.key (c.sθ.1.continuous.comp continuous_snd) τ).1.mul (S.meas hg))) m1 m2 m0
          (C := M * N * C₃) (hae.mono fun z hz => ?_)).trans ?_
    · obtain ⟨h6, -, h7⟩ := h3 _ hv z.1 z.2 hz
      set E := y.hess z.1 z.2 -
        c.θ (c.Ψ z.2) • ((c.D z.2).adjoint ∘L hx (hp g) (z.1, c.Ψ z.2) ∘L c.D z.2) with hE
      have h9 : wi_L b y z - c.θ (c.Ψ z.2) * wi_q c b g z = -(b z.2 * tr E) := by
        rw [wi_L, h6, heq, ← add_sub_cancel (c.θ (c.Ψ z.2) • ((c.D z.2).adjoint ∘L
          hx (hp g) (z.1, c.Ψ z.2) ∘L c.D z.2)) (y.hess z.1 z.2), ← hE, wi_tr_lin, wi_q]
        ring
      change ‖wi_L b y z - c.θ (c.Ψ z.2) * wi_q c b g z‖ ≤ _
      rw [h9, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, norm_zero, add_zero]
      exact (mul_le_mul (S.hM _ (subset_closure hz.1)) ((tr_le E).trans
        (mul_le_mul_of_nonneg_left h7 N.cast_nonneg)) (abs_nonneg _) hM0).trans
          (le_of_eq (by ring))
    · rw [hz, add_zero]
      gcongr
  simp only [ENNReal.coe_add, ENNReal.coe_mul]
  refine ⟨(add_le_add b1 b2).trans ?_, b3.trans ?_⟩
  · rw [add_mul]
    refine le_trans (le_of_eq ?_) le_self_add
    simp only [ENNReal.ofReal]
    ring
  · rw [add_mul, add_mul]
    refine le_trans (le_of_eq ?_) le_add_self
    simp only [ENNReal.ofReal]
    ring

private theorem wi_small (K : ℝ) {X d : ℝ≥0∞} (hX : X ≠ ⊤) (hd : 0 < d) {a : ℝ} (ha : 0 < a) :
    ∃ η, 0 < η ∧ η < a ∧ ENNReal.ofReal (K * η) * X ≤ d := by
  have h := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.comp
    (continuous_const_mul K)).tendsto (0 : ℝ)) (Or.inr hX)
  simp only [comp_apply, mul_zero, ENNReal.ofReal_zero, zero_mul] at h
  exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (((eventually_lt_nhds ha).and
    (h.eventually_le_const hd)).filter_mono nhdsWithin_le_nhds)).exists

/-- The problem in one coordinate patch, up to an error that is small for short times. -/
private theorem patch_solve (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {b : (ℝ^N) → ℝ} (hb : ContinuousOn b (closure Ω)) (hb0 : ∀ x ∈ closure Ω, 0 < b x)
    {x₀ : ℝ^N} (hx₀ : x₀ ∈ closure Ω) : ∃ (r : ℝ) (C : ℝ≥0), 0 < r ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ f : ℝ → (ℝ^N) → ℝ,
      MemLp (uncurry f) (ENNReal.ofReal p) (cylinder Ω τ) →
      (∀ t, ∀ x ∉ Metric.ball x₀ r, f t x = 0) →
      ∃ (y : Fd N) (R : ℝ → (ℝ^N) → ℝ), E10 p Ω ρ τ y ∧
        MemLp (uncurry R) (ENNReal.ofReal p) (cylinder Ω τ) ∧
        (∀ᵐ z ∂cylinder Ω τ, y.dt z.1 z.2 = b z.2 * tr (y.hess z.1 z.2) + f z.1 z.2 + R z.1 z.2) ∧
        Nm p Ω τ y ≤ C * eLpNorm (uncurry f) (ENNReal.ofReal p) (cylinder Ω τ) ∧
        eLpNorm (uncurry R) (ENNReal.ofReal p) (cylinder Ω τ) ≤
          C * ENNReal.ofReal (√τ) * eLpNorm (uncurry f) (ENNReal.ofReal p) (cylinder Ω τ) := by
  have hN0 : 0 < N := by rcases hN with rfl | rfl <;> norm_num
  have hp2 : 2 < p := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨C, hC⟩ := hp_hess hN0 hp2
  obtain ⟨M, hM⟩ := (Metric.isCompact_of_isClosed_isBounded isClosed_closure
    hΩ.2.1.closure).exists_bound_of_continuousOn hb
  have h0 := hb0 x₀ hx₀
  obtain ⟨lam, hl, hl2⟩ : ∃ lam : ℝ, 0 < lam ∧ b x₀ * lam ^ 2 = 1 := ⟨√(b x₀)⁻¹,
    Real.sqrt_pos.2 (inv_pos.2 h0), by rw [Real.sq_sqrt (inv_pos.2 h0).le, mul_inv_cancel₀ h0.ne']⟩
  have k1 := wi_k_top N p (2 / lam)
  have k2 := wi_k_top N p (2 * lam)
  obtain ⟨δ, hδ0, hδ1, hs⟩ := wi_small (7 * N) (X := C * 4 * (wi_k N p (2 / lam) *
    wi_k N p (2 * lam))) (by finiteness) (d := 4⁻¹) (by simp) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨r₁, hr₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hb x₀ hx₀) (δ / lam ^ 2) (by positivity)
  obtain ⟨c, hc⟩ := exists_ch hN0 hΩ hx₀ hl hδ0 hδ1.le hr₁
  have S : wi_S p c b M C := ⟨hN0, hp2, hΩ, hl, hδ0.le, hδ1.le, hb, hM, fun x hx => by
    have h3 := subset_closure hx.1
    have h4 := h1 h3 (lt_of_lt_of_le hx.2 hc)
    rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at h4
    rw [← hl2, ← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < lam ^ 2)]
    exact ⟨(hb0 x h3).le, h4.le⟩, fun τ hτ hτ1 f hf => hC τ hτ hτ1 f hf.sm hf.cs hf.sp, hs⟩
  rename' hp => hq
  have hM := S.hM
  have hM0 := (abs_nonneg _).trans (hM _ (subset_closure hΩ.1.nonempty.some_mem))
  have hp' := S.p1
  obtain ⟨B, h1⟩ := S.nm
  set K : ℝ≥0∞ := 2 * (4 * wi_k N p (2 * lam))
  have hKt : K ≠ ⊤ := by
    have := wi_k_top N p (2 * lam)
    finiteness
  refine ⟨c.r / 8, B * K.toNNReal, by linarith [c.hr], fun τ hτ hτ1 f hf hf0 => ?_⟩
  set A := 𝔫(uncurry f, 𝔠 Ω τ)
  have hA : 𝔫(uncurry f, 𝔠 (Ω ∩ Metric.ball x₀ c.r) τ) ≤ A := eLpNorm_mono_measure _ wi_le
  obtain ⟨G, hG, h2, h3, hG0⟩ := S.iter hτ hτ1 (hf.mono_measure wi_le)
  have h2 (k) := (h2 k).trans (mul_le_mul_right hA _)
  have h3 (k j) := (h3 k j).trans (mul_le_mul_right (mul_le_mul_right hA _) _)
  have hGn (k : ℕ) : 𝔫(G k, volume) ≤ K * A := by simpa [hG0] using h3 0 k
  set a : ℕ → Fd N := fun k => c.pb (hp (G k)) with had
  have ha (k) : E10 p Ω ρ τ (a k) := S.e10 hτ (hG k)
  have hpow : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k * A) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by simp : (2⁻¹ : ℝ≥0∞) < 1)) (Or.inr hf.ne)
  have hdif (k l) : Nm p Ω τ ((a k).dif (a l)) ≤ B * 𝔫(fun z => G k z - G l z, volume) := by
    have h4 (k) := (hp_smooth hN0 (hG k).sm (hG k).cs).1
    have h5 := (h1 τ hτ hτ1 _ ((hG k).add (hG l) (-1))).1
    rw [wi_hp (hG k).sm (hG k).cs (hG l).sm (hG l).cs, ← wi_pb_sub (h4 k) (h4 l)] at h5
    simpa [sub_eq_add_neg] using h5
  obtain ⟨y, hy, hlim⟩ := E10.complete hN hΩ hq hτ hτ1 ha fun ε hε => by
    have h4 := ENNReal.Tendsto.const_mul hpow (a := B * (2 * K)) (Or.inr (by finiteness))
    rw [mul_zero] at h4
    obtain ⟨n, hn⟩ := (h4.eventually_le_const hε).exists
    refine ⟨n, fun k hk l hl => (hdif k l).trans (le_trans ?_ hn)⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [mul_assoc, mul_assoc, two_mul, show (fun z => G (n + i) z - G (n + j) z) =
      (fun z => G (n + i) z - G n z) - fun z => G (n + j) z - G n z by funext z; simp]
    exact mul_le_mul_right ((eLpNorm_sub_le hp').trans (add_le_add (h3 n i) (h3 n j))) _
  have hR1 (k) : 𝔫(wi_L b (a k) - wi_L b y, 𝔠 Ω τ) ≤
      ENNReal.ofReal (1 + M * N) * Nm p Ω τ ((a k).dif y) := by
    refine (wi_dom hp' ((S.L (ha k)).sub (S.L hy))
      (((ha k).1.const_mul 1).add (hy.1.const_mul (-1)))
      (((ha k).2.1.const_smul (1 : ℝ)).add (hy.2.1.const_smul (-1 : ℝ)))
        (aestronglyMeasurable_const (b := (0 : ℝ))) (C := 1 + M * N)
          ((wi_ae (om_open hΩ).measurableSet τ).mono fun z hz => ?_)).trans (by
            rw [show 𝔫(fun _ : ℝ × ℝ^N => (0 : ℝ), 𝔠 Ω τ) = 0 from eLpNorm_zero, add_zero]
            exact le_rfl)
    set v := 1 * (a k).dt z.1 z.2 + -1 * y.dt z.1 z.2 with hv
    set H := (1 : ℝ) • (a k).hess z.1 z.2 + (-1 : ℝ) • y.hess z.1 z.2 with hH
    have h4 : (wi_L b (a k) - wi_L b y) z = v - b z.2 * tr H := by
      rw [hH, wi_tr_lin, ← add_zero ((-1 : ℝ) • y.hess z.1 z.2), wi_tr_lin]
      simp [tr, wi_L, hv]
      ring
    change ‖(wi_L b (a k) - wi_L b y) z‖ ≤ (1 + M * N) * (‖v‖ + ‖H‖ + ‖(0 : ℝ)‖)
    rw [h4, norm_zero, add_zero]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Real.norm_eq_abs (b _), Real.norm_eq_abs (tr _)]
    have h5 := mul_le_mul (hM z.2 (subset_closure hz)) (tr_le H) (abs_nonneg _) hM0
    nlinarith [mul_nonneg (mul_nonneg hM0 N.cast_nonneg) (norm_nonneg v), norm_nonneg H]
  have hR2 (k) : 𝔫(wi_L b (a k) - uncurry f, 𝔠 Ω τ) ≤
      2⁻¹ ^ k * A + B * ENNReal.ofReal (√τ) * (K * A) := by
    have h5 := (h1 τ hτ hτ1 _ (hG k)).2
    set Q : 𝔉 := fun z => wi_L b (c.pb (hp (G k))) z - c.θ (c.Ψ z.2) * wi_q c b (G k) z
    have hm : AEStronglyMeasurable Q (𝔠 (Ω ∩ Metric.ball x₀ c.r) τ) :=
      aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top (by
        have := ((hGn k).trans_lt (ENNReal.mul_lt_top hKt.lt_top hf)).ne
        finiteness) h5)
    rw [wi_ind Metric.isOpen_ball.measurableSet (B := Metric.ball x₀ c.r) fun z hz => by
      have h4 : f z.1 z.2 = 0 := hf0 _ _ fun h => hz (Metric.ball_subset_ball
        (by linarith [c.hr]) h)
      simp [wi_L, a, Ch.pb, hz, h4, uncurry, tr], ← sub_add_cancel (wi_L b (a k) - uncurry f) Q]
    refine (eLpNorm_add_le hp').trans (add_le_add ((eLpNorm_mono_ae
      ((((S.L (ha k)).sub hf.aestronglyMeasurable).mono_measure wi_le).sub hm)
        ((wi_ae S.geo.1 τ).mono fun z hz => ?_)).trans (h2 k))
          (h5.trans (mul_le_mul_right (hGn k) _)))
    have hθ := c.sθ.2.2 (c.Ψ z.2)
    have h8 : f z.1 z.2 = c.θ (c.Ψ z.2) * f z.1 z.2 := by
      by_cases h9 : z.2 ∈ Metric.ball x₀ (c.r / 8)
      · rw [c.oneθ _ (subset_tsupport _ (by
          rw [mem_support, c.oneχ _ ⟨subset_closure hz.1, h9⟩]
          exact one_ne_zero)), one_mul]
      · rw [hf0 _ _ h9, mul_zero]
    have h9 : ((wi_L b (a k) - uncurry f) - Q) z =
        -(c.θ (c.Ψ z.2) * (f z.1 z.2 - wi_q c b (G k) z)) := by
      simp only [Q, had, Pi.sub_apply, uncurry]
      linear_combination -h8
    rw [h9, norm_neg, norm_mul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hR : 𝔫(wi_L b y - uncurry f, 𝔠 Ω τ) ≤ B * ENNReal.ofReal (√τ) * (K * A) := by
    have h4 := (hpow.add (tendsto_const_nhds (x := B * ENNReal.ofReal (√τ) * (K * A)))).add
      (ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := 1 + M * N))))
    rw [zero_add, mul_zero, add_zero] at h4
    refine ge_of_tendsto' h4 fun k => ?_
    rw [show wi_L b y - uncurry f = (wi_L b (a k) - uncurry f) - (wi_L b (a k) - wi_L b y) by abel]
    exact (eLpNorm_sub_le hp').trans (add_le_add (hR2 k) (hR1 k))
  have hNm : Nm p Ω τ y ≤ B * (K * A) := by
    have h4 := (tendsto_const_nhds (x := B * (K * A))).add hlim
    rw [add_zero] at h4
    refine ge_of_tendsto' h4 fun k => ?_
    have h0 {V : Type} [AddCommGroup V] [Module ℝ V] (x y : V) :
        y = x - ((1 : ℝ) • x + (-1 : ℝ) • y) := by module
    have h5 : uncurry y.dt = uncurry (a k).dt - uncurry ((a k).dif y).dt :=
      funext fun z => h0 ((a k).dt z.1 z.2) (y.dt z.1 z.2)
    have h6 : uncurry y.hess = uncurry (a k).hess - uncurry ((a k).dif y).hess :=
      funext fun z => h0 ((a k).hess z.1 z.2) (y.hess z.1 z.2)
    refine le_trans ?_ (add_le_add ((h1 τ hτ hτ1 _ (hG k)).1.trans (mul_le_mul_right (hGn k) _))
      le_rfl)
    rw [Nm, h5, h6]
    refine (add_le_add (eLpNorm_sub_le hp') (eLpNorm_sub_le hp')).trans (le_of_eq ?_)
    rw [Nm, Nm]
    ring
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hKt]
  refine ⟨y, fun t x => wi_L b y (t, x) - f t x, hy, hR.trans_lt ?_, .of_forall fun z => ?_,
    mul_assoc _ _ A ▸ hNm, hR.trans (le_of_eq (by ring))⟩
  · have := hf.ne
    finiteness
  · simp only [wi_L]
    ring

end

section

/-! The linear problem: patching and iteration. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

private theorem wj_add {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q) (a b : ℝ) (f g : α → F) :
    eLpNorm (a • f + b • g) q μ ≤ ‖a‖ₑ * eLpNorm f q μ + ‖b‖ₑ * eLpNorm g q μ :=
  (eLpNorm_add_le hq).trans (add_le_add eLpNorm_const_smul_le eLpNorm_const_smul_le)

private theorem wj_nm (hp : 1 ≤ p) (T a b : ℝ) (x y : Fd N) :
    Nm p Ω T (Fd.lin a x b y) ≤ ‖a‖ₑ * Nm p Ω T x + ‖b‖ₑ * Nm p Ω T y := by
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have h₁ := wj_add (μ := cylinder Ω T) hp' a b (uncurry x.dt) (uncurry y.dt)
  have h₂ := wj_add (μ := cylinder Ω T) hp' a b (uncurry x.hess) (uncurry y.hess)
  unfold Nm
  rw [mul_add, mul_add, add_add_add_comm]
  exact add_le_add h₁ h₂

private theorem wj_tr (A B : (ℝ^N) →L[ℝ] ℝ^N) (a b : ℝ) : tr
    (a • A + b • B) = a * tr A + b * tr B := by
  simp [tr, inner_add_left, inner_smul_left, Finset.sum_add_distrib, Finset.mul_sum]

/-- Solvability up to a small error with constant `C`, for right sides vanishing outside `A`. -/
private def wjS (b : (ℝ^N) → ℝ) (p : ℝ) (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (A : Set (ℝ^N)) (C : ℝ≥0) :
    Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ f : ℝ → (ℝ^N) → ℝ,
    MemLp (uncurry f) (ENNReal.ofReal p) (cylinder Ω τ) → (∀ t, ∀ x ∉ A, f t x = 0) →
    ∃ (y : Fd N) (R : ℝ → (ℝ^N) → ℝ), E10 p Ω ρ τ y ∧
      MemLp (uncurry R) (ENNReal.ofReal p) (cylinder Ω τ) ∧
      (∀ᵐ z ∂cylinder Ω τ, y.dt z.1 z.2 = b z.2 * tr (y.hess z.1 z.2) + f z.1 z.2 + R z.1 z.2) ∧
      Nm p Ω τ y ≤ C * eLpNorm (uncurry f) (ENNReal.ofReal p) (cylinder Ω τ) ∧
      eLpNorm (uncurry R) (ENNReal.ofReal p) (cylinder Ω τ) ≤
        C * ENNReal.ofReal (√τ) * eLpNorm (uncurry f) (ENNReal.ofReal p) (cylinder Ω τ)

private theorem wj_ind {A : Set (ℝ^N)} (hA : MeasurableSet A) {f : ℝ → (ℝ^N) → ℝ} {q : ℝ≥0∞} {τ : ℝ}
    (hf : MemLp (uncurry f) q (cylinder Ω τ)) :
    MemLp (uncurry fun t => A.indicator (f t)) q (cylinder Ω τ) ∧
      eLpNorm (uncurry fun t => A.indicator (f t)) q (cylinder Ω τ) ≤
        eLpNorm (uncurry f) q (cylinder Ω τ) :=
  have h := (measurable_snd hA).nullMeasurableSet (μ := cylinder Ω τ)
  ⟨hf.indicator h, eLpNorm_indicator_le _ h⟩

/-- One step: a solution up to an error that is small for short times. -/
private theorem wj_step (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {b : (ℝ^N) → ℝ} (hb : ContinuousOn b (closure Ω)) (hb0 : ∀ x ∈ closure Ω, 0 < b x) :
    ∃ C : ℝ≥0, wjS b p Ω ρ univ C := by
  have hp1 : 1 ≤ p := by linarith [N.cast_nonneg (α := ℝ)]
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp1
  have hop : IsOpen Ω := hΩ.2.2.2.1 ▸ isOpen_lt hΩ.2.2.1.continuous continuous_const
  obtain ⟨A, C, hA, mA, h⟩ : ∃ (A : Set (ℝ^N)) (C : ℝ≥0), closure Ω ⊆ A ∧ MeasurableSet A ∧
      wjS b p Ω ρ A C := by
    refine hΩ.2.1.isCompact_closure.induction_on (p := fun S => ∃ (A : Set (ℝ^N)) (C : ℝ≥0),
      S ⊆ A ∧ MeasurableSet A ∧ wjS b p Ω ρ A C) ?_
      (fun s t hst ⟨A, C, h, h'⟩ => ⟨A, C, hst.trans h, h'⟩) ?_ ?_
    · obtain ⟨x, hx⟩ := hΩ.1.nonempty
      obtain ⟨r, C, -, h⟩ := patch_solve hN hΩ hp hb hb0 (subset_closure hx)
      exact ⟨_, C, empty_subset _, Metric.isOpen_ball.measurableSet, h⟩
    · rintro s t ⟨A, C, hA, mA, h⟩ ⟨A', C', hA', mA', h'⟩
      refine ⟨A ∪ A', C + C', union_subset_union hA hA', mA.union mA', fun τ h0 h1 f hf hz => ?_⟩
      obtain ⟨m₁, n₁⟩ := wj_ind mA hf
      obtain ⟨m₂, n₂⟩ := wj_ind mA.compl hf
      obtain ⟨y, R, hy, hR, he, hn, hr⟩ := h τ h0 h1 _ m₁ fun t x hx => indicator_of_notMem hx _
      obtain ⟨y', R', hy', hR', he', hn', hr'⟩ := h' τ h0 h1 _ m₂ fun t x hx => by
        by_cases hxA : x ∈ A
        · simp [hxA]
        · simp [hxA, hz t x (by simp [hxA, hx])]
      refine ⟨y.add y', R + R', (E1.ops hΩ hp1 h0).2.2.1 hy hy' 1 1, hR.add hR', ?_, ?_, ?_⟩
      · filter_upwards [he, he'] with z hz hz'
        have := congrFun (indicator_self_add_compl A (f z.1)) z.2
        simp only [Pi.add_apply] at this
        simp only [Fd.add, Fd.lin, wj_tr, hz, hz', Pi.add_apply]
        linear_combination this
      · refine (wj_nm hp1 _ _ _ _ _).trans ?_
        simp only [eNorm_one, one_mul, ENNReal.coe_add, add_mul]
        exact add_le_add (hn.trans (by gcongr)) (hn'.trans (by gcongr))
      · refine (eLpNorm_add_le (f := uncurry R) (g := uncurry R') hp').trans ?_
        simp only [ENNReal.coe_add, add_mul]
        exact add_le_add (hr.trans (by gcongr)) (hr'.trans (by gcongr))
    · intro x hx
      obtain ⟨r, C, hr, h⟩ := patch_solve hN hΩ hp hb hb0 hx
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), _, C, subset_rfl,
        Metric.isOpen_ball.measurableSet, h⟩
  refine ⟨C, fun τ h0 h1 f hf _ => ?_⟩
  obtain ⟨m₁, n₁⟩ := wj_ind mA hf
  obtain ⟨y, R, hy, hR, he, hn, hr⟩ := h τ h0 h1 _ m₁ fun t x hx => indicator_of_notMem hx _
  refine ⟨y, R, hy, hR, ?_, hn.trans (by gcongr), hr.trans (by gcongr)⟩
  filter_upwards [he, Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hop.measurableSet)]
    with z hz hz'
  rwa [indicator_of_mem (hA (subset_closure hz'))] at hz

end

section

/-! The linear problem: iteration. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

private theorem wj_ext {x y : Fd N} (h₁ : ∀ t u, x.val t u = y.val t u)
    (h₂ : ∀ t u, x.dt t u = y.dt t u)
    (h₃ : ∀ t u, x.grad t u = y.grad t u) (h₄ : ∀ t u, x.hess t u = y.hess t u) : x = y := by
  cases x
  cases y
  congr <;> funext t u
  exacts [h₁ t u, h₂ t u, h₃ t u, h₄ t u]

private theorem wj_tri (hp : 1 ≤ p) (T : ℝ) (x y z : Fd N) :
    Nm p Ω T (x.dif z) ≤ Nm p Ω T (x.dif y) + Nm p Ω T (y.dif z) := by
  have : x.dif z = Fd.lin 1 (x.dif y) 1 (y.dif z) := by
    apply wj_ext <;> intros <;> simp only [Fd.dif, Fd.lin] <;> first | ring1 | module
  simpa [this] using wj_nm (Ω := Ω) hp T 1 1 (x.dif y) (y.dif z)

private theorem wj_sym (hp : 1 ≤ p) (T : ℝ) (x y : Fd N) : Nm p Ω T (x.dif y) ≤ Nm p Ω T
    (y.dif x) := by
  have : x.dif y = Fd.lin (-1) (y.dif x) 0 x := by
    apply wj_ext <;> intros <;> simp only [Fd.dif, Fd.lin] <;> first | ring1 | module
  simpa [this] using wj_nm (Ω := Ω) hp T (-1) 0 (y.dif x) x

/-- The defect of the linear equation is controlled by `Nm` of the distance to approximations. -/
private theorem wj_lim (hΩ : IsC2Domain Ω ρ) (hp : 1 ≤ p) {b : (ℝ^N) → ℝ} {B : ℝ}
    (hb : ContinuousOn b (closure Ω)) (hB : ∀ x ∈ closure Ω, |b x| ≤ B) {τ : ℝ} {x y : Fd N}
    {g e : ℝ → (ℝ^N) → ℝ} (hx : AEStronglyMeasurable (uncurry x.hess) (cylinder Ω τ))
    (hy : AEStronglyMeasurable (uncurry y.hess) (cylinder Ω τ))
    (he : ∀ᵐ z ∂cylinder Ω τ,
      x.dt z.1 z.2 = b z.2 * tr (x.hess z.1 z.2) + g z.1 z.2 - e z.1 z.2) :
    eLpNorm (fun z : ℝ × ℝ^N => y.dt z.1 z.2 - b z.2 * tr (y.hess z.1 z.2) - g z.1 z.2)
      (ENNReal.ofReal p) (cylinder Ω τ) ≤ (1 + ENNReal.ofReal (B * N)) * Nm p Ω τ (x.dif y) +
        eLpNorm (uncurry e) (ENNReal.ofReal p) (cylinder Ω τ) := by
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hop : IsOpen Ω := hΩ.2.2.2.1 ▸ isOpen_lt hΩ.2.2.1.continuous continuous_const
  have hm : ∀ᵐ z ∂cylinder Ω τ, z.2 ∈ Ω :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hop.measurableSet)
  have ht : Continuous (tr (N := N)) := by unfold tr; fun_prop
  have hh : AEStronglyMeasurable (uncurry (x.dif y).hess) (cylinder Ω τ) :=
    (hx.const_smul (1 : ℝ)).add (hy.const_smul (-1 : ℝ))
  have h₂ : eLpNorm (fun z : ℝ × ℝ^N => b z.2 * tr ((x.dif y).hess z.1 z.2)) (ENNReal.ofReal p)
      (cylinder Ω τ) ≤ ENNReal.ofReal (B * N) *
        eLpNorm (uncurry (x.dif y).hess) (ENNReal.ofReal p) (cylinder Ω τ) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.mul (AEStronglyMeasurable.comp_snd
      ((hb.mono subset_closure).aestronglyMeasurable hop.measurableSet))
      (ht.comp_aestronglyMeasurable hh)) ?_ _
    filter_upwards [hm] with z hz
    rw [Pi.mul_apply, norm_mul, mul_assoc]
    exact mul_le_mul (hB _ (subset_closure hz)) (tr_le _) (norm_nonneg _)
      ((abs_nonneg _).trans (hB _ (subset_closure hz)))
  have h₁ : (fun z : ℝ × ℝ^N => y.dt z.1 z.2 - b z.2 * tr (y.hess z.1 z.2) - g z.1 z.2)
      =ᵐ[cylinder Ω τ] ((-1 : ℝ) • uncurry (x.dif y).dt + (1 : ℝ) • fun z : ℝ × ℝ^N =>
        b z.2 * tr ((x.dif y).hess z.1 z.2)) + (-1 : ℝ) • uncurry e := by
    filter_upwards [he] with z hz
    simp only [Fd.dif, Fd.lin, wj_tr, Pi.add_apply, Pi.smul_apply, uncurry_def, smul_eq_mul, hz]
    ring
  rw [eLpNorm_congr_ae h₁]
  refine (eLpNorm_add_le hp').trans (add_le_add ((wj_add hp' _ _ _ _).trans ?_)
    (eLpNorm_const_smul_le.trans (by simp)))
  simp only [eNorm_neg, eNorm_one, one_mul, add_mul, Nm]
  exact add_le_add le_self_add (h₂.trans (by gcongr; exact le_add_self))

private theorem lin_solve (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {b : (ℝ^N) → ℝ} (hb : ContinuousOn b (closure Ω)) (hb0 : ∀ x ∈ closure Ω, 0 < b x) :
    ∃ (τ₀ : ℝ) (C : ℝ≥0), 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ g : ℝ → (ℝ^N) → ℝ,
      MemLp (uncurry g) (ENNReal.ofReal p) (cylinder Ω τ) → ∃ y : Fd N, E10 p Ω ρ τ y ∧
        (∀ᵐ z ∂cylinder Ω τ, y.dt z.1 z.2 = b z.2 * tr (y.hess z.1 z.2) + g z.1 z.2) ∧
        Nm p Ω τ y ≤ C * eLpNorm (uncurry g) (ENNReal.ofReal p) (cylinder Ω τ) := by
  have hp1 : 1 ≤ p := by linarith [N.cast_nonneg (α := ℝ)]
  obtain ⟨C, hC⟩ := wj_step hN hΩ hp hb hb0
  obtain ⟨B, hB⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hb
  have hd : (0 : ℝ) < 2 * (C + 1) := by positivity
  have hτ₀ : (1 / (2 * (C + 1)) : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one hd).2 (by linarith [C.coe_nonneg]))
  refine ⟨(1 / (2 * (C + 1))) ^ 2, 2 * C, by positivity, hτ₀, fun τ h0 hτ g hg => ?_⟩
  have h1 := hτ.trans hτ₀
  have hs : C * ENNReal.ofReal √τ ≤ 2⁻¹ := by
    have : (C : ℝ) * √τ ≤ 2⁻¹ := by
      have h := Real.sqrt_le_sqrt hτ
      rw [Real.sqrt_sq (by positivity)] at h
      refine (mul_le_mul_of_nonneg_left h C.coe_nonneg).trans ?_
      rw [mul_one_div, div_le_iff₀ hd]
      linarith
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact (ENNReal.ofReal_le_ofReal this).trans_eq (by simp [ENNReal.ofReal_inv_of_pos])
  let nr (f : ℝ → (ℝ^N) → ℝ) := eLpNorm (uncurry f) (ENNReal.ofReal p) (cylinder Ω τ)
  let X := {s : Fd N × (ℝ → (ℝ^N) → ℝ) // E10 p Ω ρ τ s.1 ∧
    MemLp (uncurry s.2) (ENNReal.ofReal p) (cylinder Ω τ) ∧ ∀ᵐ z ∂cylinder Ω τ,
      s.1.dt z.1 z.2 = b z.2 * tr (s.1.hess z.1 z.2) + g z.1 z.2 - s.2 z.1 z.2}
  have hstep (s : X) : ∃ s' : X, Nm p Ω τ (s'.1.1.dif s.1.1) ≤ C * nr s.1.2 ∧
      nr s'.1.2 ≤ 2⁻¹ * nr s.1.2 := by
    obtain ⟨⟨x, e⟩, hx, he, hxe⟩ := s
    obtain ⟨y, R, hy, hR, h, hn, hr⟩ := hC τ h0 h1 e he fun _ x hx => (hx (mem_univ x)).elim
    refine ⟨⟨⟨x.add y, -R⟩, (E1.ops hΩ hp1 h0).2.2.1 hx hy 1 1, hR.neg, ?_⟩, ?_, ?_⟩
    · filter_upwards [hxe, h] with z hz hz'
      simp only [Fd.add, Fd.lin, wj_tr, hz, hz', Pi.neg_apply]
      ring
    · have : (x.add y).dif x = y := by
        apply wj_ext <;> intros <;> simp only [Fd.dif, Fd.lin, Fd.add] <;> first | ring1 | module
      exact (congrArg _ this).trans_le hn
    · refine (eLpNorm_neg (uncurry R) _ _).trans_le (hr.trans ?_)
      gcongr
  obtain ⟨y₀, -, hy₀, -⟩ := hC τ h0 h1 0 MemLp.zero fun _ _ _ => rfl
  let s₀ : X := ⟨⟨Fd.lin 0 y₀ 0 y₀, g⟩, (E1.ops hΩ hp1 h0).2.2.1 hy₀ hy₀ 0 0, hg,
    .of_forall fun z => by simp [Fd.lin, tr]⟩
  choose F hF hF' using hstep
  let S (n : ℕ) : X := F^[n] s₀
  have hS (n : ℕ) : S (n + 1) = F (S n) := iterate_succ_apply' F n s₀
  have hE (n : ℕ) : nr (S n).1.2 ≤ 2⁻¹ ^ n * nr g := by
    induction n with
    | zero => simp [S, s₀]
    | succ n ih =>
      rw [hS, pow_succ', mul_assoc]
      exact (hF' _).trans (by gcongr)
  have hT (k n : ℕ) : Nm p Ω τ ((S (k + n)).1.1.dif (S k).1.1) + 2 * C * nr (S (k + n)).1.2 ≤
      2 * C * nr (S k).1.2 := by
    induction n with
    | zero =>
      have : Nm p Ω τ ((S k).1.1.dif (S k).1.1) = 0 := by
        have : (S k).1.1.dif (S k).1.1 = Fd.lin 0 (S k).1.1 0 (S k).1.1 := by
          apply wj_ext <;> intros <;> simp only [Fd.dif, Fd.lin] <;> first | ring1 | module
        simpa [this] using wj_nm (Ω := Ω) hp1 τ 0 0 (S k).1.1 (S k).1.1
      simp [this]
    | succ n ih =>
      refine le_trans ?_ ih
      rw [← add_assoc, hS]
      have h₂ : 2 * C * nr (F (S (k + n))).1.2 ≤ C * nr (S (k + n)).1.2 :=
        (mul_le_mul_right (hF' _) _).trans_eq (by
          rw [mul_comm 2 (C : ℝ≥0∞), mul_assoc, ← mul_assoc 2,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul])
      refine (add_le_add ((wj_tri hp1 τ _ (S (k + n)).1.1 _).trans (add_le_add_left (hF _) _))
        h₂).trans_eq (by ring)
  have hlim (c : ℝ≥0∞) (hc : c ≠ ⊤) : Tendsto (fun n : ℕ => c * nr (S n).1.2) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := c * nr g)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      (Or.inr (ENNReal.mul_ne_top hc hg.ne))
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => (mul_le_mul_right (hE n) c).trans_eq (by ring)
  obtain ⟨y, hy, hyl⟩ := E10.complete hN hΩ hp h0 h1 (fun n => (S n).2.1) fun ε hε => by
    obtain ⟨K, hK⟩ := ((hlim (2 * (2 * C)) (by finiteness)).eventually (ge_mem_nhds hε)).exists
    have h (k) (hk : K ≤ k) : Nm p Ω τ ((S k).1.1.dif (S K).1.1) ≤ 2 * C * nr (S K).1.2 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact le_self_add.trans (hT K n)
    exact ⟨K, fun k hk l hl => (wj_tri hp1 τ _ (S K).1.1 _).trans <| (add_le_add (h k hk)
      ((wj_sym hp1 τ _ _).trans (h l hl))).trans <| (by ring : _ = _).trans_le hK⟩
  refine ⟨y, hy, ?_, ?_⟩
  · have h : Tendsto (fun n => (1 + ENNReal.ofReal (B * N)) * Nm p Ω τ ((S n).1.1.dif y) +
        1 * nr (S n).1.2) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul hyl (Or.inr (by finiteness))).add
        (hlim 1 ENNReal.one_ne_top)
    have := ge_of_tendsto' h fun n => (wj_lim (y := y) hΩ hp1 hb hB (S n).2.1.2.1 hy.2.1
      (S n).2.2.2).trans_eq (by rw [one_mul])
    rw [nonpos_iff_eq_zero, eLpNorm_eq_zero_iff (by simpa using by linarith)] at this
    filter_upwards [this] with z hz
    simp only [Pi.zero_apply] at hz
    linarith
  · have h0' : Nm p Ω τ (Fd.lin 0 y₀ 0 y₀) = 0 := by simpa using wj_nm (Ω := Ω) hp1 τ 0 0 y₀ y₀
    have h (n : ℕ) : Nm p Ω τ y ≤ Nm p Ω τ ((S n).1.1.dif y) + 2 * C * nr g := by
      have e : y = Fd.lin 1 (y.dif (Fd.lin 0 y₀ 0 y₀)) 1 (Fd.lin 0 y₀ 0 y₀) := by
        apply wj_ext <;> intros <;> simp only [Fd.dif, Fd.lin] <;> first | ring1 | module
      calc Nm p Ω τ y ≤ Nm p Ω τ (y.dif (Fd.lin 0 y₀ 0 y₀)) := by
            have := wj_nm (Ω := Ω) hp1 τ 1 1 (y.dif (Fd.lin 0 y₀ 0 y₀)) (Fd.lin 0 y₀ 0 y₀)
            rwa [← e, h0', mul_zero, add_zero, eNorm_one, one_mul] at this
        _ ≤ _ := (wj_tri hp1 τ _ (S n).1.1 _).trans (add_le_add (wj_sym hp1 τ _ _) ?_)
      have := le_self_add.trans (hT 0 n)
      rwa [zero_add] at this
    have := ge_of_tendsto' (hyl.add_const _) h
    simpa using this

end

section

/-! The local fixed point. -/

noncomputable section ws
open ENNReal (ofReal)

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

local notation "AESM " f:max μ:max => AEStronglyMeasurable f μ
local notation "℘" => ofReal p
local notation "It(" ε ")" => Measure.restrict (volume : Measure ℝ) (Ioo 0 ε)
local notation "Vo(" M ")" => Measure.restrict volume (Model.Ω M)
set_option quotPrecheck false in
local notation "Λ(" M ", " ε ")" => Icc 0 ε ×ˢ closure (Model.Ω M)
local notation "Cy(" M ", " ε ")" => cylinder (Model.Ω M) ε

private theorem ws_ez {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {q : ℝ≥0∞}
    (hq : q ≠ 0) {f g : X → F} (h : eLpNorm (f - g) q μ = 0) : f =ᵐ[μ] g :=
  (sub_ae_eq_zero _ _).1 ((eLpNorm_eq_zero_iff hq).1 h)

private theorem ws_ab {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y :=
  (abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

/-- triples of functions -/
private abbrev ws_T (X : Type*) := (X → ℝ) × (X → ℝ) × (X → ℝ)

section
variable {X : Type*} [MeasurableSpace X] {q : ℝ≥0∞} {μ : Measure X} {K : Set X}

/-- the distance of two triples in `L^q × L^q × C(K)` is at most `d` -/
private def ws_D (q : ℝ≥0∞) (μ : Measure X) (K : Set X) (d : ℝ) (a b : ws_T X) : Prop :=
  eLpNorm (a.1 - b.1) q μ ≤ ofReal d ∧ eLpNorm (a.2.1 - b.2.1) q μ ≤ ofReal d ∧
    ∀ x ∈ K, |a.2.2 x - b.2.2 x| ≤ d

/-- equality in `L^q × L^q × C(K)` -/
private def ws_E (μ : Measure X) (K : Set X) (a b : ws_T X) : Prop :=
  a.1 =ᵐ[μ] b.1 ∧ a.2.1 =ᵐ[μ] b.2.1 ∧ EqOn a.2.2 b.2.2 K

/-- the triple is in `L^q × L^q × C(K)` -/
private def ws_M [TopologicalSpace X] (q : ℝ≥0∞) (μ : Measure X) (K : Set X) (a : ws_T X) : Prop :=
  MemLp a.1 q μ ∧ MemLp a.2.1 q μ ∧ ContinuousOn a.2.2 K

local notation "𝓓" => ws_D q μ K
local notation "𝓔" => ws_E μ K
local notation "𝓜" => ws_M q μ K

/-- Banach's fixed point theorem in a ball of `L^q × L^q × C(K)`. -/
private theorem ws_ban [TopologicalSpace X] (hq : 1 ≤ q) (hK : IsCompact K) {c : ws_T X} (hcM : 𝓜 c)
    {η : ℝ} (hη : 0 ≤ η) (S : ws_T X → ws_T X)
    (h1 : ∀ a, 𝓜 a → 𝓓 η a c → 𝓜 (S a)) (h0 : 𝓓 (η / 2) (S c) c)
    (hc : ∀ a b d, 𝓜 a → 𝓓 η a c → 𝓜 b → 𝓓 η b c → 0 ≤ d →
      𝓓 d a b → 𝓓 (d / 2) (S a) (S b)) :
    ∃ a, 𝓜 a ∧ 𝓓 η a c ∧ 𝓔 (S a) a := by
  classical
  have : Fact (1 ≤ q) := ⟨hq⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let J {a : ws_T X} (h : 𝓜 a) : Lp ℝ q μ × Lp ℝ q μ × C(K, ℝ) :=
    (h.1.toLp, h.2.1.toLp, ⟨_, h.2.2.domRestrict⟩)
  let i (A : Lp ℝ q μ × Lp ℝ q μ × C(K, ℝ)) : ws_T X :=
    (A.1, A.2.1, fun x => if h : x ∈ K then A.2.2 ⟨x, h⟩ else 0)
  have i3 (A) (x : K) : (i A).2.2 x = A.2.2 x := by simp [i]
  have hJ {a} (h : 𝓜 a) : 𝓔 (i (J h)) a :=
    ⟨h.1.coeFn_toLp, h.2.1.coeFn_toLp, fun x hx => i3 _ ⟨x, hx⟩⟩
  have iM (A) : 𝓜 (i A) := ⟨Lp.memLp _, Lp.memLp _,
    continuousOn_iff_continuous_domRestrict.2 (A.2.2.continuous.congr fun x => (i3 A x).symm)⟩
  have nn (F G : Lp ℝ q μ) (d : ℝ) (hd : 0 ≤ d) :
      dist F G ≤ d ↔ eLpNorm (⇑F - ⇑G) q μ ≤ ofReal d := by
    rw [Lp.dist_def]
    exact (ENNReal.le_ofReal_iff_toReal_le ((Lp.memLp F).sub (Lp.memLp G)).eLpNorm_ne_top hd).symm
  have hD (A B) (d : ℝ) (hd : 0 ≤ d) : dist A B ≤ d ↔ 𝓓 d (i A) (i B) := by
    rw [Prod.dist_eq, Prod.dist_eq, sup_le_iff, sup_le_iff, nn _ _ d hd, nn _ _ d hd,
      ContinuousMap.dist_le hd]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h x hx => ?_, fun h x => ?_⟩)
    · rw [i3 A ⟨x, hx⟩, i3 B ⟨x, hx⟩]
      exact h ⟨x, hx⟩
    · simpa only [i3, ← Real.dist_eq] using h x x.2
  have cg {a a' b b' : ws_T X} {d : ℝ} (h : 𝓓 d a b) (e : 𝓔 a' a) (e' : 𝓔 b' b) : 𝓓 d a' b' :=
    ⟨(eLpNorm_congr_ae (e.1.sub e'.1)).trans_le h.1,
      (eLpNorm_congr_ae (e.2.1.sub e'.2.1)).trans_le h.2.1,
      fun x hx => by rw [e.2.2 hx, e'.2.2 hx]; exact h.2.2 x hx⟩
  have rf (a : ws_T X) : 𝓔 a a := ⟨.rfl, .rfl, fun _ _ => rfl⟩
  have sy {a b : ws_T X} (h : 𝓔 a b) : 𝓔 b a := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  have z (a : ws_T X) {d : ℝ} (hd : 0 ≤ d) : 𝓓 d a a := by simp [ws_D, hd]
  have hI (A) : dist A (J hcM) ≤ η ↔ 𝓓 η (i A) c := (hD _ _ _ hη).trans
    ⟨fun h => cg h (rf _) (sy (hJ hcM)), fun h => cg h (rf _) (hJ hcM)⟩
  let f (A) := if h : 𝓓 η (i A) c then J (h1 _ (iM A) h) else J hcM
  have hf {A} (h : 𝓓 η (i A) c) : 𝓔 (i (f A)) (S (i A)) := by
    simp only [f, dite_eq_left h]
    exact hJ (h1 _ (iM A) h)
  have hcI := (hI (J hcM)).1 (by simpa using hη)
  have dc : dist (f (J hcM)) (J hcM) ≤ η / 2 := by
    have h3 := hc _ _ 0 (iM _) hcI hcM (z _ hη) le_rfl (cg (z _ le_rfl) (hJ hcM) (rf _))
    have h4 := hf hcI
    exact (hD _ _ _ (by linarith)).2 (cg h0 ⟨h4.1.trans (ws_ez (by positivity)
      (by simpa using h3.1)), h4.2.1.trans (ws_ez (by positivity) (by simpa using h3.2.1)),
      fun x hx => (h4.2.2 hx).trans (by simpa [sub_eq_zero] using h3.2.2 x hx)⟩ (hJ hcM))
  have hL {A B} (hA : 𝓓 η (i A) c) (hB : 𝓓 η (i B) c) :
      dist (f A) (f B) ≤ dist A B / 2 := (hD _ _ _ (by positivity)).2 (cg (hc _ _ _ (iM _) hA (iM _)
    hB dist_nonneg ((hD A B _ dist_nonneg).1 le_rfl)) (hf hA) (hf hB))
  have hm : MapsTo f (Metric.closedBall (J hcM) η) (Metric.closedBall (J hcM) η) := fun A hA => by
    rw [Metric.mem_closedBall] at hA ⊢
    linarith [hL ((hI A).1 hA) hcI, dist_triangle (f A) (f (J hcM)) (J hcM)]
  have hcw : ContractingWith (1 / 2) (hm.restrict f _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun A B => ?_⟩
    refine (hL ((hI A).1 A.2) ((hI B).1 B.2)).trans (le_of_eq ?_)
    rw [Subtype.dist_eq]; simp; ring
  obtain ⟨A, hA, hfix, -⟩ := hcw.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm
    (Metric.mem_closedBall_self hη) (edist_ne_top _ _)
  have h5 := hf ((hI A).1 hA)
  rw [show f A = A from hfix] at h5
  exact ⟨i A, iM A, (hI A).1 hA, sy h5⟩

private theorem ws_dom (hq : 1 ≤ q) {f h₁ h₂ : X → ℝ} {a b c x y w : ℝ} (hf : AESM f μ)
    (hm₁ : AESM h₁ μ)
    (hm₂ : AESM h₂ μ) (h : ∀ᵐ x ∂μ, |f x| ≤ a * |h₁ x| + b * |h₂ x| + c)
    (h1 : eLpNorm h₁ q μ ≤ ofReal x) (h2 : eLpNorm h₂ q μ ≤ ofReal y)
    (h3 : eLpNorm (fun _ => (1 : ℝ)) q μ ≤ ofReal w) (ha : 0 ≤ a := by positivity)
    (hb : 0 ≤ b := by positivity) (hc : 0 ≤ c := by positivity) (hx : 0 ≤ x := by positivity)
    (hy : 0 ≤ y := by positivity) (hw : 0 ≤ w := by positivity) :
    eLpNorm f q μ ≤ ofReal (a * x + b * y + c * w) := by
  have e {k x : ℝ} (hk : 0 ≤ k) {g : X → ℝ} (hg : eLpNorm g q μ ≤ ofReal x) :
      eLpNorm (k • g) q μ ≤ ofReal (k * x) := by
    rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hk, ENNReal.ofReal_mul hk]
    gcongr
  rw [← eLpNorm_norm _ hm₁] at h1
  rw [← eLpNorm_norm _ hm₂] at h2
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity)]
  exact (eLpNorm_mono_ae_real (g := (a • fun x => ‖h₁ x‖) + (b • fun x => ‖h₂ x‖) +
    c • fun _ => (1 : ℝ)) hf (h.mono fun x hx => by simpa using hx)).trans
    ((eLpNorm_add_le hq).trans (add_le_add ((eLpNorm_add_le hq).trans
      (add_le_add (e ha h1) (e hb h2))) (e hc h3)))

end

private theorem ws_small (hΩ : IsC2Domain Ω ρ) {T₀ : ℝ} (hT : 0 < T₀) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq' : q ≠ ⊤) {f : ℝ × (ℝ^N) → ℝ} (hf : MemLp f q (cylinder Ω T₀)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] 0, eLpNorm f q (cylinder Ω ε) ≤ ofReal δ := by
  obtain ⟨d, hd, h⟩ := hf.eLpNorm_indicator_le hq hq' (ENNReal.ofReal_pos.2 hδ)
  have h1 : Tendsto (fun ε : ℝ => ofReal ε * volume Ω) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0)
      (.inr hΩ.2.1.measure_lt_top.ne : _ ∨ volume Ω ≠ ⊤)
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_le_const hd, Ioc_mem_nhdsGT hT] with ε h2 h3
  have hm : MeasurableSet (Ioo 0 ε ×ˢ (univ : Set (ℝ^N))) := measurableSet_Ioo.prod .univ
  have e : cylinder Ω ε = (cylinder Ω T₀).restrict (Ioo 0 ε ×ˢ univ) := by
    rw [cyl_eq, cyl_eq, Measure.restrict_restrict hm, prod_inter_prod, univ_inter,
      inter_eq_left.2 (Ioo_subset_Ioo_right h3.2)]
  rw [e, ← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
  refine h _ hm.nullMeasurableSet (le_trans ?_ h2)
  rw [← Measure.restrict_apply_univ, ← e, cyl_eq]
  simp [Measure.volume_eq_prod, Measure.prod_prod]

private theorem ws_c1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (K : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ a b, ‖a‖ ≤ K → ‖b‖ ≤ K →
      |f a| ≤ L ∧ |f a - f b| ≤ L * ‖a - b‖ := by
  have hc := isCompact_closedBall (0 : E) K
  obtain ⟨L, hL⟩ := hf.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max L B, L.2.trans (le_max_left _ _), fun a b ha hb => ⟨(hB a (by simpa)).trans
    (le_max_right _ _), ?_⟩⟩
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul a (by simpa) b (by simpa)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

/-- the monotone function whose inverse gives the phase -/
private def ws_b (M : Model N) (s : ℝ) (x : ℝ^N) : ℝ :=
  M.A * deriv M.F s + M.B * M.kernelMass x * s

private theorem ws_inv {M : Model N} {ρΩ : (ℝ^N) → ℝ} (hS : Std M ρΩ) {j : (ℝ^N) → ℝ^N} {C : ℝ}
    (hK : Kr M j C) : Continuous M.kernelMass ∧ ContDiff ℝ 3 (deriv M.F) ∧
      ∃ (c₀ : ℝ) (I : ℝ → (ℝ^N) → ℝ), 0 < c₀ ∧ (∀ x ∈ closure M.Ω,
      (∀ k, ws_b M (I k x) x = k) ∧ ∀ s t, c₀ * |s - t| ≤ |ws_b M s x - ws_b M t x|) ∧
      ∀ (Q : Set ℝ) (k : ℝ × (ℝ^N) → ℝ), ContinuousOn k (Q ×ˢ closure M.Ω) →
        ContinuousOn (fun z => I (k z) z.2) (Q ×ˢ closure M.Ω) := by
  obtain ⟨hac, -, c₀, hc₀, h⟩ := hS.coer hK
  have hac : Continuous M.kernelMass := continuous_iff_continuousAt.2 fun x => (hac x).continuousAt
  have hF : ContDiff ℝ 3 (deriv M.F) := ((contDiff_succ_iff_deriv (n := 3)).1 hS.hB2).2.2
  have hg (x s) : HasDerivAt (fun s => ws_b M s x)
      (M.A * iteratedDeriv 2 M.F s + M.B * M.kernelMass x) s := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (((hF.differentiable (by norm_num) s).hasDerivAt.const_mul M.A).add
      ((hasDerivAt_id s).const_mul (M.B * M.kernelMass x))).congr_deriv (by simp)
  have mono {x} (hx : x ∈ closure M.Ω) {s t : ℝ} (hst : t ≤ s) :
      c₀ * (s - t) ≤ ws_b M s x - ws_b M t x :=
    mul_sub_le_image_sub_of_le_deriv (fun s => (hg x s).differentiableAt)
      (fun s => (h x hx s).trans_eq (hg x s).deriv.symm) hst
  have sj {x} (hx : x ∈ closure M.Ω) (k : ℝ) : ∃ s, ws_b M s x = k := by
    have hd : 0 ≤ |k - ws_b M 0 x| / c₀ := by positivity
    have e := mul_div_cancel₀ |k - ws_b M 0 x| hc₀.ne'
    refine mem_range_of_exists_le_of_exists_ge (continuous_iff_continuousAt.2 fun s =>
      (hg x s).continuousAt) ⟨-(|k - ws_b M 0 x| / c₀), ?_⟩ ⟨|k - ws_b M 0 x| / c₀, ?_⟩
    · linarith [neg_abs_le (k - ws_b M 0 x), mono hx (neg_nonpos.2 hd)]
    · linarith [le_abs_self (k - ws_b M 0 x), mono hx hd]
  have hi {x} (hx : x ∈ closure M.Ω) := wt_exp (hg x) (h x hx)
  let I (k : ℝ) (x : ℝ^N) : ℝ := invFun (fun s => ws_b M s x) k
  have hI {x} (hx : x ∈ closure M.Ω) (k : ℝ) : ws_b M (I k x) x = k :=
    rightInverse_invFun (sj hx) k
  refine ⟨hac, hF, c₀, I, hc₀, fun x hx => ⟨hI hx, hi hx⟩, fun Q k hk z hz => ?_⟩
  have h1 : ContinuousWithinAt (fun w : ℝ × ℝ^N => |k w - ws_b M (I (k z) z.2) w.2| / c₀)
      (Q ×ˢ closure M.Ω) z :=
    (((hk z hz).sub (by unfold ws_b; fun_prop)).abs).div_const _
  rw [ContinuousWithinAt, hI hz.2, sub_self, abs_zero, zero_div] at h1
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    h1)
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [le_div_iff₀ hc₀, mul_comm]
  have h2 := hi hw.2 (I (k w) w.2) (I (k z) z.2)
  rwa [hI hw.2] at h2

/-- the trace of the Hessian -/
private def ws_t (y : Fd N) (z : ℝ × ℝ^N) : ℝ := tr (y.hess z.1 z.2)

private theorem ws_trc : Continuous (tr : ((ℝ^N) →L[ℝ] ℝ^N) → ℝ) := by
  unfold tr
  fun_prop

private theorem ws_trb (A : (ℝ^N) →L[ℝ] ℝ^N) : ‖tr A‖ ≤ N * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖A‖ fun i _ =>
    (abs_real_inner_le_norm _ _).trans ?_).trans (by simp))
  simpa using A.le_opNorm (EuclideanSpace.single i 1)

/-- bounds of the trace of the Hessian, the value and the gradient -/
private def ws_B (p : ℝ) (Ω : Set (ℝ^N)) (ε a b : ℝ) (y : Fd N) : Prop :=
  eLpNorm (ws_t y) (ofReal p) (cylinder Ω ε) ≤ ofReal a ∧
    ∀ t ∈ Icc 0 ε, ∀ x ∈ closure Ω, |y.val t x| ≤ b ∧ ‖y.grad t x‖ ≤ b

local notation "℧" => cylinder Ω

/-- the solution operator of the linear problem with its Lipschitz bounds -/
private theorem ws_sol (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain Ω ρ) (hp : (N : ℝ) + 2 < p)
    {b : (ℝ^N) → ℝ} (hb : ContinuousOn b (closure Ω)) (hb0 : ∀ x ∈ closure Ω, 0 < b x) :
    ∃ τ₀ C κ : ℝ, 0 < τ₀ ∧ 0 ≤ C ∧ 0 < κ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ τ₀ →
      ∃ S : (ℝ × (ℝ^N) → ℝ) → Fd N, ∀ g, MemLp g ℘ (℧ ε) →
        E10 p Ω ρ ε (S g) ∧
        (∀ᵐ z ∂℧ ε, (S g).dt z.1 z.2 = b z.2 * ws_t (S g) z + g z) ∧
        (∀ d, 0 ≤ d → eLpNorm g ℘ (℧ ε) ≤ ofReal d →
          ws_B p Ω ε (C * d) (C * ε ^ κ * d) (S g)) ∧
        ∀ g', MemLp g' ℘ (℧ ε) → ∀ d, 0 ≤ d →
          eLpNorm (g - g') ℘ (℧ ε) ≤ ofReal d →
          ws_B p Ω ε (C * d) (C * ε ^ κ * d) ((S g).dif (S g')) := by
  have hN2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨τ₀, C, hτ, hτ1, h⟩ := lin_solve hN hΩ hp hb hb0
  obtain ⟨C₂, κ, hκ, h2⟩ := emb_zero hN hΩ hp
  refine ⟨τ₀, N * C + C₂ * C, κ, hτ, by positivity, hκ, fun ε hε hετ => ?_⟩
  have key (g) (y : Fd N) (d : ℝ) (hd : 0 ≤ d) (hg : MemLp g ℘ (℧ ε))
      (hgd : eLpNorm g ℘ (℧ ε) ≤ ofReal d) (hy : E10 p Ω ρ ε y)
      (he : ∀ᵐ z ∂℧ ε, y.dt z.1 z.2 = b z.2 * ws_t y z + g z) :
      ws_B p Ω ε ((N * C + C₂ * C) * d) ((N * C + C₂ * C) * ε ^ κ * d) y := by
    obtain ⟨Y, h3, h4, h5⟩ := h ε hε hετ (Function.curry g) hg
    have hD : E10 p Ω ρ ε (y.dif Y) := (E1.ops hΩ hp1 hε).2.2.1 hy h3 _ _
    have hD1 := (E1.ops hΩ hp1 hε (z := Y)).1 hD
    have hu := (lin_unique hΩ (by linarith) hε hD1.1 hD1.2 (fun x hx => hb0 x (subset_closure hx))
      (by
        filter_upwards [he, h4] with z h6 h7
        have h7 : Y.dt z.1 z.2 = b z.2 * ws_t Y z + g z := h7
        simp only [ws_t, Fd.dif, Fd.lin, tr_lin, h6, h7]
        ring)).1
    have hp0 : ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have e1 : uncurry (y.dif Y).dt = uncurry y.dt - uncurry Y.dt := funext fun z => by
      simp [Fd.dif, Fd.lin, uncurry, sub_eq_add_neg]
    have e2 : uncurry (y.dif Y).hess = uncurry y.hess - uncurry Y.hess := funext fun z => by
      ext; simp [Fd.dif, Fd.lin, uncurry, sub_eq_add_neg]
    rw [Nm, add_eq_zero, e1, e2] at hu
    have hNm : Nm p Ω ε y ≤ ofReal (C * d) := by
      rw [Nm, eLpNorm_congr_ae (ws_ez hp0 hu.1), eLpNorm_congr_ae (ws_ez hp0 hu.2),
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact h5.trans (mul_le_mul_right hgd _)
    refine ⟨?_, fun t ht x hx => ?_⟩
    · refine ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := uncurry y.hess)
        (ws_trc.comp_aestronglyMeasurable hy.2.1) (.of_forall fun z => ws_trb _) _).trans
        (mul_le_mul_right (le_add_self.trans hNm) _)).trans ?_
      rw [← ENNReal.ofReal_mul hN2, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hd)
    have h6 := (h2 ε hε (hετ.trans hτ1) y hy t ht x hx).trans (mul_le_mul_right hNm _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₂.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
    have h7 : 0 ≤ N * C * (ε ^ κ * d) := by positivity
    constructor <;> linarith [abs_nonneg (y.val t x), norm_nonneg (y.grad t x)]
  have : Nonempty (Fd N) := ⟨⟨0, 0, 0, 0⟩⟩
  choose! S hS using fun g hg => h ε hε hετ (Function.curry g) hg
  refine ⟨S, fun g hg => ⟨(hS g hg).1, (hS g hg).2.1, fun d hd hgd =>
    key g _ d hd hg hgd (hS g hg).1 (hS g hg).2.1, fun g' hg' d hd hgd => ?_⟩⟩
  refine key (g - g') _ d hd (hg.sub hg') hgd
    ((E1.ops hΩ hp1 hε).2.2.1 (hS g hg).1 (hS g' hg').1 _ _) ?_
  filter_upwards [(hS g hg).2.1, (hS g' hg').2.1] with z h6 h7
  simp only [ws_t, Fd.dif, Fd.lin, tr_lin, h6, h7, Pi.sub_apply, Function.curry]
  ring

/-- phase, potential and nutrient -/
private abbrev ws_X (N : ℕ) := (ℝ → (ℝ^N) → ℝ) × Fd N × Fd N

/-- the values in the lower order terms -/
private def ws_V (a : ws_X N) (z : ℝ × ℝ^N) : ℝ × ℝ × ℝ × ℝ^N :=
  (a.1 z.1 z.2, a.2.1.val z.1 z.2, a.2.2.val z.1 z.2, a.2.1.grad z.1 z.2)

/-- `ws_V a` is continuous on `Λ` and bounded by `K` -/
private def ws_St (Λ : Set (ℝ × ℝ^N)) (K : ℝ) (a : ws_X N) : Prop :=
  ContinuousOn (ws_V a) Λ ∧ ∀ z ∈ Λ, ‖ws_V a z‖ ≤ K

private theorem ws_Vb {a : ws_X N} {z : ℝ × ℝ^N} {K : ℝ} (h : ‖ws_V a z‖ ≤ K) : |a.1 z.1 z.2| ≤ K ∧
    |a.2.1.val z.1 z.2| ≤ K ∧ |a.2.2.val z.1 z.2| ≤ K ∧ ‖a.2.1.grad z.1 z.2‖ ≤ K := by
  simp only [ws_V, Prod.norm_def, max_le_iff] at h
  exact h

section
variable (M : Model N) (j : (ℝ^N) → ℝ^N) (u : ℝ → (ℝ^N) → ℝ) (φ₀ : (ℝ^N) → ℝ)

/-- the source -/
private def ws_s (a : ws_X N) : ℝ → (ℝ^N) → ℝ := src M u a.1 a.2.1 a.2.2

/-- the lower order part of the equation for the potential -/
private def ws_L (a : ws_X N) (t : ℝ) (x : ℝ^N) : ℝ :=
  jd M j (a.2.1.grad t) x + M.convolve (ws_s M u a t) x

/-- the right side of the linear equation for the potential -/
private def ws_F (H : ℝ × (ℝ^N) → ℝ) (a : ws_X N) (z : ℝ × ℝ^N) : ℝ :=
  (wt M (a.1 z.1) z.2 - wt M φ₀ z.2) * ws_t a.2.1 z +
    wt M (a.1 z.1) z.2 * ws_s M u a z.1 z.2 - M.B * ws_L M j u a z.1 z.2 + H z

/-- the right side of the equation for the phase -/
private def ws_k (a : ws_X N) (z : ℝ × ℝ^N) : ℝ :=
  ws_b M (φ₀ z.2) z.2 + (a.2.1.val z.1 z.2 - a.2.1.val 0 z.2) +
    M.B * ∫ t in 0..z.1, ws_L M j u a t z.2

end

section
variable {M : Model N} {ρΩ : (ℝ^N) → ℝ} {j : (ℝ^N) → ℝ^N} {C T₀ : ℝ} {u : ℝ → (ℝ^N) → ℝ}

private theorem ws_cyl (hΩ : IsC2Domain Ω ρ) (ε : ℝ) :
    MeasurableSet Ω ∧ (∀ᵐ z ∂cylinder Ω ε, z ∈ Icc 0 ε ×ˢ closure Ω) ∧
      IsFiniteMeasure (cylinder Ω ε) := by
  have h : MeasurableSet Ω := by
    rw [hΩ.2.2.2.1]
    exact (isOpen_lt hΩ.2.2.1.continuous continuous_const).measurableSet
  have h1 : volume Ω < ⊤ := hΩ.2.1.measure_lt_top
  rw [cyl_eq]
  exact ⟨h, (ae_restrict_mem (measurableSet_Ioo.prod h)).mono fun z hz =>
    prod_mono Ioo_subset_Icc_self subset_closure hz,
    ⟨by simp [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_lt_top, h1]⟩⟩

private theorem ws_aes {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    (hΩ : IsC2Domain Ω ρ) {ε : ℝ} {f : ℝ × (ℝ^N) → F}
    (hf : ContinuousOn f (Icc 0 ε ×ˢ closure Ω)) : AESM f (cylinder Ω ε) :=
  (wt_cont hΩ.2.1 (ws_cyl hΩ ε).1 hf).aestronglyMeasurable

private theorem ws_loc {F : Type*} [NormedAddCommGroup F] {k : (ℝ^N) → F} (hk : LocallyIntegrable k)
    (hΩ : Bornology.IsBounded Ω) (x : ℝ^N) : IntegrableOn (fun y => k (x - y)) Ω := by
  have h2 := ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
    (Homeomorph.subLeft x).measurableEmbedding).2 (hk.integrableOn_isCompact
    (hΩ.isCompact_closure.image (f := fun y => x - y) (by fun_prop)))
  rw [preimage_image_eq _ sub_right_injective] at h2
  exact h2.mono_set subset_closure

private theorem ws_int {Λ : Set (ℝ^N)} {ε L : ℝ} (hL : 0 ≤ L) {H : ℝ → (ℝ^N) → ℝ}
    (h1 : ∀ᵐ t ∂It(ε), Continuous (H t) ∧ ∀ x ∈ Λ, |H t x| ≤ L)
    (h2 : ∀ x, AEStronglyMeasurable (fun t => H t x) It(ε)) :
    ContinuousOn (fun z : ℝ × ℝ^N => ∫ a in 0..z.1, H a z.2) (Icc 0 ε ×ˢ Λ) ∧
    ∀ t ∈ Icc 0 ε, ∀ x ∈ Λ, IntervalIntegrable (fun a => H a x) volume 0 t ∧
      |∫ a in 0..t, H a x| ≤ L * ε := by
  have hr {s t : ℝ} (hs : s ∈ Icc 0 ε) (ht : t ∈ Icc 0 ε) :
      volume.restrict (uIoc s t) ≤ It(ε) := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := ε))]
    exact Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) le_rfl
  have h3 {s t : ℝ} (hs : s ∈ Icc 0 ε) (ht : t ∈ Icc 0 ε) :=
    (ae_restrict_iff' measurableSet_uIoc).1 (h1.filter_mono (ae_mono (hr hs ht)))
  have hi {s t : ℝ} (hs : s ∈ Icc 0 ε) (ht : t ∈ Icc 0 ε) {x : ℝ^N} (hx : x ∈ Λ) :
      IntervalIntegrable (fun a => H a x) volume s t := by
    have : IsFiniteMeasure (volume.restrict (uIoc s t)) := ⟨by simp [uIoc]⟩
    exact intervalIntegrable_iff.2 (Integrable.of_bound ((h2 x).mono_measure (hr hs ht)) L
      ((h1.filter_mono (ae_mono (hr hs ht))).mono fun a ha => ha.2 x hx))
  have hb {s t : ℝ} (hs : s ∈ Icc 0 ε) (ht : t ∈ Icc 0 ε) {x : ℝ^N} (hx : x ∈ Λ) :
      |∫ a in s..t, H a x| ≤ L * |t - s| :=
    (Real.norm_eq_abs _).symm.trans_le <| intervalIntegral.norm_integral_le_of_norm_le_const_ae
      ((h3 hs ht).mono fun a ha h => (ha h).2 x hx)
  have h0 {t : ℝ} (ht : t ∈ Icc 0 ε) : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, ht.1.trans ht.2⟩
  refine ⟨continuousOn_prod_of_continuousOn_lipschitzOnWith _ (⟨L, hL⟩ : ℝ≥0) (fun t ht x hx => ?_)
    fun x hx => LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_, fun t ht x hx =>
    ⟨hi (h0 ht) ht hx, (hb (h0 ht) ht hx).trans (mul_le_mul_of_nonneg_left ?_ hL)⟩⟩
  · refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => L)
      (.of_forall fun y => (h2 y).mono_measure (hr (h0 ht) ht)) ?_ (by simp)
      ((h3 (h0 ht) ht).mono fun a ha h => (ha h).1.continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin] with y hy using
      (h3 (h0 ht) ht).mono fun a ha h => (ha h).2 y hy
  · simp only [Real.dist_eq]
    rw [intervalIntegral.integral_interval_sub_left (hi (h0 ht) ht hx) (hi (h0 hs) hs hx)]
    exact hb hs ht hx
  · rw [sub_zero, abs_of_nonneg ht.1]
    exact ht.2

variable (hS : Std M ρΩ) (hK : Kr M j C)
include hS hK

private theorem ws_nl {G : (ℝ^N) → ℝ^N} {S : (ℝ^N) → ℝ} {K : ℝ} (hG : AESM G Vo(M))
    (hs : AESM S Vo(M))
    (hGb : ∀ᵐ x ∂Vo(M), ‖G x‖ ≤ K) (hSb : ∀ᵐ x ∂Vo(M), |S x| ≤ K) :
    Continuous (fun x => jd M j G x + M.convolve S x) ∧
    (∀ x ∈ closure M.Ω, |jd M j G x + M.convolve S x| ≤ (N + 1) * C * K) ∧
    ∀ x, IntegrableOn (fun y => ⟪j (x - y), G y⟫) M.Ω ∧
      IntegrableOn (fun y => M.J (x - y) * S y) M.Ω := by
  have hc (i : Fin N) (y : ℝ^N) : ⟪EuclideanSpace.single i (1 : ℝ), y⟫ = y i := by
    simp [EuclideanSpace.inner_single_left]
  have hm (i : Fin N) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hG
  have hn (i : Fin N) := hGb.mono fun x hx => (PiLp.norm_apply_le (G x) i).trans hx
  have hi (i : Fin N) := hK.der (fun y => G y i) K (hm i) (hn i)
  have hii (i : Fin N) (x : ℝ^N) : IntegrableOn (fun y => G y i • j (x - y)) M.Ω :=
    (ws_loc hK.loc hS.hΩ.2.1 x).bdd_smul K (hm i) (hn i)
  have ep (x y : ℝ^N) : ⟪j (x - y), G y⟫ =
      ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), G y i • j (x - y)⟫ := by
    simp only [hc]
    simp [PiLp.inner_apply]
  have e (x : ℝ^N) : jd M j G x =
      ∑ i, ⟪EuclideanSpace.single i (1 : ℝ), dc M j (fun y => G y i) x⟫ := by
    simp only [jd, dc, ep]
    rw [integral_finsetSum _ fun i _ => (hii i x).const_inner _]
    exact Finset.sum_congr rfl fun i _ => integral_inner (hii i x) _
  have hs' := hK.der S K hs hSb
  refine ⟨?_, fun x hx => (abs_add_le _ _).trans ?_, fun x => ⟨?_,
    (ws_loc hK.locJ hS.hΩ.2.1 x).mul_bdd hs (c := K) hSb⟩⟩
  · simp only [e]
    exact (continuous_finsetSum _ fun i _ => continuous_const.inner (hi i).2.1).add
      (continuous_iff_continuousAt.2 fun x => (hs'.1 x).continuousAt)
  · have h1 : |jd M j G x| ≤ N * (C * K) := by
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (C * K) fun i _ => ?_).trans (by simp))
      rw [hc]
      exact (PiLp.norm_apply_le _ i).trans ((hi i).2.2 x hx).2
    linarith [(hs'.2.2 x hx).1]
  · simp only [ep]
    exact integrable_finsetSum _ fun i _ => (hii i x).const_inner _

/-- bounds for the source and the lower order part -/
private theorem ws_low (hu : MemLp (uncurry u) ⊤ Cy(M, T₀)) (K : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ε : ℝ, ε ≤ T₀ → ∀ a, ws_St Λ(M, ε) K a →
      (AESM (uncurry (ws_s M u a)) Cy(M, ε) ∧
        (∀ᵐ z ∂Cy(M, ε), |ws_s M u a z.1 z.2| ≤ L)) ∧
      (AESM (uncurry (ws_L M j u a)) Cy(M, ε) ∧
        (∀ᵐ t ∂It(ε), Continuous (ws_L M j u a t) ∧ ∀ x ∈ closure M.Ω, |ws_L M j u a t x| ≤ L) ∧
        ∀ x, AESM (fun t => ws_L M j u a t x) It(ε)) ∧
      ∀ a', ws_St Λ(M, ε) K a' → ∀ d, 0 ≤ d → (∀ z ∈ Λ(M, ε), ‖ws_V a z - ws_V a' z‖ ≤ d) →
        (∀ᵐ z ∂Cy(M, ε), |ws_s M u a z.1 z.2 - ws_s M u a' z.1 z.2| ≤ L * d) ∧
        ∀ᵐ t ∂It(ε), ∀ x ∈ closure M.Ω,
          |ws_L M j u a t x - ws_L M j u a' t x| ≤ L * d := by
  have hC := hK.C0
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ᵐ z ∂Cy(M, T₀), |uncurry u z| ≤ U :=
    ⟨_, ae_le_lpNorm_exponent_top hu⟩
  have hg : ContDiff ℝ 1 fun v : (ℝ × ℝ × ℝ × ℝ^N) × ℝ =>
      M.P v.1.1 * (v.1.2.2.1 - v.1.2.1) - M.h v.1.1 * v.2 :=
    ((hS.hB34.1.comp contDiff_fst.fst).mul (contDiff_fst.snd.snd.fst.sub contDiff_fst.snd.fst)).sub
      ((hS.hB34.2.comp contDiff_fst.fst).mul contDiff_snd)
  obtain ⟨L, hL, h⟩ := ws_c1 hg (max |K| U)
  have hLK : 0 ≤ (N + 1) * C * (L + |K|) := by positivity
  have hL1 : 0 ≤ (N + 1) * C * (L + 1) := by positivity
  refine ⟨L + (N + 1) * C * (L + |K|) + (N + 1) * C * (L + 1), by positivity, fun ε hεT => ?_⟩
  obtain ⟨hΩm, hm, hfin⟩ := ws_cyl hS.hΩ ε
  have hle : Cy(M, ε) ≤ Cy(M, T₀) := wt_mono hεT
  have hUε := (ae_mono hle) hU
  have hn {a : ws_X N} (h1 : ws_St Λ(M, ε) K a) {z} (hz : z ∈ Λ(M, ε)) (h2 : |uncurry u z| ≤ U) :
      ‖(ws_V a z, uncurry u z)‖ ≤ max |K| U :=
    max_le_max ((h1.2 z hz).trans (le_abs_self K)) h2
  have hSm {a : ws_X N} (h1 : ws_St Λ(M, ε) K a) :
      AESM (uncurry (ws_s M u a)) Cy(M, ε) :=
    (wt_src hS.hB34.1.continuous hS.hB34.2.continuous hS.hΩ.2.1 hΩm hεT hu h1.1.fst h1.1.snd.fst
      h1.1.snd.snd.fst).aestronglyMeasurable
  have hSb {a : ws_X N} (h1 : ws_St Λ(M, ε) K a) :
      ∀ᵐ z ∂Cy(M, ε), |ws_s M u a z.1 z.2| ≤ L := by
    filter_upwards [hUε, hm] with z h2 h3 using (h _ _ (hn h1 h3 h2) (hn h1 h3 h2)).1
  have hgr {a : ws_X N} (h1 : ws_St Λ(M, ε) K a) {z} (hz : z ∈ Λ(M, ε)) :=
    (ws_Vb ((h1.2 z hz).trans (le_abs_self K))).2.2.2
  have hsl {a : ws_X N} (h1 : ws_St Λ(M, ε) K a) :
      ∀ᵐ t ∂It(ε), t ∈ Icc 0 ε ∧ AESM (a.2.1.grad t) Vo(M) ∧ AESM (ws_s M u a t) Vo(M) ∧
        (∀ᵐ x ∂Vo(M), ‖a.2.1.grad t x‖ ≤ L + |K|) ∧
        ∀ᵐ x ∂Vo(M), |ws_s M u a t x| ≤ L + |K| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, (hSm h1).prodMk_left,
      Measure.ae_ae_of_ae_prod (hSb h1)] with t h2 h3 h4
    have h2 := Ioo_subset_Icc_self h2
    refine ⟨h2, ((h1.1.snd.snd.snd.comp (f := fun x => (t, x)) (by fun_prop) fun _ hx => ⟨h2, hx⟩
      ).mono subset_closure).aestronglyMeasurable hΩm, h3, ?_, h4.mono fun x hx =>
        hx.trans (le_add_of_nonneg_right (abs_nonneg _))⟩
    filter_upwards [ae_restrict_mem hΩm] with x hx
    linarith [hgr h1 (z := (t, x)) ⟨h2, subset_closure hx⟩]
  intro a h1
  refine ⟨⟨hSm h1, (hSb h1).mono fun z hz => hz.trans (by linarith)⟩, ⟨?_, ?_, fun x => ?_⟩,
    fun a' h1' d hd hdd => ?_⟩
  · exact (hK.yj 1 ε a.2.1.grad le_rfl (.of_bound (ws_aes hS.hΩ h1.1.snd.snd.snd) |K|
      (hm.mono fun z hz => hgr h1 hz))).1.aestronglyMeasurable.add
      (hK.yJ 1 ε _ le_rfl (.of_bound (hSm h1) L (hSb h1))).1.aestronglyMeasurable
  · filter_upwards [hsl h1] with t h2
    have h3 := ws_nl hS hK h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
    exact ⟨h3.1, fun x hx => (h3.2.1 x hx).trans (by linarith)⟩
  · have hj := (ws_loc hK.loc hS.hΩ.2.1 x).1.comp_snd (μ := It(ε))
    have hJ := (ws_loc hK.locJ hS.hΩ.2.1 x).1.comp_snd (μ := It(ε))
    exact (hj.inner (𝕜 := ℝ) (ws_aes hS.hΩ h1.1.snd.snd.snd)).integral_prod_right'.add
      (hJ.mul (hSm h1)).integral_prod_right'
  · have hd1 : ∀ᵐ z ∂Cy(M, ε), |ws_s M u a z.1 z.2 - ws_s M u a' z.1 z.2| ≤ L * d := by
      filter_upwards [hUε, hm] with z h2 h3
      refine (h _ _ (hn h1 h3 h2) (hn h1' h3 h2)).2.trans (mul_le_mul_of_nonneg_left ?_ hL)
      exact max_le (hdd z h3) (by simpa using hd)
    refine ⟨hd1.mono fun z hz => hz.trans (mul_le_mul_of_nonneg_right (by linarith) hd), ?_⟩
    filter_upwards [hsl h1, hsl h1', Measure.ae_ae_of_ae_prod hd1] with t h2 h3 h4 x hx
    have h5 := (ws_nl hS hK h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2).2.2 x
    have h6 := (ws_nl hS hK h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2).2.2 x
    have h7 := (ws_nl hS hK (K := (L + 1) * d) (h2.2.1.sub h3.2.1) (h2.2.2.1.sub h3.2.2.1) (by
      filter_upwards [ae_restrict_mem hΩm] with y hy
      have h8 := hdd (t, y) ⟨h2.1, subset_closure hy⟩
      simp only [ws_V, Prod.mk_sub_mk, Prod.norm_def, max_le_iff] at h8
      exact h8.2.2.2.trans (by nlinarith)) (h4.mono fun y hy => hy.trans (by linarith))).2.1 x hx
    have e : ws_L M j u a t x - ws_L M j u a' t x = jd M j (a.2.1.grad t - a'.2.1.grad t) x +
        M.convolve (ws_s M u a t - ws_s M u a' t) x := by
      simp only [ws_L, jd, Model.convolve, Pi.sub_apply, inner_sub_right, mul_sub]
      rw [integral_sub h5.1 h6.1, integral_sub h5.2 h6.2]
      ring
    rw [e]
    refine h7.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hd

/-- estimates for the two right sides -/
private theorem ws_est (hu : MemLp (uncurry u) ⊤ Cy(M, T₀)) {φ₀ : (ℝ^N) → ℝ}
    (hφ₀ : ContinuousOn φ₀ (closure M.Ω)) {K : ℝ} (hφK : ∀ x ∈ closure M.Ω, |φ₀ x| ≤ K) :
    ContinuousOn (wt M φ₀) (closure M.Ω) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ε ≤ T₀ → ∀ H a,
      ws_St Λ(M, ε) K a → AESM (ws_t a.2.1) Cy(M, ε) → AESM H Cy(M, ε) →
      (AESM (ws_F M j u φ₀ H a) Cy(M, ε) ∧
        ∀ e, (∀ z ∈ Λ(M, ε), |a.1 z.1 z.2 - φ₀ z.2| ≤ e) → ∀ᵐ z ∂Cy(M, ε),
          |ws_F M j u φ₀ H a z| ≤ L * e * |ws_t a.2.1 z| + 1 * |H z| + L) ∧
      (ContinuousOn (ws_k M j u φ₀ a) Λ(M, ε) ∧
        ∀ z ∈ Λ(M, ε), |ws_k M j u φ₀ a z - ws_b M (φ₀ z.2) z.2| ≤
          |a.2.1.val z.1 z.2 - a.2.1.val 0 z.2| + L * ε) ∧
      ∀ a', ws_St Λ(M, ε) K a' → ∀ d, 0 ≤ d → (∀ z ∈ Λ(M, ε), ‖ws_V a z - ws_V a' z‖ ≤ d) →
        ∀ e, (∀ z ∈ Λ(M, ε), |a'.1 z.1 z.2 - φ₀ z.2| ≤ e) →
        (∀ᵐ z ∂Cy(M, ε), |ws_F M j u φ₀ H a z - ws_F M j u φ₀ H a' z| ≤
          L * d * |ws_t a.2.1 z| + L * e * |ws_t a.2.1 z - ws_t a'.2.1 z| + L * d) ∧
        ∀ z ∈ Λ(M, ε), |ws_k M j u φ₀ a z - ws_k M j u φ₀ a' z| ≤
          |a.2.1.val z.1 z.2 - a'.2.1.val z.1 z.2| +
            |a.2.1.val 0 z.2 - a'.2.1.val 0 z.2| + L * ε * d := by
  obtain ⟨L₁, hL₁, h⟩ := ws_low hS hK hu K
  obtain ⟨hac, hF1, -⟩ := ws_inv hS hK
  have hF2 : ContDiff ℝ 1 (iteratedDeriv 2 M.F) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiff_succ_iff_deriv (n := 2)).1 hF1).2.2.of_le (by norm_num)
  obtain ⟨L₃, hL₃, h3⟩ := ws_c1 hF2 K
  obtain ⟨A₀, hA⟩ := hS.hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn hac.continuousOn
  obtain ⟨W, hW, hw⟩ : ∃ W : ℝ, 0 ≤ W ∧ ∀ (f g : (ℝ^N) → ℝ), ∀ x ∈ closure M.Ω, |f x| ≤ K →
      |g x| ≤ K → |wt M f x| ≤ W ∧ |wt M f x - wt M g x| ≤ W * |f x - g x| := by
    refine ⟨|M.A| * L₃ + |M.B| * |A₀|, by positivity, fun f g x hx hf hg => ⟨?_, ?_⟩⟩
    · exact (abs_add_le _ _).trans (add_le_add (ws_ab le_rfl (h3 _ _ hf hf).1)
        (ws_ab le_rfl ((hA x hx).trans (le_abs_self _))))
    · rw [wt, wt, add_sub_add_right_eq_sub, ← mul_sub]
      refine (ws_ab le_rfl (h3 _ _ hf hg).2).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  refine ⟨((hF2.continuous.comp_continuousOn hφ₀).const_mul _).add (hac.continuousOn.const_mul _),
    W + (2 * W + |M.B|) * L₁, by positivity, fun ε hε hεT H a h1 hm hH => ?_⟩
  obtain ⟨⟨s1, s2⟩, ⟨l1, l2, l3⟩, h2⟩ := h ε hεT a h1
  have hin := (ws_cyl hS.hΩ ε).2.1
  have hsnd {g : (ℝ^N) → ℝ} (hg : ContinuousOn g (closure M.Ω)) :
      ContinuousOn (fun z : ℝ × ℝ^N => g z.2) Λ(M, ε) :=
    hg.comp continuousOn_snd fun z hz => hz.2
  have hwc {φ : ℝ → (ℝ^N) → ℝ} (hφ : ContinuousOn (uncurry φ) Λ(M, ε)) :=
    ws_aes hS.hΩ (((hF2.continuous.comp_continuousOn hφ).const_mul M.A).add
      ((hsnd hac.continuousOn).const_mul M.B))
  have i1 := ws_int hL₁ l2 l3
  have hf {a : ws_X N} (h1 : ws_St Λ(M, ε) K a) {z} (hz : z ∈ Λ(M, ε)) := (ws_Vb (h1.2 z hz)).1
  have hWe {x y : ℝ} (hx : |x| ≤ y) : W * |x| ≤ (W + (2 * W + |M.B|) * L₁) * y :=
    mul_le_mul (le_add_of_nonneg_right (by positivity)) hx (abs_nonneg _) (by positivity)
  refine ⟨⟨?_, fun e he => ?_⟩, ⟨?_, fun z hz => ?_⟩, fun a' h1' d hd hdd e he => ⟨?_, ?_⟩⟩
  · exact ((((hwc h1.1.fst).sub (hwc (φ := fun _ => φ₀) (hsnd hφ₀))).mul hm).add
      ((hwc h1.1.fst).mul s1)).sub (l1.const_mul _) |>.add hH
  · filter_upwards [hin, s2, Measure.quasiMeasurePreserving_fst.ae l2] with z hz h3 h4
    have h6 := hw (a.1 z.1) φ₀ z.2 hz.2 (hf h1 hz) (hφK _ hz.2)
    have h7 := ws_ab (h6.2.trans (hWe (he z hz))) (le_refl |ws_t a.2.1 z|)
    have h8 := ws_ab h6.1 h3
    have h9 := ws_ab (le_refl |M.B|) (h4.2 z.2 hz.2)
    have h10 := abs_le.1 (le_refl |H z|)
    rw [abs_le] at h7 h8 h9 ⊢
    simp only [ws_F]
    constructor <;> linarith [show 0 ≤ W * L₁ by positivity]
  · exact (((hsnd ((hF1.continuous.comp_continuousOn hφ₀).const_mul M.A)).add
      (((hsnd hac.continuousOn).const_mul M.B).mul (hsnd hφ₀))).add (h1.1.snd.fst.sub (hsnd
      (h1.1.snd.fst.comp (f := fun x => (0, x)) (by fun_prop) fun _ hx => ⟨⟨le_rfl, hε.le⟩, hx⟩)))
      ).add (i1.1.const_mul _)
  · have h3 := ws_ab (le_refl |M.B|) (i1.2 z.1 hz.1 z.2 hz.2).2
    rw [ws_k, add_assoc, add_sub_cancel_left]
    have h12 : 0 ≤ (W + 2 * W * L₁) * ε := by positivity
    exact (abs_add_le _ _).trans (by linarith)
  · obtain ⟨d1, d2⟩ := h2 a' h1' d hd hdd
    filter_upwards [hin, s2, d1, Measure.quasiMeasurePreserving_fst.ae d2] with z hz h3 h4 h4'
    have h5 := hdd z hz
    simp only [ws_V, Prod.mk_sub_mk, Prod.norm_def, max_le_iff] at h5
    have h6' := hw (a'.1 z.1) φ₀ z.2 hz.2 (hf h1' hz) (hφK _ hz.2)
    have k1 := (hw (a.1 z.1) (a'.1 z.1) z.2 hz.2 (hf h1 hz) (hf h1' hz)).2
    have k2 := ws_ab (k1.trans (hWe h5.1)) (le_refl |ws_t a.2.1 z|)
    have k3 := ws_ab (h6'.2.trans (hWe (he z hz))) (le_refl |ws_t a.2.1 z - ws_t a'.2.1 z|)
    have k4 := ws_ab (k1.trans (mul_le_mul_of_nonneg_left h5.1 hW)) h3
    have k5 := ws_ab h6'.1 h4
    have k6 := ws_ab (le_refl |M.B|) (h4' z.2 hz.2)
    rw [abs_le] at k2 k3 k4 k5 k6 ⊢
    simp only [ws_F]
    constructor <;> linarith [show 0 ≤ W * d by positivity]
  · intro z hz
    obtain ⟨-, l2', l3'⟩ := (h ε hεT a' h1').2.1
    have h3 := ((ws_int (Λ := closure M.Ω) (H := fun t x => ws_L M j u a t x - ws_L M j u a' t x)
      (mul_nonneg hL₁ hd) (by
        filter_upwards [l2, l2', (h2 a' h1' d hd hdd).2] with t a1 a2 a3 using ⟨a1.1.sub a2.1, a3⟩)
      fun x => (l3 x).sub (l3' x)).2 z.1 hz.1 z.2 hz.2).2
    rw [intervalIntegral.integral_sub (i1.2 _ hz.1 _ hz.2).1
      ((ws_int hL₁ l2' l3').2 _ hz.1 _ hz.2).1] at h3
    have h4 := ws_ab (le_refl |M.B|) h3
    have h5 := abs_le.1 (le_refl |a.2.1.val z.1 z.2 - a'.2.1.val z.1 z.2|)
    have h6 := abs_le.1 (le_refl |a.2.1.val 0 z.2 - a'.2.1.val 0 z.2|)
    rw [abs_le] at h4 ⊢
    simp only [ws_k]
    constructor <;> linarith [show 0 ≤ (W + 2 * W * L₁) * ε * d by positivity]

end

private theorem ws_unif (hΩ : IsC2Domain Ω ρ) {T₀ : ℝ} (hT : 0 < T₀) {f : ℝ → (ℝ^N) → ℝ}
    (hf : ContinuousOn (uncurry f) (Icc 0 T₀ ×ˢ closure Ω)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 ε, ∀ x ∈ closure Ω, |f t x - f 0 x| ≤ δ := by
  obtain ⟨v, hv, h⟩ := hΩ.2.1.isCompact_closure.mem_uniformity_of_prod hf ⟨le_rfl, hT.le⟩
    (Metric.dist_mem_uniformity hδ)
  rw [nhdsWithin_Icc_eq_nhdsGE hT, mem_nhdsGE_iff_exists_Ico_subset] at hv
  obtain ⟨d, hd, hs⟩ := hv
  filter_upwards [Ioo_mem_nhdsGT hd] with ε hε t ht x hx using
    (h t (hs ⟨ht.1, ht.2.trans_lt hε.2⟩) x hx).le

private theorem ws_pow {C κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) : ∀ᶠ ε in 𝓝[>]
    (0 : ℝ), C * ε ^ κ ≤ θ := by
  have h := ((Real.continuousAt_rpow_const 0 κ (.inr hκ.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).const_mul C
  rw [Real.zero_rpow hκ.ne', mul_zero] at h
  exact h.eventually_le_const hθ

/-- The fixed point equations for the local solution. -/
private theorem loc_fix (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {j : (ℝ^N) → ℝ^N} {C : ℝ} (hK : Kr M j C) {T₀ : ℝ}
    (hT₀ : 0 < T₀) {u v : ℝ → (ℝ^N) → ℝ} (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω T₀))
    (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω T₀)) {φ₀ : (ℝ^N) → ℝ}
    (hφ₀ : ContinuousOn φ₀ (closure M.Ω)) {r q : Fd N} (hr : E1 p M.Ω ρΩ T₀ r)
    (hq : E1 p M.Ω ρΩ T₀ q) :
    ∃ (ε : ℝ) (φ : ℝ → (ℝ^N) → ℝ) (w z m s : Fd N), 0 < ε ∧ ε ≤ T₀ ∧ m = r.add w ∧ s = q.add z ∧
      E10 p M.Ω ρΩ ε w ∧ E10 p M.Ω ρΩ ε z ∧
      ContinuousOn (uncurry φ) (Icc 0 ε ×ˢ closure M.Ω) ∧
      (∀ᵐ z ∂cylinder M.Ω ε, m.dt z.1 z.2 =
        wt M (φ z.1) z.2 * (tr (m.hess z.1 z.2) + src M u φ m s z.1 z.2) -
          M.B * (jd M j (m.grad z.1) z.2 + M.convolve (src M u φ m s z.1) z.2)) ∧
      (∀ᵐ z ∂cylinder M.Ω ε, s.dt z.1 z.2 = tr (s.hess z.1 z.2) -
        M.P (φ z.1 z.2) * (s.val z.1 z.2 - m.val z.1 z.2) + v z.1 z.2) ∧
      ∀ t ∈ Icc 0 ε, ∀ x ∈ closure M.Ω,
        M.A * deriv M.F (φ t x) + M.B * M.kernelMass x * φ t x =
          M.A * deriv M.F (φ₀ x) + M.B * M.kernelMass x * φ₀ x + (m.val t x - m.val 0 x) +
            M.B * ∫ a in 0..t, (jd M j (m.grad a) x + M.convolve (src M u φ m s a) x) := by
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hp1 : 1 < p := by linarith
  have hP : 1 ≤ ofReal p := ENNReal.one_le_ofReal.2 hp1.le
  have hΩ := hS.hΩ
  have hcp (T : ℝ) := (isCompact_Icc (a := 0) (b := T)).prod hΩ.2.1.isCompact_closure
  obtain ⟨-, -, c₁, hc₁, hco⟩ := hS.coer hK
  obtain ⟨-, -, c₀, I, hc₀, hI, hIc⟩ := ws_inv hS hK
  obtain ⟨r1, r2, -, -, r3, r4, -⟩ := E1.props hΩ hp1 hT₀ hr
  obtain ⟨q1, -, -, -, q3, q4, -⟩ := E1.props hΩ hp1 hT₀ hq
  have hφc : ContinuousOn (fun z : ℝ × ℝ^N => φ₀ z.2) Λ(M, T₀) :=
    hφ₀.comp continuousOn_snd fun z hz => hz.2
  obtain ⟨K₀, hK₀⟩ := (hcp T₀).exists_bound_of_continuousOn (f := ws_V (fun _ => φ₀, r, q))
    (hφc.prodMk (r1.prodMk (q1.prodMk r2)))
  obtain ⟨hbc, L₁, hL₁, e1⟩ := ws_est hS hK hu hφ₀ (K := K₀ + 1) fun x hx =>
    (ws_Vb (hK₀ (0, x) ⟨⟨le_rfl, hT₀.le⟩, hx⟩)).1.trans (by linarith)
  obtain ⟨L₂, hL₂, e2⟩ := ws_low hS hK (T₀ := T₀) (u := fun _ _ => 0) MemLp.zero (K₀ + 1)
  obtain ⟨τ₁, C₁, κ₁, hτ₁, hC₁, hκ₁, hs₁⟩ := ws_sol hS.hN hΩ hp hbc
    fun x hx => hc₁.trans_le (hco x hx _)
  obtain ⟨τ₂, C₂, κ₂, hτ₂, hC₂, hκ₂, hs₂⟩ := ws_sol hS.hN hΩ hp (b := fun _ => 1)
    continuousOn_const fun _ _ => one_pos
  have hTR : MemLp (ws_t r) ℘ Cy(M, T₀) := wt_tr r4
  have hfin (T) := (ws_cyl hΩ T).2.2
  let H₁ (z : ℝ × ℝ^N) : ℝ := ws_t r z * wt M φ₀ z.2 - r.dt z.1 z.2
  let H₂ (z : ℝ × ℝ^N) : ℝ := v z.1 z.2 - q.dt z.1 z.2 + ws_t q z
  have hH₁ : MemLp H₁ ℘ Cy(M, T₀) := (hTR.mul (wt_cont hΩ.2.1 (ws_cyl hΩ T₀).1
    (hbc.comp continuousOn_snd fun z hz => hz.2))).sub r3
  have hH₂ : MemLp H₂ ℘ Cy(M, T₀) := ((hv.mono_exponent le_top).sub q3).add (wt_tr q4)
  obtain ⟨η, hηL, hη, hη1⟩ := ((ws_pow (C := L₁ * C₁) one_pos (by norm_num : (0 : ℝ) < 1 / 8)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  rw [Real.rpow_one] at hηL
  obtain ⟨δ, hδ, hδL⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + L₁ + L₂) * δ = η / 8 :=
    ⟨η / 8 / (1 + L₁ + L₂), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have hδ1 : 0 ≤ L₁ * δ := by positivity
  have hδ2 : 0 ≤ L₂ * δ := by positivity
  have hθ : 0 < min 1 (c₀ / 8) := by positivity
  have hc₀η : 0 < c₀ * η / 8 := by positivity
  have vv {F : ℝ × (ℝ^N) → ℝ} (hF : MemLp F ℘ Cy(M, T₀)) :=
    ws_small hΩ hT₀ hP ENNReal.ofReal_ne_top hF hδ
  obtain ⟨ε, ⟨hε, hεT⟩, n1, n2, n3, n4, n5, n6, n7, n8⟩ := (Filter.Eventually.and
    (Ioc_mem_nhdsGT (lt_min hT₀ (lt_min hτ₁ hτ₂)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 _)
    ((vv hTR).and ((vv hH₁).and ((vv hH₂).and ((vv (memLp_const (1 : ℝ))).and
    ((ws_pow (C := C₁) hκ₁ hθ).and ((ws_pow (C := C₂) hκ₂ hθ).and ((ws_unif hΩ hT₀ r1 hc₀η).and
    (ws_pow (C := L₁) one_pos hc₀η))))))))).exists
  rw [Real.rpow_one] at n8
  simp only [le_min_iff] at hεT n5 n6
  obtain ⟨S₁, hS₁⟩ := hs₁ ε hε hεT.2.1
  obtain ⟨S₂, hS₂⟩ := hs₂ ε hε hεT.2.2
  have hle : Cy(M, ε) ≤ Cy(M, T₀) := wt_mono hεT.1
  have hΛ : Λ(M, ε) ⊆ Λ(M, T₀) := prod_mono (Icc_subset_Icc_right hεT.1) le_rfl
  have hH₁' := hH₁.aestronglyMeasurable.mono_measure hle
  have hH₂' := hH₂.aestronglyMeasurable.mono_measure hle
  let X (a : ws_T (ℝ × ℝ^N)) : ws_X N := (Function.curry a.2.2, r.add (S₁ a.1), q.add (S₂ a.2.1))
  let c : ws_T (ℝ × ℝ^N) := (0, 0, fun z => φ₀ z.2)
  let G (a : ws_T (ℝ × ℝ^N)) : Prop :=
    ws_M ℘ Cy(M, ε) Λ(M, ε) a ∧ ws_D ℘ Cy(M, ε) Λ(M, ε) η a c
  let S (a : ws_T (ℝ × ℝ^N)) : ws_T (ℝ × ℝ^N) := (ws_F M j u φ₀ H₁ (X a),
    fun z => H₂ z - ws_s M (fun _ _ => 0) (X a) z.1 z.2, fun z => I (ws_k M j u φ₀ (X a) z) z.2)
  have tt (y w : Fd N) (z) : ws_t (y.add w) z = ws_t y z + ws_t w z := by
    simp only [ws_t, Fd.add, Fd.lin, tr_lin, one_mul]
  have tf (a) : ws_t (X a).2.1 = ws_t r + ws_t (S₁ a.1) := funext (tt r _)
  have hm₁ {a} (ha : G a) : AESM (ws_t (X a).2.1) Cy(M, ε) := by
    rw [tf]
    exact (hTR.aestronglyMeasurable.mono_measure hle).add
      (ws_trc.comp_aestronglyMeasurable (hS₁ _ ha.1.1).1.2.1)
  have b1 {a} (ha : G a) := (hS₁ _ ha.1.1).2.2.1 η hη.le (sub_zero a.1 ▸ ha.2.1)
  have b2 {a} (ha : G a) := (hS₂ _ ha.1.2.1).2.2.1 η hη.le (sub_zero a.2.1 ▸ ha.2.2.1)
  have hn {a} (ha : G a) : eLpNorm (ws_t (X a).2.1) ℘ Cy(M, ε) ≤ ofReal (δ + C₁ * η) := by
    rw [tf, ENNReal.ofReal_add hδ.le (by positivity)]
    exact (eLpNorm_add_le hP).trans (add_le_add n1 (b1 ha).1)
  have o1 {k d : ℝ} (hk : k ≤ 1) (hd : 0 ≤ d) : k * d ≤ d := mul_le_of_le_one_left hd hk
  have hSt {a} (ha : G a) : ws_St Λ(M, ε) (K₀ + 1) (X a) := by
    have pr {w : Fd N} (hw : E10 p M.Ω ρΩ ε w) :=
      E1.props hΩ hp1 hε ((E1.ops hΩ hp1.le hε (z := r)).1 hw).1
    have p1 := pr (hS₁ _ ha.1.1).1
    refine ⟨ha.1.2.2.prodMk ((((r1.mono hΛ).const_mul 1).add (p1.1.const_mul 1)).prodMk
      ((((q1.mono hΛ).const_mul 1).add ((pr (hS₂ _ ha.1.2.1).1).1.const_mul 1)).prodMk
      (((r2.mono hΛ).const_smul (1 : ℝ)).add (p1.2.1.const_smul (1 : ℝ))))), fun z hz => ?_⟩
    have h1 := ws_Vb (hK₀ z (hΛ hz))
    have h2 := (b1 ha).2 z.1 hz.1 z.2 hz.2
    have h3 := (b2 ha).2 z.1 hz.1 z.2 hz.2
    have h4 := ha.2.2.2 z hz
    have h5 := o1 n5.1 hη.le
    have h6 := o1 n6.1 hη.le
    have h7 := abs_sub_abs_le_abs_sub (a.2.2 z) (φ₀ z.2)
    simp only [ws_V, Prod.norm_def, max_le_iff, Real.norm_eq_abs, X, Fd.add, Fd.lin, one_mul,
      one_smul]
    exact ⟨by change |a.2.2 z| ≤ _; linarith, (abs_add_le _ _).trans (by linarith),
      (abs_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
  have hd {a b d} (ha : G a) (hb : G b) (hd : 0 ≤ d) (h : ws_D ℘ Cy(M, ε) Λ(M, ε) d a b) (z)
      (hz : z ∈ Λ(M, ε)) : ‖ws_V (X a) z - ws_V (X b) z‖ ≤ d ∧
        |(X a).2.1.val z.1 z.2 - (X b).2.1.val z.1 z.2| ≤ c₀ / 8 * d := by
    have h3 := ((hS₁ _ ha.1.1).2.2.2 _ hb.1.1 d hd h.1).2 z.1 hz.1 z.2 hz.2
    have h4 := (((hS₂ _ ha.1.2.1).2.2.2 _ hb.1.2.1 d hd h.2.1).2 z.1 hz.1 z.2 hz.2).1
    simp only [Fd.dif, Fd.lin, one_mul, neg_mul, one_smul, neg_smul, ← sub_eq_add_neg] at h3 h4
    simp only [ws_V, X, Fd.add, Fd.lin, one_mul, one_smul, Prod.mk_sub_mk,
      add_sub_add_left_eq_sub, Prod.norm_def, max_le_iff]
    exact ⟨⟨h.2.2 z hz, h3.1.trans (o1 n5.1 hd), h4.trans (o1 n6.1 hd), h3.2.trans (o1 n5.1 hd)⟩,
      h3.1.trans (mul_le_mul_of_nonneg_right n5.2 hd)⟩
  have hcG : G c := ⟨⟨MemLp.zero, MemLp.zero, hφc.mono hΛ⟩, by simp [ws_D, hη.le]⟩
  have hc₀' {x y k : ℝ} {z : ℝ × ℝ^N} (hz : z ∈ Λ(M, ε))
      (h : |x - ws_b M y z.2| ≤ c₀ * k) : |I x z.2 - y| ≤ k := by
    have h1 := (hI z.2 hz.2).2 (I x z.2) y
    rw [(hI z.2 hz.2).1 x] at h1
    exact le_of_mul_le_mul_left (h1.trans h) hc₀
  have E {a} (ha : G a) := e1 ε hε hεT.1 H₁ _ (hSt ha) (hm₁ ha) hH₁'
  have E' {a} (ha : G a) := e2 ε hεT.1 _ (hSt ha)
  have bF {a} (ha : G a) {e : ℝ} (he : 0 ≤ e) (h : ∀ z ∈ Λ(M, ε),
      |(X a).1 z.1 z.2 - φ₀ z.2| ≤ e) :=
    ws_dom hP (E ha).1.1 (hm₁ ha) hH₁' ((E ha).1.2 e h) (hn ha) n2 n4
  refine (ws_ban (μ := Cy(M, ε)) (c := c) hP (hcp ε) hcG.1 hη.le S (fun a ha ha' => ?_)
    ⟨?_, ?_, fun z hz => ?_⟩ fun a b d ha ha' hb hb' hd0 hD => ?_).elim
    fun a ⟨ha, ha', f1, f2, f3⟩ => ?_
  · have ha : G a := ⟨ha, ha'⟩
    exact ⟨memLp_iff.2 ((bF ha hη.le ha'.2.2).trans_lt ENNReal.ofReal_lt_top),
      (hH₂.mono_measure hle).sub (.of_bound (E' ha).1.1 L₂ (E' ha).1.2), hIc _ _ (E ha).2.1.1⟩
  · simp only [c, sub_zero]
    exact (bF hcG le_rfl fun z _ => by simp [X, c]).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  · simp only [c, sub_zero]
    refine (ws_dom hP (f := (S c).2.1) (a := 1) (b := 0) (c := L₂) (hH₂'.sub (E' hcG).1.1) hH₂' hH₂'
      ?_ n3 n3 n4).trans (ENNReal.ofReal_le_ofReal (by linarith))
    filter_upwards [(E' hcG).1.2] with z hz
    exact (abs_sub _ _).trans (by linarith)
  · refine hc₀' hz (((E hcG).2.1.2 z hz).trans
      ((add_le_add_left (?_ : _ ≤ c₀ * η / 8) _).trans (by linarith)))
    have b1 := ((hS₁ _ hcG.1.1).2.2.1 0 le_rfl (by simp [c])).2
    have b2 := (b1 z.1 hz.1 z.2 hz.2).1
    have b3 := (b1 0 ⟨le_rfl, hε.le⟩ z.2 hz.2).1
    rw [mul_zero, abs_nonpos_iff] at b2 b3
    simp only [X, Fd.add, Fd.lin, b2, b3, one_mul, add_zero]
    exact n7 z.1 hz.1 z.2 hz.2
  · have ha : G a := ⟨ha, ha'⟩
    have hb : G b := ⟨hb, hb'⟩
    have k1 := hd ha hb hd0 hD
    have k0 := fun z hz => (k1 z hz).1
    have k2 := (E ha).2.2 _ (hSt hb) d hd0 k0 η hb'.2.2
    have h6 {k : ℝ} (hk : k ≤ 1 / 8) : k * d ≤ 1 / 8 * d := mul_le_mul_of_nonneg_right hk hd0
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · have h4 : eLpNorm (ws_t (X a).2.1 - ws_t (X b).2.1) ℘ Cy(M, ε) ≤ ofReal (C₁ * d) := by
        have h5 (z) : (ws_t (X a).2.1 - ws_t (X b).2.1) z = ws_t ((S₁ a.1).dif (S₁ b.1)) z := by
          simp only [X, ws_t, Fd.add, Fd.dif, Fd.lin, tr_lin, Pi.sub_apply]; ring
        rw [funext h5]
        exact ((hS₁ _ ha.1.1).2.2.2 _ hb.1.1 d hd0 hD.1).1
      refine (ws_dom hP ((E ha).1.1.sub (E hb).1.1) (hm₁ ha) ((hm₁ ha).sub (hm₁ hb)) k2.1 (hn ha) h4
        n4).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [h6 hηL, h6 (k := L₁ * δ) (by linarith)]
    · refine (ws_dom hP (a := 0) (b := 0) (c := L₂ * d) ((hH₂'.sub (E' ha).1.1).sub
        (hH₂'.sub (E' hb).1.1)) hH₂' hH₂' ?_ n3 n3 n4).trans (ENNReal.ofReal_le_ofReal ?_)
      · filter_upwards [((E' ha).2.2 _ (hSt hb) d hd0 k0).1] with z hz
        simp only [Pi.sub_apply, zero_mul, zero_add, uncurry]
        rwa [sub_sub_sub_cancel_left, abs_sub_comm]
      · linarith [h6 (k := L₂ * δ) (by linarith)]
    · refine hc₀' hz ?_
      rw [(hI z.2 hz.2).1]
      have h1 := (k1 z hz).2
      have h2 := (k1 (0, z.2) ⟨⟨le_rfl, hε.le⟩, hz.2⟩).2
      have h3 := mul_le_mul_of_nonneg_right (n8.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hc₀.le hη1) (by norm_num : (0 : ℝ) ≤ 8))) hd0
      have h4 : 0 ≤ c₀ * d := by positivity
      exact (k2.2 z hz).trans (by linarith)
  · refine ⟨ε, (X a).1, S₁ a.1, S₂ a.2.1, (X a).2.1, (X a).2.2, hε, hεT.1, rfl, rfl,
      (hS₁ _ ha.1).1, (hS₂ _ ha.2.1).1, ha.2.2, ?_, ?_, fun t ht x hx => ?_⟩
    · filter_upwards [(hS₁ _ ha.1).2.1, f1] with z g1 g2
      simp only [S, ws_F, ws_L, ws_s, H₁] at g2
      change 1 * r.dt z.1 z.2 + 1 * (S₁ a.1).dt z.1 z.2 = wt M ((X a).1 z.1) z.2 *
        (ws_t (X a).2.1 z + _) - _
      have g3 : ws_t (X a).2.1 z = _ := tt r (S₁ a.1) z
      linear_combination g1 - g2 - wt M φ₀ z.2 * g3
    · filter_upwards [(hS₂ _ ha.2.1).2.1, f2] with z g1 g2
      simp only [S, ws_s, src, H₂] at g2
      change 1 * q.dt z.1 z.2 + 1 * (S₂ a.2.1).dt z.1 z.2 = ws_t (X a).2.2 z - _ + _
      have g3 : ws_t (X a).2.2 z = _ := tt q (S₂ a.2.1) z
      linear_combination g1 - g2 - g3
    · have g1 : I (ws_k M j u φ₀ (X a) (t, x)) x = (X a).1 t x := f3 ⟨ht, hx⟩
      exact g1 ▸ (hI x hx).1 (ws_k M j u φ₀ (X a) (t, x))

end ws

end

section

variable {p : ℝ}

/-- The increment of `J ∗ φ` is the integral of `J ∗ ∂ₜφ`. -/
private theorem wt_conv {M : Model N} (hJ : LocallyIntegrable M.J) (hb : Bornology.IsBounded M.Ω)
    (hm : MeasurableSet M.Ω) {T : ℝ} (hT : 0 < T) {φ g S d : ℝ → (ℝ^N) → ℝ}
    (h0 : Integrable (fun z => φ 0 z.2) (cylinder M.Ω T))
    (hg : Integrable (uncurry g) (cylinder M.Ω T)) (hS : Integrable (uncurry S) (cylinder M.Ω T))
    (hi : ∀ᵐ x ∂volume.restrict M.Ω, ∀ t ∈ Icc 0 T,
      φ t x - φ 0 x = ∫ r in 0..t, (g r x + S r x))
    (hd : ∀ᵐ z ∂cylinder M.Ω T, M.convolve (g z.1) z.2 = d z.1 z.2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂volume.restrict M.Ω, M.convolve (φ t) x - M.convolve (φ 0) x =
      ∫ a in 0..t, (d a x + M.convolve (S a) x) := by
  filter_upwards [wt_fub hJ hb hm h0, wt_fub hJ hb hm hg, wt_fub hJ hb hm hS, wt_slice hd]
    with x h1 h2 h3 h4
  have hr : volume.restrict (Ioc 0 t) ≤ volume.restrict (Ioo 0 T) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have h5 : Integrable (uncurry fun r y => M.J (x - y) * (g r y + S r y))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict M.Ω)) :=
    ((h2.add h3).mono_measure (Measure.prod_mono hr le_rfl)).congr
      (.of_forall fun z => (mul_add _ _ _).symm)
  have : (ae (volume.restrict (Ioo 0 T))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simpa using hT
  obtain ⟨a, ha⟩ := h1.prod_right_ae.exists
  have e : M.convolve (φ t) x = M.convolve (φ 0) x +
      ∫ y in M.Ω, ∫ r in Ioc 0 t, M.J (x - y) * (g r y + S r y) := by
    refine .trans (integral_congr_ae ?_) (integral_add ha h5.integral_prod_right)
    filter_upwards [hi] with y hy
    simp only [integral_const_mul]
    rw [← intervalIntegral.integral_of_le ht.1, ← hy t ht]
    ring
  rw [e, add_sub_cancel_left, ← integral_integral_swap h5, intervalIntegral.integral_of_le ht.1]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono hr h2.prod_right_ae, ae_mono hr h3.prod_right_ae, ae_mono hr h4]
    with r k2 k3 k4
  rw [← k4]
  refine .trans ?_ (integral_add k2 k3)
  simp only [mul_add]

/-- Local existence from references `r`, `q` with the right initial values. -/
private theorem loc_ex (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {T₀ : ℝ}
    (hT₀ : 0 < T₀) {u v : ℝ → (ℝ^N) → ℝ} (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω T₀))
    (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω T₀)) {φ₀ : (ℝ^N) → ℝ}
    (hφ₀ : ContinuousOn φ₀ (closure M.Ω)) {r q : Fd N} (hr : E1 p M.Ω ρΩ T₀ r)
    (hq : E1 p M.Ω ρΩ T₀ q) (h0 : ∀ x ∈ closure M.Ω, r.val 0 x = pot M φ₀ x) :
    ∃ (ε : ℝ) (φ φt : ℝ → (ℝ^N) → ℝ) (w z : Fd N), 0 < ε ∧ ε ≤ T₀ ∧ E10 p M.Ω ρΩ ε w ∧
      E10 p M.Ω ρΩ ε z ∧ Sl p M ρΩ ε u v φ φt (r.add w) (q.add z) ∧
      ∀ x ∈ closure M.Ω, φ 0 x = φ₀ x := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have hp1 : 1 < p := by linarith
  have hq1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1.le
  obtain ⟨j, C, hK⟩ := exists_kr M ρΩ hS
  obtain ⟨hk, -, c₀, hc₀, hco⟩ := hS.coer hK
  obtain ⟨ε, φ, w, z, m, s, hε, hεT, rfl, rfl, hw, hz, hφ, em, es, eφ⟩ :=
    loc_fix M ρΩ hS hp hK hT₀ hu hv hφ₀ hr hq
  set m := r.add w with hmd
  set s := q.add z
  have hb := hS.hΩ.2.1
  have ho : IsOpen M.Ω := by
    rw [hS.hΩ.2.2.2.1]
    exact isOpen_lt hS.hΩ.2.2.1.continuous continuous_const
  have hm := ho.measurableSet
  have hF : ContDiff ℝ 2 M.F := hS.hM.2.2.1.1
  have hF' : ∀ x s, HasDerivAt (fun s => M.A * deriv M.F s + M.B * M.kernelMass x * s)
      (M.A * iteratedDeriv 2 M.F s + M.B * M.kernelMass x) s := fun x s => by
    have h1 := (hF.differentiable_iteratedDeriv 1 (by norm_num) s).hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_one] at h1
    simpa using (h1.const_mul M.A).fun_add ((hasDerivAt_id s).const_mul (M.B * M.kernelMass x))
  have hw' := (E1.ops hS.hΩ hp1.le hε (z := w)).1 hw
  have hz' := (E1.ops hS.hΩ hp1.le hε (z := z)).1 hz
  have hm1 : E1 p M.Ω ρΩ ε m := (E1.ops hS.hΩ hp1.le hε).2.1
    ((E1.ops hS.hΩ hp1.le hT₀ (z := r)).2.2.2.1 hr ε hε hεT) hw'.1 1 1
  have hs1 : E1 p M.Ω ρΩ ε s := (E1.ops hS.hΩ hp1.le hε).2.1
    ((E1.ops hS.hΩ hp1.le hT₀ (z := q)).2.2.2.1 hq ε hε hεT) hz'.1 1 1
  obtain ⟨m1, m2, -, -, m3, m4, m5, -⟩ := hm1.props hS.hΩ hp1 hε
  have hfin : IsFiniteMeasure (cylinder M.Ω ε) := by
    rw [cyl_eq]
    exact ⟨by simpa using ((Metric.isBounded_Ioo 0 ε).prod hb).measure_lt_top⟩
  have hsr := wt_src hS.hM.2.2.2.2.2.1.1 hS.hM.2.2.2.2.2.2.1 hb hm hεT hu hφ m1
    (hs1.props hS.hΩ hp1 hε).1
  have hsp := hsr.mono_exponent (p := ENNReal.ofReal p) le_top
  have htr : MemLp (uncurry fun t x => tr (m.hess t x)) (ENNReal.ofReal p) (cylinder M.Ω ε) :=
    wt_tr m4
  have hmg := (wt_cont hb hm m2).mono_exponent (p := ENNReal.ofReal p) le_top
  have hφ0 : ∀ x ∈ closure M.Ω, φ 0 x = φ₀ x := fun x hx => by
    have h1 := eφ 0 (left_mem_Icc.2 hε.le) x hx
    rw [intervalIntegral.integral_same, sub_self, mul_zero, add_zero, add_zero] at h1
    have h2 := wt_exp (hF' x) (hco x hx) (φ 0 x) (φ₀ x)
    rw [h1, sub_self, abs_zero] at h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right h2 hc₀))
  have hin : ∀ᵐ x ∂volume.restrict M.Ω, ∀ a b, 0 ≤ a → a ≤ b → b ≤ ε →
      IntervalIntegrable (fun r => tr (m.hess r x) + src M u φ m s r x) volume a b ∧
        φ b x - φ a x = ∫ r in a..b, (tr (m.hess r x) + src M u φ m s r x) := by
    filter_upwards [m5, wt_slice em, ((htr.add hsp).integrable hq1).prod_left_ae,
      (((hK.yj p ε _ hp1.le hmg).1.add (hK.yJ p ε _ hp1.le hsp).1).integrable hq1).prod_left_ae,
      ae_restrict_mem hm] with x h1 h2 h3 h4 hx
    have hx := subset_closure hx
    have h5 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).2 h3
    have h6 : IntervalIntegrable (fun r => jd M j (m.grad r) x +
        M.convolve (src M u φ m s r) x) volume 0 ε :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le).2 h4
    have h7 := (h1 0 ε le_rfl hε.le le_rfl).1.add (h6.const_mul M.B)
    have h8 : (fun r => m.dt r x + M.B * (jd M j (m.grad r) x +
        M.convolve (src M u φ m s r) x)) =ᵐ[volume.restrict (Ioo 0 ε)]
        fun r => (M.A * iteratedDeriv 2 M.F (φ r x) + M.B * M.kernelMass x) *
          (tr (m.hess r x) + src M u φ m s r x) := by
      filter_upwards [h2] with r hr
      rw [hr]
      simp [wt]
    rw [restrict_Ioo_eq_restrict_Ioc] at h8
    refine fun a b ha hab hb => ⟨h5.mono_set ?_, wt_chain hc₀ (hF' x) (hco x hx)
      (h7.congr_ae (by rwa [uIoc_of_le hε.le])) (fun t ht => ?_) ha hab hb⟩
    · rw [uIcc_of_le hab, uIcc_of_le hε.le]
      exact Icc_subset_Icc ha hb
    · have hs : uIcc 0 t ⊆ uIcc 0 ε := by
        rw [uIcc_of_le ht.1, uIcc_of_le hε.le]
        exact Icc_subset_Icc_right ht.2
      rw [← intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset
        (by rw [uIoc_of_le ht.1]; exact Ioc_subset_Ioc_right ht.2) h8),
        intervalIntegral.integral_add (h1 0 t le_rfl ht.1 ht.2).1 ((h6.const_mul M.B).mono_set hs),
        intervalIntegral.integral_const_mul, ← (h1 0 t le_rfl ht.1 ht.2).2, eφ t ht x hx,
        hφ0 x hx]
      ring
  refine ⟨ε, φ, fun t x => tr (m.hess t x) + src M u φ m s t x, w, z, hε, hεT, hw, hz,
    ⟨hm1, hs1, hφ, fun t ht => ?_, hin, htr.add hsp, .of_forall fun _ => rfl, es⟩, hφ0⟩
  have hct : ∀ t ∈ Icc 0 ε, ContinuousOn (φ t) (closure M.Ω) ∧
      Continuous (M.convolve (φ t)) := fun t ht => by
    have h1 : ContinuousOn (φ t) (closure M.Ω) := hφ.uncurry_left t ht
    obtain ⟨K, hK'⟩ := hb.isCompact_closure.exists_bound_of_continuousOn h1
    exact ⟨h1, continuous_iff_continuousAt.2 fun x => ((hK.der _ K
      ((h1.mono subset_closure).aestronglyMeasurable hm) (ae_restrict_of_forall_mem hm
        fun x hx => hK' x (subset_closure hx))).1 x).continuousAt⟩
  have hkc : Continuous M.kernelMass := continuous_iff_continuousAt.2 fun x => (hk x).continuousAt
  have hz0 : (0 : ℝ) ∈ Icc 0 ε := left_mem_Icc.2 hε.le
  have e1 : ContinuousOn (m.val t) (closure M.Ω) := m1.uncurry_left t ht
  have e2 : ContinuousOn (pot M (φ t)) (closure M.Ω) :=
    (((continuous_const.mul (hF.continuous_deriv (by norm_num))).comp_continuousOn
      (hct t ht).1).add ((continuous_const.mul hkc).continuousOn.mul (hct t ht).1)).sub
      (continuous_const.mul (hct t ht).2).continuousOn
  refine (Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ho (e1.mono subset_closure)
    (e2.mono subset_closure)).of_subset_closure e1 e2 subset_closure subset_rfl
  filter_upwards [wt_conv (d := fun a => jd M j (m.grad a)) hK.locJ hb hm hε
    (((wt_cont hb hm ((hct 0 hz0).1.comp continuousOn_snd fun z hz => hz.2)).mono_exponent
      le_top).integrable le_rfl)
    (htr.integrable hq1) (hsr.integrable le_top) (hin.mono fun x hx t ht => (hx 0 t le_rfl
      ht.1 ht.2).2) (hK.green p ε ρΩ m hS.hΩ hp1.le hε hm1) ht, ae_restrict_mem hm] with x h1 hx
  have hx := subset_closure hx
  have h2 := eφ t ht x hx
  have h3 : m.val 0 x = pot M φ₀ x := by simp [hmd, Fd.add, Fd.lin, h0 x hx, (hw'.2 x hx).1]
  have h4 : M.convolve (φ 0) x = M.convolve φ₀ x := setIntegral_congr_fun hm fun y hy => by
    simp only [hφ0 y (subset_closure hy)]
  rw [← h1, h3, h4] at h2
  unfold pot at h2 ⊢
  linarith

end

section

/-! Continuation of a solution beyond its interval. -/

variable {Ω : Set (ℝ^N)} {T S p : ℝ}

private theorem wu_emb (T : ℝ) : MeasurableEmbedding fun z : ℝ × ℝ^N => (T + z.1, z.2) :=
  ((MeasurableEquiv.addLeft T).prodCongr (MeasurableEquiv.refl _)).measurableEmbedding

private theorem wu_cyl (Ω : Set (ℝ^N)) (hT : 0 ≤ T) (hS : 0 < S) : cylinder Ω (T + S) =
    cylinder Ω T + (cylinder Ω S).map fun z => (T + z.1, z.2) := by
  have h1 : (volume.restrict (Ioo 0 S)).map (T + ·) = volume.restrict (Ioo T (T + S)) := by
    have := ((measurePreserving_add_left volume T).restrict_preimage
      (measurableSet_Ioo (a := T) (b := T + S))).map_eq
    simpa using this
  have h2 : (volume.restrict (Ioo 0 (T + S)) : Measure ℝ) =
      volume.restrict (Ioo 0 T) + volume.restrict (Ioo T (T + S)) := by
    rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc,
      ← Ioc_union_Ioc_eq_Ioc hT (by linarith),
      Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have h3 := Measure.map_prod_map (volume.restrict (Ioo 0 S)) (volume.restrict Ω)
    (measurable_const_add T) measurable_id
  rw [h1, Measure.map_id] at h3
  rw [Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy.cylinder, h2, Measure.add_prod,
    h3]
  rfl

private theorem wu_time (Ω : Set (ℝ^N)) (T : ℝ) : ∀ᵐ z ∂cylinder Ω T, z.1 ∈ Ioo 0 T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

private theorem wu_ae {P : ℝ × (ℝ^N) → Prop} (hT : 0 ≤ T) (hS : 0 < S) (h : ∀ᵐ z ∂cylinder Ω T, P z)
    (h' : ∀ᵐ z ∂cylinder Ω S, P (T + z.1, z.2)) : ∀ᵐ z ∂cylinder Ω (T + S), P z := by
  rw [wu_cyl Ω hT hS, ae_add_measure_iff, (wu_emb T).ae_map_iff]
  exact ⟨h, h'⟩

private theorem wu_shift {f : ℝ → (ℝ^N) → ℝ} {q : ℝ≥0∞} (hT : 0 ≤ T) (hS : 0 < S)
    (h : MemLp (uncurry f) q (cylinder Ω (T + S))) :
    MemLp (uncurry fun t => f (T + t)) q (cylinder Ω S) := by
  rw [wu_cyl Ω hT hS, memLp_add_measure, (wu_emb T).memLp_map_measure_iff] at h
  exact h.2

private theorem wu_incr {f f' g g' : ℝ → ℝ} (h0 : g 0 = f T)
    (h : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable f' volume a b ∧ f b - f a = ∫ r in a..b, f' r)
    (h' : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S →
      IntervalIntegrable g' volume a b ∧ g b - g a = ∫ r in a..b, g' r) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T + S) :
    IntervalIntegrable (fun t => if t < T then f' t else g' (t - T)) volume a b ∧
      (if b < T then f b else g (b - T)) - (if a < T then f a else g (a - T)) =
        ∫ t in a..b, if t < T then f' t else g' (t - T) := by
  have e1 {b : ℝ} (hb : b ≤ T) : (if b < T then f b else g (b - T)) = f b := by
    split_ifs with h
    · rfl
    · rw [le_antisymm hb (not_lt.1 h), sub_self, h0]
  have k1 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      IntervalIntegrable (fun t => if t < T then f' t else g' (t - T)) volume a b ∧
      (if b < T then f b else g (b - T)) - (if a < T then f a else g (a - T)) =
        ∫ t in a..b, if t < T then f' t else g' (t - T) := by
    have e : EqOn f' (fun t => if t < T then f' t else g' (t - T)) (Ioo a b) := fun t ht =>
      (ite_eq_left (ht.2.trans_le hb)).symm
    rw [e1 hb, e1 (hab.trans hb), (h a b ha hab hb).2]
    exact ⟨(h a b ha hab hb).1.congr_uIoo (by rwa [uIoo_of_le hab]),
      intervalIntegral.integral_congr_Ioo_of_le hab e⟩
  have k2 {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ T + S) :
      IntervalIntegrable (fun t => if t < T then f' t else g' (t - T)) volume a b ∧
      (if b < T then f b else g (b - T)) - (if a < T then f a else g (a - T)) =
        ∫ t in a..b, if t < T then f' t else g' (t - T) := by
    have e : EqOn (fun t => g' (t - T)) (fun t => if t < T then f' t else g' (t - T)) (Ioo a b) :=
      fun t ht => (ite_eq_right (ha.trans ht.1.le).not_gt).symm
    have k := h' (a - T) (b - T) (by linarith) (by linarith) (by linarith)
    rw [ite_eq_right ha.not_gt, ite_eq_right (ha.trans hab).not_gt, k.2,
      ← intervalIntegral.integral_comp_sub_right g' T]
    exact ⟨(by simpa using k.1.comp_sub_right T : IntervalIntegrable (fun t => g' (t - T))
      volume a b).congr_uIoo (by rwa [uIoo_of_le hab]),
      intervalIntegral.integral_congr_Ioo_of_le hab e⟩
  rcases le_total b T with hbT | hbT
  · exact k1 ha hab hbT
  rcases le_total T a with haT | haT
  · exact k2 haT hab hb
  · have k := k1 ha haT le_rfl
    have k' := k2 le_rfl hbT hb
    refine ⟨k.1.trans k'.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals k.1 k'.1, ← k.2, ← k'.2]
    ring

private theorem wu_cont {K : Set (ℝ^N)} (hK : IsClosed K) {f g : ℝ → (ℝ^N) → ℝ} (hT : 0 ≤ T)
    (hS : 0 ≤ S)
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ K)) (hg : ContinuousOn (uncurry g) (Icc 0 S ×ˢ K))
    (h0 : ∀ x ∈ K, g 0 x = f T x) :
    ContinuousOn (uncurry fun t => if t < T then f t else g (t - T)) (Icc 0 (T + S) ×ˢ K) := by
  rw [← Icc_union_Icc_eq_Icc hT (by linarith : T ≤ T + S), union_prod]
  have k : MapsTo (fun z : ℝ × ℝ^N => (z.1 - T, z.2)) (Icc T (T + S) ×ˢ K) (Icc 0 S ×ˢ K) :=
    fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  refine ContinuousOn.union_of_isClosed (hf.congr fun z hz => ?_) ((hg.comp (by fun_prop) k).congr
    fun z hz => ?_) (isClosed_Icc.prod hK) (isClosed_Icc.prod hK)
  · by_cases h : z.1 < T
    · simp [uncurry, h]
    · simp [uncurry, le_antisymm hz.1.2 (not_lt.1 h), h0 _ hz.2]
  · simp [uncurry, hz.1.1.not_gt]

private theorem wu_meas {M : Model N} {ρΩ : (ℝ^N) → ℝ} (hS : Std M ρΩ) : MeasurableSet M.Ω := by
  rw [hS.hΩ.2.2.2.1]
  exact (isOpen_lt hS.hΩ.2.2.1.continuous continuous_const).measurableSet

private theorem sl_extend (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {T : ℝ}
    (hT : 0 < T) (hTM : T < M.T) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N} (h : Sl p M ρΩ T u v φ φt m s) :
    ∃ (S : ℝ) (φ' φt' : ℝ → (ℝ^N) → ℝ) (m' s' : Fd N), T < S ∧ S ≤ M.T ∧
      Sl p M ρΩ S u v φ' φt' m' s' ∧ ∀ t < T, φ' t = φ t ∧ φt' t = φt t ∧ m'.val t = m.val t ∧
        m'.dt t = m.dt t ∧ m'.grad t = m.grad t ∧ m'.hess t = m.hess t ∧ s'.val t = s.val t ∧
        s'.dt t = s.dt t ∧ s'.grad t = s.grad t ∧ s'.hess t = s.hess t := by
  have hp1 : 1 ≤ p := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨T₀, h0, h1, h2⟩ : ∃ T₀, 0 < T₀ ∧ 2 * T₀ ≤ T ∧ T + T₀ ≤ M.T :=
    ⟨min (T / 2) (M.T - T), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (T / 2) (M.T - T)], by linarith [min_le_right (T / 2) (M.T - T)]⟩
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hc : ContinuousOn (φ T) (closure M.Ω) :=
    h.cφ.comp (f := fun x => (T, x)) (by fun_prop) fun x hx => ⟨hTT, hx⟩
  obtain ⟨ε, φ₂, φt₂, w, z, hε, hεT, hw, hz, h', h4⟩ := loc_ex M ρΩ hS hp h0
    (wu_shift hT.le h0 (hu.mono_measure (cyl_mono _ h2)))
    (wu_shift hT.le h0 (hv.mono_measure (cyl_mono _ h2))) hc
    ((E1.ops hS.hΩ hp1 hT (z := m)).2.2.2.2.2.2 h.em T₀ h0 h1)
    ((E1.ops hS.hΩ hp1 hT (z := m)).2.2.2.2.2.2 h.es T₀ h0 h1)
    (fun x hx => by rw [← h.pot T hTT x hx]; simp only [Fd.ext, mul_zero, sub_zero]; ring)
  refine ⟨T + ε, fun t => if t < T then φ t else φ₂ (t - T),
    fun t => if t < T then φt t else φt₂ (t - T), Fd.glue T m ((m.ext T).add w),
    Fd.glue T s ((s.ext T).add z), by linarith, by linarith,
    ⟨E1.glue hS.hΩ hp1 hT hε (by linarith) h.em hw,
      E1.glue hS.hΩ hp1 hT hε (by linarith) h.es hz,
      wu_cont isClosed_closure hT.le hε.le h.cφ h'.cφ h4, fun t ht x hx => ?_, ?_, ?_,
      wu_ae hT.le hε ?_ ?_, wu_ae hT.le hε ?_ ?_⟩, fun t ht => by simp [Fd.glue, ht]⟩
  · by_cases k : t < T
    · simpa only [Fd.glue, ite_eq_left k] using h.pot t ⟨ht.1, k.le⟩ x hx
    · simpa only [Fd.glue, ite_eq_right k] using
        h'.pot (t - T) ⟨by linarith, by linarith [ht.2]⟩ x hx
  · filter_upwards [h.incr, h'.incr, ae_restrict_mem (wu_meas hS)] with x k k' hx a b ha hab hb
    have := wu_incr (f := fun t => φ t x) (g := fun t => φ₂ t x)
      (h4 x (subset_closure hx)) k k' a b ha hab hb
    simpa only [ite_apply] using this
  · rw [wu_cyl M.Ω hT.le hε, memLp_add_measure, (wu_emb T).memLp_map_measure_iff]
    refine ⟨(memLp_congr_ae ?_).2 h.mt, (memLp_congr_ae ?_).2 h'.mt⟩
    · filter_upwards [wu_time M.Ω T] with z hz
      simp [uncurry, hz.2]
    · filter_upwards [wu_time M.Ω ε] with z hz
      simp [uncurry, hz.1.not_gt]
  · filter_upwards [h.eqφ, wu_time M.Ω T] with z k hz
    simpa only [src, Fd.glue, ite_eq_left hz.2] using k
  · filter_upwards [h'.eqφ, wu_time M.Ω ε] with z k hz
    simpa only [src, Fd.glue, not_lt.2 (le_add_of_nonneg_right hz.1.le), ite_false,
      add_sub_cancel_left] using k
  · filter_upwards [h.eqσ, wu_time M.Ω T] with z k hz
    simpa only [Fd.glue, ite_eq_left hz.2] using k
  · filter_upwards [h'.eqσ, wu_time M.Ω ε] with z k hz
    simpa only [Fd.glue, not_lt.2 (le_add_of_nonneg_right hz.1.le), ite_false,
      add_sub_cancel_left] using k

end

section

/-! Weak parabolic equations: time identities and limits. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

section

local notation "wvS" => ℝ × ℝ^N
set_option quotPrecheck false in
local notation:max "wvR" T:max Ω:max => Ico (0 : ℝ) T ×ˢ closure Ω
local notation:max "wvV" Ω:max => Measure.restrict volume Ω

section

private theorem wv_dom (hΩ : IsC2Domain Ω ρ) : IsOpen Ω ∧ IsCompact (closure Ω) ∧ volume Ω < ⊤ := by
  obtain ⟨-, hb, hρ, he, -⟩ := hΩ
  refine ⟨?_, hb.isCompact_closure, hb.measure_lt_top⟩
  rw [he]
  exact isOpen_lt hρ.continuous continuous_const

private theorem wv_box (hΩ : IsC2Domain Ω ρ) (a b : ℝ) : MeasurableSet (Ioo a b ×ˢ Ω) ∧
    volume (Ioo a b ×ˢ Ω) < ⊤ := by
  refine ⟨measurableSet_Ioo.prod (wv_dom hΩ).1.measurableSet, ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (wv_dom hΩ).2.2

/-- Chain rule and product rule for absolutely continuous functions. -/
private theorem wv_chain {f g H h ψ ψ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hf : ∀ r ∈ Icc a b, f r - f a = ∫ s in a..r, g s)
    (hH : ∀ s, HasDerivAt H (h s) s) (hh : Continuous h) (hψ : ∀ s, HasDerivAt ψ (ψ' s) s)
    (hψ' : Continuous ψ') :
    H (f b) * ψ b - H (f a) * ψ a = ∫ r in a..b, (h (f r) * g r * ψ r + H (f r) * ψ' r) := by
  set F : ℝ → ℝ := fun r => f a + ∫ s in a..r, g s with hF
  have hFf : ∀ r ∈ Icc a b, F r = f r := fun r hr => by rw [hF]; linarith [hf r hr]
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have acF : AbsolutelyContinuousOnInterval F a b := by
    have h1 := (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := a) (b := b)
    exact h1.add (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have c1 : ∀ {G G' : ℝ → ℝ}, (∀ s, HasDerivAt G (G' s) s) → Continuous G' → ContDiff ℝ 1 G :=
    fun hG hG' => contDiff_one_iff_deriv.2 ⟨fun s => (hG s).differentiableAt, by
      rwa [show deriv _ = _ from funext fun s => (hG s).deriv]⟩
  obtain ⟨R, hR⟩ := acF.exists_bound
  have acH : AbsolutelyContinuousOnInterval (H ∘ F) a b := by
    obtain ⟨K, hK⟩ := (c1 hH hh).contDiffOn.exists_lipschitzOnWith (s := Icc (-R) R) (by decide)
      (convex_Icc _ _) isCompact_Icc
    exact hK.comp_absolutelyContinuousOnInterval (fun r hr => abs_le.1 (hR r hr)) acF
  have h2 := acH.integral_deriv_mul_eq_sub
    (c1 hψ hψ').contDiffOn.absolutelyContinuousOnInterval (g := ψ)
  rw [← hFf a (left_mem_Icc.2 hab), ← hFf b (right_mem_Icc.2 hab)]
  refine h2.symm.trans (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [hg.ae_hasDerivAt_integral] with r hr hr'
  have hr1 : r ∈ uIcc a b := uIoc_subset_uIcc hr'
  have h3 : HasDerivAt F (g r) r := (hr hr1 a left_mem_uIcc).const_add (f a)
  rw [((hH (F r)).comp r h3).deriv, (hψ r).deriv, ← hFf r (hu ▸ hr1)]
  rfl

private theorem wv_fub {Φ : (ℝ^N) → ℝ} {Θ : wvS → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntegrableOn Θ (Ioo a b ×ˢ Ω))
    (h : ∀ᵐ x ∂wvV Ω, Φ x = ∫ r in a..b, Θ (r, x)) :
    ∫ x in Ω, Φ x = ∫ z in Ioo a b ×ˢ Ω, Θ z := by
  rw [integral_congr_ae h]
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]

private theorem wv_tr1 (g G : ℝ^N) : tr ((innerSL ℝ g).smulRight G) = ⟪G, g⟫ :=
  (wf_tr.choose_spec.2 _ _).trans (real_inner_comm G g)

private theorem wv_trs (c : ℝ) (A : (ℝ^N) →L[ℝ] ℝ^N) (g G : ℝ^N) :
    tr (c • A + (innerSL ℝ g).smulRight G) = tr A * c + ⟪G, g⟫ := by
  rw [← wv_tr1, ← wf_tr.choose_spec.1, map_add, map_smul, wf_tr.choose_spec.1,
    wf_tr.choose_spec.1, smul_eq_mul, mul_comm]

private theorem wv_srt {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {s : Set X} {g G : X → E} (hg : ContinuousOn g s) (hG : ContinuousOn G s) :
    ContinuousOn (fun x => (innerSL ℝ (g x)).smulRight (G x)) s := by
  have h : ContinuousOn (fun x => ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (g x)) (G x)) s :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp_continuousOn
      ((innerSL ℝ).continuous.comp_continuousOn hg)).clm_apply hG
  exact h

private theorem wv_sl (hΩ : IsC2Domain Ω ρ) {ψ : (ℝ^N) → ℝ} {g G : (ℝ^N) → ℝ^N}
    {D : (ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N} {C B B' : ℝ} (c1 : ContinuousOn ψ (closure Ω))
    (c2 : ContinuousOn g (closure Ω)) (c3 : ContinuousOn G (closure Ω)) (c4 : ContinuousOn D Ω)
    (hψ : ∀ x ∈ Ω, HasFDerivAt ψ (innerSL ℝ (g x)) x) (hG : ∀ x ∈ Ω, HasFDerivAt G (D x) x)
    (b1 : ∀ x ∈ Ω, |ψ x| ≤ C) (b2 : ∀ x ∈ Ω, ‖g x‖ ≤ C) (b3 : ∀ x ∈ Ω, ‖D x‖ ≤ B)
    (b4 : ∀ x ∈ Ω, ‖G x‖ ≤ B') (h0 : ∀ x ∈ frontier Ω, fderiv ℝ ρ x (G x) = 0) :
    ∫ x in Ω, (tr (D x) * ψ x + ⟪G x, g x⟫) = 0 := by
  have sc := subset_closure (s := Ω)
  have h1 : ∀ x ∈ Ω, HasFDerivAt (fun x => ψ x • G x)
      (ψ x • D x + (innerSL ℝ (g x)).smulRight (G x)) x := fun x hx => (hψ x hx).smul (hG x hx)
  have h2 : ∀ x ∈ Ω, ‖ψ x • D x + (innerSL ℝ (g x)).smulRight (G x)‖ ≤ C * B + C * B' := by
    intro x hx
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (b1 x hx)
    have h3 : ‖ψ x • D x‖ ≤ C * B := by
      rw [norm_smul]
      exact mul_le_mul (b1 x hx) (b3 x hx) (norm_nonneg _) hC0
    have h4 : ‖(innerSL ℝ (g x)).smulRight (G x)‖ ≤ C * B' := by
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      exact mul_le_mul (b2 x hx) (b4 x hx) (norm_nonneg _) hC0
    exact (norm_add_le _ _).trans (add_le_add h3 h4)
  have h5 : ContinuousOn (fun x => ψ x • D x + (innerSL ℝ (g x)).smulRight (G x)) Ω :=
    ((c1.mono sc).smul c4).add (wv_srt (c2.mono sc) (c3.mono sc))
  have h6 : ∀ x ∈ frontier Ω, fderiv ℝ ρ x (ψ x • G x) = 0 := fun x hx => by
    rw [map_smul, h0 x hx, smul_zero]
  have h7 := green_zero hΩ (c1.smul c3) h1 h5 h2 h6
  rw [← h7]
  exact integral_congr_ae (Eventually.of_forall fun x => (wv_trs _ _ _ _).symm)

set_option maxHeartbeats 800000 in
-- many terms and hypotheses
/-- Green's identity in space-time for test functions that are `C¹` up to the boundary. -/
private theorem wv_green (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    {y : Fd N} (h : E1 p Ω ρ T y) {Ψ : ℝ → (ℝ^N) → ℝ} {g : ℝ → (ℝ^N) → ℝ^N} {C : ℝ}
    (hΨ : ContinuousOn (uncurry Ψ) (Icc a b ×ˢ closure Ω))
    (hg : ContinuousOn (uncurry g) (Icc a b ×ˢ closure Ω))
    (hd : ∀ t ∈ Icc a b, ∀ x ∈ Ω, HasFDerivAt (Ψ t) (innerSL ℝ (g t x)) x)
    (hC : ∀ z ∈ Icc a b ×ˢ closure Ω, |uncurry Ψ z| ≤ C ∧ ‖uncurry g z‖ ≤ C) :
    IntegrableOn (fun z : wvS => tr (y.hess z.1 z.2)) (Ioo a b ×ˢ Ω) ∧
    ContinuousOn (uncurry y.grad) (Icc 0 T ×ˢ closure Ω) ∧
    ∫ z in Ioo a b ×ˢ Ω, (tr (y.hess z.1 z.2) * Ψ z.1 z.2 + ⟪y.grad z.1 z.2, g z.1 z.2⟫) = 0 := by
  obtain ⟨-, mh, A, hA, -, hG, hN⟩ := h
  obtain ⟨mQ, fQ⟩ := wv_box hΩ a b
  obtain ⟨oΩ, cΩ, -⟩ := wv_dom hΩ
  have sc := subset_closure (s := Ω)
  have sQ : Ioo a b ×ˢ Ω ⊆ Icc a b ×ˢ closure Ω := prod_mono Ioo_subset_Icc_self sc
  have s1 : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have sT : Icc a b ×ˢ closure Ω ⊆ Icc 0 T ×ˢ closure Ω := prod_mono s1 le_rfl
  have hle : volume.restrict (Ioo a b ×ˢ Ω) ≤ cylinder Ω T := by
    rw [cyl_eq']
    exact Measure.restrict_mono (prod_mono (Ioo_subset_Ioo ha hb) le_rfl) le_rfl
  have : IsFiniteMeasure (volume.restrict (Ioo a b ×ˢ Ω)) := ⟨by simpa using fQ⟩
  have cG : ContinuousOn (uncurry y.grad) (Icc 0 T ×ˢ closure Ω) :=
    hG.continuousOn (Frequently.of_forall fun k => (hA k).2.choose_spec.cgrad)
  have hp0 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have mΨ := (hΨ.mono sQ).aestronglyMeasurable mQ (μ := volume)
  have mg := (hg.mono sQ).aestronglyMeasurable mQ (μ := volume)
  have chk := fun k => ((hA k).2.choose_spec.chess.mono (prod_mono
    (Ioo_subset_Icc_self.trans s1) le_rfl)).aestronglyMeasurable mQ (μ := volume)
  have bhk : ∀ k, ∃ B, ∀ z ∈ Ioo a b ×ˢ Ω, ‖(A k).hess z.1 z.2‖ ≤ B := fun k => by
    obtain ⟨B, hB⟩ := (hA k).2.choose_spec.bdd
    exact ⟨B, fun z hz => (hB z.1 (s1 (Ioo_subset_Icc_self hz.1)) z.2 hz.2).2.2⟩
  have ihk : ∀ k, IntegrableOn (uncurry (A k).hess) (Ioo a b ×ˢ Ω) := fun k => by
    obtain ⟨B, hB⟩ := bhk k
    exact Integrable.of_bound (chk k) B (ae_restrict_of_forall_mem mQ hB)
  have hL : Tendsto (fun k => eLpNorm (uncurry (A k).hess - uncurry y.hess) 1
      (volume.restrict (Ioo a b ×ˢ Ω))) atTop (𝓝 0) := by
    have hc : volume.restrict (Ioo a b ×ˢ Ω) univ ^ (1 / (1 : ℝ≥0∞).toReal -
        1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
      refine (ENNReal.rpow_lt_top_of_nonneg ?_ (measure_lt_top _ _).ne).ne
      rw [ENNReal.toReal_ofReal (by linarith)]
      simp only [ENNReal.toReal_one, div_one, sub_nonneg]
      exact div_le_one_of_le₀ hp1 (by linarith)
    have h0 := ENNReal.Tendsto.mul_const hN (Or.inr hc)
    rw [zero_mul] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun k => ?_
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp0 ((chk k).sub
      (mh.mono_measure hle))).trans (mul_le_mul_left ?_ _)
    refine (eLpNorm_mono_measure _ hle).trans (le_trans (le_of_eq ?_) le_add_self)
    refine congrArg (eLpNorm · _ _) (funext fun z => ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    change (A k).hess z.1 z.2 v - y.hess z.1 z.2 v =
      (1 : ℝ) • (A k).hess z.1 z.2 v + (-1 : ℝ) • y.hess z.1 z.2 v
    module
  have ihy : IntegrableOn (uncurry y.hess) (Ioo a b ×ˢ Ω) := by
    obtain ⟨k, hk⟩ := (hL.eventually (gt_mem_nhds one_pos)).exists
    have := (memLp_one_iff_integrable.2 (ihk k)).sub (g := uncurry (A k).hess - uncurry y.hess)
      (hk.trans ENNReal.one_lt_top)
    simpa [IntegrableOn] using memLp_one_iff_integrable.1 this
  obtain ⟨L, hL1, -⟩ := wf_tr (N := N)
  have i0 : ∀ {G : wvS → ℝ^N}, ContinuousOn G (Icc 0 T ×ˢ closure Ω) →
      IntegrableOn G (Ioo a b ×ˢ Ω) := fun h =>
    (h.integrableOn_compact (isCompact_Icc.prod cΩ)).mono_set (sQ.trans sT)
  have bi : ∀ {Y : Type} [NormedAddCommGroup Y] {F : wvS → Y} {R : ℝ}, 0 ≤ R →
      (∀ z ∈ Ioo a b ×ˢ Ω, ‖F z‖ ≤ R) → ∀ z, ‖(Ioo a b ×ˢ Ω).indicator F z‖ ≤ R :=
    fun h0 h z => by by_cases hz : z ∈ Ioo a b ×ˢ Ω <;> simp [hz, h0, h z]
  have p1 := fun {f g} => wf_pair (f := f) (g := g) (ν := volume.restrict (Ioo a b ×ˢ Ω))
    (c := (Ioo a b ×ˢ Ω).indicator fun z => uncurry Ψ z • .id ℝ ℝ)
    ((mΨ.smul aestronglyMeasurable_const).indicator mQ) (bi (abs_nonneg C) fun z hz => by
      simpa [norm_smul] using (hC z (sQ hz)).1.trans (le_abs_self C))
  have p2 := fun {f g'} => wf_pair (f := f) (g := g') (ν := volume.restrict (Ioo a b ×ˢ Ω))
    (c := (Ioo a b ×ˢ Ω).indicator fun z => innerSL ℝ (uncurry g z))
    (((innerSL ℝ).continuous.comp_aestronglyMeasurable mg).indicator mQ)
    (bi (abs_nonneg C) fun z hz => (innerSL_apply_norm _ _).trans_le
      ((hC z (sQ hz)).2.trans (le_abs_self C)))
  have hG1 : Tendsto (fun k => ∫⁻ z in Ioo a b ×ˢ Ω, ‖uncurry (A k).grad z - uncurry y.grad z‖ₑ)
      atTop (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence' (l := atTop)
      (μ := volume.restrict (Ioo a b ×ˢ Ω)) (f := fun _ => 0) (fun _ => 1)
      (F := fun k z => ‖uncurry (A k).grad z - uncurry y.grad z‖ₑ) (Eventually.of_forall fun k =>
        ((i0 (hA k).2.choose_spec.cgrad).1.sub (i0 cG).1).eNorm) (by
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 hG 1 one_pos] with k hk
        refine ae_restrict_of_forall_mem mQ fun z hz => ?_
        rw [← ofReal_norm, ← dist_eq_norm, dist_comm]
        exact ENNReal.ofReal_le_one.2 (hk z (sT (sQ hz))).le) (by simpa using fQ.ne)
      (ae_restrict_of_forall_mem mQ fun z hz => by
        simpa using ((hG.tendsto_at (sT (sQ hz))).sub_const (uncurry y.grad z)).eNorm)
  have hH1 := wf_sq hL (eNorm_ne_top (x := L)) (f := fun k => ∫⁻ z in Ioo a b ×ˢ Ω,
    ‖L (uncurry (A k).hess z) - L (uncurry y.hess z)‖ₑ) fun k => by
      refine le_trans ?_ (mul_le_mul_right lintegral_eNorm_le_eLpNorm_one _)
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      exact lintegral_mono fun z => (map_sub L _ _).symm ▸ L.le_opENorm _
  have e : ∀ (H : wvS → (ℝ^N) →L[ℝ] ℝ^N) (V : wvS → ℝ^N), ∀ z ∈ Ioo a b ×ˢ Ω,
      (Ioo a b ×ˢ Ω).indicator (fun z => uncurry Ψ z • ContinuousLinearMap.id ℝ ℝ) z (L (H z)) +
        (Ioo a b ×ˢ Ω).indicator (fun z => innerSL ℝ (uncurry g z)) z (V z) =
      tr (H z) * Ψ z.1 z.2 + ⟪V z, g z.1 z.2⟫ := fun H V z hz => by
    simp [hz, hL1, mul_comm, real_inner_comm, uncurry]
  obtain ⟨j1, k1⟩ := p1 (fun k => L.integrable_comp (ihk k)) (L.integrable_comp ihy) hH1
  obtain ⟨j2, k2⟩ := p2 (fun k => i0 (hA k).2.choose_spec.cgrad) (i0 cG) hG1
  refine ⟨(L.integrable_comp ihy).congr (Eventually.of_forall fun z => hL1 _), cG, ?_⟩
  refine (setIntegral_congr_fun mQ (e (uncurry y.hess) (uncurry y.grad))).symm.trans ?_
  rw [integral_add ((p1 (fun _ => L.integrable_comp ihy) (L.integrable_comp ihy) (by simp)).1 0)
    ((p2 (fun _ => i0 cG) (i0 cG) (by simp)).1 0)]
  refine tendsto_nhds_unique (k1.add k2) (tendsto_const_nhds.congr fun k => Eq.symm ?_)
  obtain ⟨g', hn⟩ := (hA k).2
  obtain ⟨B, hB⟩ := bhk k
  obtain ⟨B', hB'⟩ := (isCompact_Icc.prod cΩ).exists_bound_of_continuousOn hn.cgrad
  have i3 := ((j1 k).add (j2 k)).congr (ae_restrict_of_forall_mem mQ (e _ _))
  rw [← integral_add (j1 k) (j2 k), setIntegral_congr_fun mQ (e _ _)]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at i3 ⊢
  refine (integral_prod _ i3).trans (integral_eq_zero_of_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_))
  have ht' := Ioo_subset_Icc_self ht
  have hm : ∀ {x}, x ∈ closure Ω → (t, x) ∈ Icc a b ×ˢ closure Ω := fun hx => ⟨ht', hx⟩
  have ct : ContinuousOn (fun x : ℝ^N => (t, x)) (closure Ω) :=
    (Continuous.prodMk_right t).continuousOn
  have hx' := fun x (hx : x ∈ Ω) => hC _ (hm (sc hx))
  exact wv_sl hΩ (hΨ.comp ct fun x hx => hm hx) (hg.comp ct fun x hx => hm hx)
    (wf_sl hn.cgrad (s1 ht')) (wf_sl hn.chess (s1 ht')) (hd t ht') (hn.dgrad t (s1 ht'))
    (fun x hx => (hx' x hx).1) (fun x hx => (hx' x hx).2) (fun x hx => hB (t, x) ⟨ht, hx⟩)
    (fun x hx => hB' _ (sT (hm (sc hx)))) (hn.neu t (s1 ht'))

private theorem wv_glue {X : Type*} [TopologicalSpace X] {F : wvS → X} {T : ℝ}
    (h : ∀ t ∈ Ioo 0 T, ContinuousOn F (Icc 0 t ×ˢ closure Ω)) :
    ContinuousOn F (wvR T Ω) := fun z hz => by
  obtain ⟨h1, h2⟩ := hz.1
  refine (h ((z.1 + T) / 2) ⟨by linarith, by linarith⟩ z
    ⟨⟨h1, by linarith⟩, hz.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_fst.continuousAt.eventually (gt_mem_nhds (show z.1 < (z.1 + T) / 2 by linarith)))]
    with w hw hw'
  exact ⟨⟨hw.1.1, le_of_lt hw'⟩, hw.2⟩

/-- `f` with time derivative `ft` solves `∂ₜf = div y.grad + S` on `[0, T)`. -/
private structure wvP (p : ℝ) (Ω : Set (ℝ^N)) (ρ : (ℝ^N) → ℝ) (T : ℝ) (f ft S : ℝ → (ℝ^N) → ℝ)
    (y : Fd N) : Prop where
  e : ∀ t ∈ Ioo 0 T, E1 p Ω ρ t y
  eq : ∀ t ∈ Ioo 0 T, ∀ᵐ z ∂cylinder Ω t, ft z.1 z.2 = tr (y.hess z.1 z.2) + S z.1 z.2
  inc : ∀ t ∈ Ioo 0 T, ∀ᵐ x ∂wvV Ω, ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
    IntervalIntegrable (fun r => ft r x) volume a b ∧ f b x - f a x = ∫ r in a..b, ft r x
  mt : ∀ t ∈ Ioo 0 T, MemLp (uncurry ft) (ENNReal.ofReal p) (cylinder Ω t)
  cf : ContinuousOn (uncurry f) (wvR T Ω)
  cg : ContinuousOn (uncurry y.grad) (wvR T Ω)

variable {T : ℝ} {f ft S : ℝ → (ℝ^N) → ℝ} {y : Fd N}

private theorem wv_bd {X : Type*} [NormedAddCommGroup X] (hΩ : IsC2Domain Ω ρ) {F : wvS → X}
    (h : ContinuousOn F (wvR T Ω)) {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) :
    IntegrableOn F (Ioo a b ×ˢ Ω) ∧ ∃ C, ∀ z ∈ Icc a b ×ˢ closure Ω, ‖F z‖ ≤ C := by
  have h1 := h.mono (prod_mono (t₁ := closure Ω) (fun r (hr : r ∈ Icc a b) =>
    ⟨ha.trans hr.1, hr.2.trans_lt hb⟩) le_rfl)
  exact ⟨(h1.integrableOn_compact (isCompact_Icc.prod (wv_dom hΩ).2.1)).mono_set
    (prod_mono Ioo_subset_Icc_self subset_closure),
    (isCompact_Icc.prod (wv_dom hΩ).2.1).exists_bound_of_continuousOn h1⟩

/-- Chain rule, product rule and Green's identity combined. -/
private theorem wv_id (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) (P : wvP p Ω ρ T f ft S y)
    {H h : (ℝ^N) → ℝ → ℝ} {ψ ψ' : ℝ → (ℝ^N) → ℝ} {g : ℝ → (ℝ^N) → ℝ^N}
    (hH : ∀ x ∈ Ω, ∀ s, HasDerivAt (H x) (h x s) s) (hh : ∀ x ∈ Ω, Continuous (h x))
    (hψ : ∀ x ∈ Ω, ∀ s, HasDerivAt (fun r => ψ r x) (ψ' s x) s)
    (hψ' : ∀ x ∈ Ω, Continuous fun r => ψ' r x)
    (c1 : ContinuousOn (fun z : wvS => h z.2 (f z.1 z.2) * ψ z.1 z.2) (wvR T Ω))
    (c2 : ContinuousOn (uncurry g) (wvR T Ω))
    (c3 : ContinuousOn (fun z : wvS => H z.2 (f z.1 z.2) * ψ' z.1 z.2)
      (wvR T Ω))
    (hd : ∀ t ∈ Ico 0 T, ∀ x ∈ Ω,
      HasFDerivAt (fun x => h x (f t x) * ψ t x) (innerSL ℝ (g t x)) x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    IntegrableOn (fun z : wvS => S z.1 z.2 * (h z.2 (f z.1 z.2) * ψ z.1 z.2))
      (Ioo a b ×ˢ Ω) ∧
    IntegrableOn (fun z : wvS => ⟪y.grad z.1 z.2, g z.1 z.2⟫) (Ioo a b ×ˢ Ω) ∧
    ∫ x in Ω, (H x (f b x) * ψ b x - H x (f a x) * ψ a x) =
      ∫ z in Ioo a b ×ˢ Ω, (S z.1 z.2 * (h z.2 (f z.1 z.2) * ψ z.1 z.2) -
        ⟪y.grad z.1 z.2, g z.1 z.2⟫ + H z.2 (f z.1 z.2) * ψ' z.1 z.2) := by
  obtain ⟨mQ, fQ⟩ := wv_box hΩ a b
  have ht : (b + T) / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hbt : b ≤ (b + T) / 2 := by linarith
  have sR : Icc a b ×ˢ closure Ω ⊆ wvR T Ω :=
    prod_mono (fun r hr => ⟨ha.trans hr.1, hr.2.trans_lt hb⟩) le_rfl
  have hle : volume.restrict (Ioo a b ×ˢ Ω) ≤ cylinder Ω ((b + T) / 2) := by
    rw [cyl_eq']
    exact Measure.restrict_mono (prod_mono (Ioo_subset_Ioo ha hbt) le_rfl) le_rfl
  have : IsFiniteMeasure (volume.restrict (Ioo a b ×ˢ Ω)) := ⟨by simpa using fQ⟩
  obtain ⟨C₁, h1⟩ := (wv_bd hΩ c1 ha hb).2
  obtain ⟨C₂, h2⟩ := (wv_bd hΩ c2 ha hb).2
  obtain ⟨i1, -, hz⟩ := wv_green hΩ hp1 ha hbt (P.e _ ht)
    (Ψ := fun t x => h x (f t x) * ψ t x) (C := max C₁ C₂) (c1.mono sR) (c2.mono sR)
    (fun t ht => hd t ⟨ha.trans ht.1, ht.2.trans_lt hb⟩)
    fun z hz => ⟨(h1 z hz).trans (le_max_left _ _), (h2 z hz).trans (le_max_right _ _)⟩
  have mΨ := (wv_bd hΩ c1 ha hb).1.1
  have bΨ : ∀ᵐ z : ℝ × ℝ^N ∂volume.restrict (Ioo a b ×ˢ Ω),
      ‖h z.2 (f z.1 z.2) * ψ z.1 z.2‖ ≤ C₁ := ae_restrict_of_forall_mem mQ fun z hz =>
    h1 z ⟨Ioo_subset_Icc_self hz.1, subset_closure hz.2⟩
  have i2 : IntegrableOn (uncurry ft) (Ioo a b ×ˢ Ω) := memLp_one_iff_integrable.1
    (((P.mt _ ht).mono_measure hle).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp1))
  have i3 := Integrable.mul_bdd i1 mΨ bΨ
  have i4 := Integrable.mul_bdd i2 mΨ bΨ
  have i5 : IntegrableOn (fun z : wvS => ⟪y.grad z.1 z.2, g z.1 z.2⟫) (Ioo a b ×ˢ Ω) :=
    (wv_bd hΩ (P.cg.inner c2) ha hb).1
  have i6 := (wv_bd hΩ c3 ha hb).1
  have e1 := (P.eq _ ht).filter_mono (ae_mono hle)
  have i7 : IntegrableOn (fun z : wvS => S z.1 z.2 * (h z.2 (f z.1 z.2) * ψ z.1 z.2))
      (Ioo a b ×ˢ Ω) := by
    refine (i4.sub i3).congr ?_
    filter_upwards [e1] with z hz
    simp only [Pi.sub_apply, uncurry, hz]
    ring
  refine ⟨i7, i5, ?_⟩
  rw [wv_fub hab (i4.add i6)]
  · refine sub_eq_zero.1 ((integral_sub (i4.add i6) ((i7.sub i5).add i6)).symm.trans ?_)
    rw [← hz]
    refine integral_congr_ae ?_
    filter_upwards [e1] with z hz
    simp only [Pi.add_apply, Pi.sub_apply, uncurry, hz]
    ring
  · filter_upwards [P.inc _ ht, ae_restrict_mem (wv_dom hΩ).1.measurableSet] with x hx hx'
    rw [wv_chain hab (hx a b ha hab hbt).1 (fun r hr => (hx a r ha hr.1 (hr.2.trans hbt)).2)
      (hH x hx') (hh x hx') (hψ x hx') (hψ' x hx')]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [Pi.add_apply, uncurry]
    ring

end

end

end

section

/-! Weak parabolic equations: test functions and the limit at the final time. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

section

local notation "wvS" => ℝ × ℝ^N
set_option quotPrecheck false in
local notation:max "wvR" T:max Ω:max => Ico (0 : ℝ) T ×ˢ closure Ω
local notation:max "wvV" Ω:max => Measure.restrict volume Ω

section

variable {T : ℝ} {f ft S : ℝ → (ℝ^N) → ℝ} {y : Fd N}

private theorem wv_supp {ψ : wvS → ℝ} (hT : 0 < T) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioo 0 T ×ˢ univ) :
    ∃ b ∈ Ioo 0 T, ∀ z : wvS, z.1 ≤ 0 ∨ b ≤ z.1 → ψ z = 0 ∧ fderiv ℝ ψ z = 0 := by
  have key : ∀ z ∉ tsupport ψ, ψ z = 0 ∧ fderiv ℝ ψ z = 0 := fun z hz =>
    ⟨image_eq_zero_of_notMem_tsupport hz,
      image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)⟩
  rcases (tsupport ψ).eq_empty_or_nonempty with h0 | h0
  · exact ⟨T / 2, ⟨by linarith, by linarith⟩, fun z _ => key z (by simp [h0])⟩
  · obtain ⟨w, hw, hm⟩ := hc.isCompact.exists_isMaxOn h0 continuous_fst.continuousOn
    have h1 := (hs hw).1
    refine ⟨(w.1 + T) / 2, ⟨by linarith [h1.1], by linarith [h1.2]⟩, fun z hz => key z fun h => ?_⟩
    have h2 : z.1 ≤ w.1 := hm h
    have h3 := (hs h).1
    rcases hz with hz | hz
    · exact absurd h3.1 (not_lt.2 hz)
    · linarith [h1.2]

/-- The weak formulation with smooth test functions. -/
private theorem wv_test (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) (hT : 0 < T) (P : wvP p Ω ρ T f ft S y)
    {ψ : wvS → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioo 0 T ×ˢ univ) :
    IntegrableOn (fun z : wvS => -(f z.1 z.2 * fderiv ℝ ψ z (1, 0)) +
      (fderiv ℝ ψ z (0, y.grad z.1 z.2) - S z.1 z.2 * ψ z)) (Ioo 0 T ×ˢ Ω) ∧
    ∫ z in Ioo 0 T ×ˢ Ω, (-(f z.1 z.2 * fderiv ℝ ψ z (1, 0)) +
      (fderiv ℝ ψ z (0, y.grad z.1 z.2) - S z.1 z.2 * ψ z)) = 0 := by
  obtain ⟨b, hb, h0⟩ := wv_supp hT hc hs
  have cd := hψ.continuous_fderiv (by simp)
  set g : ℝ → (ℝ^N) → ℝ^N := fun t x => (InnerProductSpace.toDual ℝ (ℝ^N)).symm
    ((fderiv ℝ ψ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^N))) with hgd
  have hg : ∀ t x w, ⟪w, g t x⟫ = fderiv ℝ ψ (t, x) (0, w) := fun t x w => by
    rw [real_inner_comm, hgd]
    simp only [InnerProductSpace.toDual_symm_apply]
    rfl
  have cg : Continuous (uncurry g) := (InnerProductSpace.toDual ℝ (ℝ^N)).symm.continuous.comp
    (cd.clm_comp continuous_const)
  have hd := fun z => ((hψ.differentiable (by simp)) z).hasFDerivAt
  have h1 := wv_id hΩ hp1 P (H := fun _ s => s) (h := fun _ _ => 1) (ψ := fun t x => ψ (t, x))
    (ψ' := fun t x => fderiv ℝ ψ (t, x) (1, 0)) (g := g) (fun _ _ s => hasDerivAt_id s)
    (fun _ _ => continuous_const)
    (fun x _ s => (hd (s, x)).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)))
    (fun x _ => (cd.comp (Continuous.prodMk_left x)).clm_apply continuous_const)
    (by simpa only [one_mul] using hψ.continuous.continuousOn) cg.continuousOn
    (P.cf.mul (cd.clm_apply continuous_const).continuousOn)
    (fun t _ x _ => by
      simp only [one_mul]
      refine ((hd (t, x)).comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).congr_fderiv
        (ContinuousLinearMap.ext fun w => ?_)
      rw [innerSL_apply_apply, real_inner_comm, hg]
      rfl) le_rfl hb.1.le hb.2
  obtain ⟨i1, i2, i3⟩ := h1
  have i4 : IntegrableOn (fun z : wvS => f z.1 z.2 * fderiv ℝ ψ z (1, 0)) (Ioo 0 b ×ˢ Ω) :=
    (wv_bd hΩ (P.cf.mul (cd.clm_apply continuous_const).continuousOn) le_rfl hb.2).1
  have mT := (wv_box hΩ 0 T).1
  have hz : ∀ z ∈ (Ioo 0 T ×ˢ Ω) \ (Ioo 0 b ×ˢ Ω), -(f z.1 z.2 * fderiv ℝ ψ z (1, 0)) +
      (fderiv ℝ ψ z (0, y.grad z.1 z.2) - S z.1 z.2 * ψ z) = 0 := fun z hz => by
    obtain ⟨h2, h3⟩ := h0 z (Or.inr (not_lt.1 fun h => hz.2 ⟨⟨hz.1.1.1, h⟩, hz.1.2⟩))
    simp [h2, h3]
  simp only [one_mul, hg] at i1 i2 i3
  refine ⟨(i4.neg.add (i2.sub i1)).of_forall_sdiff_eq_zero mT hz, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero mT
    (prod_mono (Ioo_subset_Ioo_right hb.2.le) le_rfl) hz]
  have h4 : ∀ x, ψ (b, x) = 0 ∧ ψ (0, x) = 0 := fun x =>
    ⟨(h0 (b, x) (Or.inr le_rfl)).1, (h0 (0, x) (Or.inl le_rfl)).1⟩
  simp only [h4, mul_zero, sub_zero, integral_zero] at i3
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
    ((integral_neg _).trans (neg_eq_zero.2 i3.symm))
  ring

private theorem wv_hol {α X Y : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {F : α → X} {G : α → Y} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) :
    ∫⁻ z, ‖F z‖ₑ * ‖G z‖ₑ ∂μ ≤ eLpNorm F 2 μ * eLpNorm G 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hG]
  simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hF.eNorm hG.eNorm

private theorem wv_dual (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) (hT : 0 < T) (P : wvP p Ω ρ T f ft S y)
    (mG : MemLp (uncurry y.grad) 2 (cylinder Ω T)) (mS : MemLp (uncurry S) 2 (cylinder Ω T))
    {f' : ℝ → (ℝ^N) → ℝ} (hf : ∀ t < T, f' t = f t) : timeDerivDualNorm Ω T f' < ⊤ := by
  refine lt_of_le_of_lt (iSup₂_le fun ψ hψ => ENNReal.div_le_of_le_mul (a := ENNReal.ofReal _)
    (c := testNormL2H1 Ω T ψ) (b := eLpNorm (uncurry y.grad) 2 (cylinder Ω T) +
      eLpNorm (uncurry S) 2 (cylinder Ω T)) ?_) (ENNReal.add_lt_top.2 ⟨mG, mS⟩)
  obtain ⟨h1, h2, h3⟩ := hψ
  obtain ⟨i0, i1⟩ := wv_test hΩ hp1 hT P h1 h2 h3
  have cd := h1.continuous_fderiv (by simp)
  set L : wvS → (ℝ^N) →L[ℝ] ℝ := fun z =>
    (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^N)) with hL
  have cL : Continuous L := cd.clm_comp continuous_const
  have b1 : ∫⁻ z, ‖fderiv ℝ ψ z (0, y.grad z.1 z.2) - S z.1 z.2 * ψ z‖ₑ ∂cylinder Ω T ≤
      eLpNorm (uncurry y.grad) 2 (cylinder Ω T) * testNormL2H1 Ω T ψ +
        eLpNorm (uncurry S) 2 (cylinder Ω T) * testNormL2H1 Ω T ψ := by
    refine (lintegral_mono (g := fun z => ‖uncurry y.grad z‖ₑ * ‖‖L z‖‖ₑ +
      ‖uncurry S z‖ₑ * ‖ψ z‖ₑ) fun z => ?_).trans ?_
    · refine (eNorm_sub_le).trans (add_le_add ?_ (eNorm_mul _ _).le)
      rw [mul_comm, eNorm_norm]
      exact (L z).le_opENorm (y.grad z.1 z.2)
    · have m1 : AEMeasurable (fun z => ‖uncurry y.grad z‖ₑ * ‖‖L z‖‖ₑ) (cylinder Ω T) :=
        mG.aestronglyMeasurable.eNorm.mul cL.norm.aestronglyMeasurable.eNorm
      rw [lintegral_add_left' m1]
      exact add_le_add ((wv_hol mG.aestronglyMeasurable cL.norm.aestronglyMeasurable).trans
        (mul_le_mul_right le_add_self _)) ((wv_hol mS.aestronglyMeasurable
        h1.continuous.aestronglyMeasurable).trans
        (mul_le_mul_right le_self_add _))
  rw [add_mul]
  refine le_trans ?_ b1
  rw [cyl_eq']
  have hm : ∀ {X : Type} [NormedAddCommGroup X] {F : wvS → X}, Continuous F →
      HasCompactSupport F → MemLp F 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) := fun hF hF' =>
    (hF.memLp_of_hasCompactSupport hF' (μ := volume)).restrict _
  have hLs : HasCompactSupport fun z => ‖L z‖ := (h2.fderiv ℝ).comp_left
    (g := fun A : (ℝ × ℝ^N) →L[ℝ] ℝ => ‖A.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ^N))‖) (by simp)
  rw [cyl_eq'] at mG mS
  have hi : IntegrableOn (fun z : wvS => fderiv ℝ ψ z (0, y.grad z.1 z.2) -
      S z.1 z.2 * ψ z) (Ioo 0 T ×ˢ Ω) :=
    (((hm cL.norm hLs).integrable_mul mG.norm).mono' ((ContinuousLinearMap.id ℝ
      ((ℝ^N) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ cL.aestronglyMeasurable
      mG.aestronglyMeasurable) (Eventually.of_forall fun z => (L z).le_opNorm _)).sub
      (mS.integrable_mul (hm h1.continuous h2))
  have e1 : ∫ z in Ioo 0 T ×ˢ Ω, f' z.1 z.2 * fderiv ℝ ψ z (1, 0) =
      ∫ z in Ioo 0 T ×ˢ Ω, (fderiv ℝ ψ z (0, y.grad z.1 z.2) - S z.1 z.2 * ψ z) := by
    refine sub_eq_zero.1 ?_
    have i2 : IntegrableOn (fun z : wvS => f' z.1 z.2 * fderiv ℝ ψ z (1, 0))
        (Ioo 0 T ×ˢ Ω) := by
      refine (hi.sub i0).congr (ae_restrict_of_forall_mem (wv_box hΩ 0 T).1 fun z hz => ?_)
      simp only [Pi.sub_apply, hf z.1 hz.1.2]
      ring
    rw [← integral_sub i2 hi, ← neg_eq_zero, ← integral_neg]
    refine Eq.trans (setIntegral_congr_fun (wv_box hΩ 0 T).1 fun z hz => ?_) i1
    simp only [hf z.1 hz.1.2]
    ring
  rw [e1, ← Real.eNorm_eq_ofReal_abs]
  exact eNorm_integral_le_lintegral_eNorm _

variable {T : ℝ} {f ft S : ℝ → (ℝ^N) → ℝ} {y : Fd N}

private theorem wv_en {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (√(∫ x, f x ^ 2 ∂μ)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp

private theorem wv_ct {X : Type*} [TopologicalSpace X] {F : ℝ → (ℝ^N) → X}
    (h : ContinuousOn (uncurry F) (wvR T Ω)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContinuousOn (F t) (closure Ω) :=
  h.comp (Continuous.prodMk_right t).continuousOn fun _ hx => ⟨ht, hx⟩

variable (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) (hT : 0 < T) (P : wvP p Ω ρ T f ft S y)
  {D : ℝ → (ℝ^N) → ℝ^N} (cD : ContinuousOn (uncurry D) (wvR T Ω))
  (hD : ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, HasFDerivAt (f t) (innerSL ℝ (D t x)) x)
  (mf : MemLp (uncurry f) 2 (cylinder Ω T)) (mD : MemLp (uncurry D) 2 (cylinder Ω T))
  (mG : MemLp (uncurry y.grad) 2 (cylinder Ω T)) (mS : MemLp (uncurry S) 2 (cylinder Ω T))

include hΩ hp1 hT P cD hD mf mD mG mS

/-- Values close to the final time are close to each other in `L²`. -/
private theorem wv_cau {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ico 0 T, ∀ b ∈ Ico a T, ∫ x in Ω, (f b x - f a x) ^ 2 ≤ ε := by
  rw [cyl_eq'] at mf mD mG mS
  have sq : ∀ {X : Type} [NormedAddCommGroup X] {F : wvS → X},
      MemLp F 2 (volume.restrict (Ioo 0 T ×ˢ Ω)) → IntegrableOn (fun z => ‖F z‖ ^ 2)
      (Ioo 0 T ×ˢ Ω) := fun h => (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  set w : wvS → ℝ := fun z => ‖uncurry f z‖ ^ 2 + ‖uncurry D z‖ ^ 2 with hw
  set r : wvS → ℝ := fun z => 2 * (‖uncurry S z‖ ^ 2 + ‖uncurry y.grad z‖ ^ 2) + w z with hr
  have iw : IntegrableOn w (Ioo 0 T ×ˢ Ω) := (sq mf).add (sq mD)
  have ir : IntegrableOn r (Ioo 0 T ×ˢ Ω) := (((sq mS).add (sq mG)).const_mul 2).add iw
  have w0 : ∀ z, 0 ≤ w z := fun z => by positivity
  have r0 : ∀ z, 0 ≤ r z := fun z => by have := w0 z; positivity
  have cw : ContinuousOn w (wvR T Ω) := (P.cf.norm.pow 2).add (cD.norm.pow 2)
  obtain ⟨c, hn, hc⟩ : ∃ c, ∫ z in Ioo c T ×ˢ Ω, r z < ε / 2 ∧ c ∈ Ioo 0 T := by
    have h1 : Tendsto (volume.restrict (Ioo 0 T ×ˢ Ω) ∘ fun c => Ioo c T ×ˢ Ω) (𝓝[<] T)
        (𝓝 0) := by
      have h2 : Tendsto (fun c => ENNReal.ofReal (T - c) * volume Ω) (𝓝[<] T) (𝓝 0) := by
        have h3 : Tendsto (fun c => T - c) (𝓝[<] T) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := T)).sub
            ((tendsto_id (x := 𝓝 T)).mono_left (nhdsWithin_le_nhds (s := Iio T)))
        simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h3)
          (Or.inr (wv_dom hΩ).2.2.ne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
        fun c => (Measure.restrict_apply_le _ _).trans ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    obtain ⟨c, h2, h3⟩ := (((Integrable.tendsto_setIntegral_nhds_zero ir h1).eventually
      (gt_mem_nhds (half_pos hε))).and (Ioo_mem_nhdsLT hT)).exists
    refine ⟨c, ?_, h3⟩
    rwa [Measure.restrict_restrict_of_subset
      (prod_mono (Ioo_subset_Ioo_left h3.1.le) le_rfl)] at h2
  have s1 : Ioo c T ×ˢ Ω ⊆ Ioo 0 T ×ˢ Ω := prod_mono (Ioo_subset_Ioo_left hc.1.le) le_rfl
  have cT := sub_pos.2 hc.2
  obtain ⟨a, ha, hZ⟩ : ∃ a ∈ Ioo c T, ∫ x in Ω, w (a, x) ≤
      (T - c)⁻¹ * ∫ z in Ioo c T ×ˢ Ω, w z := by
    have h1 := iw.mono_set s1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    obtain ⟨a, ha, h2⟩ := exists_le_setAverage (μ := volume) (s := Ioo c T)
      (by simpa using hc.2) (by simp) h1.integral_prod_left
    refine ⟨a, ha, h2.trans_eq ?_⟩
    rw [setAverage_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ h1,
      Real.volume_real_Ioo_of_le hc.2.le]
    rfl
  have ha' : a ∈ Ico 0 T := ⟨hc.1.le.trans ha.1.le, ha.2⟩
  have hwr : ∫ z in Ioo c T ×ˢ Ω, w z ≤ ∫ z in Ioo c T ×ˢ Ω, r z :=
    integral_mono (iw.mono_set s1) (ir.mono_set s1) fun z => by
      simp only [hr]
      have : 0 ≤ 2 * (‖uncurry S z‖ ^ 2 + ‖uncurry y.grad z‖ ^ 2) := by positivity
      linarith
  refine ⟨a, ha', fun b hb => ?_⟩
  have cs : ContinuousOn (fun z : wvS => ((a, z.2) : ℝ × ℝ^N)) (wvR T Ω) :=
    (continuous_const.prodMk continuous_snd).continuousOn
  have ms : MapsTo (fun z : wvS => ((a, z.2) : ℝ × ℝ^N)) (wvR T Ω)
    (wvR T Ω) := fun z hz => ⟨ha', hz.2⟩
  have cfa := P.cf.comp cs ms
  have cda := cD.comp cs ms
  have h1 := wv_id hΩ hp1 P (H := fun x s => (s - f a x) ^ 2) (h := fun x s => 2 * (s - f a x))
    (ψ := fun _ _ => 1) (ψ' := fun _ _ => 0) (g := fun t x => (2 : ℝ) • (D t x - D a x))
    (fun x _ s => by simpa using ((hasDerivAt_id' s).sub_const (f a x)).fun_pow 2)
    (fun x _ => by fun_prop) (fun _ _ s => hasDerivAt_const s 1) (fun _ _ => continuous_const)
    (((P.cf.sub cfa).const_smul (2 : ℝ)).mul continuousOn_const)
    ((cD.sub cda).const_smul (2 : ℝ)) (((P.cf.sub cfa).pow 2).mul continuousOn_const)
    (fun t ht x hx => by
      simp only [mul_one]
      refine (((hD t ht x hx).sub (hD a ha' x hx)).const_mul 2).congr_fderiv ?_
      rw [map_smul, map_sub]) ha'.1 hb.1 hb.2
  obtain ⟨i1, i2, i3⟩ := h1
  simp only [mul_one, mul_zero, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at i1 i2 i3
  have s2 : Ioo a b ×ˢ Ω ⊆ Ioo c T ×ˢ Ω := prod_mono (Ioo_subset_Ioo ha.1.le hb.2.le) le_rfl
  have i4 := (wv_bd hΩ (cw.comp cs ms) ha'.1 hb.2).1
  have i5 : ∫ z in Ioo a b ×ˢ Ω, w (a, z.2) = (b - a) * ∫ x in Ω, w (a, x) := by
    have h2 := i4
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (integral_prod _ h2).trans ?_
    simp [Real.volume_real_Ioo_of_le hb.1]
  rw [i3]
  calc _ ≤ ∫ z in Ioo a b ×ˢ Ω, (r z + w (a, z.2)) := by
        refine integral_mono (i1.sub i2) ((ir.mono_set (s2.trans s1)).add i4) fun z => ?_
        have e1 : S z.1 z.2 * (2 * (f z.1 z.2 - f a z.2)) ≤
            2 * S z.1 z.2 ^ 2 + f z.1 z.2 ^ 2 + f a z.2 ^ 2 := by
          nlinarith [sq_nonneg (S z.1 z.2 - f z.1 z.2), sq_nonneg (S z.1 z.2 + f a z.2)]
        have e2 : -⟪y.grad z.1 z.2, (2 : ℝ) • (D z.1 z.2 - D a z.2)⟫ ≤
            2 * ‖y.grad z.1 z.2‖ ^ 2 + ‖D z.1 z.2‖ ^ 2 + ‖D a z.2‖ ^ 2 := by
          have h3 := norm_add_sq_real (y.grad z.1 z.2) (D z.1 z.2)
          have h4 := norm_sub_sq_real (y.grad z.1 z.2) (D a z.2)
          rw [inner_smul_right, inner_sub_right]
          nlinarith [sq_nonneg ‖y.grad z.1 z.2 + D z.1 z.2‖, sq_nonneg ‖y.grad z.1 z.2 - D a z.2‖]
        simp only [hr, hw, uncurry, Real.norm_eq_abs, sq_abs]
        linarith
    _ = (∫ z in Ioo a b ×ˢ Ω, r z) + (b - a) * ∫ x in Ω, w (a, x) := by
        rw [← i5]
        exact integral_add (ir.mono_set (s2.trans s1)) i4
    _ ≤ (∫ z in Ioo c T ×ˢ Ω, r z) + ∫ z in Ioo c T ×ˢ Ω, r z := by
        refine add_le_add (setIntegral_mono_set (ir.mono_set s1)
          (Eventually.of_forall r0) (Eventually.of_forall fun z hz => s2 hz)) (le_trans ?_ hwr)
        calc _ ≤ (T - c) * ∫ x in Ω, w (a, x) := mul_le_mul_of_nonneg_right
              (by linarith [hb.2, ha.1]) (integral_nonneg fun x => w0 _)
          _ ≤ (T - c) * ((T - c)⁻¹ * ∫ z in Ioo c T ×ˢ Ω, w z) :=
              mul_le_mul_of_nonneg_left hZ cT.le
          _ = _ := by field_simp
    _ ≤ ε := by linarith

/-- Extension to the final time. -/
private theorem wv_lim :
    ∃ f' : ℝ → (ℝ^N) → ℝ, (∀ t < T, f' t = f t) ∧ IsWeakClass Ω T f' D := by
  have ml : ∀ t ∈ Ico 0 T, MemLp (f t) 2 (wvV Ω) := fun t ht =>
    wz_slice hΩ (wv_ct P.cf ht) 2
  have en : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, eLpNorm (f s - f t) 2 (wvV Ω) =
      ENNReal.ofReal (√(∫ x in Ω, (f s x - f t x) ^ 2)) := fun s hs t ht =>
    wv_en ((ml s hs).sub (ml t ht))
  classical
  set F : ℝ → Lp ℝ 2 (wvV Ω) := fun t =>
    if h : t ∈ Ico 0 T then (ml t h).toLp (f t) else 0 with hF
  have hFt : ∀ t (h : t ∈ Ico 0 T), F t = (ml t h).toLp (f t) := fun t h => dite_eq_left h
  have hd : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, dist (F s) (F t) =
      √(∫ x in Ω, (f s x - f t x) ^ 2) := fun s hs t ht => by
    rw [dist_eq_norm, hFt s hs, hFt t ht, ← MemLp.toLp_sub, Lp.norm_toLp, en s hs t ht,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hC : Cauchy (map F (𝓝[<] T)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a, ha, h1⟩ := wv_cau hΩ hp1 hT P cD hD mf mD mG mS (ε := (ε / 3) ^ 2) (by positivity)
    have h2 : ∀ b ∈ Ico a T, dist (F b) (F a) ≤ ε / 3 := fun b hb => by
      rw [hd b ⟨ha.1.trans hb.1, hb.2⟩ a ha]
      exact Real.sqrt_le_iff.2 ⟨by positivity, h1 b hb⟩
    refine ⟨F '' Ico a T, image_mem_map (Ico_mem_nhdsLT ha.2), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    linarith [dist_triangle_right (F s) (F t) (F a), h2 s hs, h2 t ht]
  obtain ⟨g, hg⟩ := CompleteSpace.complete hC
  have hg' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F g).1 hg
  have hf' : ∀ t < T, (fun t => if t < T then f t else ⇑g : ℝ → (ℝ^N) → ℝ) t = f t :=
    fun t ht => ite_eq_left ht
  have hfT : (fun t => if t < T then f t else ⇑g : ℝ → (ℝ^N) → ℝ) T = g :=
    ite_eq_right (lt_irrefl T)
  refine ⟨_, hf', mf.ae_eq ?_, mD, ?_, fun t ht => ?_, fun t ht => ?_,
    wv_dual hΩ hp1 hT P mG mS hf'⟩
  · rw [cyl_eq']
    refine ae_restrict_of_forall_mem (wv_box hΩ 0 T).1 fun z hz => ?_
    simp only [uncurry, ite_eq_left hz.1.2]
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    rw [hf' t ht.2]
    exact wz_wg (wv_dom hΩ).1 (hD t ⟨ht.1.le, ht.2⟩)
      ((wv_ct cD ⟨ht.1.le, ht.2⟩).mono subset_closure)
  · rcases ht.2.lt_or_eq with h | rfl
    · rw [hf' t h]
      exact ml t ⟨ht.1, h⟩
    · rw [hfT]
      exact Lp.memLp g
  · rcases ht.2.lt_or_eq with h | rfl
    · have ht' : t ∈ Ico 0 T := ⟨ht.1, h⟩
      rw [hf' t h]
      have hb : (t + T) / 2 < T := by linarith
      have hU : Icc 0 ((t + T) / 2) ∈ 𝓝[Icc 0 T] t := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (show t < (t + T) / 2 by linarith))] with s hs hs'
        exact ⟨hs.1, le_of_lt hs'⟩
      obtain ⟨oΩ, cΩ, fΩ⟩ := wv_dom hΩ
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      have hc : Tendsto (fun δ : ℝ => wvV Ω univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
          ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ((tendsto_id
          (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))) (Or.inr
          (ENNReal.rpow_lt_top_of_nonneg (by simp) (by simpa using fΩ.ne)).ne)
      obtain ⟨δ, h1, h2⟩ := ((hc.eventually_le_const hε).and self_mem_nhdsWithin).exists
      filter_upwards [nhdsWithin_le_of_mem hU ((wn_unif cΩ (P.cf.mono (prod_mono
        (Icc_subset_Ico_right hb) le_rfl))).2 t ⟨ht.1, by linarith⟩ δ h2)] with s hs
      rw [ite_eq_left (hs.1.2.trans_lt hb)]
      exact (eLpNorm_le_of_ae_bound ((ml s ⟨hs.1.1, hs.1.2.trans_lt hb⟩).sub
        (ml t ht')).aestronglyMeasurable (ae_restrict_of_forall_mem oΩ.measurableSet
        fun x hx => hs.2 x (subset_closure hx))).trans h1
    · rw [hfT, ← insert_right_Ico hT.le, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_left.2 fun s hs => by simpa using mem_of_mem_nhds hs, ?_⟩
      refine (hg'.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [ite_eq_left hs.2, hFt s hs]
      exact eLpNorm_congr_ae ((ml s hs).coeFn_toLp.sub (EventuallyEq.refl _ _))

end

end

end

section

/-! Bounds for the kernel, an inequality of Poincaré type, square integrability. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

section

local notation "wvS" => ℝ × ℝ^N
set_option quotPrecheck false in
local notation:max "wvR" T:max Ω:max => Ico (0 : ℝ) T ×ˢ closure Ω
local notation:max "wvV" Ω:max => Measure.restrict volume Ω

section

variable {M : Model N} {j : (ℝ^N) → ℝ^N} {C T : ℝ}

private theorem wv_cc {ρΩ : (ℝ^N) → ℝ} (hS : Std M ρΩ) (hK : Kr M j C) {φ m : ℝ → (ℝ^N) → ℝ}
    (cφ : ContinuousOn (uncurry φ) (wvR T M.Ω))
    (cm : ContinuousOn (uncurry m) (wvR T M.Ω))
    (hp : ∀ t ∈ Ico 0 T, ∀ x ∈ closure M.Ω, m t x = pot M (φ t) x) :
    ContinuousOn (fun z : wvS => dc M j (φ z.1) z.2) (wvR T M.Ω) ∧
    ContinuousOn (fun z : wvS => M.convolve (φ z.1) z.2) (wvR T M.Ω) := by
  obtain ⟨da, c1, -⟩ := hS.coer hK
  have ca : Continuous M.kernelMass := continuous_iff_continuousAt.2 fun x => (da x).continuousAt
  have h1 : ContinuousOn (uncurry fun t => wn_kap M j (φ t)) (wvR T M.Ω) :=
    wv_glue fun t ht => wn_kapc hK hS.hΩ.2.1 (wv_dom hS.hΩ).1.measurableSet
      (cφ.mono (prod_mono (Icc_subset_Ico_right ht.2) le_rfl))
  refine ⟨(h1.add (cφ.smul (c1.comp continuous_snd).continuousOn)).congr
    fun z hz => (sub_add_cancel _ _).symm, ((((((hS.hM.2.2.1.1.continuous_deriv
      (by simp)).comp_continuousOn cφ).const_smul M.A).add (((ca.comp
      continuous_snd).continuousOn.const_smul M.B).mul cφ)).sub cm).const_smul M.B⁻¹).congr
      fun z hz => ?_⟩
  have := hp z.1 hz.1 z.2 hz.2
  have hB := hS.hM.1.2.1.ne'
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, comp_apply, uncurry, this,
    pot, smul_eq_mul]
  field_simp
  ring

private theorem wv_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℝ}
    (hF : MemLp F 2 μ)
    (hG : MemLp G 2 μ) (hC : 0 ≤ C) (h : eLpNorm F 2 μ ≤ ENNReal.ofReal C * eLpNorm G 2 μ) :
    ∫ x, F x ^ 2 ∂μ ≤ C ^ 2 * ∫ x, G x ^ 2 ∂μ := by
  have hi : ∀ F : α → ℝ, 0 ≤ ∫ x, F x ^ 2 ∂μ := fun F => integral_nonneg fun x => sq_nonneg _
  rw [wv_en hF, wv_en hG, ← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [mul_pow, Real.sq_sqrt (hi F), Real.sq_sqrt (hi G)] at this

/-- `L²` bounds for the convolutions. -/
private theorem wv_L2 (hK : Kr M j C) {g : ℝ → (ℝ^N) → ℝ}
    (hg : MemLp (uncurry g) 2 (cylinder M.Ω T))
    (hi : ∀ t ∈ Ioo 0 T, ∀ x, IntegrableOn (fun y => g t y • j (x - y)) M.Ω) :
    (MemLp (fun z : wvS => M.convolve (g z.1) z.2) 2 (cylinder M.Ω T) ∧
      ∫ z, M.convolve (g z.1) z.2 ^ 2 ∂cylinder M.Ω T ≤
        C ^ 2 * ∫ z, uncurry g z ^ 2 ∂cylinder M.Ω T) ∧
    MemLp (fun z : wvS => dc M j (g z.1) z.2) 2 (cylinder M.Ω T) ∧
      ∫ z, ‖dc M j (g z.1) z.2‖ ^ 2 ∂cylinder M.Ω T ≤
        N * C ^ 2 * ∫ z, uncurry g z ^ 2 ∂cylinder M.Ω T := by
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  have h1 := hK.yJ 2 T g one_le_two (by rwa [e2])
  rw [e2] at h1
  refine ⟨⟨h1.1, wv_sq h1.1 hg hK.C0 h1.2⟩, ?_⟩
  set b : Fin N → ℝ^N := fun i => EuclideanSpace.single i 1 with hb
  have h2 : ∀ i, MemLp (fun z : wvS => (dc M j (g z.1) z.2) i) 2 (cylinder M.Ω T) ∧
      ∫ z, (dc M j (g z.1) z.2) i ^ 2 ∂cylinder M.Ω T ≤
        C ^ 2 * ∫ z, uncurry g z ^ 2 ∂cylinder M.Ω T := fun i => by
    have h3 : MemLp (uncurry fun t x => g t x • b i) 2 (cylinder M.Ω T) :=
      hg.of_le (hg.aestronglyMeasurable.smul_const _) (Eventually.of_forall fun z => by
        simp [uncurry, hb, norm_smul])
    have h4 := hK.yj 2 T _ one_le_two (by rwa [e2])
    have h5 : (fun z : wvS => jd M j ((fun t x => g t x • b i) z.1) z.2) =ᵐ[cylinder M.Ω T]
        fun z => (dc M j (g z.1) z.2) i := by
      have h6 := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T))
        (ν := wvV M.Ω)).ae (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [h6] with z hz
      refine Eq.trans ?_ ((EuclideanSpace.proj i : (ℝ^N) →L[ℝ] ℝ).integral_comp_comm
        (hi z.1 hz z.2))
      simp only [jd]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [hb, inner_smul_right, EuclideanSpace.inner_single_right]
    rw [e2, eLpNorm_congr_ae h5] at h4
    replace h4 := And.intro (h4.1.ae_eq h5) h4.2
    refine ⟨h4.1, wv_sq h4.1 hg hK.C0 (h4.2.trans (mul_le_mul_right ?_ _))⟩
    exact eLpNorm_mono_ae h3.aestronglyMeasurable (Eventually.of_forall fun z => by
        simp [uncurry, hb, norm_smul])
  have h7 : ∀ z : wvS, ‖dc M j (g z.1) z.2‖ ^ 2 = ∑ i, (dc M j (g z.1) z.2) i ^ 2 :=
    fun z => EuclideanSpace.real_norm_sq_eq _
  have h8 : ∀ i, Integrable (fun z : wvS => (dc M j (g z.1) z.2) i ^ 2) (cylinder M.Ω T) :=
    fun i => (h2 i).1.integrable_sq
  refine ⟨MemLp.of_eval_piLp fun i => (h2 i).1, ?_⟩
  simp only [h7]
  rw [integral_finsetSum _ fun i _ => h8 i]
  refine (Finset.sum_le_sum fun i _ => (h2 i).2).trans_eq ?_
  simp [mul_assoc]

private theorem wv_ij (hK : Kr M j C) {ρ : (ℝ^N) → ℝ} (hΩ : IsC2Domain M.Ω ρ) {φ : (ℝ^N) → ℝ}
    (cφ : ContinuousOn φ (closure M.Ω)) (x : ℝ^N) :
    IntegrableOn (fun y => φ y • j (x - y)) M.Ω := by
  obtain ⟨oΩ, cΩ, fΩ⟩ := wv_dom hΩ
  obtain ⟨K, h1⟩ := cΩ.exists_bound_of_continuousOn cφ
  exact (ws_loc hK.loc hΩ.2.1 x).bdd_smul K (wz_slice hΩ cφ 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem oΩ.measurableSet fun x hx => h1 x (subset_closure hx))

/-- An inequality of Poincaré type. -/
private theorem wv_poin (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) : ∃ C : ℝ≥0, ∀ (f : (ℝ^N) → ℝ)
    (G : (ℝ^N) → ℝ^N), ContinuousOn f Ω → ContinuousOn G Ω →
    (∀ x ∈ Ω, HasFDerivAt f (innerSL ℝ (G x)) x) →
    ∫⁻ x in Ω, ‖f x‖ₑ ^ 2 ≤ C * ((∫⁻ x in Ω, ‖f x‖ₑ) ^ 2 + ∫⁻ x in Ω, ‖G x‖ₑ ^ 2) := by
  obtain ⟨r₀, c, hr, hc, hc1, hdir⟩ := inward_dir hN hΩ
  obtain ⟨oΩ, cΩ, -⟩ := wv_dom hΩ
  have mΩ := oΩ.measurableSet
  obtain ⟨s, hs, hsf, hsc⟩ := cΩ.finite_cover_balls hr
  have loc : ∀ x₀ ∈ closure Ω, ∃ C : ℝ≥0, ∀ (f : (ℝ^N) → ℝ) (G : (ℝ^N) → ℝ^N),
      ContinuousOn f Ω → ContinuousOn G Ω → (∀ x ∈ Ω, HasFDerivAt f (innerSL ℝ (G x)) x) →
      ∫⁻ x in Ω ∩ Metric.ball x₀ r₀, ‖f x‖ₑ ^ 2 ≤
        C * ((∫⁻ x in Ω, ‖f x‖ₑ) ^ 2 + ∫⁻ x in Ω, ‖G x‖ₑ ^ 2) := by
    intro x₀ hx₀
    obtain ⟨e, he, hin⟩ := hdir x₀ hx₀
    set B : Set (ℝ^N) := Metric.ball (r₀ • e) (r₀ * c) with hB
    have vB : volume B ≠ 0 := (Metric.measure_ball_pos _ _ (by positivity)).ne'
    have vB' : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have hB1 : ∀ w ∈ B, ‖w‖ ≤ 2 * r₀ ∧ ∀ x ∈ Ω ∩ Metric.ball x₀ r₀, ∀ t ∈ Icc (0 : ℝ) 1,
        x + t • w ∈ Ω := fun w hw => by
      have h1 : ‖r₀⁻¹ • w - e‖ ≤ c := by
        rw [hB, mem_ball_iff_norm] at hw
        have : r₀⁻¹ • w - e = r₀⁻¹ • (w - r₀ • e) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr]
        exact hw.le
      have h2 : w = r₀ • r₀⁻¹ • w := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      constructor
      · have h3 := norm_le_norm_add_norm_sub' (r₀⁻¹ • w) e
        rw [h2, norm_smul, Real.norm_of_nonneg hr.le]
        nlinarith
      · intro x hx t ht
        rcases ht.1.eq_or_lt with h | h
        · simpa [← h] using hx.1
        · rw [h2, smul_smul]
          exact hin x ⟨subset_closure hx.1, hx.2⟩ _ h1 _ ⟨by positivity, by nlinarith [ht.2]⟩
    refine ⟨2 * (volume B)⁻¹.toNNReal + (4 * r₀ ^ 2).toNNReal, fun f G cf cG hd => ?_⟩
    set a : (ℝ^N) → ℝ≥0∞ := Ω.indicator fun x => ‖f x‖ₑ with ha
    set b : (ℝ^N) → ℝ≥0∞ := Ω.indicator fun x => ‖G x‖ₑ ^ 2 with hbd
    classical
    have mi : ∀ {F : (ℝ^N) → ℝ≥0∞}, ContinuousOn F Ω → Measurable (Ω.indicator F) := fun h => by
      rw [← piecewise_eq_indicator]
      exact h.measurable_piecewise continuousOn_const mΩ
    have ma : Measurable a := mi cf.eNorm
    have mb : Measurable b := mi ((ENNReal.continuous_pow 2).comp_continuousOn cG.eNorm)
    have pt : ∀ w ∈ B, ∀ x ∈ Ω ∩ Metric.ball x₀ r₀, a x ^ 2 ≤ 2 * (a x * a (x + w)) +
        ENNReal.ofReal (4 * r₀ ^ 2) * ∫⁻ t in Ioo (0 : ℝ) 1, b (x + t • w) := by
      intro w hw x hx
      obtain ⟨h1, h2⟩ := hB1 w hw
      have h3 := h2 x hx
      have hl : Continuous fun t : ℝ => x + t • w := by fun_prop
      have cg : ContinuousOn (fun t : ℝ => G (x + t • w)) (Icc 0 1) := cG.comp hl.continuousOn h3
      have e0 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
      have h4 : ∫ t in (0 : ℝ)..1, -(f x * ⟪G (x + t • w), w⟫) = f x ^ 2 - f x * f (x + w) := by
        have h5 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => -(f x * f (x + t • w)))
            (-(f x * ⟪G (x + t • w), w⟫)) t := fun t ht => by
          have h6 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
            simpa using ((hasDerivAt_id t).smul_const w).const_add x
          exact (((hd _ (h3 t (e0 ▸ ht))).comp_hasDerivAt t h6).const_mul (f x)).neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h5 (ContinuousOn.intervalIntegrable
          (e0 ▸ ((cg.inner continuousOn_const).const_smul (f x)).neg))]
        simp only [one_smul, zero_smul, add_zero]
        ring
      have iG : IntervalIntegrable (fun t : ℝ => ‖G (x + t • w)‖ ^ 2) volume 0 1 :=
        ContinuousOn.intervalIntegrable (e0 ▸ cg.norm.pow 2)
      have h5 : f x ^ 2 ≤ 2 * (|f x| * |f (x + w)|) +
          4 * r₀ ^ 2 * ∫ t in (0 : ℝ)..1, ‖G (x + t • w)‖ ^ 2 := by
        have h6 : ∫ t in (0 : ℝ)..1, -(f x * ⟪G (x + t • w), w⟫) ≤
            ∫ t in (0 : ℝ)..1, (f x ^ 2 / 2 + 2 * r₀ ^ 2 * ‖G (x + t • w)‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (ContinuousOn.intervalIntegrable (e0 ▸ ((cg.inner continuousOn_const).const_smul
              (f x)).neg)) (intervalIntegrable_const.add (iG.const_mul _)) fun t _ => ?_
          have h7 : |⟪G (x + t • w), w⟫| ≤ ‖G (x + t • w)‖ * (2 * r₀) :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
          have h8 : ⟪G (x + t • w), w⟫ ^ 2 ≤ (‖G (x + t • w)‖ * (2 * r₀)) ^ 2 :=
            sq_le_sq' (abs_le.1 h7).1 (abs_le.1 h7).2
          nlinarith [sq_nonneg (f x + ⟪G (x + t • w), w⟫)]
        rw [h4, intervalIntegral.integral_add intervalIntegrable_const (iG.const_mul _),
          intervalIntegral.integral_const_mul] at h6
        simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h6
        have h9 : f x * f (x + w) ≤ |f x| * |f (x + w)| := by
          exact (le_abs_self _).trans_eq (abs_mul _ _)
        nlinarith
      have e1 : ∫⁻ t in Ioo (0 : ℝ) 1, b (x + t • w) =
          ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖G (x + t • w)‖ ^ 2) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 iG)
            (Eventually.of_forall fun t => by positivity)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        simp only [hbd, indicator_of_mem (h3 t (Ioo_subset_Icc_self ht))]
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have e2 : ∀ {x}, x ∈ Ω → a x = ENNReal.ofReal |f x| := fun hx => by
        simp only [ha, indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
      have hxw : x + w ∈ Ω := by simpa using h3 1 (by simp)
      rw [e1, e2 hx.1, e2 hxw, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      refine (ENNReal.ofReal_le_ofReal h5).trans_eq ?_
      have h6 : 0 ≤ ∫ t in (0 : ℝ)..1, ‖G (x + t • w)‖ ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le,
        ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (p := 4 * r₀ ^ 2) (by positivity),
        ENNReal.ofReal_ofNat]
    have mA := mΩ.inter (Metric.isOpen_ball (x := x₀) (ε := r₀)).measurableSet
    have h1 : volume B * ∫⁻ x in Ω ∩ Metric.ball x₀ r₀, a x ^ 2 ≤ 2 * (∫⁻ x, a x) ^ 2 +
        ENNReal.ofReal (4 * r₀ ^ 2) * (volume B * ∫⁻ x, b x) := by
      calc _ = ∫⁻ _w in B, ∫⁻ x in Ω ∩ Metric.ball x₀ r₀, a x ^ 2 := by simp [mul_comm]
        _ ≤ ∫⁻ w in B, ∫⁻ x in Ω ∩ Metric.ball x₀ r₀, (2 * (a x * a (x + w)) +
            ENNReal.ofReal (4 * r₀ ^ 2) * ∫⁻ t in Ioo (0 : ℝ) 1, b (x + t • w)) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun w hw =>
            setLIntegral_mono' mA fun x hx => pt w hw x hx
        _ ≤ ∫⁻ w in B, ((∫⁻ x, 2 * (a x * a (x + w))) + ENNReal.ofReal (4 * r₀ ^ 2) *
            ∫⁻ x, b x) := by
          refine lintegral_mono fun w => (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_add_left (by fun_prop)]
          refine add_le_add le_rfl ((lintegral_const_mul _ (by fun_prop)).trans_le
            (mul_le_mul_right ?_ _))
          rw [lintegral_lintegral_swap (by fun_prop)]
          simp [lintegral_add_right_eq_self b]
        _ = 2 * (∫⁻ w in B, ∫⁻ x, a x * a (x + w)) + ENNReal.ofReal (4 * r₀ ^ 2) *
            (volume B * ∫⁻ x, b x) := by
          have h2 : ∀ w, ∫⁻ x, 2 * (a x * a (x + w)) = 2 * ∫⁻ x, a x * a (x + w) := fun w =>
            lintegral_const_mul _ (by fun_prop)
          have h3 : Measurable fun w => ∫⁻ x, a x * a (x + w) :=
            Measurable.lintegral_prod_right' (f := fun q : (ℝ^N) × ℝ^N => a q.2 * a (q.2 + q.1))
              (by fun_prop)
          simp only [h2]
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ h3, lintegral_const,
            Measure.restrict_apply_univ]
          ring
        _ ≤ _ := by
          refine add_le_add (mul_le_mul_right ?_ _) le_rfl
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_lintegral_swap (by fun_prop), sq, ← lintegral_mul_const _ ma]
          refine lintegral_mono fun x => ?_
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left_eq_self]
    have e1 : ∫⁻ x, a x = ∫⁻ x in Ω, ‖f x‖ₑ := lintegral_indicator mΩ _
    have e2 : ∫⁻ x, b x = ∫⁻ x in Ω, ‖G x‖ₑ ^ 2 := lintegral_indicator mΩ _
    have e3 : ∫⁻ x in Ω ∩ Metric.ball x₀ r₀, ‖f x‖ₑ ^ 2 =
        ∫⁻ x in Ω ∩ Metric.ball x₀ r₀, a x ^ 2 := setLIntegral_congr_fun mA fun x hx => by
      simp only [ha, indicator_of_mem hx.1]
    rw [e3, ← e1, ← e2]
    calc _ = (volume B)⁻¹ * (volume B * ∫⁻ x in Ω ∩ Metric.ball x₀ r₀, a x ^ 2) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel vB vB', one_mul]
      _ ≤ (volume B)⁻¹ * (2 * (∫⁻ x, a x) ^ 2 +
          ENNReal.ofReal (4 * r₀ ^ 2) * (volume B * ∫⁻ x, b x)) := mul_le_mul_right h1 _
      _ = 2 * (volume B)⁻¹ * (∫⁻ x, a x) ^ 2 +
          ENNReal.ofReal (4 * r₀ ^ 2) * (((volume B)⁻¹ * volume B) * ∫⁻ x, b x) := by ring
      _ ≤ (2 * (volume B)⁻¹ + ENNReal.ofReal (4 * r₀ ^ 2)) *
          ((∫⁻ x, a x) ^ 2 + ∫⁻ x, b x) := by
          rw [ENNReal.inv_mul_cancel vB vB', one_mul, add_mul]
          exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)
      _ = _ := by
          rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 vB)]
          rfl
  choose! K hKc using loc
  have := hsf.fintype
  refine ⟨∑ x : s, K x, fun f G cf cG hd => ?_⟩
  calc _ ≤ ∫⁻ x in ⋃ x₀ : s, Ω ∩ Metric.ball (x₀ : ℝ^N) r₀, ‖f x‖ₑ ^ 2 := by
        refine lintegral_mono_set fun x hx => ?_
        obtain ⟨x₀, h1, h2⟩ := mem_iUnion₂.1 (hsc (subset_closure hx))
        exact mem_iUnion.2 ⟨⟨x₀, h1⟩, hx, h2⟩
    _ ≤ ∑' x₀ : s, ∫⁻ x in Ω ∩ Metric.ball (x₀ : ℝ^N) r₀, ‖f x‖ₑ ^ 2 := lintegral_iUnion_le _ _
    _ = ∑ x₀ : s, ∫⁻ x in Ω ∩ Metric.ball (x₀ : ℝ^N) r₀, ‖f x‖ₑ ^ 2 := tsum_fintype _
    _ ≤ ∑ x₀ : s, K x₀ * ((∫⁻ x in Ω, ‖f x‖ₑ) ^ 2 + ∫⁻ x in Ω, ‖G x‖ₑ ^ 2) :=
        Finset.sum_le_sum fun x₀ _ => hKc x₀ (hs x₀.2) f G cf cG hd
    _ = _ := by
        rw [← Finset.sum_mul]
        push_cast
        rfl

variable {T : ℝ} {f ft S : ℝ → (ℝ^N) → ℝ} {y : Fd N}

private theorem wv_ms {X : Type*} [NormedAddCommGroup X] (hΩ : IsC2Domain Ω ρ) {F : wvS → X}
    (h : ContinuousOn F (wvR T Ω)) : AEStronglyMeasurable F (cylinder Ω T) := by
  rw [cyl_eq']
  exact (h.mono (prod_mono Ioo_subset_Ico_self subset_closure)).aestronglyMeasurable
    (wv_box hΩ 0 T).1

private theorem wv_sup {X : Type*} [NormedAddCommGroup X] (hΩ : IsC2Domain Ω ρ) (hT : 0 < T)
    {F : wvS → X} (h : ContinuousOn F (wvR T Ω)) {C : ℝ}
    {w : wvS → ℝ} (hw : ContinuousOn w (wvR T Ω)) (hF : ∀ z, ‖F z‖ ^ 2 ≤ w z)
    (hC : ∀ b ∈ Ico 0 T, ∫ z in Ioo 0 b ×ˢ Ω, w z ≤ C) : MemLp F 2 (cylinder Ω T) := by
  refine (memLp_two_iff_integrable_sq_norm (wv_ms hΩ h)).2 ?_
  rw [cyl_eq']
  obtain ⟨c, -, hc, hl⟩ := exists_seq_strictMono_tendsto' hT
  have hr : ∀ n, (volume.restrict (Ioo 0 T ×ˢ Ω)).restrict (Ioo 0 (c n) ×ˢ Ω) =
      volume.restrict (Ioo 0 (c n) ×ˢ Ω) := fun n => Measure.restrict_restrict_of_subset
    (prod_mono (Ioo_subset_Ioo_right (hc n).2.le) le_rfl)
  have ha : AECover (volume.restrict (Ioo 0 T ×ˢ Ω)) atTop fun n => Ioo 0 (c n) ×ˢ Ω :=
    ⟨ae_restrict_of_forall_mem (wv_box hΩ 0 T).1 fun z hz => by
      filter_upwards [hl.eventually (lt_mem_nhds hz.1.2)] with n hn
      exact ⟨⟨hz.1.1, hn⟩, hz.2⟩, fun n => (wv_box hΩ 0 (c n)).1⟩
  refine ha.integrable_of_integral_bounded_of_nonneg_ae C (fun n => ?_)
    (Eventually.of_forall fun z => by positivity) (Eventually.of_forall fun n => ?_)
  · rw [IntegrableOn, hr]
    exact (wv_bd hΩ (h.norm.pow 2) le_rfl (hc n).2).1
  · rw [hr]
    exact (integral_mono (wv_bd hΩ (h.norm.pow 2) le_rfl (hc n).2).1
      (wv_bd hΩ hw le_rfl (hc n).2).1 hF).trans (hC _ ⟨(hc n).1.le, (hc n).2⟩)

private theorem wv_sup2 (hΩ : IsC2Domain Ω ρ) (hT : 0 < T) (h : ContinuousOn (uncurry f)
    (wvR T Ω)) {C : ℝ} (hC : ∀ b ∈ Ico 0 T, ∫ x in Ω, f b x ^ 2 ≤ C) :
    MemLp (uncurry f) 2 (cylinder Ω T) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
  refine wv_sup hΩ hT h (C := C * T) (h.norm.pow 2) (fun _ => le_rfl) fun b hb => ?_
  have h1 := (wv_bd hΩ (h.norm.pow 2) le_rfl hb.2).1
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine (integral_prod _ h1).trans_le ?_
  calc _ ≤ ∫ _t in Ioo 0 b, C := setIntegral_mono_on h1.integral_prod_left (by simp)
        measurableSet_Ioo fun t ht => by
          simpa [uncurry] using hC t ⟨ht.1.le, ht.2.trans hb.2⟩
    _ = C * b := by simp [hb.1, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.2.le hC0

private theorem wv_k (hN : 0 < N) (hΩ : IsC2Domain Ω ρ) {G : ℝ → (ℝ^N) → ℝ^N}
    (cf : ContinuousOn (uncurry f) (wvR T Ω))
    (cG : ContinuousOn (uncurry G) (wvR T Ω))
    (hd : ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, HasFDerivAt (f t) (innerSL ℝ (G t x)) x) {C : ℝ}
    (hC : ∀ b ∈ Ico 0 T, ∫ x in Ω, |f b x| ≤ C) (mG : MemLp (uncurry G) 2 (cylinder Ω T)) :
    MemLp (uncurry f) 2 (cylinder Ω T) := by
  obtain ⟨K, hK⟩ := wv_poin hN hΩ
  have mf := wv_ms hΩ cf
  have key : ∀ {X : Type} [NormedAddCommGroup X] {F : wvS → X},
      AEStronglyMeasurable F (cylinder Ω T) →
      (MemLp F 2 (cylinder Ω T) ↔ ∫⁻ z, ‖F z‖ₑ ^ 2 ∂cylinder Ω T < ⊤) := fun {X _ F} hF => by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF,
      ENNReal.rpow_lt_top_iff_of_pos (by simp)]
    simp
  rw [key mf]
  have h1 := (key mG.aestronglyMeasurable).1 mG
  have h2 : ∀ {X : Type} [NormedAddCommGroup X] {F : wvS → X},
      AEStronglyMeasurable F (cylinder Ω T) → ∫⁻ z, ‖F z‖ₑ ^ 2 ∂cylinder Ω T =
        ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖F (t, x)‖ₑ ^ 2 := fun hF =>
    lintegral_prod _ (hF.eNorm.pow_const 2)
  rw [h2 mG.aestronglyMeasurable] at h1
  rw [h2 mf]
  have h3 : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖f t x‖ₑ ^ 2 ≤
      K * (ENNReal.ofReal C ^ 2 + ∫⁻ x in Ω, ‖G t x‖ₑ ^ 2) := fun t ht => by
    have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    refine (hK (f t) (G t) ((wv_ct cf ht').mono subset_closure)
      ((wv_ct cG ht').mono subset_closure) (hd t ht')).trans ?_
    refine mul_le_mul_right (add_le_add (pow_le_pow_left' ?_ 2) le_rfl) _
    rw [← ofReal_integral_norm_eq_lintegral_eNorm
      (((wv_ct cf ht').integrableOn_compact (wv_dom hΩ).2.1).mono_set subset_closure)]
    exact ENNReal.ofReal_le_ofReal (hC t ht')
  refine (setLIntegral_mono' measurableSet_Ioo h3).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨?_, h1⟩)
  simp [ENNReal.mul_lt_top_iff]

/-- The weak formulation with product test functions. -/
private theorem wv_var (hΩ : IsC2Domain Ω ρ) (hp1 : 1 ≤ p) (hT : 0 < T) (P : wvP p Ω ρ T f ft S y)
    {θ : ℝ → ℝ} (hθ : IsTimeTest T θ) {ζ : (ℝ^N) → ℝ} (hζ : IsTestFunction ζ) :
    Integrable (fun z : wvS => -(f z.1 z.2 * ζ z.2 * deriv θ z.1) +
      (fderiv ℝ ζ z.2 (y.grad z.1 z.2) - S z.1 z.2 * ζ z.2) * θ z.1) (cylinder Ω T) ∧
    ∫ z, (-(f z.1 z.2 * ζ z.2 * deriv θ z.1) +
      (fderiv ℝ ζ z.2 (y.grad z.1 z.2) - S z.1 z.2 * ζ z.2) * θ z.1) ∂cylinder Ω T = 0 := by
  obtain ⟨h1, h2, h3⟩ := hθ
  obtain ⟨k1, k2⟩ := hζ
  have h4 := wv_test hΩ hp1 hT P (ψ := fun z => θ z.1 * ζ z.2)
    ((h1.comp contDiff_fst).mul (k1.comp contDiff_snd))
    (HasCompactSupport.intro (h2.isCompact.prod k2.isCompact) fun z hz => by
      rcases not_and_or.1 hz with h | h
      · simp only [image_eq_zero_of_notMem_tsupport h, zero_mul]
      · simp only [image_eq_zero_of_notMem_tsupport h, mul_zero])
    ((closure_minimal (t := tsupport θ ×ˢ univ) (fun z hz =>
      ⟨subset_tsupport _ (left_ne_zero_of_mul hz), mem_univ _⟩)
      ((isClosed_tsupport θ).prod isClosed_univ)).trans (prod_mono h3 le_rfl))
  have h5 : ∀ z w, fderiv ℝ (fun z : wvS => θ z.1 * ζ z.2) z w =
      θ z.1 * fderiv ℝ ζ z.2 w.2 + ζ z.2 * (w.1 * deriv θ z.1) := fun z w => by
    have a1 := ((h1.differentiable (by simp)) z.1).hasDerivAt.hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    have a2 := ((k1.differentiable (by simp)) z.2).hasFDerivAt.comp z
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    have a3 : HasFDerivAt (fun z : wvS => θ z.1 * ζ z.2) _ z := a1.mul a2
    rw [a3.fderiv]
    simp
  simp only [h5, map_zero, mul_zero, one_mul, zero_mul, zero_add, add_zero] at h4
  rw [cyl_eq']
  have h6 : (fun z : wvS => -(f z.1 z.2 * ζ z.2 * deriv θ z.1) +
      (fderiv ℝ ζ z.2 (y.grad z.1 z.2) - S z.1 z.2 * ζ z.2) * θ z.1) = fun z : wvS =>
      -(f z.1 z.2 * (ζ z.2 * deriv θ z.1)) + (θ z.1 * fderiv ℝ ζ z.2 (y.grad z.1 z.2) -
        S z.1 z.2 * (θ z.1 * ζ z.2)) := funext fun z => by ring
  rw [h6]
  exact h4

end

end

end

section

/-! The energy inequality; a solution on `[0, T)` is a weak solution up to `T`. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

section

local notation "wvS" => ℝ × ℝ^N
set_option quotPrecheck false in
local notation:max "wvR" T:max Ω:max => Ico (0 : ℝ) T ×ˢ closure Ω
local notation:max "wvV" Ω:max => Measure.restrict volume Ω

section

variable {M : Model N} {ρΩ : (ℝ^N) → ℝ} {T : ℝ} {u v φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N}

local notation:max "wvD" z:max => ‖Fd.grad m (Prod.fst z) (Prod.snd z)‖ ^ 2 +
  ‖Fd.grad s (Prod.fst z) (Prod.snd z)‖ ^ 2

private theorem wv_fact (hS : Std M ρΩ) (hp1 : 1 < p)
    (h : ∀ t ∈ Ioo 0 T, Sl p M ρΩ t u v φ φt m s) :
    wvP p M.Ω ρΩ T φ φt (src M u φ m s) m ∧
    wvP p M.Ω ρΩ T s.val s.dt
      (fun t x => -(M.P (φ t x) * (s.val t x - m.val t x)) + v t x) s ∧
    ContinuousOn (uncurry m.val) (wvR T M.Ω) ∧
    (∀ t ∈ Ico 0 T, ∀ x ∈ M.Ω, HasFDerivAt (m.val t) (innerSL ℝ (m.grad t x)) x ∧
      HasFDerivAt (s.val t) (innerSL ℝ (s.grad t x)) x) ∧
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure M.Ω, m.val t x = pot M (φ t) x := by
  have pm := fun t ht => E1.props hS.hΩ hp1 ht.1 (h t ht).em
  have ps := fun t ht => E1.props hS.hΩ hp1 ht.1 (h t ht).es
  have up : ∀ t ∈ Ico 0 T, (t + T) / 2 ∈ Ioo 0 T ∧ t ∈ Icc 0 ((t + T) / 2) := fun t ht =>
    ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, ht.1, by linarith [ht.2]⟩
  refine ⟨⟨fun t ht => (h t ht).em, fun t ht => (h t ht).eqφ, fun t ht => (h t ht).incr,
    fun t ht => (h t ht).mt, wv_glue fun t ht => (h t ht).cφ, wv_glue fun t ht => (pm t ht).2.1⟩,
    ⟨fun t ht => (h t ht).es, fun t ht => ?_, fun t ht => (ps t ht).2.2.2.2.2.2.1,
    fun t ht => (ps t ht).2.2.2.2.1, wv_glue fun t ht => (ps t ht).1,
    wv_glue fun t ht => (ps t ht).2.1⟩, wv_glue fun t ht => (pm t ht).1, fun t ht x hx =>
    ⟨(pm _ (up t ht).1).2.2.1 t (up t ht).2 x hx, (ps _ (up t ht).1).2.2.1 t (up t ht).2 x hx⟩,
    fun t ht x hx => (h _ (up t ht).1).pot t (up t ht).2 x hx⟩
  filter_upwards [(h t ht).eqσ] with z hz
  rw [hz]
  ring

private theorem wv_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : MemLp F ⊤ μ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᵐ z ∂μ, |F z| ≤ U := by
  refine ⟨(eLpNorm F ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := μ)] with z hz
  have h1 := ENNReal.toReal_mono hF.ne (hz.trans eLpNormEssSup_le_eLpNorm_top)
  simpa using h1

private theorem wv_kb {A B Ca a c₁ c₂ c₃ c₄ φ F F' σ e : ℝ} (hA : 0 < A) (hB : 0 < B) (hc₂ : 0 < c₂)
    (hF : c₂ * φ ^ 2 ≤ F + c₁) (hc₃ : 0 < c₃) (hF' : |F'| ≤ 1 + (c₃ * F + c₄)) (ha : 0 ≤ a)
    (ha' : a ≤ Ca) (he : e = A * (F + c₁) + B * a * φ ^ 2 / 2 + σ ^ 2 / 2) :
    φ ^ 2 ≤ e / (A * c₂) ∧ σ ^ 2 ≤ 2 * e ∧ 0 ≤ e ∧ |A * F' + B * a * φ| ≤
      (A * (1 + c₃ * |c₁| + c₄) + B * Ca) + (c₃ + B * Ca / (A * c₂)) * e := by
  have h0 : 0 ≤ c₂ * φ ^ 2 := by positivity
  have h1 : 0 ≤ B * a * φ ^ 2 / 2 := by positivity
  have h2 : 0 ≤ A * (F + c₁) := mul_nonneg hA.le (h0.trans hF)
  have h3 := sq_nonneg σ
  have h4 : φ ^ 2 ≤ e / (A * c₂) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨h4, by linarith, by linarith, ?_⟩
  have h5 : |φ| ≤ 1 + φ ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (φ + 1)],
    by nlinarith [sq_nonneg (φ - 1)]⟩
  have h6 : |A * F'| ≤ A * (1 + c₃ * |c₁| + c₄) + c₃ * e := by
    rw [abs_mul, abs_of_pos hA]
    have h7 : A * |F'| ≤ A * (1 + (c₃ * F + c₄)) := mul_le_mul_of_nonneg_left hF' hA.le
    have h8 : c₃ * (A * (F + c₁)) ≤ c₃ * e := mul_le_mul_of_nonneg_left (by linarith) hc₃.le
    have h9 : A * c₃ * (-c₁) ≤ A * c₃ * |c₁| :=
      mul_le_mul_of_nonneg_left (neg_le_abs c₁) (by positivity)
    linarith
  have h7 : |B * a * φ| ≤ B * Ca + B * Ca / (A * c₂) * e := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ B * a)]
    calc _ ≤ B * Ca * (1 + φ ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left ha' hB.le) h5
          (abs_nonneg _) (mul_nonneg hB.le (ha.trans ha'))
      _ ≤ B * Ca * (1 + e / (A * c₂)) := mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg hB.le (ha.trans ha'))
      _ = _ := by ring
  linarith [abs_add_le (A * F') (B * a * φ)]

private theorem wv_pt {B P Cp H Ch u U v V L₀ L₁ k m σ w gm dc gs ip e : ℝ} (hB : 0 < B)
    (hP : 0 ≤ P)
    (hP' : P ≤ Cp) (hH : |H| ≤ Ch) (hu : |u| ≤ U) (hv : |v| ≤ V) (hk : k = m + B * w)
    (hkb : |k| ≤ L₀ + L₁ * e) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (he : 0 ≤ e) (hσ : σ ^ 2 ≤ 2 * e)
    (hip : gm ^ 2 - B * (gm * dc) ≤ ip) :
    (P * (σ - m) - H * u) * k + (-(P * (σ - m)) + v) * σ - ip - gs ^ 2 ≤
      (Ch * U * (L₀ + L₁) + 2 * V) * (1 + e) + (Cp + 1) * B ^ 2 * (w ^ 2 + dc ^ 2) -
        (gm ^ 2 + gs ^ 2) / 2 := by
  have hCh := (abs_nonneg _).trans hH
  have hU := (abs_nonneg _).trans hu
  have hV := (abs_nonneg _).trans hv
  have h1 : P * (σ - m) * k - P * (σ - m) * σ ≤ Cp * (B ^ 2 * w ^ 2) := by
    calc _ = P * (-(σ - m) ^ 2 + (σ - m) * (B * w)) := by rw [hk]; ring
      _ ≤ P * (B ^ 2 * w ^ 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (σ - m - B * w), sq_nonneg (σ - m), sq_nonneg (B * w)]) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right hP' (by positivity)
  have h2 : -(H * u * k) ≤ Ch * U * (L₀ + L₁) * (1 + e) := by
    calc _ ≤ |H * u * k| := neg_le_abs _
      _ = |H| * |u| * |k| := by rw [abs_mul, abs_mul]
      _ ≤ Ch * U * (L₀ + L₁ * e) := mul_le_mul (mul_le_mul hH hu (abs_nonneg _) hCh) hkb
          (abs_nonneg _) (by positivity)
      _ ≤ _ := by
          rw [mul_assoc (Ch * U)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h3 : v * σ ≤ 2 * V * (1 + e) := by
    calc _ ≤ |v * σ| := le_abs_self _
      _ = |v| * |σ| := abs_mul _ _
      _ ≤ V * (1 + σ ^ 2) := mul_le_mul hv (abs_le.2 ⟨by nlinarith [sq_nonneg (σ + 1)],
          by nlinarith [sq_nonneg (σ - 1)]⟩) (abs_nonneg _) hV
      _ ≤ V * (2 * (1 + e)) := mul_le_mul_of_nonneg_left (by linarith) hV
      _ = _ := by ring
  have h4 : B * (gm * dc) ≤ gm ^ 2 / 2 + B ^ 2 * dc ^ 2 := by
    nlinarith [sq_nonneg (gm - B * dc), sq_nonneg (B * dc)]
  have h5 : 0 ≤ Cp * (B ^ 2 * dc ^ 2) := mul_nonneg (hP.trans hP') (by positivity)
  have h6 : 0 ≤ B ^ 2 * w ^ 2 := by positivity
  nlinarith [sq_nonneg gs]

private theorem wv_ip {B : ℝ} (hB : 0 ≤ B) (x y : ℝ^N) :
    ‖x‖ ^ 2 - B * (‖x‖ * ‖y‖) ≤ ⟪x, x + B • y⟫ := by
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_real_inner_le_norm x y)) hB]

private theorem wv_key {L K K₁ K₃ C₃ e f D w d θ a : ℝ} (hK₁ : 0 ≤ K₁) (hK : 0 ≤ K₃ * C₃)
    (h1 : L ≤ K₁ * (1 + e) + K₃ * (w + d) - D / 2) (h2 : f ≤ e / a) (h3 : 0 ≤ θ) (h4 : θ ≤ 1)
    (hKK : K = K₁ + K₃ * C₃ / a) : θ * L - K * (θ * e) ≤
      (K₁ - θ * D / 2) + (K₃ * (θ * w + θ * d) - K₃ * C₃ * (θ * f)) := by
  have q9 := mul_le_mul_of_nonneg_left h1 h3
  have r1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) hK
  have r2 : K₁ * θ ≤ K₁ := mul_le_of_le_one_right hK₁ h4
  have r3 : K * (θ * e) = K₁ * (θ * e) + K₃ * C₃ * (θ * (e / a)) := by
    rw [hKK]
    ring
  linarith

private theorem wv_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {X₁ X₂ Θ c d q : α → ℝ} {K₁ K₃ a b : ℝ} (h1 : Integrable X₁ μ) (h2 : Integrable X₂ μ)
    (h3 : Integrable Θ μ) (h4 : Integrable c μ) (h5 : Integrable d μ) (h6 : Integrable q μ)
    (hK : 0 ≤ K₃) (key : ∀ᵐ z ∂μ, X₁ z + X₂ z ≤ (K₁ - Θ z / 2) +
      (K₃ * (c z + d z) - K₃ * (a + b) * q z)) (hc : ∫ z, c z ∂μ ≤ a * ∫ z, q z ∂μ)
    (hd : ∫ z, d z ∂μ ≤ b * ∫ z, q z ∂μ) :
    (∫ z, X₁ z ∂μ) + ∫ z, X₂ z ∂μ ≤ K₁ * μ.real univ - (∫ z, Θ z ∂μ) / 2 := by
  have j7 := (integrable_const (μ := μ) K₁).sub (h3.div_const 2)
  have j8 := (h4.add h5).const_mul K₃
  have j9 := h6.const_mul (K₃ * (a + b))
  have t1 := integral_mono_ae (h1.add h2) (j7.add (j8.sub j9)) key
  have t2 : ∫ z, ((K₁ - Θ z / 2) + (K₃ * (c z + d z) - K₃ * (a + b) * q z)) ∂μ =
      (K₁ * μ.real univ - (∫ z, Θ z ∂μ) / 2) + (K₃ * ((∫ z, c z ∂μ) + ∫ z, d z ∂μ) -
        K₃ * (a + b) * ∫ z, q z ∂μ) := by
    refine (integral_add j7 (j8.sub j9)).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (integral_sub (integrable_const _) (h3.div_const 2)).trans
        (congrArg₂ (· - ·) ?_ (integral_div _ _))
      simp [mul_comm]
    · refine (integral_sub j8 j9).trans (congrArg₂ (· - ·) ?_ (integral_const_mul _ _))
      exact (integral_const_mul _ _).trans (congrArg _ (integral_add h4 h5))
  have t3 := (integral_add h1 h2).symm.trans_le (t1.trans_eq t2)
  have t4 := mul_le_mul_of_nonneg_left (add_le_add hc hd) hK
  linarith

set_option maxHeartbeats 800000 in
-- many terms and hypotheses
/-- The energy is bounded up to the final time. -/
private theorem wv_energy (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p) (hT : 0 < T) (hTM : T ≤ M.T)
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    (h : ∀ t ∈ Ioo 0 T, Sl p M ρΩ t u v φ φt m s) {j : (ℝ^N) → ℝ^N} {C : ℝ} (hK : Kr M j C) :
    ∃ C₀ : ℝ, ∀ b ∈ Ico 0 T, ∫ x in M.Ω, φ b x ^ 2 ≤ C₀ ∧ ∫ x in M.Ω, s.val b x ^ 2 ≤ C₀ ∧
      ∫ x in M.Ω, |m.val b x + M.B * M.convolve (φ b) x| ≤ C₀ ∧
      ∫ z in Ioo 0 b ×ˢ M.Ω, wvD z ≤ C₀ := by
  have hp1 : 1 < p := by linarith [N.cast_nonneg (α := ℝ)]
  obtain ⟨P1, P2, cm, hd, hpot⟩ := wv_fact hS hp1 h
  obtain ⟨⟨hA, hB, -⟩, ⟨-, -, ha0, -⟩, ⟨hF2, -⟩, ⟨c₁, c₂, hc₂, hFc⟩, ⟨z, c₃, c₄, hz, -, hc₃, hc₄,
    hFz⟩, ⟨-, c₅, q, -, -, -, hP0⟩, -, Ch, hCh⟩ := hS.hM
  replace hc₂ : 0 < c₂ := by simpa [hS.hχ] using hc₂
  obtain ⟨Cp, hCp⟩ := hS.hB7
  obtain ⟨da, -, -⟩ := hS.coer hK
  have hΩ := hS.hΩ
  obtain ⟨oΩ, cΩ, fΩ⟩ := wv_dom hΩ
  have : IsFiniteMeasure (wvV M.Ω) := ⟨by simpa using fΩ⟩
  have ca : Continuous M.kernelMass := continuous_iff_continuousAt.2 fun x => (da x).continuousAt
  obtain ⟨Ca, hCa⟩ := cΩ.exists_bound_of_continuousOn ca.continuousOn
  obtain ⟨U, hU0, hU⟩ := wv_top hu
  obtain ⟨V, hV0, hV⟩ := wv_top hv
  obtain ⟨cd, cc⟩ := wv_cc hS hK P1.cf cm hpot
  have dF : ∀ s, HasDerivAt M.F (deriv M.F s) s := fun s =>
    (hF2.differentiable (by simp) s).hasDerivAt
  have cF' : Continuous (deriv M.F) := hF2.continuous_deriv (by simp)
  have hF' : ∀ s, |deriv M.F s| ≤ 1 + (c₃ * M.F s + c₄) := fun s => by
    have h1 := hFz s
    rcases le_total |deriv M.F s| 1 with h2 | h2
    · linarith [Real.rpow_nonneg (abs_nonneg (deriv M.F s)) z]
    · have h3 := Real.rpow_le_rpow_of_exponent_le h2 hz.le
      rw [Real.rpow_one] at h3
      linarith
  have hF : ∀ s, c₂ * s ^ 2 ≤ M.F s + c₁ := fun s => by
    have := hFc s
    rw [sq_abs] at this
    linarith
  have hk : ∀ t ∈ Ico 0 T, ∀ x ∈ closure M.Ω, M.A * deriv M.F (φ t x) +
      M.B * M.kernelMass x * φ t x = m.val t x + M.B * M.convolve (φ t) x := fun t ht x hx => by
    rw [hpot t ht x hx, pot]
    ring
  obtain ⟨x₀, hx₀⟩ := hΩ.1.nonempty
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa x₀ (subset_closure hx₀))
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh 0)
  have hCp0 : 0 ≤ Cp := (abs_nonneg _).trans (hCp 0)
  set L₀ := M.A * (1 + c₃ * |c₁| + c₄) + M.B * Ca with hL₀
  set L₁ := c₃ + M.B * Ca / (M.A * c₂) with hL₁
  have hL₀0 : 0 ≤ L₀ := by positivity
  have hL₁0 : 0 ≤ L₁ := by positivity
  set K₁ := Ch * U * (L₀ + L₁) + 2 * V with hK₁
  set K₃ := (Cp + 1) * M.B ^ 2 with hK₃
  set C₃ := C ^ 2 + N * C ^ 2 with hC₃
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₃0 : 0 ≤ K₃ := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  set K := K₁ + K₃ * C₃ / (M.A * c₂) with hKK
  have hK0 : 0 ≤ K := by positivity
  set θ : ℝ → ℝ := fun t => Real.exp (-K * t) with hθ
  set η : ℝ → ℝ := fun t => Real.exp (-K * t / 2) with hη
  have hηθ : ∀ t, η t ^ 2 = θ t := fun t => by
    rw [hη, hθ, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have cθ : Continuous θ := by fun_prop
  have cη : Continuous η := by fun_prop
  have cKθ : Continuous fun t => -K * θ t := continuous_const.mul cθ
  have dθ : ∀ s, HasDerivAt θ (-K * θ s) s := fun s => by
    have := ((hasDerivAt_id s).const_mul (-K)).exp
    simpa [hθ, mul_comm] using this
  set e : ℝ → (ℝ^N) → ℝ := fun t x => M.A * (M.F (φ t x) + c₁) +
    M.B * M.kernelMass x * φ t x ^ 2 / 2 + s.val t x ^ 2 / 2 with hed
  have cfs : ∀ {X : Type} [TopologicalSpace X] {G : ℝ → X} {S : Set (ℝ × ℝ^N)}, Continuous G →
    ContinuousOn (fun z : wvS => G z.1) S := fun hG => (hG.comp continuous_fst).continuousOn
  have cas : ContinuousOn (fun z : wvS => M.kernelMass z.2) (wvR T M.Ω) :=
    (ca.comp continuous_snd).continuousOn
  have cH₁ : ContinuousOn (fun z : wvS => M.A * (M.F (φ z.1 z.2) + c₁) +
      M.B * M.kernelMass z.2 * φ z.1 z.2 ^ 2 / 2) (wvR T M.Ω) :=
    (((hF2.continuous.comp_continuousOn P1.cf).add continuousOn_const).const_smul M.A).add
      (((cas.const_smul M.B).mul (P1.cf.pow 2)).div_const 2)
  have cH₂ : ContinuousOn (fun z : wvS => s.val z.1 z.2 ^ 2 / 2) (wvR T M.Ω) :=
    (P2.cf.pow 2).div_const 2
  have ce : ContinuousOn (uncurry e) (wvR T M.Ω) := cH₁.add cH₂
  have sl : ∀ {F : ℝ → (ℝ^N) → ℝ}, ContinuousOn (uncurry F) (wvR T M.Ω) →
      ∀ b ∈ Ico 0 T, IntegrableOn (F b) M.Ω := fun hF b hb =>
    ((wv_ct hF hb).integrableOn_compact cΩ).mono_set subset_closure
  have kb : ∀ x, 0 ≤ M.kernelMass x → x ∈ M.Ω → ∀ t, _ := fun x h1 hx t =>
    wv_kb (σ := s.val t x) (e := e t x) hA hB hc₂ (hF (φ t x)) hc₃ (hF' (φ t x)) h1
      ((le_abs_self _).trans (hCa x (subset_closure hx))) rfl
  have h00 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have main : ∀ b ∈ Ico 0 T, θ b * (∫ x in M.Ω, e b x) +
      (∫ z in Ioo 0 b ×ˢ M.Ω, θ z.1 * wvD z) / 2 ≤
      (∫ x in M.Ω, e 0 x) + K₁ * volume.real (Ioo 0 T ×ˢ M.Ω) := by
    intro b hb
    obtain ⟨i1, i2, i3⟩ := wv_id hΩ hp1.le P1
      (H := fun x s => M.A * (M.F s + c₁) + M.B * M.kernelMass x * s ^ 2 / 2)
      (h := fun x s => M.A * deriv M.F s + M.B * M.kernelMass x * s)
      (ψ := fun t _ => θ t) (ψ' := fun t _ => -K * θ t)
      (g := fun t x => θ t • (m.grad t x + M.B • dc M j (φ t) x))
      (fun x _ s => by
        refine ((((dF s).add_const c₁).const_mul M.A).add (((hasDerivAt_pow 2 s).const_mul
          (M.B * M.kernelMass x)).div_const 2)).congr_deriv ?_
        push_cast
        ring)
      (fun x _ => (cF'.const_smul M.A).add (continuous_const.mul continuous_id))
      (fun _ _ s => dθ s) (fun _ _ => cKθ)
      ((((cF'.comp_continuousOn P1.cf).const_smul M.A).add
        ((cas.const_smul M.B).mul P1.cf)).mul (cfs cθ))
      ((cfs cθ).smul (P1.cg.add (cd.const_smul M.B)))
      (cH₁.mul (cfs cKθ))
      (fun t ht x hx => by
        have h1 := ((hK.der (φ t) _ (wz_slice hΩ (wv_ct P1.cf ht) 2).aestronglyMeasurable
          (ae_restrict_of_forall_mem oΩ.measurableSet fun x hx =>
            (cΩ.exists_bound_of_continuousOn (wv_ct P1.cf ht)).choose_spec x
              (subset_closure hx))).1 x)
        have h2 := ((hd t ht x hx).1.add (h1.const_mul M.B)).mul_const (θ t)
        refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
        · filter_upwards [oΩ.mem_nhds hx] with w hw
          rw [hk t ht w (subset_closure hw)]
          rfl
        · rw [map_smul, map_add, map_smul]) le_rfl hb.1 hb.2
    obtain ⟨k1, k2, k3⟩ := wv_id hΩ hp1.le P2 (H := fun _ s => s ^ 2 / 2) (h := fun _ s => s)
      (ψ := fun t _ => θ t) (ψ' := fun t _ => -K * θ t) (g := fun t x => θ t • s.grad t x)
      (fun _ _ s => by simpa using (hasDerivAt_pow 2 s).div_const 2) (fun _ _ => continuous_id)
      (fun _ _ s => dθ s) (fun _ _ => cKθ) (P2.cf.mul (cfs cθ))
      ((cfs cθ).smul P2.cg) (cH₂.mul (cfs cKθ))
      (fun t ht x hx => by
        refine ((hd t ht x hx).2.mul_const (θ t)).congr_fderiv ?_
        rw [map_smul]) le_rfl hb.1 hb.2
    obtain ⟨mQ, fQ⟩ := wv_box hΩ 0 b
    have : IsFiniteMeasure (volume.restrict (Ioo 0 b ×ˢ M.Ω)) := ⟨by simpa using fQ⟩
    have sT : Ioo 0 b ×ˢ M.Ω ⊆ Ioo 0 T ×ˢ M.Ω :=
      prod_mono (Ioo_subset_Ioo_right hb.2.le) le_rfl
    set g : ℝ → (ℝ^N) → ℝ := fun t x => η t * φ t x with hg
    have cg : ContinuousOn (uncurry g) (wvR T M.Ω) := (cfs cη).mul P1.cf
    have mg : MemLp (uncurry g) 2 (cylinder M.Ω b) := by
      rw [cyl_eq']
      obtain ⟨h1, B, hB⟩ := wv_bd hΩ cg le_rfl hb.2
      exact MemLp.of_bound h1.1 B (ae_restrict_of_forall_mem mQ fun z hz =>
        hB z ⟨Ioo_subset_Icc_self hz.1, subset_closure hz.2⟩)
    obtain ⟨⟨l1, l2⟩, l3, l4⟩ := wv_L2 hK mg fun t ht x =>
      wv_ij hK hΩ (wv_ct cg ⟨ht.1.le, ht.2.trans hb.2⟩) x
    rw [cyl_eq'] at l1 l2 l3 l4 hU hV
    have g1 : ∀ t x, M.convolve (g t) x = η t * M.convolve (φ t) x := fun t x => by
      simp only [Model.convolve, hg, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    have g2 : ∀ t x, dc M j (g t) x = η t • dc M j (φ t) x := fun t x => by
      simp only [dc, hg, ← integral_smul, smul_smul]
    have j1 : IntegrableOn (fun z : wvS => M.convolve (g z.1) z.2 ^ 2)
      (Ioo 0 b ×ˢ M.Ω) := l1.integrable_sq
    have j2 : IntegrableOn (fun z : wvS => ‖dc M j (g z.1) z.2‖ ^ 2) (Ioo 0 b ×ˢ M.Ω) :=
      (memLp_two_iff_integrable_sq_norm l3.aestronglyMeasurable).1 l3
    have j3 : IntegrableOn (fun z : wvS => uncurry g z ^ 2) (Ioo 0 b ×ˢ M.Ω) :=
      (wv_bd hΩ (cg.pow 2) le_rfl hb.2).1
    have j4 : IntegrableOn (fun z : wvS => θ z.1 * wvD z) (Ioo 0 b ×ˢ M.Ω) :=
      (wv_bd hΩ ((cfs cθ).mul ((P1.cg.norm.pow 2).add (P2.cg.norm.pow 2))) le_rfl hb.2).1
    have hle : Ioo 0 b ×ˢ M.Ω ⊆ Ioo 0 M.T ×ˢ M.Ω :=
      sT.trans (prod_mono (Ioo_subset_Ioo_right hTM) le_rfl)
    have a1 : ∀ᵐ z ∂volume.restrict (Ioo 0 b ×ˢ M.Ω), 0 ≤ M.kernelMass z.2 := by
      rw [← cyl_eq']
      exact Measure.quasiMeasurePreserving_snd.ae ha0
    have t7 := by
      refine wv_comb ((i1.sub i2).add (wv_bd hΩ (cH₁.mul (cfs cKθ)) le_rfl hb.2).1)
        ((k1.sub k2).add (wv_bd hΩ (cH₂.mul (cfs cKθ)) le_rfl hb.2).1) j4 j1 j2 j3 hK₃0
        (K₁ := K₁) ?_ l2 l4
      filter_upwards [a1, ae_restrict_of_ae_restrict_of_subset hle hU,
        ae_restrict_of_ae_restrict_of_subset hle hV, ae_restrict_mem mQ] with z a1 a2 a3 hz
      have ht : z.1 ∈ Ico 0 T := ⟨hz.1.1.le, hz.1.2.trans hb.2⟩
      have q0 := hk z.1 ht z.2 (subset_closure hz.2)
      obtain ⟨q1, q2, q3, q4⟩ := kb z.2 a1 hz.2 z.1
      rw [q0] at q4
      have q5 : ‖m.grad z.1 z.2‖ ^ 2 - M.B * (‖m.grad z.1 z.2‖ * ‖dc M j (φ z.1) z.2‖) ≤
          ⟪m.grad z.1 z.2, m.grad z.1 z.2 + M.B • dc M j (φ z.1) z.2⟫ := wv_ip hB.le _ _
      have q6 := wv_pt hB (hP0 _).1 ((le_abs_self _).trans (hCp (φ z.1 z.2)))
        (hCh (φ z.1 z.2)) a2 a3 rfl q4 hL₀0 hL₁0 q3 q2 q5 (gs := ‖s.grad z.1 z.2‖)
      have q7 : 0 ≤ θ z.1 := (Real.exp_pos _).le
      have q8 : θ z.1 ≤ 1 := Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hK0) ht.1)
      refine (le_of_eq ?_).trans
        ((wv_key hK₁0 (mul_nonneg hK₃0 hC₃0) q6 q1 q7 q8 hKK).trans_eq ?_)
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, uncurry, src, q0, inner_smul_right,
          real_inner_self_eq_norm_sq, hed]
        ring
      · simp only [g1, g2, mul_pow, hηθ, norm_smul, Real.norm_eq_abs, sq_abs, hC₃]
        simp only [hg, uncurry, mul_pow, hηθ]
    have n1 := sl (F := fun t x => M.A * (M.F (φ t x) + c₁) +
      M.B * M.kernelMass x * φ t x ^ 2 / 2) cH₁
    have n2 := sl (F := fun t x => s.val t x ^ 2 / 2) cH₂
    have t3 := Eq.trans (a := θ b * (∫ x in M.Ω, e b x) - θ 0 * ∫ x in M.Ω, e 0 x) (by
      refine Eq.trans ?_ (integral_add (((n1 b hb).mul_const _).sub ((n1 0 h00).mul_const _))
        (((n2 b hb).mul_const _).sub ((n2 0 h00).mul_const _)))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
        ((sl ce b hb).const_mul _) ((sl ce 0 h00).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hed]
      ring) (congrArg₂ (· + ·) i3 k3)
    replace t7 := t3.trans_le t7
    have t9 := mul_le_mul_of_nonneg_left (measureReal_mono sT (wv_box hΩ 0 T).2.ne) hK₁0
    have t11 : θ 0 = 1 := by simp [hθ]
    rw [t11, one_mul, measureReal_restrict_apply_univ] at t7
    linarith only [t7, t9]
  have ha1 : ∀ᵐ x ∂wvV M.Ω, 0 ≤ M.kernelMass x ∧ x ∈ M.Ω :=
    ha0.and (ae_restrict_mem oΩ.measurableSet)
  set R := (∫ x in M.Ω, e 0 x) + K₁ * volume.real (Ioo 0 T ×ˢ M.Ω) with hR
  have hEn : ∀ b, 0 ≤ ∫ x in M.Ω, e b x := fun b => integral_nonneg_of_ae (by
    filter_upwards [ha1] with x hx
    exact (kb x hx.1 hx.2 b).2.2.1)
  have hR0 : 0 ≤ R := add_nonneg (hEn 0) (by positivity)
  have hϑ : 0 < θ T := Real.exp_pos _
  have hθm : ∀ t ≤ T, θ T ≤ θ t := fun t ht =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ht (neg_nonpos.2 hK0))
  refine ⟨R / θ T * (1 / (M.A * c₂) + 2 + L₁ + 2) + L₀ * volume.real M.Ω, fun b hb => ?_⟩
  have hD0 : ∀ z : wvS, 0 ≤ wvD z := fun z => by
    positivity
  have m1 := main b hb
  have cD := (P1.cg.norm.pow 2).add (P2.cg.norm.pow 2)
  have hD1 : θ T * ∫ z in Ioo 0 b ×ˢ M.Ω, wvD z ≤
      ∫ z in Ioo 0 b ×ˢ M.Ω, θ z.1 * wvD z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((wv_bd hΩ cD le_rfl hb.2).1.const_mul _)
      (wv_bd hΩ ((cfs cθ).mul cD) le_rfl hb.2).1 (wv_box hΩ 0 b).1 fun z hz =>
      mul_le_mul_of_nonneg_right (hθm _ (hz.1.2.le.trans hb.2.le)) (hD0 z)
  have hD2 : 0 ≤ ∫ z in Ioo 0 b ×ˢ M.Ω, wvD z :=
    integral_nonneg hD0
  have hE1 : ∫ x in M.Ω, e b x ≤ R / θ T := by
    rw [le_div_iff₀ hϑ]
    have h1 := mul_le_mul_of_nonneg_right (hθm b hb.2.le) (hEn b)
    have h2 := mul_nonneg hϑ.le hD2
    rw [mul_comm]
    linarith only [h1, h2, hD1, m1]
  have hD3 : ∫ z in Ioo 0 b ×ˢ M.Ω, wvD z ≤
      2 * (R / θ T) := by
    rw [← mul_div_assoc, le_div_iff₀ hϑ]
    have h1 : 0 ≤ θ b * ∫ x in M.Ω, e b x := mul_nonneg (Real.exp_pos _).le (hEn b)
    rw [mul_comm]
    linarith only [h1, hD1, m1]
  have hRθ : 0 ≤ R / θ T := by positivity
  have hq : 0 ≤ 1 / (M.A * c₂) := by positivity
  have hLv : 0 ≤ L₀ * volume.real M.Ω := by positivity
  have fin : ∀ {F : (ℝ^N) → ℝ}, IntegrableOn F M.Ω → (∀ x, 0 ≤ M.kernelMass x → x ∈ M.Ω →
      F x ≤ L₀ + (1 / (M.A * c₂) + 2 + L₁) * e b x) → ∫ x in M.Ω, F x ≤
      R / θ T * (1 / (M.A * c₂) + 2 + L₁ + 2) + L₀ * volume.real M.Ω := fun h1 h2 => by
    have ie := (sl ce b hb).const_mul (1 / (M.A * c₂) + 2 + L₁)
    have h3 := integral_mono_ae h1 ((integrable_const L₀).add ie)
      (ha1.mono fun x hx => h2 x hx.1 hx.2)
    have h4 := (integral_add (integrable_const L₀) ie).trans (congrArg₂ (· + ·)
      (integral_const L₀) (integral_const_mul _ _))
    have h5 := h3.trans_eq h4
    simp only [smul_eq_mul, measureReal_restrict_apply_univ] at h5
    have h6 := mul_le_mul_of_nonneg_left hE1 (by positivity : 0 ≤ 1 / (M.A * c₂) + 2 + L₁)
    linarith only [h5, h6, hRθ]
  refine ⟨fin (sl (F := fun t x => φ t x ^ 2) (by exact P1.cf.pow 2) b hb) fun x h1 h2 => ?_,
    fin (sl (F := fun t x => s.val t x ^ 2) (by exact P2.cf.pow 2) b hb) fun x h1 h2 => ?_,
    fin (sl (F := fun t x => |m.val t x + M.B * M.convolve (φ t) x|)
      (cm.add (cc.const_smul M.B)).abs b hb) fun x h1 h2 => ?_,
    by linarith only [hD3, hLv, mul_nonneg hRθ hq, mul_nonneg hRθ hL₁0, hRθ]⟩
  all_goals
    obtain ⟨q1, q2, q3, q4⟩ := kb x h1 h2 b
    rw [hk b hb x (subset_closure h2)] at q4
    rw [div_eq_mul_one_div] at q1
    linarith only [q1, q2, q3, q4, hL₀0, mul_nonneg hq q3, mul_nonneg hL₁0 q3]

set_option maxHeartbeats 800000 in
-- many terms and hypotheses
/-- A solution on `[0, T)` is a weak solution up to the time `T`. -/
private theorem weak_up (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {T : ℝ}
    (hT : 0 < T) (hTM : T ≤ M.T) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N} (h : ∀ t ∈ Ioo 0 T, Sl p M ρΩ t u v φ φt m s) :
    ∃ (φ' μ' σ' : ℝ → (ℝ^N) → ℝ) (Dφ : ℝ → (ℝ^N) → ℝ^N),
      ({M with T := T} : Model N).IsWeakSolution u v (φ 0) (s.val 0) φ' μ' σ' Dφ m.grad s.grad ∧
      ∀ t ∈ Ico 0 T, φ' t = φ t ∧ σ' t = s.val t := by
  have hp1 : 1 < p := by linarith [N.cast_nonneg (α := ℝ)]
  have hN0 : 0 < N := by rcases hS.hN with h | h <;> omega
  have hΩ := hS.hΩ
  obtain ⟨j, C, hK⟩ := exists_kr M ρΩ hS
  obtain ⟨P1, P2, cm, hd, hpot⟩ := wv_fact hS hp1 h
  obtain ⟨C₀, hE⟩ := wv_energy hS hp hT hTM hu hv h hK
  obtain ⟨da, cda, c₀, hc₀, hwt⟩ := hS.coer hK
  obtain ⟨cd, cc⟩ := wv_cc hS hK P1.cf cm hpot
  obtain ⟨oΩ, cΩ, fΩ⟩ := wv_dom hΩ
  have sc := subset_closure (s := M.Ω)
  have hF2 : ContDiff ℝ 2 M.F := hS.hM.2.2.1.1
  have ca : Continuous M.kernelMass := continuous_iff_continuousAt.2 fun x => (da x).continuousAt
  have fQ : IsFiniteMeasure (cylinder M.Ω T) := ⟨by
    rw [cyl_eq']
    simpa using (wv_box hΩ 0 T).2⟩
  have cdas : ContinuousOn (fun z : wvS => dc M j (fun _ => 1) z.2)
      (wvR T M.Ω) := (cda.comp continuous_snd).continuousOn
  set V : ℝ → (ℝ^N) → ℝ^N := fun t x => m.grad t x + M.B • (dc M j (φ t) x -
    φ t x • dc M j (fun _ => 1) x) with hV
  set D : ℝ → (ℝ^N) → ℝ^N := fun t x => (wt M (φ t) x)⁻¹ • V t x with hD
  have dD : ∀ t ∈ Ico 0 T, ∀ x ∈ M.Ω, HasFDerivAt (φ t) (innerSL ℝ (D t x)) x := fun t ht =>
    phase_grad hS hK (wv_ct P1.cf ht) (fun x hx => (hd t ht x hx).1)
      fun x hx => hpot t ht x (sc hx)
  have cV : ContinuousOn (uncurry V) (wvR T M.Ω) :=
    P1.cg.add ((cd.sub (P1.cf.smul cdas)).const_smul M.B)
  have cw : ContinuousOn (fun z : wvS => wt M (φ z.1) z.2) (wvR T M.Ω) :=
    (((hF2.continuous_iteratedDeriv 2 le_rfl).comp_continuousOn P1.cf).const_smul M.A).add
      ((ca.comp continuous_snd).continuousOn.const_smul M.B)
  have cD : ContinuousOn (uncurry D) (wvR T M.Ω) :=
    (cw.inv₀ fun z hz => (hc₀.trans_le (hwt z.2 hz.2 _)).ne').smul cV
  have mφ := wv_sup2 hΩ hT P1.cf fun b hb => (hE b hb).1
  have mσ := wv_sup2 hΩ hT P2.cf fun b hb => (hE b hb).2.1
  have cg := (P1.cg.norm.pow 2).add (P2.cg.norm.pow 2)
  have mGm := wv_sup hΩ hT P1.cg cg (fun z => le_add_of_nonneg_right (sq_nonneg _))
    fun b hb => (hE b hb).2.2.2
  have mGs := wv_sup hΩ hT P2.cg cg (fun z => le_add_of_nonneg_left (sq_nonneg _))
    fun b hb => (hE b hb).2.2.2
  obtain ⟨⟨mc, -⟩, md, -⟩ := wv_L2 hK mφ fun t ht x =>
    wv_ij hK hΩ (wv_ct P1.cf ⟨ht.1.le, ht.2⟩) x
  have hder : ∀ t ∈ Ico 0 T, ∀ x, HasFDerivAt (M.convolve (φ t))
      (innerSL ℝ (dc M j (φ t) x)) x := fun t ht => by
    obtain ⟨K, h1⟩ := cΩ.exists_bound_of_continuousOn (wv_ct P1.cf ht)
    exact (hK.der (φ t) K (wz_slice hΩ (wv_ct P1.cf ht) 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem oΩ.measurableSet fun x hx => h1 x (sc hx))).1
  have mk := wv_k hN0 hΩ (f := fun t x => m.val t x + M.B * M.convolve (φ t) x)
    (G := fun t x => m.grad t x + M.B • dc M j (φ t) x) (cm.add (cc.const_smul M.B))
    (P1.cg.add (cd.const_smul M.B)) (fun t ht x hx => by
      refine ((hd t ht x hx).1.add ((hder t ht x).const_mul M.B)).congr_fderiv ?_
      rw [map_add, map_smul]) (fun b hb => (hE b hb).2.2.1) (mGm.add (md.const_smul M.B))
  have mm : MemLp (uncurry m.val) 2 (cylinder M.Ω T) := by
    refine (mk.sub (mc.const_mul M.B)).ae_eq (Eventually.of_forall fun z => ?_)
    simp [uncurry]
  have hsub : volume.restrict (Ioo 0 T ×ˢ M.Ω) ≤ cylinder M.Ω M.T := by
    rw [cyl_eq']
    exact Measure.restrict_mono (prod_mono (Ioo_subset_Ioo_right hTM) le_rfl) le_rfl
  rw [← cyl_eq'] at hsub
  have mu : MemLp (uncurry u) 2 (cylinder M.Ω T) := (hu.mono_measure hsub).mono_exponent le_top
  have mv : MemLp (uncurry v) 2 (cylinder M.Ω T) := (hv.mono_measure hsub).mono_exponent le_top
  obtain ⟨Cp, hCp⟩ := hS.hB7
  obtain ⟨ch, Ch, hCh⟩ := hS.hM.2.2.2.2.2.2
  have mb : ∀ {c F : wvS → ℝ} {K : ℝ}, ContinuousOn c (wvR T M.Ω) → (∀ z, |c z| ≤ K) →
      MemLp F 2 (cylinder M.Ω T) → MemLp (fun z => c z * F z) 2 (cylinder M.Ω T) :=
    fun h1 h2 h3 => h3.of_le_mul ((wv_ms hΩ h1).mul h3.aestronglyMeasurable)
      (Eventually.of_forall fun z => (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (h2 z) (norm_nonneg _)))
  have mP := mb (hS.hB34.1.continuous.comp_continuousOn P1.cf) (fun _ => hCp _) (mσ.sub mm)
  have mh := mb (ch.comp_continuousOn P1.cf) (fun _ => hCh _) mu
  obtain ⟨Ca, hCa⟩ := cΩ.exists_bound_of_continuousOn cda.continuousOn
  have mQ : ∀ᵐ z ∂cylinder M.Ω T, z ∈ Ioo 0 T ×ˢ M.Ω := by
    rw [cyl_eq']
    exact ae_restrict_mem (wv_box hΩ 0 T).1
  have mda : MemLp (fun z : wvS => φ z.1 z.2 • dc M j (fun _ => 1) z.2) 2
      (cylinder M.Ω T) := by
    refine mφ.of_le_mul (c := Ca) (wv_ms hΩ (P1.cf.smul cdas)) (mQ.mono fun z hz => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCa _ (sc hz.2)) (norm_nonneg _)
  have mV : MemLp (uncurry V) 2 (cylinder M.Ω T) := mGm.add ((md.sub mda).const_smul M.B)
  have mD : MemLp (uncurry D) 2 (cylinder M.Ω T) := by
    refine mV.of_le_mul (c := c₀⁻¹) (wv_ms hΩ cD) (mQ.mono fun z hz => ?_)
    have h1 : c₀ ≤ wt M (φ z.1) z.2 := hwt z.2 (sc hz.2) (φ z.1 z.2)
    refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_inv, Real.norm_of_nonneg (hc₀.le.trans h1)]
    exact inv_anti₀ hc₀ h1
  obtain ⟨φ', hφ', W1⟩ := wv_lim hΩ hp1.le hT P1 cD dD mφ mD mGm (mP.sub mh)
  obtain ⟨σ', hσ', W2⟩ := wv_lim hΩ hp1.le hT P2 P2.cg (fun t ht x hx => (hd t ht x hx).2) mσ
    mGs mGs (mP.neg.add mv)
  have h0 : ∀ {f g : ℝ → (ℝ^N) → ℝ} {Df : ℝ → (ℝ^N) → ℝ^N}, (∀ t < T, f t = g t) →
      IsWeakClass M.Ω T f Df →
      Tendsto (fun t => eLpNorm (f t - g 0) 2 (wvV M.Ω)) (𝓝[>] 0) (𝓝 0) :=
    fun {f g Df} hfg W => by
      have h1 := W.2.2.2.2.1 0 ⟨le_rfl, hT.le⟩
      rw [hfg 0 hT] at h1
      exact h1.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT))
  refine ⟨φ', m.val, σ', D, ⟨⟨?_, ?_, fun θ hθ ζ hζ => ?_, h0 hφ' W1, h0 hσ' W2⟩, W1, mm, mGm,
    W2⟩, fun t ht => ⟨hφ' t ht.2, hσ' t ht.2⟩⟩
  · filter_upwards [W1.2.2.1, W2.2.2.1, ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
    exact ⟨h1, wz_wg oΩ (fun x hx => (hd t ht' x hx).1) ((wv_ct P1.cg ht').mono sc), h2⟩
  · filter_upwards [mQ] with z hz
    rw [hφ' _ hz.1.2, hpot z.1 ⟨hz.1.1.le, hz.1.2⟩ z.2 (sc hz.2)]
    change _ = _ - M.χ * _
    rw [hS.hχ, zero_mul, sub_zero]
    rfl
  · have cg : ∀ {F G : wvS → ℝ}, (∀ᵐ z ∂cylinder M.Ω T, F z = G z) →
        Integrable F (cylinder M.Ω T) ∧ ∫ z, F z ∂cylinder M.Ω T = 0 →
        Integrable G (cylinder M.Ω T) ∧ ∫ z, G z ∂cylinder M.Ω T = 0 := fun h1 h2 =>
      ⟨h2.1.congr h1, (integral_congr_ae h1).symm.trans h2.2⟩
    refine and_assoc.1 ⟨cg ?_ (wv_var hΩ hp1.le hT P1 hθ hζ),
      cg ?_ (wv_var hΩ hp1.le hT P2 hθ hζ)⟩ <;> filter_upwards [mQ] with z hz <;>
    simp only [hφ' _ hz.1.2, hσ' _ hz.1.2, src, Model.flux, hS.hχ, zero_mul, add_zero, zero_smul,
      sub_zero]

end

end

end

section

/-! Boundedness of solutions and continuity of the phase up to the final time. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

/-- Continuous functions that agree a.e. on the cylinder agree up to the lateral boundary. -/
private theorem wx_ext (hO : IsOpen Ω) {a T : ℝ} (ha : 0 ≤ a) (haT : a < T) {f g : ℝ × (ℝ^N) → ℝ}
    (hf : ContinuousOn f (Ico a T ×ˢ closure Ω)) (hg : ContinuousOn g (Ico a T ×ˢ closure Ω))
    (h : ∀ᵐ z ∂cylinder Ω T, f z = g z) : EqOn f g (Ico a T ×ˢ closure Ω) := by
  have hs : Ioo a T ×ˢ Ω ⊆ Ico a T ×ˢ closure Ω := prod_mono Ioo_subset_Ico_self subset_closure
  refine Set.EqOn.of_subset_closure (s := Ioo a T ×ˢ Ω) ?_ hf hg hs ?_
  · refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_Ioo.prod hO) (hf.mono hs)
      (hg.mono hs)
    rw [cyl_eq'] at h
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono (Ioo_subset_Ioo_left ha) subset_rfl) h
  · rw [closure_prod_eq, closure_Ioo haT.ne]
    exact prod_mono Ico_subset_Icc_self subset_rfl

/-- A function continuous on `[0, t]` for all `t < T` is continuous on `[0, T)`. -/
private theorem wx_Ico {T : ℝ} {S : Set (ℝ^N)} {f : ℝ × (ℝ^N) → ℝ}
    (h : ∀ t ∈ Ioo 0 T, ContinuousOn f (Icc 0 t ×ˢ S)) : ContinuousOn f (Ico 0 T ×ˢ S) := by
  refine continuousOn_of_locally_continuousOn fun z hz => ?_
  obtain ⟨t, h1, h2⟩ := exists_between hz.1.2
  exact ⟨{w | w.1 < t}, isOpen_lt continuous_fst continuous_const, h1,
    (h t ⟨hz.1.1.trans_lt h1, h2⟩).mono fun w hw => ⟨⟨hw.1.1.1, hw.2.le⟩, hw.1.2⟩⟩

/-- A solution on `[0, T)` is bounded, and its phase is continuous up to the time `T`. -/
private theorem holder_up (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {T : ℝ}
    (hT : 0 < T) (hTM : T ≤ M.T) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N} (h : ∀ t ∈ Ioo 0 T, Sl p M ρΩ t u v φ φt m s) :
    (∃ K : ℝ, ∀ t ∈ Ico 0 T, ∀ x ∈ closure M.Ω, |φ t x| ≤ K ∧ |s.val t x| ≤ K) ∧
    ∃ φ' : ℝ → (ℝ^N) → ℝ, ContinuousOn (uncurry φ') (Icc 0 T ×ˢ closure M.Ω) ∧
      ∀ t < T, φ' t = φ t := by
  have hp1 : 1 < p := by linarith [N.cast_nonneg (α := ℝ)]
  have hO : IsOpen M.Ω := by
    rw [hS.hΩ.2.2.2.1]
    exact isOpen_lt hS.hΩ.2.2.1.continuous continuous_const
  have hc : IsCompact (closure M.Ω) := hS.hΩ.2.1.isCompact_closure
  have cφ := wx_Ico fun t ht => (h t ht).cφ
  have cs := wx_Ico fun t ht => (E1.props hS.hΩ hp1 ht.1 (h t ht).es).1
  have h0 (f : ℝ → (ℝ^N) → ℝ) (hf : ContinuousOn (uncurry f) (Ico 0 T ×ˢ closure M.Ω)) :
      MemLp (f 0) ⊤ (volume.restrict M.Ω) := by
    have hf0 : ContinuousOn (f 0) (closure M.Ω) :=
      hf.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop) fun x hx => ⟨⟨le_rfl, hT⟩, hx⟩
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf0
    exact memLp_top_of_bound ((hf0.mono subset_closure).aestronglyMeasurable hO.measurableSet) C
      ((ae_restrict_mem hO.measurableSet).mono fun x hx => hC x (subset_closure hx))
  have hle : cylinder M.Ω T ≤ cylinder M.Ω M.T :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hTM) le_rfl) le_rfl
  obtain ⟨f, μ, σ, Df, hw, he⟩ := weak_up M ρΩ hS hp hT hTM hu hv h
  obtain ⟨⟨K, hK⟩, hH⟩ := weak_solution_bounded_holder { M with T := T } ρΩ hS.hN hS.hΩ hT hS.hM
    hS.hB7 hS.hχ (hu.mono_measure hle) (hv.mono_measure hle) (h0 φ cφ) (h0 s.val cs)
  obtain ⟨C, β, hβ, -, hH⟩ := hH (T / 2) (by linarith) (by simpa using hT)
  obtain ⟨r, r', hr, hrC⟩ := hH _ _ _ _ _ _ hw
  have hin : ∀ᵐ z ∂cylinder M.Ω T, f z.1 z.2 = φ z.1 z.2 ∧ σ z.1 z.2 = s.val z.1 z.2 := by
    rw [cyl_eq']
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hO.measurableSet)] with z hz
    have := he z.1 ⟨hz.1.1.le, hz.1.2⟩
    exact ⟨congrFun this.1 _, congrFun this.2 _⟩
  have hb (g : ℝ → (ℝ^N) → ℝ) (hg : ContinuousOn (uncurry g) (Ico 0 T ×ˢ closure M.Ω))
      (hgK : ∀ᵐ z ∂cylinder M.Ω T, |g z.1 z.2| ≤ K) : ∀ t ∈ Ico 0 T, ∀ x ∈ closure M.Ω,
      |g t x| ≤ K := fun t ht x hx =>
    max_eq_right_iff.1 <| wx_ext hO le_rfl hT (f := fun z => max |uncurry g z| K)
      (g := fun _ => K) (hg.abs.sup continuousOn_const) continuousOn_const
      (hgK.mono fun _ => max_eq_right) (mk_mem_prod ht hx)
  refine ⟨⟨K, fun t ht x hx => ⟨hb φ cφ ?_ t ht x hx, hb s.val cs ?_ t ht x hx⟩⟩,
    fun t => if t < T then φ t else r t, ?_, fun t ht => ite_eq_left ht⟩
  · filter_upwards [hK _ _ _ _ _ _ hw, hin] with z h1 h2
    exact h2.1 ▸ h1.1
  · filter_upwards [hK _ _ _ _ _ _ hw, hin] with z h1 h2
    exact h2.2 ▸ h1.2
  have cr : ContinuousOn (uncurry r) (Icc (T / 2) T ×ˢ closure M.Ω) := by
    intro z hz
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (g := fun w => C * (‖w.2 - z.2‖ ^ β + |w.1 - z.1| ^ (β / 2))) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hrC _ hw.1 _ hz.1 _ hw.2 _ hz.2)
    · have : Continuous fun w : ℝ × (ℝ^N) => C * (‖w.2 - z.2‖ ^ β + |w.1 - z.1| ^ (β / 2)) := by
        fun_prop (disch := positivity)
      simpa [hβ.ne'] using (this.tendsto z).mono_left nhdsWithin_le_nhds
  have hE := wx_ext hO (by linarith) (by linarith) (f := uncurry φ) (g := uncurry r)
    (cφ.mono (prod_mono (Ico_subset_Ico_left (by linarith)) subset_rfl))
    (cr.mono (prod_mono Ico_subset_Icc_self subset_rfl))
    (by filter_upwards [hr, hin] with z h1 h2 using (h1.1.trans h2.1).symm)
  refine continuousOn_of_locally_continuousOn fun z hz => ?_
  obtain h1 | h1 := lt_or_ge z.1 T
  · refine ⟨{w | w.1 < T}, isOpen_lt continuous_fst continuous_const, h1,
      ContinuousOn.congr (f := uncurry φ)
      (cφ.mono fun w hw => ⟨⟨hw.1.1.1, hw.2⟩, hw.1.2⟩) fun w hw => ?_⟩
    exact congrFun (ite_eq_left hw.2) _
  · refine ⟨{w | T / 2 < w.1}, isOpen_lt continuous_const continuous_fst,
      (half_lt_self hT).trans_le h1,
      ContinuousOn.congr (f := uncurry r)
      (cr.mono fun w hw => ⟨⟨hw.2.le, hw.1.1.2⟩, hw.1.2⟩) fun w hw => ?_⟩
    by_cases h2 : w.1 < T
    · exact (congrFun (ite_eq_left h2) _).trans (hE ⟨⟨hw.2.le, h2⟩, hw.1.2⟩)
    · exact congrFun (ite_eq_right h2) _

end

section

/-! Solutions extend to the end of their interval. -/

variable {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {p : ℝ}

section

local notation "pp" => ENNReal.ofReal p
set_option quotPrecheck false in
local notation "cQ" Ω:max T:max => Icc (0 : ℝ) T ×ˢ closure Ω
local notation "nQ" f:max Ω:max T:max => eLpNorm (uncurry f) pp (cylinder Ω T)

variable {E : Type*} [NormedAddCommGroup E] {S T a : ℝ} {q : ℝ≥0∞} {f : ℝ × (ℝ^N) → E}
  {b : (ℝ^N) → ℝ} {y w : Fd N}

private theorem wy_bd (hST : S ≤ T) (hf : AEStronglyMeasurable f (cylinder Ω S)) {K : ℝ≥0∞}
    (h : ∀ᵐ z ∂cylinder Ω S, ‖f z‖ₑ ≤ K) :
    eLpNorm f q (cylinder Ω S) ≤ K * cylinder Ω T univ ^ q.toReal⁻¹ := by
  refine (eLpNorm_le_of_ae_eNorm_bound hf h).trans ?_
  rw [smul_eq_mul]
  gcongr
  exact cyl_mono Ω hST

private theorem wy_un (Ω : Set (ℝ^N)) (hT : 0 < T) : ∃ u : ℕ → ℝ, Monotone u ∧
    (∀ n, u n ∈ Ioo 0 T) ∧
    Tendsto u atTop (𝓝 T) ∧ Ioo 0 T ×ˢ Ω = ⋃ n, Ioo 0 (u n) ×ˢ Ω := by
  obtain ⟨u, hu, hm, hl⟩ := exists_seq_strictMono_tendsto' hT
  refine ⟨u, hu.monotone, hm, hl, Subset.antisymm (fun z hz => ?_) (iUnion_subset fun n =>
    prod_mono (Ioo_subset_Ioo_right (hm n).2.le) subset_rfl)⟩
  obtain ⟨n, hn⟩ := (hl.eventually (lt_mem_nhds hz.1.2)).exists
  exact mem_iUnion.2 ⟨n, ⟨hz.1.1, hn⟩, hz.2⟩

private theorem wy_ae (hT : 0 < T) {P : ℝ × (ℝ^N) → Prop}
    (h : ∀ t ∈ Ioo 0 T, ∀ᵐ z ∂cylinder Ω t, P z) : ∀ᵐ z ∂cylinder Ω T, P z := by
  obtain ⟨u, -, hm, -, hU⟩ := wy_un Ω hT
  rw [cyl_eq, hU, ae_restrict_iUnion_iff]
  exact fun n => cyl_eq Ω (u n) ▸ h _ (hm n)

private theorem wy_sup (hT : 0 < T) (hp : 0 < p) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ t ∈ Ioo 0 T, eLpNorm f pp (cylinder Ω t) ≤ K) :
    eLpNorm f pp (cylinder Ω T) ≠ ⊤ := by
  obtain ⟨u, hu, hm, -, hU⟩ := wy_un Ω hT
  have hf := fun n => aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hK (h _ (hm n)))
  have hf' : AEStronglyMeasurable f (cylinder Ω T) := by
    rw [cyl_eq, hU, aestronglyMeasurable_iUnion_iff]
    exact fun n => cyl_eq Ω (u n) ▸ hf n
  have key : ∀ μ : Measure (ℝ × ℝ^N), AEStronglyMeasurable f μ →
      (eLpNorm f pp μ ≤ K ↔ ∫⁻ z, ‖f z‖ₑ ^ p ∂μ ≤ K ^ p) := fun μ hμ => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hμ,
      ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_le_iff hp]
  refine ne_top_of_le_ne_top hK ((key _ hf').2 ?_)
  rw [cyl_eq, hU, setLIntegral_iUnion_of_directed]
  · exact iSup_le fun n => cyl_eq Ω (u n) ▸ (key _ (hf n)).1 (h _ (hm n))
  · exact Monotone.directed_le fun n k h => prod_mono (Ioo_subset_Ioo_right (hu h)) subset_rfl

private theorem wy_shift (Ω : Set (ℝ^N)) (ha : 0 ≤ a) (h : a + S ≤ T) : QuasiMeasurePreserving
    (fun z : ℝ × ℝ^N => (a + z.1, z.2)) (cylinder Ω S) (cylinder Ω T) := by
  have : (volume : Measure (ℝ × ℝ^N)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have e : (fun z : ℝ × ℝ^N => (a + z.1, z.2)) = ((a, 0) + ·) := by
    ext z <;> simp
  rw [cyl_eq, cyl_eq, e]
  refine (measurePreserving_add_left volume _).quasiMeasurePreserving.restrict fun z hz => ?_
  rw [← e]
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

private theorem wy_sb (ha : 0 ≤ a) (h : a + S ≤ T) (hf : MemLp f ⊤ (cylinder Ω T)) :
    eLpNorm (fun z => f (a + z.1, z.2)) q (cylinder Ω S) ≤
      eLpNorm f ⊤ (cylinder Ω T) * cylinder Ω T univ ^ q.toReal⁻¹ := by
  have h1 := wy_shift Ω ha h
  have h2 : ∀ᵐ z ∂cylinder Ω T, ‖f z‖ₑ ≤ eLpNorm f ⊤ (cylinder Ω T) := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  exact wy_bd (by linarith) (hf.aestronglyMeasurable.comp_quasiMeasurePreserving h1) (h1.ae h2)

private theorem wy_congr {P : Fd N → Prop} (h : E1P P p Ω ρ T y)
    (h1 : ∀ z ∈ cQ Ω T, y.val z.1 z.2 = w.val z.1 z.2 ∧ y.grad z.1 z.2 = w.grad z.1 z.2)
    (h2 : uncurry y.dt =ᵐ[cylinder Ω T] uncurry w.dt)
    (h3 : uncurry y.hess =ᵐ[cylinder Ω T] uncurry w.hess) : E1P P p Ω ρ T w := by
  obtain ⟨hd, hh, a, ha, hv, hg, hn⟩ := h
  refine ⟨hd.congr h2, hh.congr h3, a, ha, hv.congr_right fun z hz => (h1 z hz).1,
    hg.congr_right fun z hz => (h1 z hz).2, hn.congr fun k => congrArg₂ (· + ·)
      (eLpNorm_congr_ae (h2.mono fun z hz => ?_)) (eLpNorm_congr_ae (h3.mono fun z hz => ?_))⟩
  · exact congrArg (1 * (a k).dt z.1 z.2 + -1 * ·) hz
  · exact congrArg ((1 : ℝ) • (a k).hess z.1 z.2 + (-1 : ℝ) • ·) hz

private theorem wy_p (hp : (N : ℝ) + 2 < p) : 2 < p ∧ 1 < p ∧ 1 ≤ pp := by
  have : 2 < p := by linarith [N.cast_nonneg (α := ℝ)]
  exact ⟨this, by linarith, by simpa using (by linarith : 1 ≤ p)⟩

private theorem wy_abs {X K : ℝ≥0∞} (hX : X ≠ ⊤) (h : X ≤ (4⁻¹ + 4⁻¹) * X + K) : X ≤ 2 * K := by
  have h4 : (4⁻¹ + 4⁻¹ : ℝ≥0∞) = 2⁻¹ := by
    refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  rw [h4, mul_comm, ← div_eq_mul_inv] at h
  nth_rw 1 [← ENNReal.add_halves X] at h
  rw [← ENNReal.mul_div_cancel (a := 2) (b := X) two_ne_zero ENNReal.ofNat_ne_top]
  gcongr
  exact (ENNReal.add_le_add_iff_left (ENNReal.div_ne_top hX two_ne_zero)).1 h

private theorem wy_zero [NormedSpace ℝ E] {f g : ℝ → (ℝ^N) → E}
    (hq : q ≠ 0) {μ : Measure (ℝ × ℝ^N)}
    (h : eLpNorm (uncurry fun t x => (1 : ℝ) • f t x + (-1 : ℝ) • g t x) q μ = 0) :
    uncurry f =ᵐ[μ] uncurry g := by
  filter_upwards [(eLpNorm_eq_zero_iff hq).1 h] with z hz
  simpa [uncurry, ← sub_eq_add_neg, sub_eq_zero] using hz

private theorem wy_dif [NormedSpace ℝ E] {f g : ℝ → (ℝ^N) → E}
    (hq : 1 ≤ q) (h : S ≤ T) : eLpNorm (uncurry f) q (cylinder Ω S) ≤
    eLpNorm (uncurry fun t x => (1 : ℝ) • f t x + (-1 : ℝ) • g t x) q (cylinder Ω S) +
      eLpNorm (uncurry g) q (cylinder Ω T) := by
  refine (eLpNorm_congr_ae (ae_of_all _ fun z => ?_)).le.trans ((eLpNorm_add_le hq).trans
    (add_le_add_right (eLpNorm_mono_measure _ (cyl_mono Ω h)) _))
  simp [uncurry]

variable (hΩ : IsC2Domain Ω ρ)

include hΩ

private theorem wy_meas : MeasurableSet Ω :=
  (om_open hΩ).measurableSet

private theorem wy_mem (T : ℝ) :
    ∀ᵐ z ∂cylinder Ω T, z ∈ Ioo 0 T ×ˢ Ω ∧ z ∈ cQ Ω T := by
  rw [cyl_eq]
  exact (ae_restrict_mem (measurableSet_Ioo.prod (wy_meas hΩ))).mono fun z hz =>
    ⟨hz, Ioo_subset_Icc_self hz.1, subset_closure hz.2⟩

private theorem wy_cpt (T : ℝ) : IsCompact (cQ Ω T) :=
  isCompact_Icc.prod hΩ.2.1.isCompact_closure

private theorem wy_bmem (hT : 0 < T) {K : ℝ}
    (h : ∀ t ∈ Ioo 0 T, ContinuousOn f (cQ Ω t))
    (hb : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, ‖f (t, x)‖ ≤ K) : MemLp f ⊤ (cylinder Ω T) := by
  obtain ⟨u, -, hm, -, hU⟩ := wy_un Ω hT
  refine memLp_top_of_bound ?_ K ((wy_mem hΩ T).mono fun z hz =>
    hb z.1 ⟨hz.1.1.1.le, hz.1.1.2⟩ z.2 hz.2.2)
  rw [cyl_eq, hU, aestronglyMeasurable_iUnion_iff]
  exact fun n => cyl_eq Ω (u n) ▸ (wz_cyl hΩ le_rfl (h _ (hm n)) ⊤).aestronglyMeasurable

/-- the defect of `y` in the linear equation -/
private noncomputable def wyF (b : (ℝ^N) → ℝ) (y : Fd N) (t : ℝ) (x : ℝ^N) : ℝ :=
  y.dt t x - b x * tr (y.hess t x)

private theorem wy_F (hb : ContinuousOn b (closure Ω)) (h : Nm p Ω T y ≠ ⊤) :
    nQ (wyF b y) Ω T ≠ ⊤ :=
  have h := ENNReal.add_ne_top.1 h
  (MemLp.sub h.1.lt_top ((wz_cyl hΩ le_rfl (hb.comp continuousOn_snd fun _ hz => hz.2) ⊤).mul
    (wt_tr h.2.lt_top))).ne

private theorem wy_nm (hp1 : 1 < p) (hT : 0 < T) (h : E1 p Ω ρ T y) :
    Nm p Ω T y ≠ ⊤ :=
  have h := (h.props hΩ hp1 hT).2.2.2.2
  ENNReal.add_ne_top.2 ⟨h.1.ne, h.2.1.ne⟩

private theorem wy_uniq (hp2 : 2 < p) (hS : 0 < S) {Y : Fd N}
    (hb0 : ∀ x ∈ closure Ω, 0 < b x) (hw : E1 p Ω ρ S w)
    (hw0 : ∀ x ∈ closure Ω, w.val 0 x = 0 ∧ w.grad 0 x = 0) (hY : E10 p Ω ρ S Y)
    (h : ∀ᵐ z ∂cylinder Ω S, Y.dt z.1 z.2 = b z.2 * tr (Y.hess z.1 z.2) + wyF b w z.1 z.2) :
    uncurry w.dt =ᵐ[cylinder Ω S] uncurry Y.dt ∧ uncurry w.hess =ᵐ[cylinder Ω S] uncurry Y.hess ∧
      ∀ z ∈ cQ Ω S, w.val z.1 z.2 = Y.val z.1 z.2 ∧ w.grad z.1 z.2 = Y.grad z.1 z.2 := by
  have hp1 : 1 ≤ p := by linarith
  have hq : pp ≠ 0 := by simpa using by linarith
  obtain ⟨hY1, hY0⟩ := (E1.ops hΩ hp1 hS (z := Y)).1 hY
  obtain ⟨hn, hv⟩ := lin_unique hΩ hp2 hS ((E1.ops hΩ hp1 hS).2.1 hw hY1 1 (-1))
    (fun x hx => by simp [Fd.lin, hw0 x hx, hY0 x hx]) (fun x hx => hb0 x (subset_closure hx))
    (h.mono fun z h => by
      simp only [Fd.lin, wj_tr, h, wyF]
      ring)
  obtain ⟨n1, n2⟩ := add_eq_zero.1 hn
  refine ⟨wy_zero hq n1, wy_zero hq n2, fun z hz => ?_⟩
  simpa [Fd.lin, ← sub_eq_add_neg, sub_eq_zero] using hv _ hz.1 _ hz.2

/-- all fields of `f` and `g` agree at the time `t` -/
private def wyEq (f g : Fd N) (t : ℝ) : Prop :=
  f.val t = g.val t ∧ f.dt t = g.dt t ∧ f.grad t = g.grad t ∧ f.hess t = g.hess t

private theorem wy_close (hN : N = 2 ∨ N = 3) (hp : (N : ℝ) + 2 < p)
    (hb : ContinuousOn b (closure Ω)) (hb0 : ∀ x ∈ closure Ω, 0 < b x) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (T : ℝ) (y : Fd N) (C₁ C₂ : ℝ≥0∞) (η₁ : ℝ),
      C₁ ≠ ⊤ → C₂ ≠ ⊤ → 0 < T → 0 < η₁ →
      (∀ t ∈ Ioo 0 T, E1 p Ω ρ t y) →
      (∀ a S, 0 ≤ a → T - η₁ ≤ a → 0 < S → a + S < T → nQ (wyF b (y.shift a)) Ω S ≤
        δ * nQ (y.shift a).hess Ω S + C₂ * nQ (y.shift a).grad Ω S + C₁) →
      ∃ y', E1 p Ω ρ T y' ∧ ∀ t < T, wyEq y' y t := by
  obtain ⟨hp2, hp1, hq1⟩ := wy_p hp
  obtain ⟨τ₀, C, hτ, hτ1, HL⟩ := lin_solve hN hΩ hp hb hb0
  obtain ⟨Ce, κ, hκ, HE⟩ := emb_zero hN hΩ hp
  obtain ⟨δ, hδ, hδC⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.coe_ne_top (r := C))
    (by simp : (4⁻¹ : ℝ≥0∞) ≠ 0)
  refine ⟨δ, hδ, fun T y C₁ C₂ η₁ hC₁ hC₂ hT hη₁ hy hF => ?_⟩
  have := cyl_fin hΩ 1
  set V := cylinder Ω 1 univ ^ (pp).toReal⁻¹
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have B : ∀ c : ℝ, 0 < c → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ c := fun c hc =>
    nhdsWithin_le_nhds (Iic_mem_nhds hc)
  have h0 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
    (Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto)
    (Or.inr (by finiteness : (C * C₂ * (Ce * V) : ℝ≥0∞) ≠ ⊤))
  rw [Real.zero_rpow hκ.ne', ENNReal.ofReal_zero, mul_zero] at h0
  obtain ⟨η, hηs, hη : 0 < η, hητ, hηT, hηη⟩ := (((h0.mono_left nhdsWithin_le_nhds).eventually
    (ge_mem_nhds (by simp : (0 : ℝ≥0∞) < 4⁻¹))).and (eventually_mem_nhdsWithin.and ((B τ₀ hτ).and
      ((B (T / 3) (by positivity)).and (B η₁ hη₁))))).exists
  obtain ⟨a, rfl⟩ : ∃ a, T = a + η := ⟨T - η, by ring⟩
  have ha : 0 < a := by linarith
  have ha' : a ∈ Ioo 0 (a + η) := ⟨ha, by linarith⟩
  set R := y.ext a with hR'
  have hR : E1 p Ω ρ η R := (E1.ops hΩ hp1.le ha (z := y)).2.2.2.2.2.2 (hy a ha') η hη
    (by linarith)
  set w := (y.shift a).dif R with hw'
  have hw : ∀ S ∈ Ioo 0 η, E1 p Ω ρ S w := fun S hS => by
    have hS' : a + S ∈ Ioo 0 (a + η) := ⟨by linarith [hS.1], by linarith [hS.2]⟩
    exact (E1.ops hΩ hp1.le hS.1).2.1
      ((E1.ops hΩ hp1.le hS'.1 (z := y)).2.2.2.2.2.1 (hy _ hS') a S ha.le hS.1 le_rfl)
      ((E1.ops hΩ hp1.le hη (z := y)).2.2.2.1 hR S hS.1 hS.2.le) 1 (-1)
  have hw0 : ∀ x ∈ closure Ω, w.val 0 x = 0 ∧ w.grad 0 x = 0 := fun x _ => by
    simp only [hw', hR', Fd.dif, Fd.lin, Fd.shift, Fd.ext, add_zero, mul_zero, sub_zero]
    exact ⟨by ring, by module⟩
  set K : ℝ≥0∞ := δ * nQ R.hess Ω η + C₂ * nQ R.grad Ω η + C₁ +
    nQ (wyF b R) Ω η with hK
  have hKt : K ≠ ⊤ := by
    have h1 := (wz_cyl hΩ le_rfl (hR.props hΩ hp1 hη).2.1 pp).ne
    have h2 := wy_nm hΩ hp1 hη hR
    have h3 := wy_F hΩ hb h2
    have h4 := (ENNReal.add_ne_top.1 h2).2
    finiteness
  have hbd : ∀ S ∈ Ioo 0 η, Nm p Ω S w ≤ 2 * (C * K) := fun S hS => by
    have hX := wy_nm hΩ hp1 hS.1 (hw S hS)
    obtain ⟨Y, hY, hYe, hYn⟩ := HL S hS.1 (hS.2.le.trans hητ) _ (wy_F hΩ hb hX).lt_top
    obtain ⟨e1, e2, e3⟩ := wy_uniq hΩ hp2 hS.1 hb0 (hw S hS) hw0 hY hYe
    have hS1 : S ≤ 1 := hS.2.le.trans (hητ.trans hτ1)
    have hNm : Nm p Ω S w = Nm p Ω S Y :=
      congrArg₂ (· + ·) (eLpNorm_congr_ae e1) (eLpNorm_congr_ae e2)
    have hgr : nQ w.grad Ω S ≤ Ce * ENNReal.ofReal (η ^ κ) * Nm p Ω S w * V := by
      refine wy_bd hS1 (wz_cyl hΩ le_rfl
        ((hw S hS).props hΩ hp1 hS.1).2.1 ⊤).aestronglyMeasurable ?_
      filter_upwards [wy_mem hΩ S] with z ⟨_, hz⟩
      have h2 := HE S hS.1 hS1 Y hY z.1 hz.1 z.2 hz.2
      rw [← hNm, ← (e3 z hz).2] at h2
      refine (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (abs_nonneg _))).trans (h2.trans ?_))
      gcongr
      exacts [hS.1.le, hS.2.le]
    have hfb : nQ (wyF b w) Ω S ≤
        (δ + C₂ * (Ce * V * ENNReal.ofReal (η ^ κ))) * Nm p Ω S w + K := by
      have h1 : uncurry (wyF b w) = uncurry (wyF b (y.shift a)) - uncurry (wyF b R) := by
        ext z
        simp only [uncurry, wyF, hw', Fd.dif, Fd.lin, wj_tr, Pi.sub_apply]
        ring
      have h3 : nQ (y.shift a).hess Ω S ≤ _ :=
        (wy_dif hq1 hS.2.le (g := R.hess)).trans (add_le_add_left (c := Nm p Ω S w) le_add_self _)
      have h4 : nQ (y.shift a).grad Ω S ≤ _ :=
        (wy_dif hq1 hS.2.le (g := R.grad)).trans (add_le_add_left hgr _)
      rw [h1]
      refine (eLpNorm_sub_le hq1).trans ((add_le_add ((hF a S ha.le (by linarith) hS.1
        (by linarith [hS.2])).trans (add_le_add_left (add_le_add (mul_le_mul_right h3 _)
          (mul_le_mul_right h4 _)) _)) (eLpNorm_mono_measure _ (cyl_mono Ω hS.2.le))).trans
            (le_of_eq ?_))
      rw [hK]
      ring
    refine wy_abs hX (((hNm ▸ hYn).trans (mul_le_mul_right hfb _)).trans ?_)
    rw [mul_add, ← mul_assoc]
    gcongr
    rw [mul_add]
    exact add_le_add (mul_comm (C : ℝ≥0∞) δ ▸ hδC.le) (le_trans (le_of_eq (by ring)) hηs)
  have hfin : 2 * (C * K) ≠ ⊤ := by finiteness
  have hwn : Nm p Ω η w ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨wy_sup hη (by linarith) hfin fun S hS => le_self_add.trans (hbd S hS),
      wy_sup hη (by linarith) hfin fun S hS => le_add_self.trans (hbd S hS)⟩
  obtain ⟨Y, hY, hYe, -⟩ := HL η hη hητ _ (wy_F hΩ hb hwn).lt_top
  have hu := fun S (hS : S ∈ Ioo 0 η) => wy_uniq hΩ hp2 hS.1 hb0 (hw S hS) hw0
    ((E1.ops hΩ hp1.le hη (z := y)).2.2.2.2.1 hY S hS.1 hS.2.le) (ae_mono (cyl_mono Ω hS.2.le) hYe)
  have hY' : E10 p Ω ρ η (Fd.glue η w (Y.shift η)) := by
    have k := (wy_ae hη fun S hS => (hu S hS).1.and (hu S hS).2.1).and (wy_mem hΩ η)
    refine wy_congr hY (fun z hz => ?_) (k.mono fun z h => ?_) (k.mono fun z h => ?_)
    · rcases hz.1.2.lt_or_eq with h | h
      · obtain ⟨e1, e2⟩ := (hu ((z.1 + η) / 2) ⟨by linarith [hz.1.1], by linarith⟩).2.2 z
          ⟨⟨hz.1.1, by linarith⟩, hz.2⟩
        simp [Fd.glue, h, e1, e2]
      · simp [Fd.glue, Fd.shift, h]
    · simpa [uncurry, Fd.glue, h.2.1.1.2] using h.1.1.symm
    · simpa [uncurry, Fd.glue, h.2.1.1.2] using h.1.2.symm
  refine ⟨_, E1.glue hΩ hp1.le ha hη (by linarith) (hy a ha') hY', fun t ht => ?_⟩
  rcases lt_or_ge t a with h | h
  · simp [wyEq, Fd.glue, h]
  · simp only [wyEq, Fd.glue, h.not_gt, (by linarith : t - a < η), ite_true, ite_false, Fd.add,
      Fd.lin, hw', Fd.dif, Fd.shift, add_sub_cancel]
    exact ⟨by ext; ring, by ext; ring, by ext1; module, by ext1; module⟩

omit hΩ

variable {M : Model N} {j : (ℝ^N) → ℝ^N} {C T : ℝ} {u v φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N}

set_option quotPrecheck false in
local notation "qM" T:max => Icc (0 : ℝ) T ×ˢ closure M.Ω
local notation "vM" => Measure.restrict volume M.Ω
local notation "cM" T:max => cylinder M.Ω T
local notation "cO" f:max T:max => ContinuousOn (uncurry f) (qM T)

private theorem wy_swap {f g : ℝ × (ℝ^N) → ℝ} (hf : AEStronglyMeasurable f (cylinder Ω T))
    (hg : AEStronglyMeasurable g (cylinder Ω T)) (h : ∀ᵐ x ∂volume.restrict Ω,
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), f (t, x) = g (t, x)) : f =ᵐ[cylinder Ω T] g := by
  have h1 : ∫⁻ z, ‖(f - g) z‖ₑ ∂cylinder Ω T = 0 := (lintegral_prod_symm _ (hf.sub hg).eNorm).trans
    ((lintegral_congr_ae (g := 0) (h.mono fun x hx => (lintegral_congr_ae (g := 0)
      (hx.mono fun t ht => by simp [ht])).trans (by simp))).trans (by simp))
  exact ((lintegral_eq_zero_iff' (hf.sub hg).eNorm).1 h1).mono fun z hz => by
    simpa [sub_eq_zero] using hz

private theorem wy_J (hK : Kr M j C) (hΩ : IsC2Domain M.Ω ρ) {x : ℝ^N} (hx : x ∈ closure M.Ω) :
    IntegrableOn (fun y => M.J (x - y)) M.Ω := by
  obtain ⟨R, hR⟩ := hΩ.2.1.subset_closedBall 0
  refine (((integrable_indicator_iff measurableSet_closedBall).2 (hK.locJ.integrableOn_isCompact
    (isCompact_closedBall 0 (R + R)))).comp_sub_left x).integrableOn.congr_fun
      (fun y hy => ?_) (wy_meas hΩ)
  exact indicator_of_mem (mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (add_le_add
    (mem_closedBall_zero_iff.1 (closure_minimal hR Metric.isClosed_closedBall hx))
      (mem_closedBall_zero_iff.1 (hR hy))))) _

private theorem wy_cc (hK : Kr M j C) (hΩ : IsC2Domain M.Ω ρ) (hφ : cO φ T) {x : ℝ^N}
    (hx : x ∈ closure M.Ω) : ContinuousOn (fun t => M.convolve (φ t) x) (Icc 0 T) := by
  have hm := ae_restrict_mem (μ := volume) (wy_meas hΩ)
  have hJ := wy_J hK hΩ hx
  obtain ⟨B, hB⟩ := (wy_cpt hΩ T).exists_bound_of_continuousOn hφ
  refine fun t ht => continuousWithinAt_of_dominated (bound := fun y => |M.J (x - y)| * B)
    (eventually_mem_nhdsWithin.mono fun r hr => hJ.aestronglyMeasurable.mul
      (wz_slice hΩ (wz_sc hφ hr) ⊤).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun r hr => hm.mono fun y hy => ?_) (hJ.abs.mul_const _)
    (hm.mono fun y hy => continuousWithinAt_const.mul (ContinuousOn.comp hφ
      (f := fun t => (t, y)) (by fun_prop) (fun t ht => ⟨ht, subset_closure hy⟩) t ht))
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB (r, y) ⟨hr, subset_closure hy⟩)
    (norm_nonneg _))

private theorem wy_der (hT : 0 < T) {f g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 T)
    (h : ∀ t ∈ Icc 0 T, f t - f 0 = ∫ r in 0..t, g r) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt f (g t) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae hi.ae_hasDerivAt_integral] with t ht h1
  rw [uIcc_of_le hT.le] at h1
  refine ((h1 (Ioo_subset_Icc_self ht) 0 ⟨le_rfl, hT.le⟩).const_add (f 0)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr => ?_)
  simp only [← h r (Ioo_subset_Icc_self hr), add_sub_cancel]

private theorem wy_a (hS : Std M ρ) (hK : Kr M j C) : Continuous M.kernelMass :=
  continuous_iff_continuousAt.2 fun x => ((hS.coer hK).1 x).continuousAt

private theorem wy_wt (hS : Std M ρ) (hK : Kr M j C) (hφ : cO φ T) :
    ContinuousOn (fun z : ℝ × ℝ^N => wt M (φ z.1) z.2) (qM T) :=
  (continuousOn_const.mul ((hS.hB2.continuous_iteratedDeriv 2 (by norm_num)).comp_continuousOn
    hφ)).add (continuousOn_const.mul ((wy_a hS hK).comp_continuousOn continuousOn_snd))

private theorem wy_src (hS : Std M ρ) (hu : MemLp (uncurry u) ⊤ (cM M.T)) (hT : T ≤ M.T)
    (hφ : AEStronglyMeasurable (uncurry φ) (cM T)) (hm : MemLp (uncurry m.val) ⊤ (cM T))
    (hs : MemLp (uncurry s.val) ⊤ (cM T)) : MemLp (uncurry (src M u φ m s)) ⊤ (cM T) := by
  obtain ⟨Cp, hCp⟩ := hS.hB7
  obtain ⟨-, -, -, -, -, -, -, Ch, hCh⟩ := hS.hM
  exact ((memLp_top_of_bound (hS.hB34.1.continuous.comp_aestronglyMeasurable hφ) Cp
    (ae_of_all _ fun _ => hCp _)).mul (hs.sub hm)).sub ((memLp_top_of_bound
      (hS.hB34.2.continuous.comp_aestronglyMeasurable hφ) Ch (ae_of_all _ fun _ => hCh _)).mul
        (hu.mono_measure (cyl_mono _ hT)))

private theorem wy_meq (hS : Std M ρ) (hp1 : 1 < p) (hK : Kr M j C) (hT : 0 < T)
    (hs : MemLp (uncurry (src M u φ m s)) ⊤ (cM T)) (h : Sl p M ρ T u v φ φt m s) :
    ∀ᵐ z ∂cM T, m.dt z.1 z.2 =
      wt M (φ z.1) z.2 * (tr (m.hess z.1 z.2) + src M u φ m s z.1 z.2) -
        M.B * (jd M j (m.grad z.1) z.2 + M.convolve (src M u φ m s z.1) z.2) := by
  have hΩ := hS.hΩ
  have := cyl_fin hΩ T
  have L1 : ∀ {g : ℝ × (ℝ^N) → ℝ}, MemLp g pp (cM T) → Integrable g (cM T) := fun h =>
    memLp_one_iff_integrable.1 (h.mono_exponent (by simpa using hp1.le))
  obtain ⟨-, c2, -, -, -, c6, c7, -⟩ := h.em.props hΩ hp1 hT
  have : Nonempty (Icc 0 T) := ⟨0, le_rfl, hT.le⟩
  have hsm : MemLp _ pp _ := hs.mono_exponent le_top
  set d : ℝ → (ℝ^N) → ℝ := fun t x => jd M j (m.grad t) x + M.convolve (src M u φ m s t) x
  have yd : MemLp (uncurry d) pp (cM T) :=
    (hK.yj p T _ hp1.le (wz_cyl hΩ le_rfl c2 _)).1.add (hK.yJ p T _ hp1.le hsm).1
  have hi : ∀ᵐ x ∂vM, ∀ t ∈ Icc 0 T, φ t x - φ 0 x =
      ∫ r in 0..t, (tr (m.hess r x) + src M u φ m s r x) := by
    filter_upwards [h.incr, wt_slice h.eqφ] with x h1 h2 t ht
    rw [(h1 0 t le_rfl ht.1 ht.2).2, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) h2)
  have Q := fun t (ht : t ∈ Icc 0 T) => wt_conv (d := fun t => jd M j (m.grad t))
    hK.locJ hΩ.2.1 (wy_meas hΩ) hT
    (L1 (wz_cyl hΩ le_rfl (h.cφ.comp (f := fun z => (0, z.2)) (by fun_prop) fun z hz =>
      ⟨⟨le_rfl, hT.le⟩, hz.2⟩) _))
      (L1 (g := uncurry fun t x => tr (m.hess t x)) (wt_tr c6)) (L1 hsm) hi
        (hK.green p T ρ m hΩ hp1.le hT h.em) ht
  have e1 : uncurry m.dt =ᵐ[cM T] fun z => wt M (φ z.1) z.2 * φt z.1 z.2 - M.B * d z.1 z.2 := by
    refine wy_swap h.em.1 (((wz_cyl hΩ le_rfl (wy_wt hS hK h.cφ) ⊤).aestronglyMeasurable.mul
      h.mt.aestronglyMeasurable).sub (yd.aestronglyMeasurable.const_mul _)) ?_
    filter_upwards [c7, h.incr, ae_all_iff.2 fun n => Q _ (TopologicalSpace.denseSeq (Icc 0 T) n).2,
      (L1 yd).prod_left_ae, ae_restrict_mem (wy_meas hΩ)] with x h1 h2 h3 h4 hx
    replace h4 : IntervalIntegrable (d · x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 h4
    have h6 : ContinuousOn (fun t => ∫ r in 0..t, d r x) (Icc 0 T) := by
      simpa only [uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval' h4 left_mem_uIcc
    have h5 := congrFun ((TopologicalSpace.denseRange_denseSeq (Icc 0 T)).equalizer
      (continuousOn_iff_continuous_domRestrict.1 ((wy_cc hK hΩ h.cφ (subset_closure hx)).sub
        (continuousOn_const (c := M.convolve (φ 0) x))))
      (continuousOn_iff_continuous_domRestrict.1 h6) (funext h3))
    filter_upwards [wy_der hT (f := (m.val · x)) (h1 0 T le_rfl hT.le le_rfl).1
        fun t ht => (h1 0 t le_rfl ht.1 ht.2).2,
      wy_der hT (f := (φ · x)) (h2 0 T le_rfl hT.le le_rfl).1
        fun t ht => (h2 0 t le_rfl ht.1 ht.2).2,
      wy_der hT (f := fun t => M.convolve (φ t) x) h4 fun t ht => h5 ⟨t, ht⟩,
      ae_restrict_mem measurableSet_Ioo] with t g1 g2 g3 ht
    have k : HasDerivAt (deriv M.F) (iteratedDeriv 2 M.F (φ t x)) (φ t x) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (hS.hB2.differentiable_iteratedDeriv 1 (by norm_num) (φ t x)).hasDerivAt
    refine (g1.unique (((((k.comp (h := (φ · x)) t g2).const_mul M.A).add
      (g2.const_mul (M.B * M.kernelMass x))).sub (g3.const_mul M.B)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr =>
          h.pot r (Ioo_subset_Icc_self hr) x (subset_closure hx)))).trans ?_
    simp only [wt]
    ring
  filter_upwards [e1, h.eqφ] with z h1 h2
  rw [← h2]
  exact h1

private theorem wy_pot (hS : Std M ρ) (hK : Kr M j C) (hφ : cO φ T) :
    (∃ B, ∀ z ∈ qM T, |pot M (φ z.1) z.2| ≤ B) ∧
      ∀ x ∈ closure M.Ω, ContinuousOn (fun t => pot M (φ t) x) (Icc 0 T) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ^N => M.A * deriv M.F (φ z.1 z.2) +
      M.B * M.kernelMass z.2 * φ z.1 z.2) (qM T) :=
    (continuousOn_const.mul ((hS.hB2.continuous_deriv (by norm_num)).comp_continuousOn hφ)).add
      ((continuousOn_const.mul ((wy_a hS hK).comp_continuousOn continuousOn_snd)).mul hφ)
  obtain ⟨B1, hB1⟩ := (wy_cpt hS.hΩ T).exists_bound_of_continuousOn h1
  obtain ⟨B2, hB2⟩ := (wy_cpt hS.hΩ T).exists_bound_of_continuousOn hφ
  refine ⟨⟨B1 + |M.B| * (C * B2), fun z hz => (abs_sub _ _).trans
    (add_le_add (hB1 z hz) ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))))⟩,
    fun x hx => (h1.comp (f := fun t => (t, x)) (by fun_prop) fun t ht => ⟨ht, hx⟩).sub
      (continuousOn_const.mul (wy_cc hK hS.hΩ hφ hx))⟩
  exact ((hK.der (φ z.1) B2 (wz_slice hS.hΩ (wz_sc hφ hz.1) ⊤).aestronglyMeasurable
    ((ae_restrict_mem (wy_meas hS.hΩ)).mono fun y hy =>
      hB2 (z.1, y) ⟨hz.1, subset_closure hy⟩)).2.2 z.2 hz.2).1

private theorem wy_lim (hT : 0 < T) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (h : ∀ t ∈ Ico 0 T, f t = g t) : ∀ t ∈ Icc 0 T, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Ico_subset_Icc_self (closure_Ico hT.ne).ge

private theorem sl_close (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {T : ℝ}
    (hT : 0 < T) (hTM : T ≤ M.T) {u v : ℝ → (ℝ^N) → ℝ}
    (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T)) (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T))
    {φ φt : ℝ → (ℝ^N) → ℝ} {m s : Fd N} (h : ∀ t ∈ Ioo 0 T, Sl p M ρΩ t u v φ φt m s) :
    ∃ (φ' φt' : ℝ → (ℝ^N) → ℝ) (m' s' : Fd N), Sl p M ρΩ T u v φ' φt' m' s' ∧
      ∀ t < T, φ' t = φ t ∧ φt' t = φt t ∧ m'.val t = m.val t ∧
        m'.dt t = m.dt t ∧ m'.grad t = m.grad t ∧ m'.hess t = m.hess t ∧ s'.val t = s.val t ∧
        s'.dt t = s.dt t ∧ s'.grad t = s.grad t ∧ s'.hess t = s.hess t := by
  obtain ⟨-, hp1, hq1⟩ := wy_p hp
  have hΩ := hS.hΩ
  have := cyl_fin hΩ T
  obtain ⟨j, C, hK⟩ := exists_kr M ρΩ hS
  obtain ⟨⟨K, hKb⟩, φ', hφ, hφe⟩ := holder_up M ρΩ hS hp hT hTM hu hv h
  obtain ⟨⟨B, hB⟩, hpc⟩ := wy_pot hS hK hφ
  have hpot : ∀ t ∈ Ico 0 T, ∀ x ∈ closure M.Ω, m.val t x = pot M (φ' t) x := fun t ht x hx => by
    rw [hφe t ht.2]
    exact (h ((t + T) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩).pot t
      ⟨ht.1, by linarith [ht.2]⟩ x hx
  have hm := wy_bmem hΩ hT (f := uncurry m.val) (K := B)
    (fun t ht => ((h t ht).em.props hΩ hp1 ht.1).1) fun t ht x hx =>
      (congrArg abs (hpot t ht x hx)).trans_le (hB (t, x) ⟨⟨ht.1, ht.2.le⟩, hx⟩)
  have hs := wy_bmem hΩ hT (f := uncurry s.val) (K := K)
    (fun t ht => ((h t ht).es.props hΩ hp1 ht.1).1) fun t ht x hx => (hKb t ht x hx).2
  have hφm : AEStronglyMeasurable (uncurry φ) (cylinder M.Ω T) :=
    (wz_cyl hΩ le_rfl hφ ⊤).aestronglyMeasurable.congr
      ((wy_mem hΩ T).mono fun z hz => congrFun (hφe z.1 hz.1.1.2) z.2)
  have hsr := wy_src hS hu hTM hφm hm hs
  set V := cylinder M.Ω T univ ^ (pp : ℝ≥0∞).toReal⁻¹
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  obtain ⟨m', hm', hme⟩ : ∃ m', E1 p M.Ω ρΩ T m' ∧ ∀ t < T, wyEq m' m t := by
    have hwc := wy_wt hS hK hφ
    have hWm := wz_cyl hΩ le_rfl hwc ⊤
    have hWs : MemLp _ ⊤ _ := hWm.mul hsr
    obtain ⟨-, -, c₀, hc₀, hc⟩ := hS.coer hK
    have hbc : ContinuousOn (wt M (φ' T)) (closure M.Ω) :=
      hwc.comp (f := fun x => (T, x)) (by fun_prop) fun x hx => ⟨⟨hT.le, le_rfl⟩, hx⟩
    obtain ⟨δ, hδ, H⟩ := wy_close hΩ hS.hN hp hbc fun x hx => hc₀.trans_le (hc x hx _)
    obtain ⟨η₁, hη₁, hη⟩ := Metric.uniformContinuousOn_iff_le.1
      ((wy_cpt hΩ T).uniformContinuousOn_of_continuous hwc) (δ / (N + 1)) (by positivity)
    refine H T m _ (‖M.B‖ₑ * ENNReal.ofReal C) η₁ (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hWs.ne hV, ENNReal.mul_ne_top (by finiteness : ‖M.B‖ₑ ≠ ⊤)
        (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) (ENNReal.mul_ne_top hsr.ne hV))⟩)
      (by finiteness) hT hη₁ (fun t ht => (h t ht).em) fun a S ha haη hS0 haS => ?_
    have hT' : a + S ∈ Ioo 0 T := ⟨by linarith, haS⟩
    obtain ⟨-, c2, -, -, -, c6, -⟩ := ((E1.ops hΩ hp1.le hT'.1 (z := m)).2.2.2.2.2.1
      (h _ hT').em a S ha hS0 le_rfl).props hΩ hp1 hS0
    set g := fun t => src M u φ m s (a + t)
    have g3 : nQ g M.Ω S ≤ _ := wy_sb ha haS.le hsr
    obtain ⟨-, y2⟩ := hK.yJ p S g hp1.le (g3.trans_lt (ENNReal.mul_lt_top hsr hV.lt_top))
    obtain ⟨-, y4⟩ := hK.yj p S _ hp1.le (wz_cyl hΩ le_rfl c2 _)
    have hz' : ∀ z ∈ Ioo 0 S ×ˢ M.Ω, (a + z.1, z.2) ∈ Icc 0 T ×ˢ closure M.Ω := fun z hz =>
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, subset_closure hz.2⟩
    have e : uncurry (wyF (wt M (φ' T)) (m.shift a)) =ᵐ[cylinder M.Ω S]
        ((fun z => (wt M (φ' (a + z.1)) z.2 - wt M (φ' T) z.2) * tr ((m.shift a).hess z.1 z.2)) +
          fun z => ((fun z : ℝ × ℝ^N => wt M (φ' z.1) z.2) * uncurry (src M u φ m s))
            (a + z.1, z.2)) - (M.B • (fun z => jd M j ((m.shift a).grad z.1) z.2) +
          M.B • fun z => M.convolve (g z.1) z.2) := by
      filter_upwards [(wy_shift M.Ω ha le_rfl).ae (wy_meq hS hp1 hK hT'.1
        (hsr.mono_measure (cyl_mono _ haS.le)) (h _ hT')), wy_mem hΩ S] with z h1 ⟨hz, _⟩
      simp only [uncurry, wyF, Fd.shift, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
        smul_eq_mul, hφe (a + z.1) (by linarith [hz.1.2]), g, h1]
      ring
    refine (eLpNorm_congr_ae e).le.trans ((eLpNorm_sub_le hq1).trans ((add_le_add
      ((eLpNorm_add_le hq1).trans (add_le_add (?_ : _ ≤ (δ : ℝ≥0∞) * nQ (m.shift a).hess M.Ω S)
        (wy_sb ha haS.le hWs)))
      ((eLpNorm_add_le hq1).trans (add_le_add (eLpNorm_const_smul_le.trans (mul_le_mul_right y4 _))
        (eLpNorm_const_smul_le.trans (mul_le_mul_right (y2.trans (mul_le_mul_right g3 _))
          _))))).trans (le_of_eq (by ring))))
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'
      (((hWm.aestronglyMeasurable.comp_quasiMeasurePreserving (wy_shift M.Ω ha haS.le)).sub
        ((hbc.mono subset_closure).aestronglyMeasurable (wy_meas hΩ)).comp_snd).mul
          (wt_tr c6).aestronglyMeasurable) ?_ _
    filter_upwards [wy_mem hΩ S] with z ⟨hz, _⟩
    have h1 := hη _ (hz' z hz) (T, z.2) ⟨⟨hT.le, le_rfl⟩, subset_closure hz.2⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_le]
      constructor <;> linarith [hz.1.1, hz.1.2])
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul δ.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ((norm_mul _ _).trans_le ((mul_le_mul h1 ((tr_le _).trans
      (mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ N + 1) (norm_nonneg _)))
        (abs_nonneg _) (by positivity)).trans ?_))
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨s', hs', hse⟩ : ∃ s', E1 p M.Ω ρΩ T s' ∧ ∀ t < T, wyEq s' s t := by
    have ⟨a, b, c, d, e, f, _⟩ := hS.hM
    have hsr := (wy_src (M := {M with h := fun _ => 1}) {hS with
      hM := ⟨a, b, c, d, e, f, continuous_const, 1, by simp⟩
      hB34 := ⟨hS.hB34.1, contDiff_const⟩} hv hTM hφm hm hs).neg
    obtain ⟨δ, -, H⟩ := wy_close hΩ hS.hN hp (continuousOn_const (c := (1 : ℝ)))
      fun _ _ => one_pos
    refine H T s _ 0 1 (ENNReal.mul_ne_top hsr.ne hV) ENNReal.zero_ne_top hT one_pos
      (fun t ht => (h t ht).es) fun a S ha _ hS0 haS =>
        le_add_left ((eLpNorm_congr_ae ?_).le.trans (wy_sb ha haS.le hsr))
    filter_upwards [(wy_shift M.Ω ha le_rfl).ae (h (a + S) ⟨by linarith, haS⟩).eqσ] with z h1
    simp only [uncurry, wyF, Fd.shift, Pi.neg_apply, src] at h1 ⊢
    rw [h1]
    ring
  obtain ⟨c1, -, -, -, -, c6, -⟩ := hm'.props hΩ hp1 hT
  have e0 : ∀ t < T, src M u φ' m' s' t = src M u φ m s t := fun t ht => by
    ext x
    simp only [src, (hme t ht).1, (hse t ht).1, hφe t ht]
  have eqφ : ∀ᵐ z ∂cylinder M.Ω T, φt z.1 z.2 =
      tr (m'.hess z.1 z.2) + src M u φ' m' s' z.1 z.2 := by
    filter_upwards [wy_ae hT fun t ht => (h t ht).eqφ, wy_mem hΩ T] with z h1 ⟨hz, _⟩
    rw [h1, e0 z.1 hz.1.2, (hme z.1 hz.1.2).2.2.2]
  have hmt : MemLp (uncurry φt) pp (cylinder M.Ω T) := (memLp_congr_ae eqφ).2
    ((wt_tr c6).add ((hsr.mono_exponent le_top).ae_eq
      ((wy_mem hΩ T).mono fun z hz => (congrFun (e0 z.1 hz.1.1.2) z.2).symm)))
  refine ⟨φ', φt, m', s', ⟨hm', hs', hφ, fun t ht x hx => wy_lim hT
    (c1.comp (f := fun r => (r, x)) (by fun_prop) fun r hr => ⟨hr, hx⟩) (hpc x hx) (fun r hr => by
      simp only [comp_apply, uncurry, (hme r hr.2).1, hpot r hr x hx]) t ht, ?_, hmt, eqφ, ?_⟩,
    fun t ht => have ⟨a, b, c, d⟩ := hme t ht; ⟨hφe t ht, rfl, a, b, c, d, hse t ht⟩⟩
  · obtain ⟨w, -, hw, hwT, -⟩ := wy_un M.Ω hT
    filter_upwards [ae_all_iff.2 fun n => (h _ (hw n)).incr, (memLp_one_iff_integrable.1
      (hmt.mono_exponent hq1)).prod_left_ae, ae_restrict_mem (wy_meas hΩ)] with x h1 h2 hx a b ha
      hab hbT
    have hi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable (fun r => φt r x) volume a b :=
      fun a b ha hab hb => ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 h2).mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hT.le]
        exact Icc_subset_Icc ha hb)
    have h6 : ContinuousOn (fun r => φ' r x) (Icc 0 T) := hφ.comp (f := fun r => (r, x))
      (by fun_prop) fun r hr => ⟨hr, subset_closure hx⟩
    have h7 := intervalIntegral.continuousOn_primitive_interval' (hi 0 T le_rfl hT.le le_rfl)
      left_mem_uIcc
    have h4 := wy_lim hT (h6.sub (continuousOn_const (c := φ' 0 x))) (uIcc_of_le hT.le ▸ h7)
      fun r hr => by
      obtain ⟨n, hn⟩ := (hwT.eventually (lt_mem_nhds hr.2)).exists
      rw [Pi.sub_apply, hφe r hr.2, hφe 0 hT]
      exact (h1 n 0 r le_rfl hr.1 hn.le).2
    refine ⟨hi a b ha hab hbT, ?_⟩
    rw [← intervalIntegral.integral_interval_sub_left (hi 0 b le_rfl (ha.trans hab) hbT)
      (hi 0 a le_rfl ha (hab.trans hbT)), ← h4 b ⟨ha.trans hab, hbT⟩, ← h4 a ⟨ha, hab.trans hbT⟩]
    simp
  · filter_upwards [wy_ae hT fun t ht => (h t ht).eqσ, wy_mem hΩ T] with z h1 ⟨hz, _⟩
    rw [(hse z.1 hz.1.2).2.1, h1, (hme z.1 hz.1.2).1, (hse z.1 hz.1.2).2.2.2, (hse z.1 hz.1.2).1,
      hφe z.1 hz.1.2]

end

end

section

/-! Global existence by continuation. -/

variable {p : ℝ}

/-- Continuation: solutions `Y` on `[0, T]`, described by `P T Y`, that can be extended and closed
exist up to the final time. -/
private theorem wu_zorn {B : Type*} (P : ℝ → (ℝ → B) → Prop) {T₁ T₀ : ℝ} {Y₀ : ℝ → B} (h0 : 0 < T₀)
    (h01 : T₀ ≤ T₁) (hP : P T₀ Y₀)
    (hr : ∀ S T Y Y', 0 < S → S ≤ T → (∀ t ∈ Icc 0 S, Y' t = Y t) → P T Y → P S Y')
    (he : ∀ T Y, 0 < T → T < T₁ → P T Y → ∃ S Y', T < S ∧ S ≤ T₁ ∧ P S Y' ∧ ∀ t < T, Y' t = Y t)
    (hc : ∀ T Y, 0 < T → T ≤ T₁ → (∀ t ∈ Ioo 0 T, P t Y) → ∃ Y', P T Y' ∧ ∀ t < T, Y' t = Y t) :
    ∃ Y, P T₁ Y ∧ Y 0 = Y₀ 0 := by
  classical
  let α := {a : ℝ × (ℝ → B) // 0 < a.1 ∧ a.1 ≤ T₁ ∧ (∀ t ∈ Ioo 0 a.1, P t a.2) ∧ a.2 0 = Y₀ 0}
  let r : α → α → Prop := fun a b => a.1.1 ≤ b.1.1 ∧ ∀ t < a.1.1, b.1.2 t = a.1.2 t
  have : Nonempty α := ⟨⟨(T₀, Y₀), h0, h01, fun t ht =>
    hr t T₀ Y₀ Y₀ ht.1 ht.2.le (fun _ _ => rfl) hP, rfl⟩⟩
  have hch : ∀ c, IsChain r c → c.Nonempty → ∃ ub, ∀ a ∈ c, r a ub := fun c hc hn => by
    let Z : ℝ → B := fun t => if h : ∃ a ∈ c, t < a.1.1 then h.choose.1.2 t else Y₀ t
    have hZ : ∀ a ∈ c, ∀ t < a.1.1, Z t = a.1.2 t := fun a ha t ht => by
      have h : ∃ a ∈ c, t < a.1.1 := ⟨a, ha, ht⟩
      have e : Z t = h.choose.1.2 t := dite_eq_left h
      rw [e]
      by_cases k : h.choose = a
      · rw [k]
      · rcases hc h.choose_spec.1 ha k with k | k
        · exact (k.2 t h.choose_spec.2).symm
        · exact k.2 t ht
    have hb : BddAbove ((fun a : α => a.1.1) '' c) :=
      ⟨T₁, by rintro _ ⟨a, -, rfl⟩; exact a.2.2.1⟩
    have hle : ∀ a ∈ c, a.1.1 ≤ sSup ((fun a : α => a.1.1) '' c) := fun a ha =>
      le_csSup hb (mem_image_of_mem _ ha)
    have ⟨a, ha⟩ := hn
    refine ⟨⟨(sSup ((fun a : α => a.1.1) '' c), Z), a.2.1.trans_le (hle a ha),
      csSup_le (hn.image _) (by rintro _ ⟨a, -, rfl⟩; exact a.2.2.1), fun t ht => ?_,
      (hZ a ha 0 a.2.1).trans a.2.2.2.2⟩, fun a ha => ⟨hle a ha, hZ a ha⟩⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, htb⟩ := exists_lt_of_lt_csSup (hn.image _) ht.2
    exact hr t t _ _ ht.1 le_rfl (fun s hs => hZ b hb s (hs.2.trans_lt htb))
      (b.2.2.2.1 t ⟨ht.1, htb⟩)
  obtain ⟨⟨⟨T, Y⟩, hT, hT1, hY, hY0⟩, hm⟩ := exists_maximal_of_nonempty_chains_bounded hch
    fun {a b c} h h' => ⟨h.1.trans h'.1, fun t ht =>
      (h'.2 t (ht.trans_le h.1)).trans (h.2 t ht)⟩
  obtain ⟨Y', h1, h2⟩ := hc T Y hT hT1 hY
  rcases hT1.eq_or_lt with rfl | hlt
  · exact ⟨Y', h1, (h2 0 hT).trans hY0⟩
  obtain ⟨S, Y'', h3, h4, h5, h6⟩ := he T Y' hT hlt h1
  have h7 : ∀ t < T, Y'' t = Y t := fun t ht => (h6 t ht).trans (h2 t ht)
  exact absurd (hm ⟨(S, Y''), hT.trans h3, h4, fun t ht =>
    hr t S _ _ ht.1 ht.2.le (fun _ _ => rfl) h5, (h7 0 hT).trans hY0⟩ ⟨h3.le, h7⟩).1 h3.not_ge

/-- the fields of a function at one time -/
private abbrev wu_F (N : ℕ) : Type :=
  ((ℝ^N) → ℝ) × ((ℝ^N) → ℝ) × ((ℝ^N) → ℝ^N) × ((ℝ^N) → (ℝ^N) →L[ℝ] ℝ^N)

/-- the function with the given fields -/
private def wu_fd (y : ℝ → wu_F N) : Fd N :=
  ⟨fun t => (y t).1, fun t => (y t).2.1, fun t => (y t).2.2.1, fun t => (y t).2.2.2⟩

/-- `Sl` for the family of all fields -/
private def wu_P (p : ℝ) (M : Model N) (ρΩ : (ℝ^N) → ℝ) (u v : ℝ → (ℝ^N) → ℝ) (T : ℝ)
    (Y : ℝ → ((ℝ^N) → ℝ) × ((ℝ^N) → ℝ) × wu_F N × wu_F N) : Prop :=
  Sl p M ρΩ T u v (fun t => (Y t).1) (fun t => (Y t).2.1) (wu_fd fun t => (Y t).2.2.1)
    (wu_fd fun t => (Y t).2.2.2)

/-- all fields as one family -/
private def wu_Y (φ φt : ℝ → (ℝ^N) → ℝ) (m s : Fd N) (t : ℝ) :
    ((ℝ^N) → ℝ) × ((ℝ^N) → ℝ) × wu_F N × wu_F N :=
  (φ t, φt t, (m.val t, m.dt t, m.grad t, m.hess t), s.val t, s.dt t, s.grad t, s.hess t)

private theorem wu_E1 {Ω : Set (ℝ^N)} {ρ : (ℝ^N) → ℝ} {S : ℝ} {y y' : ℝ → wu_F N}
    (h : ∀ t ∈ Icc 0 S, y' t = y t) (hy : E1 p Ω ρ S (wu_fd y)) : E1 p Ω ρ S (wu_fd y') := by
  obtain ⟨h1, h2, a, h3, h4, h5, h6⟩ := hy
  have k : ∀ᵐ z ∂cylinder Ω S, y' z.1 = y z.1 :=
    (wu_time Ω S).mono fun z hz => h _ (Ioo_subset_Icc_self hz)
  have k1 : uncurry (wu_fd y').dt =ᵐ[cylinder Ω S] uncurry (wu_fd y).dt :=
    k.mono fun z hz => by simp [uncurry, wu_fd, hz]
  have k2 : uncurry (wu_fd y').hess =ᵐ[cylinder Ω S] uncurry (wu_fd y).hess :=
    k.mono fun z hz => by simp [uncurry, wu_fd, hz]
  refine ⟨h1.congr k1.symm, h2.congr k2.symm, a, h3,
    h4.congr_right fun z hz => by simp [uncurry, wu_fd, h _ hz.1],
    h5.congr_right fun z hz => by simp [uncurry, wu_fd, h _ hz.1], h6.congr fun n => ?_⟩
  refine congrArg₂ (· + ·) (eLpNorm_congr_ae ?_) (eLpNorm_congr_ae ?_)
  · exact k.mono fun z hz => by simp [uncurry, wu_fd, Fd.dif, Fd.lin, hz]
  · exact k.mono fun z hz => by simp [uncurry, wu_fd, Fd.dif, Fd.lin, hz]

private theorem wu_res (hp1 : 1 ≤ p) {M : Model N} {ρΩ : (ℝ^N) → ℝ} (hΩ : IsC2Domain M.Ω ρΩ)
    {u v : ℝ → (ℝ^N) → ℝ} {S T : ℝ}
    {Y Y' : ℝ → ((ℝ^N) → ℝ) × ((ℝ^N) → ℝ) × wu_F N × wu_F N} (hS : 0 < S) (hST : S ≤ T)
    (h : ∀ t ∈ Icc 0 S, Y' t = Y t) (hY : wu_P p M ρΩ u v T Y) : wu_P p M ρΩ u v S Y' := by
  have hT := hS.trans_le hST
  have hI : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hST
  have k : ∀ᵐ z ∂cylinder M.Ω S, Y' z.1 = Y z.1 :=
    (wu_time M.Ω S).mono fun z hz => h _ (Ioo_subset_Icc_self hz)
  have hr {y : Fd N} (hy : E1 p M.Ω ρΩ T y) :=
    (E1.ops hΩ hp1 hT (z := y)).2.2.2.1 hy S hS hST
  refine ⟨wu_E1 (fun t ht => by rw [h t ht]) (hr hY.em), wu_E1 (fun t ht => by rw [h t ht])
    (hr hY.es), (hY.cφ.mono (prod_mono hI le_rfl)).congr fun z hz => by simp [uncurry, h _ hz.1],
    fun t ht x hx => ?_, ?_, (memLp_congr_ae (k.mono fun z hz => by simp [uncurry, hz])).2
      (hY.mt.mono_measure (cyl_mono _ hST)), ?_, ?_⟩
  · have := hY.pot t (hI ht) x hx
    simp only [wu_fd] at this ⊢
    rwa [h t ht]
  · filter_upwards [hY.incr] with x hx a b ha hab hb
    have hx := hx a b ha hab (hb.trans hST)
    have e : EqOn (fun r => (Y r).2.1 x) (fun r => (Y' r).2.1 x) (Ioo a b) := fun r hr => by
      simp only [h r ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩]
    rw [h a ⟨ha, hab.trans hb⟩, h b ⟨ha.trans hab, hb⟩, hx.2]
    exact ⟨hx.1.congr_uIoo (by rwa [uIoo_of_le hab]),
      intervalIntegral.integral_congr_Ioo_of_le hab e⟩
  · filter_upwards [k, ae_mono (cyl_mono _ hST) hY.eqφ] with z h1 h2
    simpa only [src, wu_fd, h1] using h2
  · filter_upwards [k, ae_mono (cyl_mono _ hST) hY.eqσ] with z h1 h2
    simpa only [wu_fd, h1] using h2

private theorem sl_global (M : Model N) (ρΩ : (ℝ^N) → ℝ) (hS : Std M ρΩ) (hp : (N : ℝ) + 2 < p)
    {u v : ℝ → (ℝ^N) → ℝ} (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T))
    (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T)) {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N}
    (h : M.IsCompatibleWsp ρΩ (2 - 2 / p) p φ₀ σ₀ Gφ₀ Gσ₀) :
    ∃ (φ φt : ℝ → (ℝ^N) → ℝ) (m s : Fd N), Sl p M ρΩ M.T u v φ φt m s ∧
      φ 0 =ᵐ[volume.restrict M.Ω] φ₀ ∧ s.val 0 =ᵐ[volume.restrict M.Ω] σ₀ := by
  have hp1 : 1 ≤ p := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨f, r, q, hf, hf0, hr, hq, hr0, hq0⟩ := init_data M ρΩ hS hp h
  have h0 : 0 < min 1 M.T := lt_min one_pos hS.hT
  have hm := cyl_mono M.Ω (min_le_right 1 M.T)
  obtain ⟨ε, φ, φt, w, z, hε, hεT, -, hz, hs, hφ⟩ := loc_ex M ρΩ hS hp h0 (hu.mono_measure hm)
    (hv.mono_measure hm) hf ((E1.ops hS.hΩ hp1 one_pos (z := r)).2.2.2.1 hr _ h0 (min_le_left _ _))
    ((E1.ops hS.hΩ hp1 one_pos (z := q)).2.2.2.1 hq _ h0 (min_le_left _ _)) hr0
  obtain ⟨Y, hY, hY0⟩ := wu_zorn (wu_P p M ρΩ u v) (Y₀ := wu_Y φ φt (r.add w) (q.add z)) hε
    (hεT.trans (min_le_right _ _)) hs (fun S T Y Y' h1 h2 h3 h4 => wu_res hp1 hS.hΩ h1 h2 h3 h4)
    (fun T Y h1 h2 h3 => by
      obtain ⟨S, φ', φt', m', s', h4, h5, h6, h7⟩ := sl_extend M ρΩ hS hp h1 h2 hu hv h3
      exact ⟨S, wu_Y φ' φt' m' s', h4, h5, h6, fun t ht => by simp [wu_Y, h7 t ht, wu_fd]⟩)
    (fun T Y h1 h2 h3 => by
      obtain ⟨φ', φt', m', s', h6, h7⟩ := sl_close M ρΩ hS hp h1 h2 hu hv h3
      exact ⟨wu_Y φ' φt' m' s', h6, fun t ht => by simp [wu_Y, h7 t ht, wu_fd]⟩)
  refine ⟨_, _, _, _, hY, ?_, ?_⟩
  · filter_upwards [hf0, ae_restrict_mem (wu_meas hS)] with x h1 h2
    simp only [hY0, wu_Y, hφ x (subset_closure h2), h1]
  · filter_upwards [hq0, ae_restrict_mem (wu_meas hS)] with x h1 h2
    have := (((E1.ops hS.hΩ hp1 hε (z := z)).1 hz).2 x (subset_closure h2)).1
    simp [wu_fd, hY0, wu_Y, Fd.add, Fd.lin, h1, this]

end

/-- **Global maximal regularity** (Fornoni, Theorem 4.7). Assume `N ∈ {2, 3}`,
`Ω = {ρΩ < 0}` is a bounded connected `C²` domain, `T > 0`, hypotheses A1–A7, B1, B2, B3–B4,
B7, no chemotaxis (`χ = 0`), controls `u, v ∈ L^∞(Q_T)`, `p > N + 2`, `s = 2 - 2/p`, and initial
data `(φ₀, σ₀) ∈ M^{s,p}` with gradients `Gφ₀, Gσ₀`. Then the maximal regular solution with
`ρ = 1` exists on all of `[0, T)`: there is a maximal regular solution `(φ, σ)` on `[0, T)`
(`Model.IsMaxRegSolution` with `τ = T`), so its maximal time is `t⁺ = T`.

Source: M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard
tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204,
Theorem 4.7. -/
public theorem maximal_regular_solution_global (M : Model N) (ρΩ : (ℝ^N) → ℝ)
    (hN : N = 2 ∨ N = 3) (hΩ : IsC2Domain M.Ω ρΩ) (hT : 0 < M.T)
    (hM : M.StandingHypotheses) (hB1 : M.B1) (hB2 : M.B2) (hB34 : M.B34) (hB7 : M.B7)
    (hχ : M.χ = 0) {p s : ℝ} (hp : (N : ℝ) + 2 < p) (hs : s = 2 - 2 / p)
    {u v : ℝ → (ℝ^N) → ℝ} (hu : MemLp (uncurry u) ⊤ (cylinder M.Ω M.T))
    (hv : MemLp (uncurry v) ⊤ (cylinder M.Ω M.T)) {φ₀ σ₀ : (ℝ^N) → ℝ} {Gφ₀ Gσ₀ : (ℝ^N) → ℝ^N}
    (h₀ : M.IsCompatibleWsp ρΩ s p φ₀ σ₀ Gφ₀ Gσ₀) :
    ∃ φ σ : SpaceTimeField N, M.IsMaxRegSolution ρΩ p 1 s M.T u v φ₀ σ₀ φ σ := by
  subst hs
  have hS : Std M ρΩ := ⟨hN, hΩ, hT, hM, hB1, hB2, hB34, hB7, hχ⟩
  obtain ⟨_, _, _, _, h, h1, h2⟩ := sl_global M ρΩ hS hp hu hv h₀
  exact max_of_sl M ρΩ hS hp hu hv h h1 h2

end WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted
