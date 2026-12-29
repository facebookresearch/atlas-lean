/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import all Domains.Biology.CancerGenomics.BoundaryDrugInjectionTumourDecay
import Domains.Biology.CancerGenomics.BoundaryDrugInjectionDecay
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Uniqueness of weak solutions of the boundary drug injection model

Two weak solutions of the chemotherapy model of
`Domains.Biology.CancerGenomics.BoundaryDrugInjection` for the same injection rate have the same
densities almost everywhere (Theorem 2.3, uniqueness).

## Main results

* `WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.weakSolution_unique`: under
  `Model.Hypotheses`, `Model.DiffusivityHolder`, `Model.ConsumptionLipschitz` and
  `Model.InputBound v τ A`, any two weak solutions on `(0, τ)` for `v` have the same densities
  almost everywhere in `(0, τ) × Ω`.

## Proof

Let `w` be the difference of one density of the two solutions.

* `L¹` estimate. The diffusivities are Lipschitz in the density, so testing with a smooth
  approximation of `sign w` bounds the increase of `∫_Ω |w|` by the `L¹` norms of the differences of
  the reactions and of the boundary fluxes. For the drug, the flux difference is at most a constant
  times `|N₁ - N₂|` on the boundary, which a trace inequality bounds by the `L¹` norms of `N₁ - N₂`
  and of its gradient.
* Oscillation estimate. The normal-cell density `N₂` is a bounded solution of a parabolic equation
  with bounded measurable diffusivity and no flux. On `0 < s ≤ τ`, its essential spatial
  oscillation on each time slice is small on space-time cells up to the boundary with radius
  proportional to `√s`: an energy estimate for `log ((1 + h) / (u + h))`, a Poincaré inequality for
  functions vanishing on part of the cell, and a level-set iteration based on a Nash inequality
  reduce the oscillation from one cell to the next.
* Gradient estimate. For `0 < σ ≤ 1/2`, `s > 0`, and short intervals `h = t - s ≤ σ θ² s`, on
  such cells the functional `∫ η² (w² + ε²)^((1 + σ) / 2) (1 + Λ σ (N₂ - z₀)²)` for the
  normal-cell density difference `w` controls `σ ∫∫ (w² + ε²)^((σ - 1) / 2) |∇w|²`. This bounds the
  `L¹` norm of `∇w` over the interval of length `h` by a constant times `√(h / σ) y^(1 - σ / 2)`,
  where `y` bounds the `L¹` norms of all differences.
* An Osgood argument, with `σ` of the order of `1 / log (1 / y)`, shows that `y` vanishes.

The diffusivities enter through their bounds and their Lipschitz continuity in the density; the
proof does not use the Hölder condition `Model.DiffusivityHolder`, which the statement keeps.

## References

* J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
  Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024):
  Theorem 2.3.
-/


set_option linter.style.longFile 8900

open MeasureTheory Set Filter Topology Metric Function
open scoped ContDiff ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (surfaceMeasure cylMeasure lateralMeasure IsH1 IsTrace IsTimeTest IsL2H1 IsL2H1Trace IsContL2)
open Domains.Biology.CancerGenomics.BoundaryDrugInjection

namespace WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted

variable {n : ℕ} {Ω : Set (E n)}

/-- Evolution equation `∂ₜZ = ∇ · J + F` without flux, integrated in time and tested with
`C_c^∞(ℝⁿ)` functions. -/
private structure Evol (Ω : Set (E n)) (τ : ℝ) (Z : ℝ → E n → ℝ) (DZ J : Fin n → ℝ → E n → ℝ)
    (F : ℝ → E n → ℝ) : Prop where
  l2h1 : IsL2H1 τ Ω Z DZ
  cont : IsContL2 τ Ω Z
  memJ : ∀ i, MemLp (uncurry (J i)) 2 (cylMeasure τ Ω)
  memF : MemLp (uncurry F) 2 (cylMeasure τ Ω)
  eq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ →
    (∫ x in Ω, Z t x * φ x) - ∫ x in Ω, Z s x * φ x =
      ∫ z in Ioo s t ×ˢ Ω, (F z.1 z.2 * φ z.2 - ∑ i, J i z.1 z.2 * partialDeriv i φ z.2)

/-- The same with a boundary flux whose `L¹(∂Ω)` norm at time `r` is at most `β r`. -/
private structure EvolB (Ω : Set (E n)) (τ : ℝ) (Z : ℝ → E n → ℝ) (DZ J : Fin n → ℝ → E n → ℝ)
    (F : ℝ → E n → ℝ) (β : ℝ → ℝ) : Prop where
  l2h1 : IsL2H1 τ Ω Z DZ
  cont : IsContL2 τ Ω Z
  memJ : ∀ i, MemLp (uncurry (J i)) 2 (cylMeasure τ Ω)
  memF : MemLp (uncurry F) 2 (cylMeasure τ Ω)
  β_nonneg : ∀ r, 0 ≤ β r
  β_int : IntegrableOn β (Ioo 0 τ)
  eq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, |φ x| ≤ 1) →
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ →
    |(∫ x in Ω, Z t x * φ x) - (∫ x in Ω, Z s x * φ x) -
      ∫ z in Ioo s t ×ˢ Ω, (F z.1 z.2 * φ z.2 - ∑ i, J i z.1 z.2 * partialDeriv i φ z.2)| ≤
      ∫ r in Ioo s t, β r

/-- Bounded solution of `∂ₜZ = ∇ · (a ∇Z) + F` without flux, with `κ ≤ a ≤ A`, `|F| ≤ F₀`. -/
private structure Sol (Ω : Set (E n)) (τ κ A F₀ K : ℝ) (Z : ℝ → E n → ℝ)
    (DZ J : Fin n → ℝ → E n → ℝ)
    (F : ℝ → E n → ℝ) : Prop where
  evol : Evol Ω τ Z DZ J F
  flux : ∀ᵐ z ∂cylMeasure τ Ω, ∃ a : ℝ, κ ≤ a ∧ a ≤ A ∧ ∀ i, J i z.1 z.2 = a * DZ i z.1 z.2
  src : ∀ᵐ z ∂cylMeasure τ Ω, |F z.1 z.2| ≤ F₀
  bdd : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K

/-- The flux of the difference of two solutions: `J = a ∇w + c D` with `κ ≤ a ≤ A` and
`|c| ≤ L |w|`. -/
private def DiffFlux (Ω : Set (E n)) (τ κ A L : ℝ) (w : ℝ → E n → ℝ) (Dw D J : Fin n → ℝ → E n → ℝ)
    :
    Prop :=
  ∀ᵐ z ∂cylMeasure τ Ω, ∃ a c : ℝ, κ ≤ a ∧ a ≤ A ∧ |c| ≤ L * |w z.1 z.2| ∧
    ∀ i, J i z.1 z.2 = a * Dw i z.1 z.2 + c * D i z.1 z.2

/-- `g y = log ((1 + h) / (y + h))` on `[0, 1]`, with the matching derivatives. -/
private def IsLog (h : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ y ∈ Icc (0 : ℝ) 1, g y = Real.log ((1 + h) / (y + h)) ∧
    deriv g y = -(1 / (y + h)) ∧ deriv (deriv g) y = 1 / (y + h) ^ 2

/-- A smooth convex ramp: `0` on `(-∞, 0]`, between `y - 1` and `y` for `y ≥ 0`. -/
private noncomputable def ramp (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, Real.smoothTransition t

private theorem bridge_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem bridge_mono {τ : ℝ} {F : ℝ × E n → ℝ} (hF : MemLp F 2 (cylMeasure τ Ω))
    {φ : E n → ℝ}
    (hφ : MemLp φ 2 (volume.restrict Ω)) :
    Integrable (fun p : ℝ × E n => F p * φ p.2)
      ((volume.restrict (Ioo 0 τ)).prod (volume.restrict Ω)) := by
  rw [cylMeasure_eq] at hF
  exact hF.integrable_mul (hφ.comp_snd _)

private theorem bridge_le {τ s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) :
    volume.restrict (Ioo s t ×ˢ Ω) ≤ cylMeasure τ Ω :=
  Measure.restrict_mono (prod_mono_left (Ioo_subset_Ioo hs ht)) le_rfl

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem bridge_test (hΩ : IsSmoothBoundedDomain Ω) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : MemLp φ 2 (volume.restrict Ω) ∧
      ∀ i, MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
  ⟨(test_admissible hΩ hφ hc).1.1, fun i => ((test_admissible hΩ hφ hc).1.2 i).1⟩

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem bridge_integrable (hΩ : IsSmoothBoundedDomain Ω) {τ s t : ℝ}
    {J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hJ : ∀ i, MemLp (uncurry (J i)) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) (hs : 0 ≤ s) (ht : t ≤ τ) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun z : ℝ × E n =>
      F z.1 z.2 * φ z.2 - ∑ i, J i z.1 z.2 * partialDeriv i φ z.2)
      (volume.restrict (Ioo s t ×ˢ Ω)) := by
  obtain ⟨h0, h1⟩ := bridge_test hΩ hφ hc
  refine Integrable.mono_measure ?_ (bridge_le hs ht)
  rw [cylMeasure_eq]
  exact (bridge_mono hF h0).sub (integrable_finsetSum _ fun i _ => bridge_mono (hJ i) (h1 i))

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem bridge_flux {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hτ : 0 < τ)
    {a Z F g : ℝ → E n → ℝ} {DZ : Fin n → ℝ → E n → ℝ} {Z₀ : E n → ℝ}
    (hw : IsWeakEquation τ Ω a Z DZ Z₀ F g)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * DZ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) (hg : MemLp (uncurry g) 2 (lateralMeasure τ Ω))
    {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ) :
    IntegrableOn (fun r => ∫ x, g r x * φ x ∂surfaceMeasure Ω) (Ioo 0 τ) ∧
    (∫ x in Ω, Z t x * φ x) - ∫ x in Ω, Z s x * φ x =
      (∫ z in Ioo s t ×ˢ Ω,
        (F z.1 z.2 * φ z.2 - ∑ i, a z.1 z.2 * DZ i z.1 z.2 * partialDeriv i φ z.2)) +
        ∫ r in Ioo s t, ∫ x, g r x * φ x ∂surfaceMeasure Ω := by
  have hfs : IsFiniteMeasure (surfaceMeasure Ω) := finiteSurface hΩ
  have hGi := bridge_integrable (s := s) (t := t) (J := fun i t x => a t x * DZ i t x) hΩ hA hF
    hs ht hφ hc
  obtain ⟨hZ, hcont, -, hweak⟩ := hw
  obtain ⟨h1, htr⟩ := test_admissible hΩ hφ hc
  have hZ2 := hZ.1
  rw [cylMeasure_eq] at hA hF hZ2 hweak
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo 0 τ)
  let σ := surfaceMeasure Ω
  let G (p : ℝ × E n) := F p.1 p.2 * φ p.2 - ∑ i, a p.1 p.2 * DZ i p.1 p.2 * partialDeriv i φ p.2
  let B (p : ℝ × E n) := g p.1 p.2 * φ p.2
  have hG : Integrable G (ν.prod μ) := by
    refine (hF.integrable_mul (h1.1.comp_snd ν)).sub (integrable_finsetSum _ fun i _ => ?_)
    exact (hA i).integrable_mul ((h1.2 i).1.comp_snd ν)
  have hB : Integrable B (ν.prod σ) := MemLp.integrable_mul (p := 2) (q := 2) hg
    ((hφ.continuous.memLp_of_hasCompactSupport hc : MemLp φ 2 σ).comp_snd ν)
  have hZφ : Integrable (fun p : ℝ × E n => Z p.1 p.2 * φ p.2) (ν.prod μ) :=
    hZ2.integrable_mul (h1.1.comp_snd ν)
  have hbdd {m : Measure (E n)} {θ : ℝ → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
      {g : ℝ × E n → ℝ} (hg : Integrable g (ν.prod m)) :
      Integrable (fun p => θ p.1 * g p) (ν.prod m) := by
    obtain ⟨C, hC⟩ := hθ.bounded_above_of_compact_support hθc
    exact hg.bdd_mul (hθ.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hC p.1)
  let U (t : ℝ) := ∫ x in Ω, Z t x * φ x
  let q (t : ℝ) := (∫ x, G (t, x) ∂μ) + ∫ x, B (t, x) ∂σ
  have hU : ContinuousOn U (Icc 0 τ) := continuousOn_pairing hcont h1.1
  have hq : IntegrableOn q (Ioo 0 τ) := hG.integral_prod_left.add hB.integral_prod_left
  have hqw (θ : ℝ → ℝ) (hθ : IsTimeTest τ θ) :
      ∫ t in Ioo 0 τ, (deriv θ t * U t + θ t * q t) = 0 := by
    have hθ1 := hbdd (hθ.1.continuous_deriv (by simp)) hθ.2.1.deriv hZφ
    have hθ2 := hbdd hθ.1.continuous hθ.2.1 hG
    have hθ3 := hbdd hθ.1.continuous hθ.2.1 hB
    have hzero := hweak θ hθ _ _ _ h1 htr
    have hprod : (∫ p, (deriv θ p.1 * (Z p.1 p.2 * φ p.2) + θ p.1 * G p) ∂ν.prod μ) +
        ∫ p, θ p.1 * B p ∂ν.prod σ = 0 := by
      have he : (∫ p, θ p.1 * B p ∂ν.prod σ) =
          ∫ z, θ z.1 * g z.1 z.2 * φ z.2 ∂lateralMeasure τ Ω :=
        integral_congr_ae (ae_of_all _ fun p => (mul_assoc _ _ _).symm)
      have h12 : Integrable (fun p : ℝ × E n =>
          deriv θ p.1 * (Z p.1 p.2 * φ p.2) + θ p.1 * G p) (ν.prod μ) := hθ1.add hθ2
      rw [he, ← hzero, ← integral_add h12]
      · refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
        have hs : a p.1 p.2 * ∑ i, DZ i p.1 p.2 * partialDeriv i φ p.2 =
            ∑ i, a p.1 p.2 * DZ i p.1 p.2 * partialDeriv i φ p.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        simp only [G, hs, Pi.zero_apply]
        ring
      · refine (hθ1.add hθ2).neg.congr (ae_of_all _ fun p => ?_)
        have hs : a p.1 p.2 * ∑ i, DZ i p.1 p.2 * partialDeriv i φ p.2 =
            ∑ i, a p.1 p.2 * DZ i p.1 p.2 * partialDeriv i φ p.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        simp only [G, hs, Pi.neg_apply, Pi.add_apply]
        ring
    rw [integral_add hθ1 hθ2, integral_prod _ hθ1, integral_prod _ hθ2,
      integral_prod _ hθ3] at hprod
    have e1 : ∀ t, deriv θ t * U t + θ t * q t = (∫ x, deriv θ t * (Z t x * φ x) ∂μ) +
        (∫ x, θ t * G (t, x) ∂μ) + ∫ x, θ t * B (t, x) ∂σ := fun t => by
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [U, q]
      ring
    have i1 : Integrable (fun t => ∫ x, deriv θ t * (Z t x * φ x) ∂μ) ν := hθ1.integral_prod_left
    have i2 : Integrable (fun t => ∫ x, θ t * G (t, x) ∂μ) ν := hθ2.integral_prod_left
    have i3 : Integrable (fun t => ∫ x, θ t * B (t, x) ∂σ) ν := hθ3.integral_prod_left
    have i12 : Integrable (fun t => (∫ x, deriv θ t * (Z t x * φ x) ∂μ) +
      ∫ x, θ t * G (t, x) ∂μ) ν := i1.add i2
    simp only [e1]
    rw [integral_add i12 i3, integral_add i1 i2]
    exact hprod
  have hqi : IntervalIntegrable q volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mpr hq
  let P (t : ℝ) := ∫ s in (0 : ℝ)..t, q s
  have hPc : ContinuousOn P (Icc 0 τ) := by
    have := intervalIntegral.continuousOn_primitive_interval' hqi left_mem_uIcc
    rwa [uIcc_of_le hτ.le] at this
  have hsub {c d : ℝ} (hc : c ∈ Icc 0 τ) (hd : d ∈ Icc 0 τ) (hcd : c ≤ d) :
      P d - P c = ∫ t in Ioo c d, q t := by
    have hs {c d : ℝ} (hc : c ∈ Icc 0 τ) (hd : d ∈ Icc 0 τ) : IntervalIntegrable q volume c d :=
      hqi.mono_set (uIcc_subset_uIcc (uIcc_of_le hτ.le ▸ hc) (uIcc_of_le hτ.le ▸ hd))
    have hz : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hτ.le⟩
    rw [intervalIntegral.integral_interval_sub_left (hs hz hd) (hs hz hc),
      intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
  have hopen : ∀ c ∈ Ioo 0 τ, ∀ d ∈ Ioo 0 τ, c < d → U c - P c = U d - P d := by
    intro c hc d hd hcd
    have h1 := sub_eq_setIntegral_of_weak hU hq hqw hc.1 hcd hd.2
    have h2 := hsub (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hd) hcd.le
    linarith
  have hm : τ / 2 ∈ Ioo 0 τ := ⟨by linarith, by linarith⟩
  have hconst : EqOn (fun t => U t - P t) (fun _ => U (τ / 2) - P (τ / 2)) (Icc 0 τ) := by
    refine EqOn.of_subset_closure (s := Ioo 0 τ) (fun c hc => ?_) (hU.sub hPc)
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo hτ.ne).ge
    rcases lt_trichotomy c (τ / 2) with h | h | h
    · exact hopen c hc _ hm h
    · simp only [h]
    · exact (hopen _ hm c hc h).symm
  have hs' : s ∈ Icc 0 τ := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 τ := ⟨hs.trans hst, ht⟩
  have h2 := hsub hs' ht' hst
  have h3 := hconst hs'
  have h4 := hconst ht'
  simp only at h3 h4
  refine ⟨hB.integral_prod_left, ?_⟩
  have h5 : (∫ x in Ω, Z t x * φ x) - (∫ x in Ω, Z s x * φ x) = ∫ r in Ioo s t, q r := by
    rw [← h2]
    change U t - U s = _
    linarith
  rw [h5]
  have hmono : volume.restrict (Ioo s t) ≤ ν :=
    Measure.restrict_mono (Ioo_subset_Ioo hs ht) le_rfl
  rw [integral_add (hG.integral_prod_left.mono_measure hmono)
    (hB.integral_prod_left.mono_measure hmono)]
  congr 1
  rw [Measure.volume_eq_prod] at hGi ⊢
  exact (setIntegral_prod G hGi).symm

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem bridge_slices {τ : ℝ} {Z : ℝ → E n → ℝ} {D : Fin n → ℝ → E n → ℝ}
    (h : IsL2H1 τ Ω Z D) : ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      MemLp (Z t) 2 (volume.restrict Ω) ∧ ∀ i, MemLp (D i t) 2 (volume.restrict Ω) := by
  have h1 := h.1
  have h2 := h.2.1
  rw [cylMeasure_eq] at h1 h2
  filter_upwards [memLp_slice h1, ae_all_iff.mpr fun i => memLp_slice (h2 i)] with t a b
  exact ⟨a, b⟩

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem bridge_lateral_slices {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {g : ℝ → E n → ℝ}
    (hg : MemLp (uncurry g) 2 (lateralMeasure τ Ω)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 τ), MemLp (g t) 2 (surfaceMeasure Ω) := by
  have hfs : IsFiniteMeasure (surfaceMeasure Ω) := finiteSurface hΩ
  exact memLp_slice hg

private theorem bridge_sub_class {τ : ℝ} {Z₁ Z₂ : ℝ → E n → ℝ} {D₁ D₂ : Fin n → ℝ → E n → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω) (h₁ : IsL2H1 τ Ω Z₁ D₁) (h₂ : IsL2H1 τ Ω Z₂ D₂)
    (c₁ : IsContL2 τ Ω Z₁) (c₂ : IsContL2 τ Ω Z₂) :
    IsL2H1 τ Ω (fun t x => Z₁ t x - Z₂ t x) (fun i t x => D₁ i t x - D₂ i t x) ∧
      IsContL2 τ Ω fun t x => Z₁ t x - Z₂ t x := by
  refine ⟨⟨h₁.1.sub h₂.1, fun i => (h₁.2.1 i).sub (h₂.2.1 i), ?_⟩,
    ⟨fun t ht => (c₁.1 t ht).sub (c₂.1 t ht), fun s hs => ?_⟩⟩
  · filter_upwards [h₁.2.2, h₂.2.2, bridge_slices h₁, bridge_slices h₂]
      with t h1 h2 m1 m2 i ψ hψ
    obtain ⟨hψ0, hψ1⟩ := bridge_test hΩ hψ.1 hψ.2.1
    simp only [sub_mul]
    rw [integral_sub (bridge_mul m1.1 (hψ1 i)) (bridge_mul m2.1 (hψ1 i)),
      integral_sub (bridge_mul (m1.2 i) hψ0) (bridge_mul (m2.2 i) hψ0), h1 i ψ hψ, h2 i ψ hψ]
    ring
  · have h0 := (c₁.2 s hs).add (c₂.2 s hs)
    rw [add_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he : ((fun x => Z₁ t x - Z₂ t x) - fun x => Z₁ s x - Z₂ s x) =
        (Z₁ t - Z₁ s) - (Z₂ t - Z₂ s) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [he]
    exact eLpNorm_sub_le one_le_two

private theorem Evol.sub {τ : ℝ} {Z₁ Z₂ : ℝ → E n → ℝ} {D₁ D₂ J₁ J₂ : Fin n → ℝ → E n → ℝ}
    {F₁ F₂ : ℝ → E n → ℝ} (hΩ : IsSmoothBoundedDomain Ω) (h₁ : Evol Ω τ Z₁ D₁ J₁ F₁)
    (h₂ : Evol Ω τ Z₂ D₂ J₂ F₂) :
    Evol Ω τ (fun t x => Z₁ t x - Z₂ t x) (fun i t x => D₁ i t x - D₂ i t x)
      (fun i t x => J₁ i t x - J₂ i t x) (fun t x => F₁ t x - F₂ t x) := by
  have hZ := bridge_sub_class hΩ h₁.l2h1 h₂.l2h1 h₁.cont h₂.cont
  refine ⟨hZ.1, hZ.2, fun i => (h₁.memJ i).sub (h₂.memJ i), h₁.memF.sub h₂.memF,
    fun φ hφ hc s t hs hst ht => ?_⟩
  · obtain ⟨hφ0, -⟩ := bridge_test hΩ hφ hc
    have hz {Z : ℝ → E n → ℝ} (h : IsContL2 τ Ω Z) {r : ℝ} (hr : r ∈ Icc 0 τ) :
        Integrable (fun x => Z r x * φ x) (volume.restrict Ω) := (h.1 r hr).integrable_mul hφ0
    have hs' : s ∈ Icc 0 τ := ⟨hs, hst.trans ht⟩
    have ht' : t ∈ Icc 0 τ := ⟨hs.trans hst, ht⟩
    have e1 := h₁.eq φ hφ hc s t hs hst ht
    have e2 := h₂.eq φ hφ hc s t hs hst ht
    simp only [sub_mul]
    rw [integral_sub (hz h₁.cont ht') (hz h₂.cont ht'),
      integral_sub (hz h₁.cont hs') (hz h₂.cont hs')]
    have e3 := integral_sub (bridge_integrable (s := s) (t := t) hΩ h₁.memJ h₁.memF hs ht hφ hc)
      (bridge_integrable (s := s) (t := t) hΩ h₂.memJ h₂.memF hs ht hφ hc)
    rw [← e1, ← e2] at e3
    have e4 : ∀ z : ℝ × E n, F₁ z.1 z.2 * φ z.2 - F₂ z.1 z.2 * φ z.2 -
        ∑ i, (J₁ i z.1 z.2 * partialDeriv i φ z.2 - J₂ i z.1 z.2 * partialDeriv i φ z.2) =
        (F₁ z.1 z.2 * φ z.2 - ∑ i, J₁ i z.1 z.2 * partialDeriv i φ z.2) -
          (F₂ z.1 z.2 * φ z.2 - ∑ i, J₂ i z.1 z.2 * partialDeriv i φ z.2) := fun z => by
      rw [Finset.sum_sub_distrib]
      ring
    simp only [e4]
    rw [e3]
    ring

private theorem Evol.affine {τ : ℝ} {Z : ℝ → E n → ℝ} {D J : Fin n → ℝ → E n → ℝ}
    {F : ℝ → E n → ℝ} (hΩ : IsSmoothBoundedDomain Ω) (h : Evol Ω τ Z D J F) (α β : ℝ) :
    Evol Ω τ (fun t x => α * Z t x + β) (fun i t x => α * D i t x)
      (fun i t x => α * J i t x) (fun t x => α * F t x) := by
  have hfin := (⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩ :
    IsFiniteMeasure (volume.restrict Ω))
  have hfc : IsFiniteMeasure (cylMeasure τ Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_cylMeasure hΩ τ
  refine ⟨⟨(h.l2h1.1.const_mul α).add (memLp_const β), fun i => (h.l2h1.2.1 i).const_mul α, ?_⟩,
    ⟨fun t ht => ((h.cont.1 t ht).const_mul α).add (memLp_const β), fun s hs => ?_⟩,
    fun i => (h.memJ i).const_mul α, h.memF.const_mul α, fun φ hφ hc s t hs hst ht => ?_⟩
  · filter_upwards [h.l2h1.2.2, bridge_slices h.l2h1] with t h1 m1 i ψ hψ
    obtain ⟨hψ0, hψ1⟩ := bridge_test hΩ hψ.1 hψ.2.1
    have h0 : (∫ x in Ω, β * partialDeriv i ψ x) = 0 := by
      rw [integral_const_mul,
        Domains.Biology.CancerGenomics.CahnHilliardDarcySolute.integral_partialDeriv_eq_zero hψ,
        mul_zero]
    have h2 := h1 i ψ hψ
    simp only [add_mul, mul_assoc]
    rw [integral_add ((bridge_mul m1.1 (hψ1 i)).const_mul α)
      (((hψ1 i).integrable one_le_two).const_mul β), h0, integral_const_mul, integral_const_mul, h2]
    ring
  · have h0 := ENNReal.Tendsto.const_mul (a := ‖α‖ₑ) (h.cont.2 s hs) (Or.inr eNorm_ne_top)
    rw [mul_zero] at h0
    refine h0.congr fun t => ?_
    rw [← eLpNorm_const_smul]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · obtain ⟨hφ0, -⟩ := bridge_test hΩ hφ hc
    have hz {r : ℝ} (hr : r ∈ Icc 0 τ) :
        (∫ x in Ω, (α * Z r x + β) * φ x) = α * (∫ x in Ω, Z r x * φ x) + ∫ x in Ω, β * φ x := by
      simp only [add_mul, mul_assoc]
      rw [integral_add ((bridge_mul (h.cont.1 r hr) hφ0).const_mul α)
        ((hφ0.integrable one_le_two).const_mul β), integral_const_mul]
    have e1 := h.eq φ hφ hc s t hs hst ht
    rw [hz ⟨hs, hst.trans ht⟩, hz ⟨hs.trans hst, ht⟩]
    have e4 : ∀ z : ℝ × E n, α * F z.1 z.2 * φ z.2 -
        ∑ i, α * J i z.1 z.2 * partialDeriv i φ z.2 =
        α * (F z.1 z.2 * φ z.2 - ∑ i, J i z.1 z.2 * partialDeriv i φ z.2) := fun z => by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_assoc]
    have e2 := integral_const_mul (μ := volume.restrict (Ioo s t ×ˢ Ω)) α
      fun z : ℝ × E n => F z.1 z.2 * φ z.2 - ∑ i, J i z.1 z.2 * partialDeriv i φ z.2
    simp only [e4]
    rw [e2, ← e1]
    ring

private theorem Evol.toEvolB {τ : ℝ} {Z : ℝ → E n → ℝ} {D J : Fin n → ℝ → E n → ℝ}
    {F : ℝ → E n → ℝ} (h : Evol Ω τ Z D J F) : EvolB Ω τ Z D J F (fun _ => 0) :=
  ⟨h.l2h1, h.cont, h.memJ, h.memF, fun _ => le_rfl, integrableOn_zero,
    fun φ hφ hc _ s t hs hst ht => by simp [h.eq φ hφ hc s t hs hst ht]⟩

private theorem evol_of_weak {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hτ : 0 < τ)
    {a Z F : ℝ → E n → ℝ} {DZ : Fin n → ℝ → E n → ℝ} {Z₀ : E n → ℝ}
    (hw : IsWeakEquation τ Ω a Z DZ Z₀ F fun _ _ => 0)
    (hA : ∀ i, MemLp (fun p : ℝ × E n => a p.1 p.2 * DZ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF : MemLp (uncurry F) 2 (cylMeasure τ Ω)) :
    Evol Ω τ Z DZ (fun i t x => a t x * DZ i t x) F :=
  ⟨hw.1, hw.2.1, hA, hF, fun φ hφ hc s t hs hst ht => by
    simpa using (bridge_flux hΩ hτ hw hA hF MemLp.zero hφ hc hs hst ht).2⟩

private theorem evolB_of_weak {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hτ : 0 < τ)
    {a₁ a₂ Z₁ Z₂ F₁ F₂ g₁ g₂ : ℝ → E n → ℝ} {D₁ D₂ : Fin n → ℝ → E n → ℝ} {Z₀ : E n → ℝ}
    (h₁ : IsWeakEquation τ Ω a₁ Z₁ D₁ Z₀ F₁ g₁) (h₂ : IsWeakEquation τ Ω a₂ Z₂ D₂ Z₀ F₂ g₂)
    (hA₁ : ∀ i, MemLp (fun p : ℝ × E n => a₁ p.1 p.2 * D₁ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hA₂ : ∀ i, MemLp (fun p : ℝ × E n => a₂ p.1 p.2 * D₂ i p.1 p.2) 2 (cylMeasure τ Ω))
    (hF₁ : MemLp (uncurry F₁) 2 (cylMeasure τ Ω)) (hF₂ : MemLp (uncurry F₂) 2 (cylMeasure τ Ω))
    (hg₁ : MemLp (uncurry g₁) 2 (lateralMeasure τ Ω))
    (hg₂ : MemLp (uncurry g₂) 2 (lateralMeasure τ Ω)) :
    EvolB Ω τ (fun t x => Z₁ t x - Z₂ t x) (fun i t x => D₁ i t x - D₂ i t x)
      (fun i t x => a₁ t x * D₁ i t x - a₂ t x * D₂ i t x) (fun t x => F₁ t x - F₂ t x)
      (fun r => ∫ x, |g₁ r x - g₂ r x| ∂surfaceMeasure Ω) := by
  have hfs : IsFiniteMeasure (surfaceMeasure Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.finiteSurface hΩ
  have hfl : IsFiniteMeasure (lateralMeasure τ Ω) := by
    unfold lateralMeasure
    infer_instance
  have hZ := bridge_sub_class hΩ h₁.1 h₂.1 h₁.2.1 h₂.2.1
  have hgi : Integrable (fun p : ℝ × E n => g₁ p.1 p.2 - g₂ p.1 p.2) (lateralMeasure τ Ω) :=
    (hg₁.sub hg₂).integrable one_le_two
  have hslice := hgi.prod_right_ae
  refine ⟨hZ.1, hZ.2, fun i => (hA₁ i).sub (hA₂ i), hF₁.sub hF₂,
    fun r => integral_nonneg fun x => abs_nonneg _, hgi.abs.integral_prod_left,
    fun φ hφ hc hφ1 s t hs hst ht => ?_⟩
  obtain ⟨i1, e1⟩ := bridge_flux hΩ hτ h₁ hA₁ hF₁ hg₁ hφ hc hs hst ht
  obtain ⟨i2, e2⟩ := bridge_flux hΩ hτ h₂ hA₂ hF₂ hg₂ hφ hc hs hst ht
  have hsub : Ioo s t ⊆ Ioo 0 τ := Ioo_subset_Ioo hs ht
  obtain ⟨hφ0, -⟩ := bridge_test hΩ hφ hc
  have hz {Z : ℝ → E n → ℝ} (h : IsContL2 τ Ω Z) {r : ℝ} (hr : r ∈ Icc 0 τ) :
      Integrable (fun x => Z r x * φ x) (volume.restrict Ω) := (h.1 r hr).integrable_mul hφ0
  have hs' : s ∈ Icc 0 τ := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 τ := ⟨hs.trans hst, ht⟩
  have e3 := integral_sub
    (bridge_integrable (s := s) (t := t) (J := fun i t x => a₁ t x * D₁ i t x) hΩ hA₁ hF₁ hs ht
      hφ hc)
    (bridge_integrable (s := s) (t := t) (J := fun i t x => a₂ t x * D₂ i t x) hΩ hA₂ hF₂ hs ht
      hφ hc)
  have e4 : ∀ z : ℝ × E n, F₁ z.1 z.2 * φ z.2 - F₂ z.1 z.2 * φ z.2 -
      ∑ i, (a₁ z.1 z.2 * D₁ i z.1 z.2 * partialDeriv i φ z.2 -
        a₂ z.1 z.2 * D₂ i z.1 z.2 * partialDeriv i φ z.2) =
      (F₁ z.1 z.2 * φ z.2 - ∑ i, a₁ z.1 z.2 * D₁ i z.1 z.2 * partialDeriv i φ z.2) -
        (F₂ z.1 z.2 * φ z.2 - ∑ i, a₂ z.1 z.2 * D₂ i z.1 z.2 * partialDeriv i φ z.2) := fun z => by
    rw [Finset.sum_sub_distrib]
    ring
  simp only [sub_mul, e4]
  rw [integral_sub (hz h₁.2.1 ht') (hz h₂.2.1 ht'),
    integral_sub (hz h₁.2.1 hs') (hz h₂.2.1 hs'), e3]
  have e5 : (∫ x in Ω, Z₁ t x * φ x) - (∫ x in Ω, Z₂ t x * φ x) -
      ((∫ x in Ω, Z₁ s x * φ x) - ∫ x in Ω, Z₂ s x * φ x) -
      ((∫ z in Ioo s t ×ˢ Ω, (F₁ z.1 z.2 * φ z.2 -
          ∑ i, a₁ z.1 z.2 * D₁ i z.1 z.2 * partialDeriv i φ z.2)) -
        ∫ z in Ioo s t ×ˢ Ω, (F₂ z.1 z.2 * φ z.2 -
          ∑ i, a₂ z.1 z.2 * D₂ i z.1 z.2 * partialDeriv i φ z.2)) =
      ∫ r in Ioo s t, ((∫ x, g₁ r x * φ x ∂surfaceMeasure Ω) -
        ∫ x, g₂ r x * φ x ∂surfaceMeasure Ω) := by
    rw [integral_sub (i1.mono_set hsub) (i2.mono_set hsub)]
    linarith
  rw [e5, ← Real.norm_eq_abs]
  have hβ : IntegrableOn (fun r => ∫ x, |g₁ r x - g₂ r x| ∂surfaceMeasure Ω) (Ioo 0 τ) :=
    hgi.abs.integral_prod_left
  refine norm_integral_le_of_norm_le (hβ.mono_set hsub) ?_
  have m1 := bridge_lateral_slices hΩ hg₁
  have m2 := bridge_lateral_slices hΩ hg₂
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hslice,
    ae_restrict_of_ae_restrict_of_subset hsub m1, ae_restrict_of_ae_restrict_of_subset hsub m2]
    with r hr h1 h2
  have hφs : MemLp φ 2 (surfaceMeasure Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
  rw [← integral_sub (bridge_mul h1 hφs) (bridge_mul h2 hφs)]
  refine norm_integral_le_of_norm_le hr.abs (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  change |g₁ r x * φ x - g₂ r x * φ x| ≤ |g₁ r x - g₂ r x|
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hφ1 x)

private theorem chain_cut {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (K : ℝ) : ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧
    (∃ C, ∀ y, |B y| ≤ C ∧ |deriv B y| ≤ C) ∧
    ∀ y, |y| ≤ K → B y = A y ∧ deriv B y = deriv A y := by
  let χ : ContDiffBump (0 : ℝ) := ⟨|K| + 1, |K| + 2, by positivity, by linarith⟩
  have hB : ContDiff ℝ ∞ fun y => χ y * A y := χ.contDiff.mul hA
  have hc : HasCompactSupport fun y => χ y * A y := χ.hasCompactSupport.mul_right
  obtain ⟨C₁, h₁⟩ := hB.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₂, h₂⟩ := (hB.continuous_deriv (by simp)).bounded_above_of_compact_support hc.deriv
  refine ⟨_, hB, ⟨max C₁ C₂, fun y => ⟨(h₁ y).trans (le_max_left _ _),
    (h₂ y).trans (le_max_right _ _)⟩⟩, fun y hy => ?_⟩
  have hev : (fun y => χ y * A y) =ᶠ[𝓝 y] A := by
    have hm : y ∈ ball (0 : ℝ) (|K| + 1) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      linarith [le_abs_self K]
    filter_upwards [isOpen_ball.mem_nhds hm] with z hz
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  exact ⟨hev.self_of_nhds, hev.deriv_eq⟩

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (tendsto_eLpNorm_dominated
  tendsto_eLpNorm_add) in
private theorem chain_lim {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℕ → α → ℝ}
    {c₀ : α → ℝ}
    {C : ℝ} (hc : ∀ k, AEStronglyMeasurable (c k) μ) (hb : ∀ k x, |c k x| ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun k => c k x) atTop (𝓝 (c₀ x))) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf₀ : MemLp f₀ 2 μ) (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (ht : Tendsto (fun k => eLpNorm (f k - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => c k x * f k x - c₀ x * f₀ x) 2 μ) atTop (𝓝 0) := by
  have hc₀ : AEStronglyMeasurable c₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hc hl
  have hb₀ : ∀ᵐ x ∂μ, |c₀ x| ≤ C := by
    filter_upwards [hl] with x hx
    exact le_of_tendsto hx.abs (Eventually.of_forall fun k => hb k x)
  have h1 : Tendsto (fun k => eLpNorm (fun x => c k x * (f k x - f₀ x)) 2 μ) atTop (𝓝 0) := by
    have hz : Tendsto (fun k => ENNReal.ofReal C * eLpNorm (f k - f₀) 2 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ht (.inr (ENNReal.ofReal_ne_top (r := C)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le)
      fun k => eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hc k).mul
        ((hf k).sub hf₀.aestronglyMeasurable)) (ae_of_all _ fun x => ?_) 2
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb k x) (norm_nonneg _)
  have h2 : Tendsto (fun k => eLpNorm (fun x => (c k x - c₀ x) * f₀ x) 2 μ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_dominated (b := fun x => (2 * C : ℝ) * f₀ x) (fun k =>
      ((hc k).sub hc₀).mul hf₀.aestronglyMeasurable) (hf₀.const_mul _) (fun k => ?_) ?_
    · filter_upwards [hb₀] with x hx
      have h0 := (abs_nonneg _).trans hx
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C)]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hb k x]
    · filter_upwards [hl] with x hx
      simpa using (hx.sub_const (c₀ x)).mul_const (f₀ x)
  refine (tendsto_eLpNorm_add h1 h2).congr fun k => ?_
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

private theorem chain_partial_mul {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y * g y) x _ = _
  change fderiv ℝ (fun y => f y * g y) x = _ at this
  rw [this]
  change f x * fderiv ℝ g x _ + g x * fderiv ℝ f x _ = _
  change _ = fderiv ℝ f x _ * g x + f x * fderiv ℝ g x _
  ring

private theorem chain_partial_comp {f : E n → ℝ} {A : ℝ → ℝ} {x : E n}
    (hA : DifferentiableAt ℝ A (f x))
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    partialDeriv i (fun y => A (f y)) x = deriv A (f x) * partialDeriv i f x := by
  have := (hA.hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  change fderiv ℝ (A ∘ f) x _ = _
  rw [this]
  rfl

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (exists_smooth_approx
  isFiniteMeasure_domain tendsto_eLpNorm_add partialDeriv_continuous) in
private theorem chain_approx (hΩ : IsSmoothBoundedDomain Ω) {u v : E n → ℝ}
    {Du Dv : Fin n → E n → ℝ}
    (hu : IsH1 Ω u Du) (hv : IsH1 Ω v Dv) {K : ℝ} (bu : ∀ᵐ x ∂volume.restrict Ω, |u x| ≤ K)
    (bv : ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ K) {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∃ φ : ℕ → E n → ℝ, (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k)) ∧
      Tendsto (fun k => eLpNorm (φ k - fun x => η x * (A (u x) * B (v x))) 2
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - fun x =>
        partialDeriv i η x * (A (u x) * B (v x)) + η x * (deriv A (u x) * Du i x * B (v x) +
          A (u x) * (deriv B (v x) * Dv i x))) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
  have := isFiniteMeasure_domain hΩ
  obtain ⟨A', hA', ⟨CA, hCA⟩, hAA⟩ := chain_cut hA K
  obtain ⟨B', hB', ⟨CB, hCB⟩, hBB⟩ := chain_cut hB K
  obtain ⟨φ, hφ, hφu, hφD⟩ := exists_smooth_approx hΩ hu
  obtain ⟨ψ, hψ, hψv, hψD⟩ := exists_smooth_approx hΩ hv
  obtain ⟨ns, hns, haeu⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hφu
    ).exists_seq_tendsto_ae
  obtain ⟨ms, hms, haev⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (hψv.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hsub := (hns.comp hms).tendsto_atTop
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  let p (k : ℕ) := φ (ns (ms k))
  let q (k : ℕ) := ψ (ns (ms k))
  have hp (k : ℕ) : ContDiff ℝ ∞ (p k) := (hφ _).1
  have hq (k : ℕ) : ContDiff ℝ ∞ (q k) := (hψ _).1
  have hpu : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k => p k x) atTop (𝓝 (u x)) := by
    filter_upwards [haeu] with x hx using hx.comp hms.tendsto_atTop
  have hqv : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k => q k x) atTop (𝓝 (v x)) := haev
  have hdA : Continuous (deriv A') := hA'.continuous_deriv (by simp)
  have hdB : Continuous (deriv B') := hB'.continuous_deriv (by simp)
  have h1 : Tendsto (fun _ : ℕ => eLpNorm ((fun _ : E n => (1 : ℝ)) - fun _ => (1 : ℝ)) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by simp
  have hbd (a b c : ℝ) {Ca Cb Cc : ℝ} (ha : |a| ≤ Ca) (hb : |b| ≤ Cb) (hc : |c| ≤ Cc) :
      |a * (b * c)| ≤ Ca * (Cb * Cc) := by
    rw [abs_mul, abs_mul]
    have := (abs_nonneg _).trans ha
    have := (abs_nonneg _).trans hb
    gcongr
  refine ⟨fun k x => η x * (A' (p k x) * B' (q k x)), fun k => ⟨hη.mul ((hA'.comp (hp k)).mul
    (hB'.comp (hq k))), hηc.mul_right⟩, ?_, fun i => ?_⟩
  · have h0 := chain_lim (c := fun k x => η x * (A' (p k x) * B' (q k x)))
      (c₀ := fun x => η x * (A' (u x) * B' (v x))) (C := Cη * (CA * CB))
      (f := fun _ _ => (1 : ℝ)) (f₀ := fun _ => 1) (μ := volume.restrict Ω)
      (fun k => (hη.continuous.mul ((hA'.continuous.comp (hp k).continuous).mul
        (hB'.continuous.comp (hq k).continuous))).aestronglyMeasurable)
      (fun k x => hbd _ _ _ (hCη x) (hCA _).1 (hCB _).1) (by
        filter_upwards [hpu, hqv] with x h1 h2
        exact (((hA'.continuous.tendsto _).comp h1).mul
          ((hB'.continuous.tendsto _).comp h2)).const_mul _) (memLp_const 1)
      (fun _ => aestronglyMeasurable_const) h1
    refine h0.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [bu, bv] with x hx hx'
    simp only [Pi.sub_apply, mul_one, (hAA _ hx).1, (hBB _ hx').1]
  · obtain ⟨Cd, hCd⟩ := (partialDeriv_continuous hη i).bounded_above_of_compact_support
      (hηc.fderiv_apply ℝ _)
    have h0 := chain_lim (c := fun k x => partialDeriv i η x * (A' (p k x) * B' (q k x)))
      (c₀ := fun x => partialDeriv i η x * (A' (u x) * B' (v x))) (C := Cd * (CA * CB))
      (f := fun _ _ => (1 : ℝ)) (f₀ := fun _ => 1) (μ := volume.restrict Ω)
      (fun k => ((partialDeriv_continuous hη i).mul ((hA'.continuous.comp (hp k).continuous).mul
        (hB'.continuous.comp (hq k).continuous))).aestronglyMeasurable)
      (fun k x => hbd _ _ _ (hCd x) (hCA _).1 (hCB _).1) (by
        filter_upwards [hpu, hqv] with x h1 h2
        exact (((hA'.continuous.tendsto _).comp h1).mul
          ((hB'.continuous.tendsto _).comp h2)).const_mul _) (memLp_const 1)
      (fun _ => aestronglyMeasurable_const) h1
    have h2 := chain_lim (c := fun k x => η x * (deriv A' (p k x) * B' (q k x)))
      (c₀ := fun x => η x * (deriv A' (u x) * B' (v x))) (C := Cη * (CA * CB))
      (f := fun k => partialDeriv i (p k)) (f₀ := Du i) (μ := volume.restrict Ω)
      (fun k => (hη.continuous.mul ((hdA.comp (hp k).continuous).mul
        (hB'.continuous.comp (hq k).continuous))).aestronglyMeasurable)
      (fun k x => hbd _ _ _ (hCη x) (hCA _).2 (hCB _).1) (by
        filter_upwards [hpu, hqv] with x h1 h2
        exact (((hdA.tendsto _).comp h1).mul
          ((hB'.continuous.tendsto _).comp h2)).const_mul _) (hu.2 i).1
      (fun k => (partialDeriv_continuous (hp k) i).aestronglyMeasurable) ((hφD i).comp hsub)
    have h3 := chain_lim (c := fun k x => η x * (A' (p k x) * deriv B' (q k x)))
      (c₀ := fun x => η x * (A' (u x) * deriv B' (v x))) (C := Cη * (CA * CB))
      (f := fun k => partialDeriv i (q k)) (f₀ := Dv i) (μ := volume.restrict Ω)
      (fun k => (hη.continuous.mul ((hA'.continuous.comp (hp k).continuous).mul
        (hdB.comp (hq k).continuous))).aestronglyMeasurable)
      (fun k x => hbd _ _ _ (hCη x) (hCA _).1 (hCB _).2) (by
        filter_upwards [hpu, hqv] with x h1 h2
        exact (((hA'.continuous.tendsto _).comp h1).mul
          ((hdB.tendsto _).comp h2)).const_mul _) (hv.2 i).1
      (fun k => (partialDeriv_continuous (hq k) i).aestronglyMeasurable) ((hψD i).comp hsub)
    refine (tendsto_eLpNorm_add (tendsto_eLpNorm_add h0 h2) h3).congr fun k =>
      eLpNorm_congr_ae ?_
    filter_upwards [bu, bv] with x hx hx'
    have e1 := chain_partial_mul (f := η) (g := fun x => A' (p k x) * B' (q k x)) (x := x)
      (hη.differentiable (by simp) x) (((hA'.comp (hp k)).mul
        (hB'.comp (hq k))).differentiable (by simp) x) i
    have e2 := chain_partial_mul (f := fun x => A' (p k x)) (g := fun x => B' (q k x)) (x := x)
      ((hA'.comp (hp k)).differentiable (by simp) x) ((hB'.comp (hq k)).differentiable
        (by simp) x) i
    have e3 := chain_partial_comp (f := p k) (A := A') (x := x) (hA'.differentiable (by simp) _)
      ((hp k).differentiable (by simp) x) i
    have e4 := chain_partial_comp (f := q k) (A := B') (x := x) (hB'.differentiable (by simp) _)
      ((hq k).differentiable (by simp) x) i
    simp only [Pi.sub_apply, Pi.add_apply, mul_one]
    rw [e1, e2, e3, e4, (hAA _ hx).1, (hAA _ hx).2, (hBB _ hx').1, (hBB _ hx').2]
    ring

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg zeroExt cylMeasure_eq
  smoothDomain_isOpen integral_prod_mul_eq_avg partialDeriv_continuous partialDeriv_compact) in
private theorem chain_incr_smooth {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {Z : ℝ → E n → ℝ}
    {DZ J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} (hZ : Evol Ω τ Z DZ J F) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {r s : ℝ} (hs : 0 < s) (hr : s < r)
    (hrτ : r < τ) :
    (∫ x in Ω, (Z r x - Z (r - s) x) * φ x) =
      s * ((∫ x in Ω, avg s (zeroExt τ Ω F) (r, x) * φ x) -
        ∑ i, ∫ x in Ω, avg s (zeroExt τ Ω (J i)) (r, x) * partialDeriv i φ x) := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have hφ2 : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hφ3 (i : Fin n) : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    (partialDeriv_continuous hφ i).memLp_of_hasCompactSupport (partialDeriv_compact hc i)
  have h := hZ.eq φ hφ hc (r - s) r (by linarith) (by linarith) hrτ.le
  simp only [sub_mul]
  rw [integral_sub (f := fun x => Z r x * φ x) (g := fun x => Z (r - s) x * φ x)
    ((hZ.cont.1 r ⟨by linarith, hrτ.le⟩).integrable_mul hφ2)
    ((hZ.cont.1 (r - s) ⟨by linarith, by linarith⟩).integrable_mul hφ2)]
  refine h.trans ?_
  have hA := hZ.memJ
  have hF := hZ.memF
  rw [cylMeasure_eq] at hA hF
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo (r - s) r)
  have hsub : ν.prod μ ≤ (volume.restrict (Ioo 0 τ)).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo (sub_pos.mpr hr).le hrτ.le) le_rfl)
      le_rfl
  have hF1 : Integrable (fun p : ℝ × E n => F p.1 p.2 * φ p.2) (ν.prod μ) :=
    (hF.mono_measure hsub).integrable_mul (hφ2.comp_snd ν)
  have hA1 (i : Fin n) : Integrable (fun p : ℝ × E n => J i p.1 p.2 *
      partialDeriv i φ p.2) (ν.prod μ) :=
    ((hA i).mono_measure hsub).integrable_mul ((hφ3 i).comp_snd ν)
  have hsum := integrable_finsetSum Finset.univ fun i _ => hA1 i
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_sub hF1 hsum,
    integral_finsetSum _ fun i _ => hA1 i, integral_prod_mul_eq_avg ho hs hr hrτ hF1, mul_sub,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_prod_mul_eq_avg ho hs hr hrτ (hA1 i)

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg zeroExt
  partialDeriv_continuous partialDeriv_compact) in
private theorem chain_incr {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {Z : ℝ → E n → ℝ}
    {DZ J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} (hZ : Evol Ω τ Z DZ J F) {r s : ℝ}
    (hs : 0 < s) (hr : s < r) (hrτ : r < τ)
    (hF' : MemLp (fun x => avg s (zeroExt τ Ω F) (r, x)) 2 (volume.restrict Ω))
    (hJ' : ∀ i, MemLp (fun x => avg s (zeroExt τ Ω (J i)) (r, x)) 2 (volume.restrict Ω))
    {ζ : E n → ℝ} {Dζ : Fin n → E n → ℝ} (hζ : MemLp ζ 2 (volume.restrict Ω))
    (hDζ : ∀ i, MemLp (Dζ i) 2 (volume.restrict Ω)) {φ : ℕ → E n → ℝ}
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k))
    (h0 : Tendsto (fun k => eLpNorm (φ k - ζ) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - Dζ i) 2 (volume.restrict Ω))
      atTop (𝓝 0)) :
    (∫ x in Ω, (Z r x - Z (r - s) x) * ζ x) =
      s * ((∫ x in Ω, avg s (zeroExt τ Ω F) (r, x) * ζ x) -
        ∑ i, ∫ x in Ω, avg s (zeroExt τ Ω (J i)) (r, x) * Dζ i x) := by
  have hφm (k : ℕ) : MemLp (φ k) 2 (volume.restrict Ω) :=
    (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2
  have hφm1 (k : ℕ) (i : Fin n) : MemLp (partialDeriv i (φ k)) 2 (volume.restrict Ω) :=
    (partialDeriv_continuous (hφ k).1 i).memLp_of_hasCompactSupport
      (partialDeriv_compact (hφ k).2 i)
  have hlim {u : E n → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) {f : ℕ → E n → ℝ} {f' : E n → ℝ}
      (hf : ∀ k, MemLp (f k) 2 (volume.restrict Ω)) (hf' : MemLp f' 2 (volume.restrict Ω))
      (ht : Tendsto (fun k => eLpNorm (f k - f') 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun k => ∫ x in Ω, u x * f k x) atTop (𝓝 (∫ x in Ω, u x * f' x)) :=
    ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => hu) hf hu hf' (by simp) ht
  refine tendsto_nhds_unique (hlim (u := fun x => Z r x - Z (r - s) x)
    ((hZ.cont.1 r ⟨by linarith, hrτ.le⟩).sub (hZ.cont.1 (r - s) ⟨by linarith, by linarith⟩))
    hφm hζ h0) ?_
  have hR := ((hlim hF' hφm hζ h0).sub (tendsto_finsetSum Finset.univ fun i _ =>
    hlim (hJ' i) (fun k => hφm1 k i) (hDζ i) (h1 i))).const_mul s
  exact hR.congr fun k => (chain_incr_smooth hΩ hZ (hφ k).1 (hφ k).2 hs hr hrτ).symm

private theorem chain_taylor1 {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (K : ℝ) : ∃ C, 0 ≤ C ∧
    (∀ y, |y| ≤ K → |G y| ≤ C ∧ |deriv G y| ≤ C) ∧ ∀ y z, |y| ≤ K → |z| ≤ K →
      |G y - G z - deriv G y * (y - z)| ≤ C * (y - z) ^ 2 := by
  have hG1 : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  obtain ⟨C₀, h₀⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  obtain ⟨C₁, h₁⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
    hG1.continuous.continuousOn
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
    (hG1.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 (max C₀ (max C₁ C₂)), le_max_left _ _, fun y hy => ⟨?_, ?_⟩, fun y z hy hz => ?_⟩
  · exact (h₀ y (abs_le.mp hy)).trans (by simp)
  · exact (h₁ y (abs_le.mp hy)).trans (by simp)
  have hC : C₂ ≤ max 0 (max C₀ (max C₁ C₂)) := by simp
  have hC2 : 0 ≤ C₂ := (norm_nonneg _).trans (h₂ y (abs_le.mp hy))
  have hsub : uIcc y z ⊆ Icc (-K) K := uIcc_subset_Icc (abs_le.mp hy) (abs_le.mp hz)
  have hd (p : ℝ) (hp : p ∈ uIcc y z) : ‖deriv G p - deriv G y‖ ≤ C₂ * |y - z| := by
    have := (convex_uIcc y z).norm_image_sub_le_of_norm_deriv_le (f := deriv G) (C := C₂)
      (fun x _ => hG1.differentiable (by simp) x) (fun x hx => h₂ x (hsub hx)) left_mem_uIcc hp
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC2)
    rw [Real.norm_eq_abs, abs_sub_comm y z]
    exact abs_sub_left_of_mem_uIcc hp
  have h3 := (convex_uIcc y z).norm_image_sub_le_of_norm_deriv_le
    (f := fun p => G p - deriv G y * p) (C := C₂ * |y - z|)
    (fun x _ => (hG.differentiable (by simp) x).sub (differentiableAt_id.const_mul _))
    (fun x hx => by
      have he : deriv (fun p => G p - deriv G y * p) x = deriv G x - deriv G y := by
        have := ((hG.differentiable (by simp) x).hasDerivAt.fun_sub
          ((hasDerivAt_id x).const_mul (deriv G y))).deriv
        simpa using this
      rw [he]
      exact hd x hx) right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← pow_two] at h3
  calc |G y - G z - deriv G y * (y - z)| =
        |G y - deriv G y * y - (G z - deriv G y * z)| := by ring_nf
    _ ≤ C₂ * (y - z) ^ 2 := h3
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (sq_nonneg _)

private theorem chain_taylor {G Φ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ ∞ Φ) (K : ℝ) :
    ∃ C, 0 ≤ C ∧ (∀ y z, |y| ≤ K → |z| ≤ K → |G y * Φ z| ≤ C ∧ |deriv G y * Φ z| ≤ C ∧
      |G y * deriv Φ z| ≤ C) ∧ ∀ y z y' z', |y| ≤ K → |z| ≤ K → |y'| ≤ K → |z'| ≤ K →
      |G y * Φ z - G y' * Φ z' - (deriv G y * Φ z * (y - y') + G y * deriv Φ z * (z - z'))| ≤
        C * ((y - y') ^ 2 + (z - z') ^ 2) := by
  obtain ⟨A, hA, hA1, hA2⟩ := chain_taylor1 hG K
  obtain ⟨B, hB, hB1, hB2⟩ := chain_taylor1 hΦ K
  have hm (a b : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    gcongr
  refine ⟨4 * (A * B), by positivity, fun y z hy hz => ⟨?_, ?_, ?_⟩,
    fun y z y' z' hy hz hy' hz' => ?_⟩
  · linarith [hm _ _ (hA1 y hy).1 (hB1 z hz).1, mul_nonneg hA hB]
  · linarith [hm _ _ (hA1 y hy).2 (hB1 z hz).1, mul_nonneg hA hB]
  · linarith [hm _ _ (hA1 y hy).1 (hB1 z hz).2, mul_nonneg hA hB]
  have h1 := hA2 y y' hy hy'
  have h2 := hB2 z z' hz hz'
  have e : G y * Φ z - G y' * Φ z' - (deriv G y * Φ z * (y - y') + G y * deriv Φ z * (z - z')) =
      (G y - G y' - deriv G y * (y - y')) * Φ z + G y * (Φ z - Φ z' - deriv Φ z * (z - z')) -
        (G y - G y') * (Φ z - Φ z') := by ring
  have hl {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {C : ℝ} (hC : ∀ y, |y| ≤ K → |H y| ≤ C ∧
      |deriv H y| ≤ C) {p q : ℝ} (hp : |p| ≤ K) (hq : |q| ≤ K) : |H p - H q| ≤ C * |p - q| := by
    have := (convex_Icc (-K) K).norm_image_sub_le_of_norm_deriv_le (f := H) (C := C)
      (fun x _ => hH.differentiable (by simp) x) (fun x hx => (hC x (abs_le.mpr hx)).2)
      (abs_le.mp hq) (abs_le.mp hp)
    exact this
  have h3 := hl hG hA1 hy hy'
  have h4 := hl hΦ hB1 hz hz'
  have t1 : |(G y - G y' - deriv G y * (y - y')) * Φ z| ≤ A * (y - y') ^ 2 * B := by
    rw [abs_mul]
    gcongr
    exact (hB1 z hz).1
  have t2 : |G y * (Φ z - Φ z' - deriv Φ z * (z - z'))| ≤ A * (B * (z - z') ^ 2) := by
    rw [abs_mul]
    gcongr
    exact (hA1 y hy).1
  have t3 : |(G y - G y') * (Φ z - Φ z')| ≤ A * |y - y'| * (B * |z - z'|) := by
    rw [abs_mul]
    gcongr
  have t4 : A * |y - y'| * (B * |z - z'|) ≤ A * B * ((y - y') ^ 2 + (z - z') ^ 2) := by
    have := two_mul_le_add_sq |y - y'| |z - z'|
    rw [sq_abs, sq_abs] at this
    have h0 : 0 ≤ |y - y'| * |z - z'| := by positivity
    calc A * |y - y'| * (B * |z - z'|) = A * B * (|y - y'| * |z - z'|) := by ring
      _ ≤ _ := by
        gcongr
        linarith
  rw [e]
  calc _ ≤ |(G y - G y' - deriv G y * (y - y')) * Φ z| +
        |G y * (Φ z - Φ z' - deriv Φ z * (z - z'))| + |(G y - G y') * (Φ z - Φ z')| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      have := mul_nonneg (mul_nonneg hA hB) (sq_nonneg (y - y'))
      have := mul_nonneg (mul_nonneg hA hB) (sq_nonneg (z - z'))
      nlinarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (abs_integral_mul_le) in
private theorem chain_energy_cont {τ : ℝ} [IsFiniteMeasure (volume.restrict Ω)] {w Z : ℝ → E n → ℝ}
    (hw : IsContL2 τ Ω w) (hZ : IsContL2 τ Ω Z) {K : ℝ}
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (bZ : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K) {G Φ : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ ∞ Φ) {η : E n → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) :
    ContinuousOn (fun t => ∫ x in Ω, η x * (G (w t x) * Φ (Z t x))) (Icc 0 τ) := by
  obtain ⟨C, hC, hC1, hC2⟩ := chain_taylor hG hΦ K
  obtain ⟨M, hM⟩ := hη.bounded_above_of_compact_support hηc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hm (t : ℝ) (ht : t ∈ Icc 0 τ) : MemLp (fun x => η x * (G (w t x) * Φ (Z t x))) 2
      (volume.restrict Ω) := by
    refine MemLp.of_bound (hη.aestronglyMeasurable.mul
      ((hG.continuous.comp_aestronglyMeasurable (hw.1 t ht).aestronglyMeasurable).mul
      (hΦ.continuous.comp_aestronglyMeasurable (hZ.1 t ht).aestronglyMeasurable))) (M * C) ?_
    filter_upwards [bw t ht, bZ t ht] with x h1 h2
    rw [norm_mul]
    exact mul_le_mul (hM x) (hC1 _ _ h1 h2).1 (norm_nonneg _) hM0
  intro s hs
  have h1 : MemLp (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω) := memLp_const 1
  -- the increment is at most `M C' (|Δw| + |ΔZ|)`
  let e (f : ℝ → E n → ℝ) (t : ℝ) := (eLpNorm (f t - f s) 2 (volume.restrict Ω)).toReal *
    (eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)).toReal
  have he {f : ℝ → E n → ℝ} (hf : IsContL2 τ Ω f) :
      Tendsto (e f) (𝓝[Icc 0 τ] s) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hf.2 s hs)).mul_const
      (eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)).toReal
  have h0 : Tendsto (fun t => M * (C + C * (2 * |K|)) * (e w t + e Z t)) (𝓝[Icc 0 τ] s)
      (𝓝 0) := by
    simpa using ((he hw).add (he hZ)).const_mul (M * (C + C * (2 * |K|)))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hdw := (hw.1 t ht).sub (hw.1 s hs)
  have hdZ := (hZ.1 t ht).sub (hZ.1 s hs)
  have hit := (hm t ht).integrable (by norm_num)
  have his := (hm s hs).integrable (by norm_num)
  have hai {f : E n → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
      ∫ x in Ω, |f x| ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal *
        (eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)).toReal := by
    have h2 := (le_abs_self _).trans (abs_integral_mul_le hf.abs h1)
    simp only [mul_one] at h2
    refine h2.trans_eq ?_
    congr 2
    exact eLpNorm_norm _ hf.aestronglyMeasurable
  rw [Real.dist_eq, ← integral_sub hit his]
  calc _ ≤ ∫ x in Ω, |η x * (G (w t x) * Φ (Z t x)) - η x * (G (w s x) * Φ (Z s x))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Ω, M * (C + C * (2 * |K|)) * (|(w t - w s) x| + |(Z t - Z s) x|) := by
        refine integral_mono_ae (hit.sub his).abs (((hdw.integrable (by norm_num)).abs.add
          (hdZ.integrable (by norm_num)).abs).const_mul _) ?_
        filter_upwards [bw t ht, bZ t ht, bw s hs, bZ s hs] with x h1 h2 h3 h4
        have h5 := hC2 _ _ _ _ h1 h2 h3 h4
        obtain ⟨-, h6, h7⟩ := hC1 _ _ h1 h2
        change |η x * (G (w t x) * Φ (Z t x)) - η x * (G (w s x) * Φ (Z s x))| ≤
          M * (C + C * (2 * |K|)) * (|w t x - w s x| + |Z t x - Z s x|)
        rw [← mul_sub, abs_mul, mul_assoc]
        refine mul_le_mul (hM x) ?_ (abs_nonneg _) hM0
        have hq {a b : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ K) : (a - b) ^ 2 ≤ 2 * |K| * |a - b| := by
          rw [← sq_abs, pow_two]
          refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
          linarith [le_abs_self K]
        have h8 := hq h1 h3
        have h9 := hq h2 h4
        have h10 : |deriv G (w t x) * Φ (Z t x) * (w t x - w s x)| ≤ C * |w t x - w s x| := by
          rw [abs_mul]
          gcongr
        have h11 : |G (w t x) * deriv Φ (Z t x) * (Z t x - Z s x)| ≤ C * |Z t x - Z s x| := by
          rw [abs_mul]
          gcongr
        have h12 := mul_le_mul_of_nonneg_left (add_le_add h8 h9) hC
        rw [abs_le] at h5 h10 h11 ⊢
        constructor <;> nlinarith
    _ ≤ _ := by
        rw [integral_const_mul, integral_add (hdw.integrable (by norm_num)).abs
          (hdZ.integrable (by norm_num)).abs]
        gcongr
        · exact hai hdw
        · exact hai hdZ

private theorem chain_fubini {R : Set ℝ} {f : ℝ × E n → ℝ}
    (hf : Integrable f ((volume.restrict R).prod (volume.restrict Ω))) :
    ∫ z in R ×ˢ Ω, f z = ∫ r in R, ∫ x in Ω, f (r, x) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hf]

private theorem chain_strip {R : Set ℝ} {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) :
    MemLp f 2 ((volume.restrict R).prod (volume.restrict Ω)) := by
  refine hf.mono_measure ?_
  rw [Measure.volume_eq_prod]
  exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self

private theorem chain_strip_int {R : Set ℝ} {f g : ℝ × E n → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    Integrable (fun z => f z * g z) ((volume.restrict R).prod (volume.restrict Ω)) :=
  (chain_strip hf).integrable_mul (chain_strip hg)

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (abs_integral_mul_le) in
private theorem chain_strip_le {A : Set (ℝ × E n)} {f g : ℝ × E n → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : |∫ z in A, f z * g z| ≤
      (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  refine (abs_integral_mul_le (hf.mono_measure Measure.restrict_le_self)
    (hg.mono_measure Measure.restrict_le_self)).trans ?_
  exact mul_le_mul (ENNReal.toReal_mono hf.ne (eLpNorm_mono_measure _ Measure.restrict_le_self))
    (ENNReal.toReal_mono hg.ne (eLpNorm_mono_measure _ Measure.restrict_le_self))
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg tendsto_avg) in
private theorem chain_avg_mem {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) {h : ℕ → ℝ}
    (hh : ∀ k, 0 < h k) (h0 : Tendsto h atTop (𝓝 0)) :
    ∀ᶠ k in atTop, MemLp (avg (h k) f) 2 volume := by
  filter_upwards [(tendsto_avg hf hh h0).eventually_lt_const ENNReal.zero_lt_top] with k hk
  have : MemLp (fun p => avg (h k) f p - f p) 2 volume := hk
  exact (this.add hf).ae_eq (ae_of_all _ fun p => sub_add_cancel _ _)

private theorem chain_window {f : ℝ × E n → ℝ} (hΩ : MeasurableSet Ω) (hf : Integrable f volume)
    {s t : ℝ} {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in Ioo (s + h k) (t + h k) ×ˢ Ω, f z) atTop
      (𝓝 (∫ z in Ioo s t ×ˢ Ω, f z)) := by
  have hm (a b : ℝ) : MeasurableSet (Ioo a b ×ˢ Ω) := measurableSet_Ioo.prod hΩ
  simp only [← integral_indicator (hm _ _)]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun k => (hf.aestronglyMeasurable.indicator (hm _ _))) hf.norm
    (fun k => ae_of_all _ fun z => norm_indicator_le_norm_self _ _) ?_
  have hne : ∀ᵐ z : ℝ × E n, z.1 ≠ t := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume t)
  filter_upwards [hne] with z hz
  by_cases hzΩ : z.2 ∈ Ω
  · rcases lt_or_ge s z.1 with hs | hs
    · rcases lt_or_gt_of_ne hz with ht | ht
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h0.eventually (gt_mem_nhds (sub_pos.mpr hs))] with k hk
        have h1 : z ∈ Ioo s t ×ˢ Ω := ⟨⟨hs, ht⟩, hzΩ⟩
        have h2 : z ∈ Ioo (s + h k) (t + h k) ×ˢ Ω :=
          ⟨⟨by linarith, by linarith [hh k]⟩, hzΩ⟩
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h0.eventually (gt_mem_nhds (sub_pos.mpr ht))] with k hk
        have h1 : z ∉ Ioo s t ×ˢ Ω := fun h => absurd h.1.2 (not_lt.mpr ht.le)
        have h2 : z ∉ Ioo (s + h k) (t + h k) ×ˢ Ω := fun h => by linarith [h.1.2]
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    · refine tendsto_const_nhds.congr fun k => ?_
      have h1 : z ∉ Ioo s t ×ˢ Ω := fun h => absurd h.1.1 (not_lt.mpr hs)
      have h2 : z ∉ Ioo (s + h k) (t + h k) ×ˢ Ω := fun h => by linarith [h.1.1, hh k]
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  · refine tendsto_const_nhds.congr fun k => ?_
    have h1 : z ∉ Ioo s t ×ˢ Ω := fun h => hzΩ h.2
    have h2 : z ∉ Ioo (s + h k) (t + h k) ×ˢ Ω := fun h => hzΩ h.2
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg tendsto_avg) in
private theorem chain_lim_pair (hΩ : MeasurableSet Ω) {f g : ℝ × E n → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {s t : ℝ} {h : ℕ → ℝ} (hh : ∀ k, 0 < h k)
    (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in Ioo (s + h k) (t + h k) ×ˢ Ω, avg (h k) f z * g z) atTop
      (𝓝 (∫ z in Ioo s t ×ˢ Ω, f z * g z)) := by
  have h1 : Tendsto (fun k => (eLpNorm (fun p => avg (h k) f p - f p) 2 volume).toReal *
      (eLpNorm g 2 volume).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_avg hf hh h0)).mul_const (eLpNorm g 2 volume).toReal
  have h2 : Tendsto (fun k => ∫ z in Ioo (s + h k) (t + h k) ×ˢ Ω, (avg (h k) f z - f z) * g z)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [chain_avg_mem hf hh h0] with k hk
    exact chain_strip_le (hk.sub hf) hg
  have h3 := h2.add (chain_window (s := s) (t := t) hΩ (hf.integrable_mul hg) hh h0)
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [chain_avg_mem hf hh h0] with k hk
  have i1 : Integrable (fun z => (avg (h k) f z - f z) * g z) volume :=
    (hk.sub hf).integrable_mul hg
  have i2 : Integrable (fun z => f z * g z) volume := hf.integrable_mul hg
  refine (integral_add i1.integrableOn i2.integrableOn).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (avg (h k) f z - f z) * g z + f z * g z = _
  ring

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg tendsto_avg
  tendsto_translate) in
private theorem chain_lim_shift {f g : ℝ × E n → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) {s t : ℝ} {h : ℕ → ℝ} (hh : ∀ k, 0 < h k)
    (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z in Ioo (s + h k) (t + h k) ×ˢ Ω,
      avg (h k) f z * (g z - g (z - (h k, 0)))) atTop (𝓝 0) := by
  have : (volume : Measure (ℝ × E n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hy : Tendsto (fun k => ((h k, 0) : ℝ × E n)) atTop (𝓝 0) := by
    rw [← Prod.mk_zero_zero]
    exact h0.prodMk_nhds tendsto_const_nhds
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((tendsto_translate hg).comp hy)
  have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_avg hf hh h0)).add_const (eLpNorm f 2 volume).toReal
  have h3 := h2.mul h1
  rw [ENNReal.toReal_zero, mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [chain_avg_mem hf hh h0] with k hk
  have hs : MemLp (fun z => g (z - (h k, 0))) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_sub_right volume _)
  refine (chain_strip_le hk (hg.sub hs)).trans ?_
  have e1 : eLpNorm (g - fun z => g (z - (h k, 0))) 2 volume =
      eLpNorm (fun z => g (z - (h k, 0)) - g z) 2 volume := eLpNorm_sub_comm _ _ _ _
  have e2 : eLpNorm (avg (h k) f) 2 volume ≤
      eLpNorm (fun p => avg (h k) f p - f p) 2 volume + eLpNorm f 2 volume := by
    have := eLpNorm_add_le (f := fun p => avg (h k) f p - f p) (g := f) (μ := volume) (p := 2)
      (by norm_num)
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext p
    simp
  have e3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hk.sub hf).ne, hf.ne⟩) e2
  rw [ENNReal.toReal_add (hk.sub hf).ne hf.ne] at e3
  have e4 : (g - fun z => g (z - (h k, 0))) = fun z => g z - g (z - (h k, 0)) := rfl
  rw [e4] at e1
  change _ * (eLpNorm (fun z => g z - g (z - (h k, 0))) 2 volume).toReal ≤ _
  rw [e1]
  exact mul_le_mul_of_nonneg_right e3 ENNReal.toReal_nonneg

private theorem chain_ae_shift {τ s t h : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂volume.restrict (Ioo 0 τ), P r) :
    ∀ᵐ r ∂volume.restrict (Ioo (s + h) (t + h)), P (r - h) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hP ⊢
  filter_upwards [(measurePreserving_sub_right volume h).quasiMeasurePreserving.ae hP] with r hr hm
  exact hr ⟨by linarith [hm.1], by linarith [hm.2]⟩

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (cylMeasure_eq memLp_slice) in
private theorem chain_ae_h1 {τ : ℝ} {Z : ℝ → E n → ℝ} {DZ J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hZ : Evol Ω τ Z DZ J F) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 τ), IsH1 Ω (Z r) fun i => DZ i r := by
  have h1 := hZ.l2h1.2.1
  rw [cylMeasure_eq] at h1
  filter_upwards [hZ.l2h1.2.2, eventually_all.mpr fun i => memLp_slice (h1 i),
    ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hr
  exact ⟨hZ.cont.1 r (Ioo_subset_Icc_self hr), fun i => ⟨hr2 i, hr1 i⟩⟩

/-- A scalar and its gradient, as a family over `Option (Fin n)`. -/
private def chainTs (ζ : ℝ → E n → ℝ) (Dζ : Fin n → ℝ → E n → ℝ) (j : Option (Fin n)) (t : ℝ)
    (x : E n) : ℝ :=
  j.elim (ζ t x) fun i => -Dζ i t x

/-- A source and its flux, as a family over `Option (Fin n)`. -/
private def chainFl (F : ℝ → E n → ℝ) (J : Fin n → ℝ → E n → ℝ) (j : Option (Fin n))
    : ℝ → E n → ℝ :=
  j.elim F J

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg zeroExt) in
private theorem chain_incr_opt {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {Z : ℝ → E n → ℝ}
    {DZ J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} (hZ : Evol Ω τ Z DZ J F) {r s : ℝ}
    (hs : 0 < s) (hr : s < r) (hrτ : r < τ)
    (hF' : ∀ j, MemLp (fun x => avg s (zeroExt τ Ω (chainFl F J j)) (r, x)) 2
      (volume.restrict Ω))
    {ζ : E n → ℝ} {Dζ : Fin n → E n → ℝ} (hζ : MemLp ζ 2 (volume.restrict Ω))
    (hDζ : ∀ i, MemLp (Dζ i) 2 (volume.restrict Ω)) {φ : ℕ → E n → ℝ}
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k))
    (h0 : Tendsto (fun k => eLpNorm (φ k - ζ) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - Dζ i) 2 (volume.restrict Ω))
      atTop (𝓝 0)) :
    (∫ x in Ω, (Z r x - Z (r - s) x) * ζ x) =
      s * ∑ j : Option (Fin n), ∫ x in Ω, avg s (zeroExt τ Ω (chainFl F J j)) (r, x) *
        j.elim (ζ x) fun i => -Dζ i x := by
  rw [chain_incr hΩ hZ hs hr hrτ (hF' none) (fun i => hF' (some i)) hζ hDζ hφ h0 h1,
    Fintype.sum_option]
  simp only [chainFl, Option.elim, mul_neg, integral_neg, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

/-- The test function `η A(w) B(Z)`. -/
private def chainZ (A B : ℝ → ℝ) (w Z : ℝ → E n → ℝ) (η : E n → ℝ) (r : ℝ) (x : E n) : ℝ :=
  η x * (A (w r x) * B (Z r x))

/-- The gradient of the test function `η A(w) B(Z)`. -/
private noncomputable def chainD (A B : ℝ → ℝ) (w Z : ℝ → E n → ℝ) (Dw DZ : Fin n → ℝ → E n → ℝ)
    (η : E n → ℝ) (i : Fin n) (r : ℝ) (x : E n) : ℝ :=
  partialDeriv i η x * (A (w r x) * B (Z r x)) + η x * (deriv A (w r x) * Dw i r x * B (Z r x) +
    A (w r x) * (deriv B (Z r x) * DZ i r x))

private theorem chain_memLp_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ}
    {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) : MemLp g 2 μ := by
  obtain ⟨k, hk⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
  have h1 : MemLp (f k - g) 2 μ := hk
  exact ((hf k).sub h1).ae_eq (ae_of_all _ fun x => by simp)

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg zeroExt
  partialDeriv_continuous partialDeriv_compact) in
private theorem chain_test {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {Y w Z : ℝ → E n → ℝ}
    {DY JY Dw DZ : Fin n → ℝ → E n → ℝ} {FY : ℝ → E n → ℝ} (hY : Evol Ω τ Y DY JY FY)
    {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {η : E n → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {K r h : ℝ} (hh : 0 < h) (hr : h < r)
    (hrτ : r < τ) (h1 : IsH1 Ω (w r) fun i => Dw i r) (h2 : IsH1 Ω (Z r) fun i => DZ i r)
    (b1 : ∀ᵐ x ∂volume.restrict Ω, |w r x| ≤ K) (b2 : ∀ᵐ x ∂volume.restrict Ω, |Z r x| ≤ K)
    (hF' : ∀ j, MemLp (fun x => avg h (zeroExt τ Ω (chainFl FY JY j)) (r, x)) 2
      (volume.restrict Ω)) :
    MemLp (chainZ A B w Z η r) 2 (volume.restrict Ω) ∧
    (∫ x in Ω, (Y r x - Y (r - h) x) * chainZ A B w Z η r x) =
      h * ∑ j : Option (Fin n), ∫ x in Ω, avg h (zeroExt τ Ω (chainFl FY JY j)) (r, x) *
        chainTs (chainZ A B w Z η) (chainD A B w Z Dw DZ η) j r x := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := chain_approx hΩ h1 h2 b1 b2 hA hB hη hηc
  have m0 : MemLp (chainZ A B w Z η r) 2 (volume.restrict Ω) := chain_memLp_of_tendsto
    (fun k => (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2) hφ0
  have m1 (i : Fin n) : MemLp (chainD A B w Z Dw DZ η i r) 2 (volume.restrict Ω) :=
    chain_memLp_of_tendsto (fun k => (partialDeriv_continuous (hφ k).1 i
      ).memLp_of_hasCompactSupport (partialDeriv_compact (hφ k).2 i)) (hφ1 i)
  exact ⟨m0, chain_incr_opt hΩ hY hh hr hrτ hF' m0 m1 hφ hφ0 hφ1⟩

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg zeroExt
  exists_smooth_approx partialDeriv_continuous partialDeriv_compact tendsto_eLpNorm_add) in
private theorem chain_square {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {Y : ℝ → E n → ℝ}
    {DY JY : Fin n → ℝ → E n → ℝ} {FY : ℝ → E n → ℝ} (hY : Evol Ω τ Y DY JY FY)
    {r h : ℝ} (hh : 0 < h) (hr : h < r) (hrτ : r < τ) (h1 : IsH1 Ω (Y r) fun i => DY i r)
    (h2 : IsH1 Ω (Y (r - h)) fun i => DY i (r - h))
    (hF' : ∀ j, MemLp (fun x => avg h (zeroExt τ Ω (chainFl FY JY j)) (r, x)) 2
      (volume.restrict Ω)) :
    (∫ x in Ω, (Y r x - Y (r - h) x) ^ 2) =
      h * ∑ j : Option (Fin n), ∫ x in Ω, avg h (zeroExt τ Ω (chainFl FY JY j)) (r, x) *
        (chainTs Y DY j r x - chainTs Y DY j (r - h) x) := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_smooth_approx hΩ h1
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_smooth_approx hΩ h2
  have hneg {f : ℕ → E n → ℝ} {g : E n → ℝ}
      (hf : Tendsto (fun k => eLpNorm (f k - g) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (g - f k) 2 (volume.restrict Ω)) atTop (𝓝 0) :=
    hf.congr fun k => eLpNorm_sub_comm _ _ _ _
  have h := chain_incr_opt hΩ hY hh hr hrτ hF' (ζ := fun x => Y r x - Y (r - h) x)
    (Dζ := fun i x => DY i r x - DY i (r - h) x) (φ := fun k x => φ k x - ψ k x)
    (h1.1.sub h2.1) (fun i => (h1.2 i).1.sub (h2.2 i).1)
    (fun k => ⟨(hφ k).1.sub (hψ k).1, (hφ k).2.sub (hψ k).2⟩)
    ((tendsto_eLpNorm_add hφ0 (hneg hψ0)).congr fun k => by
      congr 1
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring)
    (fun i => (tendsto_eLpNorm_add (hφ1 i) (hneg (hψ1 i))).congr fun k => by
      congr 1
      funext x
      have hd : partialDeriv i (fun y => φ k y - ψ k y) x =
          partialDeriv i (φ k) x - partialDeriv i (ψ k) x := by
        have := (((hφ k).1.differentiable (by simp) x).hasFDerivAt.fun_sub
          ((hψ k).1.differentiable (by simp) x).hasFDerivAt).fderiv
        change fderiv ℝ (fun y => φ k y - ψ k y) x _ = _
        rw [this]
        rfl
      simp only [Pi.add_apply, Pi.sub_apply, hd]
      ring)
  simp only [pow_two]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext x
  cases j
  · rfl
  · simp only [chainTs, Option.elim]
    ring

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg zeroExt) in
private theorem chain_slice {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {w Z : ℝ → E n → ℝ}
    {Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ} {Fw FZ : ℝ → E n → ℝ} (hw : Evol Ω τ w Dw Jw Fw)
    (hZ : Evol Ω τ Z DZ JZ FZ) {K : ℝ}
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (bZ : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K) {G Φ : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ ∞ Φ) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r h : ℝ, 0 < h → h < r → r < τ →
    IsH1 Ω (w r) (fun i => Dw i r) → IsH1 Ω (w (r - h)) (fun i => Dw i (r - h)) →
    IsH1 Ω (Z r) (fun i => DZ i r) → IsH1 Ω (Z (r - h)) (fun i => DZ i (r - h)) →
    (∀ j, MemLp (fun x => avg h (zeroExt τ Ω (chainFl Fw Jw j)) (r, x)) 2 (volume.restrict Ω)) →
    (∀ j, MemLp (fun x => avg h (zeroExt τ Ω (chainFl FZ JZ j)) (r, x)) 2 (volume.restrict Ω)) →
    |(∫ x in Ω, η x * (G (w r x) * Φ (Z r x))) -
        (∫ x in Ω, η x * (G (w (r - h) x) * Φ (Z (r - h) x))) -
        h * ((∑ j : Option (Fin n), ∫ x in Ω, avg h (zeroExt τ Ω (chainFl Fw Jw j)) (r, x) *
            chainTs (chainZ (deriv G) Φ w Z η) (chainD (deriv G) Φ w Z Dw DZ η) j r x) +
          ∑ j : Option (Fin n), ∫ x in Ω, avg h (zeroExt τ Ω (chainFl FZ JZ j)) (r, x) *
            chainTs (chainZ G (deriv Φ) w Z η) (chainD G (deriv Φ) w Z Dw DZ η) j r x)| ≤
      h * (C * ((∑ j : Option (Fin n), ∫ x in Ω,
          avg h (zeroExt τ Ω (chainFl Fw Jw j)) (r, x) *
            (chainTs w Dw j r x - chainTs w Dw j (r - h) x)) +
          ∑ j : Option (Fin n), ∫ x in Ω, avg h (zeroExt τ Ω (chainFl FZ JZ j)) (r, x) *
            (chainTs Z DZ j r x - chainTs Z DZ j (r - h) x))) := by
  obtain ⟨C, hC, hC1, hC2⟩ := chain_taylor hG hΦ K
  obtain ⟨M, hM⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * C, by positivity, fun r h hh hr hrτ w1 w2 Z1 Z2 hFw hFZ => ?_⟩
  have hrI : r ∈ Icc 0 τ := ⟨by linarith, hrτ.le⟩
  have hrI' : r - h ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
  obtain ⟨m1, e1⟩ := chain_test hΩ hw (contDiff_infty_iff_deriv.mp hG).2 hΦ hη hηc hh hr hrτ w1 Z1
    (bw r hrI) (bZ r hrI) hFw
  obtain ⟨m2, e2⟩ := chain_test hΩ hZ hG (contDiff_infty_iff_deriv.mp hΦ).2 hη hηc hh hr hrτ w1 Z1
    (bw r hrI) (bZ r hrI) hFZ
  have e3 := chain_square hΩ hw hh hr hrτ w1 w2 hFw
  have e4 := chain_square hΩ hZ hh hr hrτ Z1 Z2 hFZ
  have hm (t : ℝ) (ht : t ∈ Icc 0 τ) : Integrable (fun x => η x * (G (w t x) * Φ (Z t x)))
      (volume.restrict Ω) := by
    refine Integrable.of_bound (hη.continuous.aestronglyMeasurable.mul
      ((hG.continuous.comp_aestronglyMeasurable (hw.cont.1 t ht).aestronglyMeasurable).mul
      (hΦ.continuous.comp_aestronglyMeasurable (hZ.cont.1 t ht).aestronglyMeasurable))) (M * C) ?_
    filter_upwards [bw t ht, bZ t ht] with x h1 h2
    rw [norm_mul]
    exact mul_le_mul (hM x) (hC1 _ _ h1 h2).1 (norm_nonneg _) hM0
  have dw := w1.1.sub w2.1
  have dZ := Z1.1.sub Z2.1
  have i1 : Integrable (fun x => (w r x - w (r - h) x) * chainZ (deriv G) Φ w Z η r x)
      (volume.restrict Ω) := dw.integrable_mul m1
  have i2 : Integrable (fun x => (Z r x - Z (r - h) x) * chainZ G (deriv Φ) w Z η r x)
      (volume.restrict Ω) := dZ.integrable_mul m2
  have i3 : Integrable (fun x => (w r x - w (r - h) x) ^ 2) (volume.restrict Ω) := dw.integrable_sq
  have i4 : Integrable (fun x => (Z r x - Z (r - h) x) ^ 2) (volume.restrict Ω) := dZ.integrable_sq
  have i5 : Integrable (fun x => η x * (G (w r x) * Φ (Z r x)) -
      η x * (G (w (r - h) x) * Φ (Z (r - h) x))) (volume.restrict Ω) := (hm r hrI).sub (hm _ hrI')
  have i6 : Integrable (fun x => (w r x - w (r - h) x) * chainZ (deriv G) Φ w Z η r x +
      (Z r x - Z (r - h) x) * chainZ G (deriv Φ) w Z η r x) (volume.restrict Ω) := i1.add i2
  rw [mul_add, ← e1, ← e2]
  rw [mul_left_comm, mul_add h, ← e3, ← e4, ← integral_add i3 i4, ← integral_const_mul,
    ← integral_add i1 i2, ← integral_sub (hm r hrI) (hm _ hrI'),
    ← integral_sub i5 i6, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((i3.add i4).const_mul _) ?_
  filter_upwards [bw r hrI, bZ r hrI, bw _ hrI', bZ _ hrI'] with x h1 h2 h3 h4
  have h5 := hC2 _ _ _ _ h1 h2 h3 h4
  have e : η x * (G (w r x) * Φ (Z r x)) - η x * (G (w (r - h) x) * Φ (Z (r - h) x)) -
      ((w r x - w (r - h) x) * chainZ (deriv G) Φ w Z η r x +
        (Z r x - Z (r - h) x) * chainZ G (deriv Φ) w Z η r x) =
      η x * (G (w r x) * Φ (Z r x) - G (w (r - h) x) * Φ (Z (r - h) x) -
        (deriv G (w r x) * Φ (Z r x) * (w r x - w (r - h) x) +
          G (w r x) * deriv Φ (Z r x) * (Z r x - Z (r - h) x))) := by
    simp only [chainZ]
    ring
  rw [e, norm_mul]
  exact (mul_le_mul (hM x) h5 (abs_nonneg _) hM0).trans_eq (mul_assoc _ _ _).symm

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (ae_cylMeasure_of_slices) in
private theorem chain_ae_bound {τ K : ℝ} {Z : ℝ → E n → ℝ}
    (hZ : AEStronglyMeasurable (uncurry Z) (cylMeasure τ Ω))
    (bZ : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K) :
    ∀ᵐ z ∂cylMeasure τ Ω, |Z z.1 z.2| ≤ K :=
  ae_cylMeasure_of_slices (p := fun z => |Z z.1 z.2| ≤ K)
    (nullMeasurableSet_le (continuous_abs.comp_aestronglyMeasurable hZ).aemeasurable
      aemeasurable_const) fun t ht => bZ t (Ioo_subset_Icc_self ht)

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (partialDeriv_continuous
  isFiniteMeasure_cylMeasure) in
private theorem chain_ts_memLp {τ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {w Z : ℝ → E n → ℝ}
    {Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ} {Fw FZ : ℝ → E n → ℝ} (hw : Evol Ω τ w Dw Jw Fw)
    (hZ : Evol Ω τ Z DZ JZ FZ)
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (bZ : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K) {A B : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (j : Option (Fin n)) :
    MemLp (uncurry (chainTs (chainZ A B w Z η) (chainD A B w Z Dw DZ η) j)) 2
      (cylMeasure τ Ω) := by
  have := isFiniteMeasure_cylMeasure hΩ τ
  have mw := hw.l2h1.1.aestronglyMeasurable
  have mZ := hZ.l2h1.1.aestronglyMeasurable
  have aw := chain_ae_bound mw bw
  have aZ := chain_ae_bound mZ bZ
  obtain ⟨CA, -, hCA, -⟩ := chain_taylor1 hA K
  obtain ⟨CB, -, hCB, -⟩ := chain_taylor1 hB K
  obtain ⟨M, hM⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hdA := (contDiff_infty_iff_deriv.mp hA).2.continuous
  have hdB := (contDiff_infty_iff_deriv.mp hB).2.continuous
  have key {ξ : E n → ℝ} (hξ : Continuous ξ) {L : ℝ} (hL : ∀ x, |ξ x| ≤ L) {P Q : ℝ → ℝ}
      (hP : Continuous P) (hQ : Continuous Q) {CP CQ : ℝ} (hCP : ∀ y, |y| ≤ K → |P y| ≤ CP)
      (hCQ : ∀ y, |y| ≤ K → |Q y| ≤ CQ) {f : ℝ × E n → ℝ} (hf : MemLp f 2 (cylMeasure τ Ω)) :
      MemLp (fun z => ξ z.2 * (P (w z.1 z.2) * Q (Z z.1 z.2)) * f z) 2 (cylMeasure τ Ω) := by
    refine hf.of_le_mul (c := L * (CP * CQ)) (((hξ.comp continuous_snd).aestronglyMeasurable.mul
      ((hP.comp_aestronglyMeasurable mw).mul (hQ.comp_aestronglyMeasurable mZ))).mul
        hf.aestronglyMeasurable) ?_
    filter_upwards [aw, aZ] with z h1 h2
    rw [norm_mul, norm_mul, norm_mul]
    have h3 := hL z.2
    have h4 := hCP _ h1
    have h5 := hCQ _ h2
    have := (abs_nonneg _).trans h3
    have := (abs_nonneg _).trans h4
    simp only [Real.norm_eq_abs]
    gcongr
  have h1 : MemLp (fun _ : ℝ × E n => (1 : ℝ)) 2 (cylMeasure τ Ω) := memLp_const 1
  cases j with
  | none =>
    refine (key hη.continuous hM hA.continuous hB.continuous (fun y hy => (hCA y hy).1)
      (fun y hy => (hCB y hy).1) h1).ae_eq (ae_of_all _ fun z => ?_)
    simp [chainTs, chainZ, uncurry]
  | some i =>
    obtain ⟨M', hM'⟩ := (partialDeriv_continuous hη i).bounded_above_of_compact_support
      (hηc.fderiv_apply ℝ _)
    refine (((key (partialDeriv_continuous hη i) hM' hA.continuous hB.continuous
      (fun y hy => (hCA y hy).1) (fun y hy => (hCB y hy).1) h1).add
      (key hη.continuous hM hdA hB.continuous (fun y hy => (hCA y hy).2)
        (fun y hy => (hCB y hy).1) (hw.l2h1.2.1 i))).add
      (key hη.continuous hM hA.continuous hdB (fun y hy => (hCA y hy).1)
        (fun y hy => (hCB y hy).2) (hZ.l2h1.2.1 i))).neg.ae_eq (ae_of_all _ fun z => ?_)
    simp only [chainTs, chainD, uncurry, Option.elim, Pi.neg_apply, Pi.add_apply]
    ring

private theorem chain_fl_memLp {τ : ℝ} {Z : ℝ → E n → ℝ} {DZ J : Fin n → ℝ → E n → ℝ}
    {F : ℝ → E n → ℝ} (hZ : Evol Ω τ Z DZ J F) (j : Option (Fin n)) :
    MemLp (uncurry (chainFl F J j)) 2 (cylMeasure τ Ω) := by
  cases j
  · exact hZ.memF
  · exact hZ.memJ _

private theorem chain_id_memLp {τ : ℝ} {Z : ℝ → E n → ℝ} {DZ J : Fin n → ℝ → E n → ℝ}
    {F : ℝ → E n → ℝ} (hZ : Evol Ω τ Z DZ J F) (j : Option (Fin n)) :
    MemLp (uncurry (chainTs Z DZ j)) 2 (cylMeasure τ Ω) := by
  cases j
  · exact hZ.l2h1.1
  · exact (hZ.l2h1.2.1 _).neg

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (avg zeroExt zeroExt_memLp
  isFiniteMeasure_domain smoothDomain_isOpen tendsto_average_difference memLp_slice) in
private theorem chain_interior {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {w Z : ℝ → E n → ℝ}
    {Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ} {Fw FZ : ℝ → E n → ℝ} (hw : Evol Ω τ w Dw Jw Fw)
    (hZ : Evol Ω τ Z DZ JZ FZ) {K : ℝ}
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (bZ : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K) {G Φ : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ ∞ Φ) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < τ) :
    (∫ x in Ω, η x * (G (w t x) * Φ (Z t x))) - ∫ x in Ω, η x * (G (w s x) * Φ (Z s x)) =
      (∑ j : Option (Fin n), ∫ z in Ioo s t ×ˢ Ω, chainFl Fw Jw j z.1 z.2 *
          chainTs (chainZ (deriv G) Φ w Z η) (chainD (deriv G) Φ w Z Dw DZ η) j z.1 z.2) +
        ∑ j : Option (Fin n), ∫ z in Ioo s t ×ˢ Ω, chainFl FZ JZ j z.1 z.2 *
          chainTs (chainZ G (deriv Φ) w Z η) (chainD G (deriv Φ) w Z Dw DZ η) j z.1 z.2 := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have := isFiniteMeasure_domain hΩ
  have hdG := (contDiff_infty_iff_deriv.mp hG).2
  have hdΦ := (contDiff_infty_iff_deriv.mp hΦ).2
  let e (r : ℝ) := ∫ x in Ω, η x * (G (w r x) * Φ (Z r x))
  have he : ContinuousOn e (Icc 0 τ) :=
    chain_energy_cont hw.cont hZ.cont bw bZ hG hΦ hη.continuous hηc
  let h (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hh (k : ℕ) : 0 < h k := by positivity
  have hh0 : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨C, hC, hslice⟩ := chain_slice hΩ hw hZ bw bZ hG hΦ hη hηc
  let f₁ (j : Option (Fin n)) := zeroExt τ Ω (chainFl Fw Jw j)
  let f₂ (j : Option (Fin n)) := zeroExt τ Ω (chainFl FZ JZ j)
  let g₁ (j : Option (Fin n)) := zeroExt τ Ω
    (chainTs (chainZ (deriv G) Φ w Z η) (chainD (deriv G) Φ w Z Dw DZ η) j)
  let g₂ (j : Option (Fin n)) := zeroExt τ Ω
    (chainTs (chainZ G (deriv Φ) w Z η) (chainD G (deriv Φ) w Z Dw DZ η) j)
  let u₁ (j : Option (Fin n)) := zeroExt τ Ω (chainTs w Dw j)
  let u₂ (j : Option (Fin n)) := zeroExt τ Ω (chainTs Z DZ j)
  have hf₁ (j : Option (Fin n)) : MemLp (f₁ j) 2 volume := zeroExt_memLp ho (chain_fl_memLp hw j)
  have hf₂ (j : Option (Fin n)) : MemLp (f₂ j) 2 volume := zeroExt_memLp ho (chain_fl_memLp hZ j)
  have hg₁ (j : Option (Fin n)) : MemLp (g₁ j) 2 volume :=
    zeroExt_memLp ho (chain_ts_memLp hΩ hw hZ bw bZ hdG hΦ hη hηc j)
  have hg₂ (j : Option (Fin n)) : MemLp (g₂ j) 2 volume :=
    zeroExt_memLp ho (chain_ts_memLp hΩ hw hZ bw bZ hG hdΦ hη hηc j)
  have hu₁ (j : Option (Fin n)) : MemLp (u₁ j) 2 volume := zeroExt_memLp ho (chain_id_memLp hw j)
  have hu₂ (j : Option (Fin n)) : MemLp (u₂ j) 2 volume := zeroExt_memLp ho (chain_id_memLp hZ j)
  -- limits of the averaged terms
  let W (k : ℕ) : Set (ℝ × E n) := Ioo (s + h k) (t + h k) ×ˢ Ω
  let X (k : ℕ) := (∑ j, ∫ z in W k, avg (h k) (f₁ j) z * g₁ j z) +
    ∑ j, ∫ z in W k, avg (h k) (f₂ j) z * g₂ j z
  let Y (k : ℕ) := (∑ j, ∫ z in W k, avg (h k) (f₁ j) z * (u₁ j z - u₁ j (z - (h k, 0)))) +
    ∑ j, ∫ z in W k, avg (h k) (f₂ j) z * (u₂ j z - u₂ j (z - (h k, 0)))
  have hX : Tendsto X atTop (𝓝 ((∑ j, ∫ z in Ioo s t ×ˢ Ω, f₁ j z * g₁ j z) +
      ∑ j, ∫ z in Ioo s t ×ˢ Ω, f₂ j z * g₂ j z)) :=
    (tendsto_finsetSum _ fun j _ => chain_lim_pair ho (hf₁ j) (hg₁ j) hh hh0).add
      (tendsto_finsetSum _ fun j _ => chain_lim_pair ho (hf₂ j) (hg₂ j) hh hh0)
  have hY : Tendsto Y atTop (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun j _ =>
      chain_lim_shift (Ω := Ω) (s := s) (t := t) (hf₁ j) (hu₁ j) hh hh0).add
      (tendsto_finsetSum Finset.univ fun j _ =>
        chain_lim_shift (Ω := Ω) (s := s) (t := t) (hf₂ j) (hu₂ j) hh hh0)
    rw [Finset.sum_const_zero, add_zero] at this
    exact this
  have hE := tendsto_average_difference he hs hst ht hh hh0
  have hle : ∀ᶠ k in atTop, |(h k)⁻¹ * (∫ r in Ioo (s + h k) (t + h k), (e r - e (r - h k))) -
      X k| ≤ C * Y k := by
    filter_upwards [hh0.eventually (gt_mem_nhds (sub_pos.mpr ht)),
      eventually_all.mpr fun j => chain_avg_mem (hf₁ j) hh hh0,
      eventually_all.mpr fun j => chain_avg_mem (hf₂ j) hh hh0] with k hk a₁ a₂
    have hk0 := hh k
    let R := Ioo (s + h k) (t + h k)
    have hR : R ⊆ Ioo 0 τ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let ν := volume.restrict R
    have hsl {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) :
        ∀ᵐ r ∂ν, MemLp (fun x => f (r, x)) 2 (volume.restrict Ω) := memLp_slice (chain_strip hf)
    have hsh {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) :
        MemLp (fun z => f z - f (z - (h k, 0))) 2 volume := by
      have : (volume : Measure (ℝ × E n)).IsAddHaarMeasure := by
        rw [Measure.volume_eq_prod]
        infer_instance
      exact hf.sub (hf.comp_measurePreserving (measurePreserving_sub_right volume _))
    have hei : Integrable (fun r => e r - e (r - h k)) ν := by
      refine Integrable.sub (he.integrableOn_Icc.mono_set (hR.trans Ioo_subset_Icc_self)) ?_
      have hc : ContinuousOn (fun r => e (r - h k)) (Icc (s + h k) (t + h k)) :=
        he.comp (continuous_sub_right (h k)).continuousOn fun r hr =>
          ⟨show 0 ≤ r - h k by linarith [hr.1], show r - h k ≤ τ by linarith [hr.2]⟩
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have int {f g : Option (Fin n) → ℝ × E n → ℝ} (hf : ∀ j, MemLp (f j) 2 volume)
        (hg : ∀ j, MemLp (g j) 2 volume) :
        Integrable (fun r => ∑ j, ∫ x in Ω, f j (r, x) * g j (r, x)) ν :=
      integrable_finsetSum _ fun j _ => (chain_strip_int (hf j) (hg j)).integral_prod_left
    have fub {f g : Option (Fin n) → ℝ × E n → ℝ} (hf : ∀ j, MemLp (f j) 2 volume)
        (hg : ∀ j, MemLp (g j) 2 volume) : (∑ j, ∫ z in W k, f j z * g j z) =
          ∫ r in R, ∑ j, ∫ x in Ω, f j (r, x) * g j (r, x) := by
      rw [integral_finsetSum _ fun j _ => (chain_strip_int (hf j) (hg j)).integral_prod_left]
      exact Finset.sum_congr rfl fun j _ => chain_fubini (chain_strip_int (hf j) (hg j))
    have hXk : X k = ∫ r in R, ((∑ j, ∫ x in Ω, avg (h k) (f₁ j) (r, x) * g₁ j (r, x)) +
        ∑ j, ∫ x in Ω, avg (h k) (f₂ j) (r, x) * g₂ j (r, x)) := by
      rw [integral_add (int a₁ hg₁) (int a₂ hg₂), ← fub a₁ hg₁, ← fub a₂ hg₂]
    have hYk : Y k = ∫ r in R, ((∑ j, ∫ x in Ω, avg (h k) (f₁ j) (r, x) *
          (u₁ j (r, x) - u₁ j ((r, x) - (h k, 0)))) +
        ∑ j, ∫ x in Ω, avg (h k) (f₂ j) (r, x) * (u₂ j (r, x) - u₂ j ((r, x) - (h k, 0)))) := by
      rw [integral_add (int a₁ fun j => hsh (hu₁ j)) (int a₂ fun j => hsh (hu₂ j)),
        ← fub a₁ fun j => hsh (hu₁ j), ← fub a₂ fun j => hsh (hu₂ j)]
    have hz {f : ℝ → E n → ℝ} {r : ℝ} (hr : r ∈ Ioo 0 τ) {x : E n} (hx : x ∈ Ω) :
        zeroExt τ Ω f (r, x) = f r x := indicator_of_mem (mk_mem_prod hr hx) _
    have hpt : ∀ᵐ r ∂ν, |(e r - e (r - h k)) -
        h k * ((∑ j, ∫ x in Ω, avg (h k) (f₁ j) (r, x) * g₁ j (r, x)) +
          ∑ j, ∫ x in Ω, avg (h k) (f₂ j) (r, x) * g₂ j (r, x))| ≤
        h k * (C * ((∑ j, ∫ x in Ω, avg (h k) (f₁ j) (r, x) *
            (u₁ j (r, x) - u₁ j ((r, x) - (h k, 0)))) +
          ∑ j, ∫ x in Ω, avg (h k) (f₂ j) (r, x) *
            (u₂ j (r, x) - u₂ j ((r, x) - (h k, 0))))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_mono (Measure.restrict_mono hR le_rfl)
        (chain_ae_h1 hw), ae_mono (Measure.restrict_mono hR le_rfl) (chain_ae_h1 hZ),
        chain_ae_shift hs ht.le (chain_ae_h1 hw), chain_ae_shift hs ht.le (chain_ae_h1 hZ),
        eventually_all.mpr fun j => hsl (a₁ j), eventually_all.mpr fun j => hsl (a₂ j)]
        with r hr w1 Z1 w2 Z2 b₁ b₂
      have hr1 : r ∈ Ioo 0 τ := hR hr
      have hr2 : r - h k ∈ Ioo 0 τ := ⟨by linarith [hr.1], by linarith [hr1.2]⟩
      refine le_of_eq_of_le ?_ ((hslice r (h k) hk0 (by linarith [hr2.1]) hr1.2 w1 w2 Z1 Z2 b₁
        b₂).trans_eq ?_)
      · congr 3
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun ho fun x hx => ?_
        · simp only [f₁, g₁, hz hr1 hx]
        · simp only [f₂, g₂, hz hr1 hx]
      · congr 3 <;> refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun ho fun x hx => ?_
        · simp only [f₁, u₁, hz hr1 hx, Prod.mk_sub_mk, sub_zero, hz hr2 hx]
        · simp only [f₂, u₂, hz hr1 hx, Prod.mk_sub_mk, sub_zero, hz hr2 hx]
    have ix := (int a₁ hg₁).fun_add (int a₂ hg₂)
    have iy := (int a₁ fun j => hsh (hu₁ j)).fun_add (int a₂ fun j => hsh (hu₂ j))
    simp only [← Real.norm_eq_abs] at hpt
    have hfin := norm_integral_le_of_norm_le ((iy.const_mul C).const_mul (h k)) hpt
    rw [integral_const_mul, integral_const_mul] at hfin
    have h7 := integral_sub hei (ix.const_mul (h k))
    rw [integral_const_mul] at h7
    have h8 : ‖(∫ r in R, (e r - e (r - h k))) - h k * X k‖ ≤ h k * (C * Y k) := by
      rw [hXk, hYk]
      refine le_of_eq_of_le ?_ hfin
      congr 1
      exact h7.symm
    have h9 : (h k)⁻¹ * (∫ r in R, (e r - e (r - h k))) - X k =
        (h k)⁻¹ * ((∫ r in R, (e r - e (r - h k))) - h k * X k) := by
      field_simp
    rw [h9, abs_mul, abs_of_pos (inv_pos.mpr hk0), inv_mul_le_iff₀ hk0]
    exact h8
  have hlim := le_of_tendsto_of_tendsto (hE.sub hX).abs (hY.const_mul C) hle
  rw [mul_zero] at hlim
  have h10 := sub_eq_zero.mp (abs_nonpos_iff.mp hlim)
  refine h10.trans ?_
  have hz {f g : ℝ → E n → ℝ} : (∫ z in Ioo s t ×ˢ Ω, zeroExt τ Ω f z * zeroExt τ Ω g z) =
      ∫ z in Ioo s t ×ˢ Ω, f z.1 z.2 * g z.1 z.2 := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod ho) fun z hz => ?_
    have hm : z ∈ Ioo 0 τ ×ˢ Ω := ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    change zeroExt τ Ω f z * zeroExt τ Ω g z = _
    rw [zeroExt, zeroExt, indicator_of_mem hm, indicator_of_mem hm]
    rfl
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => hz

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (isFiniteMeasure_domain
  smoothDomain_isOpen) in
private theorem chain_rule {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {w Z : ℝ → E n → ℝ}
    {Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ} {Fw FZ : ℝ → E n → ℝ} (hw : Evol Ω τ w Dw Jw Fw)
    (hZ : Evol Ω τ Z DZ JZ FZ) {K : ℝ}
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (bZ : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K) {G Φ : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ ∞ Φ) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    (∫ x in Ω, η x * (G (w t x) * Φ (Z t x))) - ∫ x in Ω, η x * (G (w s x) * Φ (Z s x)) =
      ∫ z in Ioo s t ×ˢ Ω,
        (η z.2 * (Fw z.1 z.2 * (deriv G (w z.1 z.2) * Φ (Z z.1 z.2)) +
            FZ z.1 z.2 * (G (w z.1 z.2) * deriv Φ (Z z.1 z.2))) -
          ∑ i, (Jw i z.1 z.2 * (partialDeriv i η z.2 * (deriv G (w z.1 z.2) * Φ (Z z.1 z.2)) +
              η z.2 * (deriv (deriv G) (w z.1 z.2) * Dw i z.1 z.2 * Φ (Z z.1 z.2) +
                deriv G (w z.1 z.2) * (deriv Φ (Z z.1 z.2) * DZ i z.1 z.2))) +
            JZ i z.1 z.2 * (partialDeriv i η z.2 * (G (w z.1 z.2) * deriv Φ (Z z.1 z.2)) +
              η z.2 * (deriv G (w z.1 z.2) * Dw i z.1 z.2 * deriv Φ (Z z.1 z.2) +
                G (w z.1 z.2) * (deriv (deriv Φ) (Z z.1 z.2) * DZ i z.1 z.2))))) := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have := isFiniteMeasure_domain hΩ
  have hdG := (contDiff_infty_iff_deriv.mp hG).2
  have hdΦ := (contDiff_infty_iff_deriv.mp hΦ).2
  let f₁ (j : Option (Fin n)) (z : ℝ × E n) := chainFl Fw Jw j z.1 z.2 *
    chainTs (chainZ (deriv G) Φ w Z η) (chainD (deriv G) Φ w Z Dw DZ η) j z.1 z.2
  let f₂ (j : Option (Fin n)) (z : ℝ × E n) := chainFl FZ JZ j z.1 z.2 *
    chainTs (chainZ G (deriv Φ) w Z η) (chainD G (deriv Φ) w Z Dw DZ η) j z.1 z.2
  have i₁ (j : Option (Fin n)) : Integrable (f₁ j) (cylMeasure τ Ω) :=
    (chain_fl_memLp hw j).integrable_mul (chain_ts_memLp hΩ hw hZ bw bZ hdG hΦ hη hηc j)
  have i₂ (j : Option (Fin n)) : Integrable (f₂ j) (cylMeasure τ Ω) :=
    (chain_fl_memLp hZ j).integrable_mul (chain_ts_memLp hΩ hw hZ bw bZ hG hdΦ hη hηc j)
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ τ) :
      volume.restrict (Ioo a b ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo ha hb) Subset.rfl) le_rfl
  have hsum {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ τ) :
      (∑ j, ∫ z in Ioo a b ×ˢ Ω, f₁ j z) + ∑ j, ∫ z in Ioo a b ×ˢ Ω, f₂ j z =
        ∫ z in Ioo a b ×ˢ Ω, ((∑ j, f₁ j z) + ∑ j, f₂ j z) := by
    rw [integral_add (integrable_finsetSum _ fun j _ => (i₁ j).mono_measure (hsub ha hb))
      (integrable_finsetSum _ fun j _ => (i₂ j).mono_measure (hsub ha hb)),
      integral_finsetSum _ fun j _ => (i₁ j).mono_measure (hsub ha hb),
      integral_finsetSum _ fun j _ => (i₂ j).mono_measure (hsub ha hb)]
  have hpt (z : ℝ × E n) : ((∑ j, f₁ j z) + ∑ j, f₂ j z) =
      (η z.2 * (Fw z.1 z.2 * (deriv G (w z.1 z.2) * Φ (Z z.1 z.2)) +
            FZ z.1 z.2 * (G (w z.1 z.2) * deriv Φ (Z z.1 z.2))) -
          ∑ i, (Jw i z.1 z.2 * (partialDeriv i η z.2 * (deriv G (w z.1 z.2) * Φ (Z z.1 z.2)) +
              η z.2 * (deriv (deriv G) (w z.1 z.2) * Dw i z.1 z.2 * Φ (Z z.1 z.2) +
                deriv G (w z.1 z.2) * (deriv Φ (Z z.1 z.2) * DZ i z.1 z.2))) +
            JZ i z.1 z.2 * (partialDeriv i η z.2 * (G (w z.1 z.2) * deriv Φ (Z z.1 z.2)) +
              η z.2 * (deriv G (w z.1 z.2) * Dw i z.1 z.2 * deriv Φ (Z z.1 z.2) +
                G (w z.1 z.2) * (deriv (deriv Φ) (Z z.1 z.2) * DZ i z.1 z.2))))) := by
    rw [Fintype.sum_option, Fintype.sum_option, Finset.sum_add_distrib]
    simp only [f₁, f₂, chainFl, chainTs, chainZ, chainD, Option.elim, mul_neg,
      Finset.sum_neg_distrib]
    ring
  simp only [← hpt]
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have key {t' : ℝ} (h1 : s < t') (h2 : t' < τ) := (chain_interior hΩ hw hZ bw bZ hG hΦ hη hηc
    hs h1 h2).trans (hsum hs h2.le)
  rcases ht.lt_or_eq with ht | rfl
  · exact key hst ht
  -- the endpoint `t = τ`
  let d (k : ℕ) : ℝ := (t - s) / ((k : ℝ) + 2)
  have hd (k : ℕ) : 0 < d k := div_pos (sub_pos.mpr hst) (by positivity)
  have hd1 (k : ℕ) : d k < t - s := div_lt_self (sub_pos.mpr hst) (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdt : Tendsto (fun k => t - d k) atTop (𝓝 t) := by simpa using hd0.const_sub t
  have hanti : Antitone d := fun a b hab => by
    have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    exact div_le_div_of_nonneg_left (sub_pos.mpr hst).le (by positivity) (by linarith)
  have hun : (⋃ k, Ioo s (t - d k) ×ˢ Ω) = Ioo s t ×ˢ Ω := by
    refine Subset.antisymm (iUnion_subset fun k => prod_mono (Ioo_subset_Ioo le_rfl
      (by linarith [hd k])) Subset.rfl) fun z hz => ?_
    obtain ⟨k, hk⟩ := (hdt.eventually (lt_mem_nhds hz.1.2)).exists
    exact mem_iUnion.mpr ⟨k, ⟨hz.1.1, hk⟩, hz.2⟩
  have hint : Integrable (fun z => (∑ j, f₁ j z) + ∑ j, f₂ j z) (cylMeasure t Ω) :=
    (integrable_finsetSum _ fun j _ => i₁ j).add (integrable_finsetSum _ fun j _ => i₂ j)
  have hR := tendsto_setIntegral_of_monotone (μ := volume)
    (f := fun z => (∑ j, f₁ j z) + ∑ j, f₂ j z) (s := fun k => Ioo s (t - d k) ×ˢ Ω)
    (fun k => measurableSet_Ioo.prod ho) (fun a b hab => prod_mono (Ioo_subset_Ioo le_rfl
      (by linarith [hanti hab])) Subset.rfl) (by
        rw [hun]
        exact hint.mono_measure (hsub hs le_rfl))
  rw [hun] at hR
  have hc := chain_energy_cont hw.cont hZ.cont bw bZ hG hΦ hη.continuous hηc t
    ⟨hs.trans hst.le, le_rfl⟩
  have hL := (hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hdt, Eventually.of_forall fun k =>
    ⟨by linarith [hd1 k], by linarith [hd k]⟩⟩)).sub_const
      (∫ x in Ω, η x * (G (w s x) * Φ (Z s x)))
  exact tendsto_nhds_unique hL (hR.congr fun k =>
    (key (by linarith [hd1 k]) (by linarith [hd k])).symm)

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
/-- Smooth tests that converge weakly to `g ∘ v` in `H¹(Ω)`, bounded by `1`. -/
private theorem contr_test (hΩ : IsSmoothBoundedDomain Ω) {v : E n → ℝ} {Dv : Fin n → E n → ℝ}
    (hv : IsH1 Ω v Dv) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : ∀ y, |g y| ≤ 1)
    {C : ℝ≥0} (hC : ∀ y, ‖deriv g y‖₊ ≤ C) :
    ∃ ψ : ℕ → E n → ℝ, (∀ k, ContDiff ℝ ∞ (ψ k) ∧ HasCompactSupport (ψ k) ∧ ∀ x, |ψ k x| ≤ 1) ∧
      (∀ u, MemLp u 2 (volume.restrict Ω) →
        Tendsto (fun k => ∫ x in Ω, u x * ψ k x) atTop (𝓝 (∫ x in Ω, u x * g (v x)))) ∧
      ∀ i u, MemLp u 2 (volume.restrict Ω) →
        Tendsto (fun k => ∫ x in Ω, u x * partialDeriv i (ψ k) x) atTop
          (𝓝 (∫ x in Ω, u x * (deriv g (v x) * Dv i x))) := by
  have := isFiniteMeasure_domain hΩ
  obtain ⟨φ, hφ, hφv, hφD⟩ := exists_smooth_approx hΩ hv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hφv
    ).exists_seq_tendsto_ae
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hφm (k : ℕ) : AEStronglyMeasurable (φ k) (volume.restrict Ω) :=
    (hφ k).1.continuous.aestronglyMeasurable
  have hgb {f : E n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
      MemLp (fun x => g (f x)) 2 (volume.restrict Ω) :=
    MemLp.of_bound (hg.continuous.comp_aestronglyMeasurable hf) 1 (ae_of_all _ fun x => hg1 _)
  refine ⟨fun k x => g (φ (ns k) x), fun k => ⟨hg.comp (hφ _).1, (hφ _).2.comp_left hg0,
    fun x => hg1 _⟩, fun u hu => ?_, fun i u hu => ?_⟩
  · refine ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => hu)
      (fun k => hgb (hφm _)) hu (hgb hv.1.aestronglyMeasurable) (by simp) ?_
    refine tendsto_eLpNorm_dominated (b := fun _ => (2 : ℝ)) (fun k =>
      (hgb (hφm _)).aestronglyMeasurable.sub (hgb hv.1.aestronglyMeasurable).aestronglyMeasurable)
      (memLp_const _) (fun k => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
      refine (abs_sub _ _).trans ?_
      linarith [hg1 (φ (ns k) x), hg1 (v x)]
    · filter_upwards [hae] with x hx
      simpa using ((hg.continuous.tendsto _).comp hx).sub_const (g (v x))
  · have hgu {f : E n → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
        MemLp (fun x => u x * deriv g (f x)) 2 (volume.restrict Ω) :=
      hu.of_le_mul (c := C) (hu.aestronglyMeasurable.mul (hg'.comp_aestronglyMeasurable hf))
        (ae_of_all _ fun x => by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    have ht := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
      (P := volume.restrict Ω) (fun k => hgu (hφm (ns k)))
      (fun k => (partialDeriv_continuous (hφ (ns k)).1 i).memLp_of_hasCompactSupport
        (partialDeriv_compact (hφ (ns k)).2 i)) (hgu hv.1.aestronglyMeasurable) (hv.2 i).1
      (by
        refine tendsto_eLpNorm_dominated (b := fun x => (2 * C : ℝ) * u x) (fun k =>
          (hgu (hφm _)).aestronglyMeasurable.sub (hgu hv.1.aestronglyMeasurable
            ).aestronglyMeasurable) (hu.const_mul _) (fun k => ae_of_all _ fun x => ?_) ?_
        · rw [Pi.sub_apply, ← mul_sub, norm_mul, norm_mul, mul_comm,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C)]
          refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
          have h1 : ‖deriv g (φ (ns k) x)‖ ≤ C := hC _
          have h2 : ‖deriv g (v x)‖ ≤ C := hC _
          linarith
        · filter_upwards [hae] with x hx
          simpa using (((hg'.tendsto _).comp hx).const_mul (u x)).sub_const (u x * deriv g (v x)))
      ((hφD i).comp hns.tendsto_atTop)
    simp only [mul_assoc] at ht
    refine ht.congr fun k => integral_congr_ae (ae_of_all _ fun x => ?_)
    have hd := ((hg.differentiable (by simp) (φ (ns k) x)).hasDerivAt.comp_hasFDerivAt x
        ((hφ (ns k)).1.differentiable (by simp) x).hasFDerivAt).fderiv
    have hd' : partialDeriv i (fun x => g (φ (ns k) x)) x =
        deriv g (φ (ns k) x) * partialDeriv i (φ (ns k)) x := by
      change fderiv ℝ (g ∘ φ (ns k)) x _ = _
      rw [hd]
      rfl
    simp only [hd']

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
/-- The average of `F` over the time interval `(r - s, r)`. -/
private noncomputable def contrAvg (s τ : ℝ) (Ω : Set (E n)) (F : ℝ → E n → ℝ) (r : ℝ) (x : E n)
    : ℝ :=
  avg s (zeroExt τ Ω F) (r, x)

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
/-- The increment over `(r - s, r)` tested with a function bounded by `1`. -/
private theorem contr_inc {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {w : ℝ → E n → ℝ}
    {Dw J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} {β : ℝ → ℝ} (hw : EvolB Ω τ w Dw J F β)
    {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h1 : ∀ x, |φ x| ≤ 1)
    {r s : ℝ} (hs : 0 < s) (hr : s < r) (hrτ : r < τ) :
    ∫ x in Ω, (w r x - w (r - s) x) * φ x ≤
      s * ((∫ x in Ω, contrAvg s τ Ω F r x * φ x) -
        ∑ i, ∫ x in Ω, contrAvg s τ Ω (J i) r x * partialDeriv i φ x) +
      ∫ ρ in Ioo (r - s) r, β ρ := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have hφ2 : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hφd (i : Fin n) : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    (partialDeriv_continuous hφ i).memLp_of_hasCompactSupport (partialDeriv_compact hc i)
  have heq := (abs_le.mp (hw.eq φ hφ hc h1 (r - s) r (by linarith) (by linarith) hrτ.le)).2
  have hA := hw.memJ
  have hF := hw.memF
  rw [cylMeasure_eq] at hF
  simp only [cylMeasure_eq] at hA
  have hsub : (volume.restrict (Ioo (r - s) r)).prod (volume.restrict Ω) ≤
      (volume.restrict (Ioo 0 τ)).prod (volume.restrict Ω) :=
    Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo (by linarith) hrτ.le) le_rfl) le_rfl
  have hF1 : Integrable (fun p : ℝ × E n => F p.1 p.2 * φ p.2)
      ((volume.restrict (Ioo (r - s) r)).prod (volume.restrict Ω)) :=
    (hF.mono_measure hsub).integrable_mul (hφ2.comp_snd _)
  have hA1 (i : Fin n) : Integrable (fun p : ℝ × E n => J i p.1 p.2 * partialDeriv i φ p.2)
      ((volume.restrict (Ioo (r - s) r)).prod (volume.restrict Ω)) :=
    ((hA i).mono_measure hsub).integrable_mul ((hφd i).comp_snd _)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_sub hF1 (integrable_finsetSum _ fun i _ => hA1 i),
    integral_finsetSum _ fun i _ => hA1 i, integral_prod_mul_eq_avg ho hs hr hrτ hF1,
    Finset.sum_congr rfl fun i _ => integral_prod_mul_eq_avg ho hs hr hrτ (hA1 i),
    ← Finset.mul_sum, ← mul_sub] at heq
  have hr1 : MemLp (w r) 2 (volume.restrict Ω) := hw.cont.1 r ⟨(hs.trans hr).le, hrτ.le⟩
  have hr2 : MemLp (w (r - s)) 2 (volume.restrict Ω) :=
    hw.cont.1 (r - s) ⟨by linarith, by linarith⟩
  have hI : ∫ x in Ω, (w r x - w (r - s) x) * φ x =
      (∫ x in Ω, w r x * φ x) - ∫ x in Ω, w (r - s) x * φ x := by
    rw [← integral_sub (f := fun x => w r x * φ x) (g := fun x => w (r - s) x * φ x)
      (hr1.integrable_mul hφ2) (hr2.integrable_mul hφ2)]
    simp only [sub_mul]
  rw [hI]
  simp only [contrAvg]
  linarith

/-- A `1`-Lipschitz function of an `L²` function is integrable on a finite measure space. -/
private theorem contr_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {j : ℝ → ℝ} (hj : ∀ a b, |j a - j b| ≤ |a - b|) {f : α → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun x => j (f x)) μ := by
  have hc : Continuous j := (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    simpa [Real.dist_eq] using hj a b).continuous
  refine ((hf.integrable (by norm_num)).abs.add (integrable_const |j 0|)).mono'
    (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have h := hj (f x) 0
  rw [sub_zero] at h
  have h' := abs_sub_abs_le_abs_sub (j (f x)) (j 0)
  rw [Real.norm_eq_abs, Pi.add_apply]
  linarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
/-- The energy `∫ j (w t)` is continuous in time. -/
private theorem contr_continuousOn {τ : ℝ} [IsFiniteMeasure (volume.restrict Ω)] {w : ℝ → E n → ℝ}
    (hw : IsContL2 τ Ω w) {j : ℝ → ℝ} (hj : ∀ a b, |j a - j b| ≤ |a - b|) :
    ContinuousOn (fun t => ∫ x in Ω, j (w t x)) (Icc 0 τ) := by
  intro s hs
  have h1 : MemLp (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω) := memLp_const 1
  have h0 : Tendsto (fun t => (eLpNorm (w t - w s) 2 (volume.restrict Ω)).toReal *
      (eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)).toReal) (𝓝[Icc 0 τ] s) (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hw.2 s hs)).mul_const
      (eLpNorm (fun _ : E n => (1 : ℝ)) 2 (volume.restrict Ω)).toReal
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hd := (hw.1 t ht).sub (hw.1 s hs)
  have hit := contr_integrable hj (hw.1 t ht)
  have his := contr_integrable hj (hw.1 s hs)
  have hd1 : Integrable (fun x => |(w t - w s) x| * 1) (volume.restrict Ω) := by
    simpa using (hd.integrable (by norm_num)).abs
  rw [Real.dist_eq, ← integral_sub hit his]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hit.sub his).abs hd1 fun x => by
    rw [mul_one]
    exact hj _ _).trans ((le_abs_self _).trans ((abs_integral_mul_le hd.abs h1).trans_eq ?_)))
  congr 2
  exact eLpNorm_norm _ hd.aestronglyMeasurable

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
/-- The increment of the energy over `(r - s, r)`. -/
private theorem contr_step {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    {w : ℝ → E n → ℝ} {Dw J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} {β : ℝ → ℝ}
    (hw : EvolB Ω τ w Dw J F β) {j g : ℝ → ℝ} (hj : ∀ a b, |j a - j b| ≤ |a - b|)
    (hjg : ∀ a b, j a - j b ≤ (a - b) * g a) (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0)
    (hg1 : ∀ y, |g y| ≤ 1) {C : ℝ≥0} (hC : ∀ y, ‖deriv g y‖₊ ≤ C) {r s : ℝ} (hs : 0 < s)
    (hr : s < r) (hrτ : r < τ)
    (hF' : MemLp (fun x => contrAvg s τ Ω F r x) 2 (volume.restrict Ω))
    (hA' : ∀ i, MemLp (fun x => contrAvg s τ Ω (J i) r x) 2 (volume.restrict Ω))
    (h1 : IsH1 Ω (w r) fun i => Dw i r) :
    (∫ x in Ω, j (w r x)) - ∫ x in Ω, j (w (r - s) x) ≤
      s * ((∫ x in Ω, contrAvg s τ Ω F r x * g (w r x)) -
        ∑ i, ∫ x in Ω, contrAvg s τ Ω (J i) r x * (deriv g (w r x) * Dw i r x)) +
      ∫ ρ in Ioo (r - s) r, β ρ := by
  have hrm : MemLp (w r) 2 (volume.restrict Ω) := hw.cont.1 r ⟨(hs.trans hr).le, hrτ.le⟩
  have hsm : MemLp (w (r - s)) 2 (volume.restrict Ω) :=
    hw.cont.1 (r - s) ⟨(sub_pos.mpr hr).le, by linarith⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := contr_test hΩ h1 hg hg0 hg1 hC
  have hgm : MemLp (fun x => g (w r x)) 2 (volume.restrict Ω) :=
    MemLp.of_bound (hg.continuous.comp_aestronglyMeasurable hrm.aestronglyMeasurable) 1
      (ae_of_all _ fun x => hg1 _)
  have key := le_of_tendsto_of_tendsto (hψ0 (fun x => w r x - w (r - s) x) (hrm.sub hsm))
    ((((hψ0 _ hF').sub (tendsto_finsetSum Finset.univ fun i _ => hψ1 i _ (hA' i))).const_mul
      s).add_const (∫ ρ in Ioo (r - s) r, β ρ))
    (Eventually.of_forall fun k => contr_inc hΩ hw (hψ k).1 (hψ k).2.1 (hψ k).2.2 hs hr hrτ)
  refine le_trans ?_ key
  rw [← integral_sub (contr_integrable hj hrm) (contr_integrable hj hsm)]
  exact integral_mono ((contr_integrable hj hrm).sub (contr_integrable hj hsm))
    ((hrm.sub hsm).integrable_mul hgm) fun x => hjg _ _

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
/-- The energy inequality for a convex function with bounded smooth derivative `g`. -/
private theorem contr_energy {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {w : ℝ → E n → ℝ}
    {Dw J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} {β : ℝ → ℝ} (hw : EvolB Ω τ w Dw J F β)
    {j g : ℝ → ℝ} (hj : ∀ a b, |j a - j b| ≤ |a - b|) (hjg : ∀ a b, j a - j b ≤ (a - b) * g a)
    (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : ∀ y, |g y| ≤ 1) {C : ℝ≥0}
    (hC : ∀ y, ‖deriv g y‖₊ ≤ C) {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ < s₂) (h2 : s₂ < τ) :
    IntegrableOn (fun z : ℝ × E n => F z.1 z.2 * g (w z.1 z.2) -
        ∑ i, J i z.1 z.2 * (deriv g (w z.1 z.2) * Dw i z.1 z.2)) (Ioo s₁ s₂ ×ˢ Ω) ∧
      (∫ x in Ω, j (w s₂ x)) - ∫ x in Ω, j (w s₁ x) ≤
        (∫ z in Ioo s₁ s₂ ×ˢ Ω, (F z.1 z.2 * g (w z.1 z.2) -
          ∑ i, J i z.1 z.2 * (deriv g (w z.1 z.2) * Dw i z.1 z.2))) + ∫ r in Ioo s₁ s₂, β r := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have := isFiniteMeasure_domain hΩ
  have := isFiniteMeasure_cylMeasure hΩ τ
  have hτ : 0 < τ := h0.trans_lt (h12.trans h2)
  let μ := volume.restrict Ω
  let B (i : Fin n) (p : ℝ × E n) := deriv g (w p.1 p.2) * Dw i p.1 p.2
  let W (p : ℝ × E n) := g (w p.1 p.2)
  let H (p : ℝ × E n) := F p.1 p.2 * W p - ∑ i, J i p.1 p.2 * B i p
  have hwm := hw.l2h1.1.aestronglyMeasurable
  have hW : MemLp W 2 (cylMeasure τ Ω) :=
    MemLp.of_bound (hg.continuous.comp_aestronglyMeasurable hwm) 1 (ae_of_all _ fun p => hg1 _)
  have hB (i : Fin n) : MemLp (B i) 2 (cylMeasure τ Ω) :=
    (hw.l2h1.2.1 i).of_le_mul (((hg.continuous_deriv (by simp)).comp_aestronglyMeasurable
      hwm).mul (hw.l2h1.2.1 i).aestronglyMeasurable) (ae_of_all _ fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have hHi : Integrable H (cylMeasure τ Ω) := (hw.memF.integrable_mul hW).sub
    (integrable_finsetSum _ fun i _ => (hw.memJ i).integrable_mul (hB i))
  have hHp : Integrable H ((volume.restrict (Ioo 0 τ)).prod μ) := by rwa [cylMeasure_eq] at hHi
  let q (r : ℝ) := ∫ x in Ω, H (r, x)
  have hqi : IntegrableOn q (Ioo 0 τ) := hHp.integral_prod_left
  have hii {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 τ)) : IntervalIntegrable f volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.le).mpr hf
  have hprim {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 τ)) :
      ContinuousOn (fun t => ∫ ρ in (0 : ℝ)..t, f ρ) (Icc 0 τ) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f) (a := 0)
      (b := τ) ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hf |>.mono_set
        (uIcc_of_le hτ.le).subset)
    rwa [uIcc_of_le hτ.le] at h
  have hdiff {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 τ)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
      (hb : b ≤ τ) : (∫ ρ in (0 : ℝ)..b, f ρ) - ∫ ρ in (0 : ℝ)..a, f ρ = ∫ ρ in Ioo a b, f ρ := by
    have hsub {c : ℝ} (hc : c ∈ Icc 0 τ) : IntervalIntegrable f volume 0 c :=
      (hii hf).mono_set (by rw [uIcc_of_le hc.1, uIcc_of_le hτ.le]; exact Icc_subset_Icc_right hc.2)
    rw [intervalIntegral.integral_interval_sub_left (hsub ⟨ha.trans hab, hb⟩)
      (hsub ⟨ha, hab.trans hb⟩), intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  let Φ (t : ℝ) := (∫ x in Ω, j (w t x)) - ∫ ρ in (0 : ℝ)..t, β ρ
  have hΦ : ContinuousOn Φ (Icc 0 τ) := (contr_continuousOn hw.cont hj).sub (hprim hw.β_int)
  let η (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hη (k : ℕ) : 0 < η k := by positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (i : Fin n) := zeroExt τ Ω (J i)
  let G := zeroExt τ Ω F
  have hA2 (i : Fin n) : MemLp (A i) 2 volume := zeroExt_memLp ho (hw.memJ i)
  have hG2 : MemLp G 2 volume := zeroExt_memLp ho hw.memF
  let D (f : ℝ × E n → ℝ) (k : ℕ) (p : ℝ × E n) := avg (η k) f p - f p
  have hD {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) :
      Tendsto (fun k => (eLpNorm (D f k) 2 volume).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_avg hf hη hη0)
    rw [ENNReal.toReal_zero] at h
    exact h
  let δ (k : ℕ) : ℝ := (eLpNorm (D G k) 2 volume).toReal * (eLpNorm W 2 (cylMeasure τ Ω)).toReal +
    ∑ i, (eLpNorm (D (A i) k) 2 volume).toReal * (eLpNorm (B i) 2 (cylMeasure τ Ω)).toReal
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa using ((hD hG2).mul_const _).add (tendsto_finsetSum Finset.univ fun i _ =>
      (hD (hA2 i)).mul_const (eLpNorm (B i) 2 (cylMeasure τ Ω)).toReal)
  have hlimq {c : ℝ} (hc0 : 0 ≤ c) (hc : c < τ) :
      Tendsto (fun k => ∫ ρ in (0 : ℝ)..c + η k, q ρ) atTop (𝓝 (∫ ρ in (0 : ℝ)..c, q ρ)) := by
    refine (hprim hqi c ⟨hc0, hc.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using hη0.const_add c
    · filter_upwards [hη0.eventually (gt_mem_nhds (sub_pos.mpr hc))] with k hk
      exact ⟨by linarith [hη k], by linarith⟩
  have hsubQ : volume.restrict (Ioo s₁ s₂ ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo h0 h2.le) subset_rfl) le_rfl
  refine ⟨hHi.mono_measure hsubQ, ?_⟩
  have hgoal : Φ s₂ - Φ s₁ ≤ 0 + ((∫ ρ in (0 : ℝ)..s₂, q ρ) - ∫ ρ in (0 : ℝ)..s₁, q ρ) := by
    refine le_of_tendsto_of_tendsto (tendsto_average_difference hΦ h0 h12 h2 hη hη0)
      (hδ.add ((hlimq (h0.trans h12.le) h2).sub (hlimq h0 (h12.trans h2)))) ?_
    have hmem {f : ℝ × E n → ℝ} (hf : MemLp f 2 volume) :
        ∀ᶠ k in atTop, MemLp (avg (η k) f) 2 volume := by
      filter_upwards [(tendsto_avg hf hη hη0).eventually_lt_const ENNReal.zero_lt_top] with k hk
      have : MemLp (fun p => avg (η k) f p - f p) 2 volume := hk
      exact (this.add hf).ae_eq (ae_of_all _ fun p => sub_add_cancel _ _)
    filter_upwards [hη0.eventually (gt_mem_nhds (sub_pos.mpr h2)), hmem hG2,
      eventually_all.mpr fun i => hmem (hA2 i)] with k hk hGk hAk
    have hk0 := hη k
    let R := Ioo (s₁ + η k) (s₂ + η k)
    have hR : R ⊆ Ioo 0 τ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let ν := volume.restrict R
    have hνQ : ν.prod μ ≤ cylMeasure τ Ω := by
      rw [cylMeasure_eq]
      exact Measure.prod_mono (Measure.restrict_mono hR le_rfl) le_rfl
    have hνV : ν.prod μ ≤ volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    let T (p : ℝ × E n) := D G k p * W p - ∑ i, D (A i) k p * B i p
    have hT1 : Integrable (fun p => D G k p * W p) (ν.prod μ) :=
      ((hGk.sub hG2).mono_measure hνV).integrable_mul (hW.mono_measure hνQ)
    have hT2 (i : Fin n) : Integrable (fun p => D (A i) k p * B i p) (ν.prod μ) :=
      (((hAk i).sub (hA2 i)).mono_measure hνV).integrable_mul ((hB i).mono_measure hνQ)
    have hTi : Integrable T (ν.prod μ) := hT1.sub (integrable_finsetSum _ fun i _ => hT2 i)
    have hsl {f : ℝ × E n → ℝ} (hf : MemLp f 2 (ν.prod μ)) :
        ∀ᵐ r ∂ν, MemLp (fun x => f (r, x)) 2 μ := memLp_slice hf
    have hslice : ∀ᵐ r ∂ν, Φ r - Φ (r - η k) ≤ η k * ((∫ x in Ω, T (r, x)) + q r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hsl (hGk.mono_measure hνV),
        eventually_all.mpr fun i => hsl ((hAk i).mono_measure hνV),
        hsl (hW.mono_measure hνQ), eventually_all.mpr fun i => hsl ((hB i).mono_measure hνQ),
        eventually_all.mpr fun i => hsl ((hw.l2h1.2.1 i).mono_measure hνQ),
        ae_mono (Measure.restrict_mono hR le_rfl) hw.l2h1.2.2, hTi.prod_right_ae,
        (hHi.mono_measure hνQ).prod_right_ae] with r hr hG' hA' hW' hB' hZ1 hZ2 hT' hH'
      have hr0 : η k < r := by linarith [hr.1]
      have hrτ := (hR hr).2
      have hstep := contr_step hΩ hw hj hjg hg hg0 hg1 hC hk0 hr0 hrτ hG' hA'
        ⟨hw.cont.1 r (Ioo_subset_Icc_self (hR hr)), fun i => ⟨hZ1 i, hZ2 i⟩⟩
      have hβ := hdiff hw.β_int (sub_pos.mpr hr0).le (sub_le_self r hk0.le) hrτ.le
      have hsum : (∫ x in Ω, contrAvg (η k) τ Ω F r x * g (w r x)) -
          ∑ i, ∫ x in Ω, contrAvg (η k) τ Ω (J i) r x * (deriv g (w r x) * Dw i r x) =
          (∫ x in Ω, T (r, x)) + q r := by
        have i1 : Integrable (fun x => contrAvg (η k) τ Ω F r x * g (w r x)) μ :=
          hG'.integrable_mul hW'
        have i2 (i : Fin n) : Integrable (fun x => contrAvg (η k) τ Ω (J i) r x *
            (deriv g (w r x) * Dw i r x)) μ := (hA' i).integrable_mul (hB' i)
        rw [← integral_add hT' hH', ← integral_finsetSum _ fun i _ => i2 i,
          ← integral_sub i1 (integrable_finsetSum _ fun i _ => i2 i)]
        refine setIntegral_congr_fun ho fun x hx => ?_
        have hm : (r, x) ∈ Ioo 0 τ ×ˢ Ω := mk_mem_prod (hR hr) hx
        have hGx : G (r, x) = F r x := indicator_of_mem hm _
        have hAx (i : Fin n) : A i (r, x) = J i r x := indicator_of_mem hm _
        simp only [T, H, D, hGx, hAx, sub_mul, Finset.sum_sub_distrib]
        change avg (η k) G (r, x) * W (r, x) - ∑ i, avg (η k) (A i) (r, x) * B i (r, x) = _
        ring
      rw [hsum] at hstep
      simp only [Φ]
      linarith
    have hΦi : Integrable (fun r => Φ r - Φ (r - η k)) ν := by
      refine Integrable.sub (hΦ.integrableOn_Icc.mono_set (hR.trans Ioo_subset_Icc_self)) ?_
      have hc : ContinuousOn (fun r => Φ (r - η k)) (Icc (s₁ + η k) (s₂ + η k)) :=
        hΦ.comp (continuous_sub_right (η k)).continuousOn fun r hr =>
          ⟨show 0 ≤ r - η k by linarith [hr.1], show r - η k ≤ τ by linarith [hr.2]⟩
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hqR : Integrable q ν := hqi.mono_set hR
    have hTl : Integrable (fun r => ∫ x in Ω, T (r, x)) ν := hTi.integral_prod_left
    have hint := integral_mono_ae hΦi ((hTl.add hqR).const_mul (η k)) hslice
    rw [inv_mul_le_iff₀ hk0]
    refine hint.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    simp only [Pi.add_apply]
    rw [integral_add hTl hqR, ← integral_prod _ hTi,
      hdiff hqi (by linarith : 0 ≤ s₁ + η k) (by linarith : s₁ + η k ≤ s₂ + η k) (by linarith)]
    refine add_le_add ?_ le_rfl
    have hbd {f u : ℝ × E n → ℝ} (hf : MemLp f 2 volume) (hfk : MemLp (avg (η k) f) 2 volume)
        (hu : MemLp u 2 (cylMeasure τ Ω)) : |∫ p, D f k p * u p ∂ν.prod μ| ≤
        (eLpNorm (D f k) 2 volume).toReal * (eLpNorm u 2 (cylMeasure τ Ω)).toReal :=
      (abs_integral_mul_le ((hfk.sub hf).mono_measure hνV) (hu.mono_measure hνQ)).trans
        (mul_le_mul (ENNReal.toReal_mono (hfk.sub hf).ne (eLpNorm_mono_measure _ hνV))
          (ENNReal.toReal_mono hu.ne (eLpNorm_mono_measure _ hνQ)) ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg)
    rw [integral_sub hT1 (integrable_finsetSum _ fun i _ => hT2 i),
      integral_finsetSum _ fun i _ => hT2 i, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact add_le_add ((le_abs_self _).trans (hbd hG2 hGk hW)) (Finset.sum_le_sum fun i _ =>
      (neg_le_abs _).trans (hbd (hA2 i) (hAk i) (hB i)))
  have hβ := hdiff hw.β_int h0 h12.le h2.le
  rw [hdiff hqi h0 h12.le h2.le, zero_add] at hgoal
  have hHQ : Integrable H ((volume.restrict (Ioo s₁ s₂)).prod μ) := by
    have := hHi.mono_measure hsubQ
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at this
  have hfub : ∫ z in Ioo s₁ s₂ ×ˢ Ω, H z = ∫ ρ in Ioo s₁ s₂, q ρ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hHQ]
  change _ ≤ (∫ z in Ioo s₁ s₂ ×ˢ Ω, H z) + _
  rw [hfub]
  simp only [Φ] at hgoal
  linarith

/-- The derivative of `y ↦ y / √(y² + ε²)`. -/
private theorem contr_hasDerivAt {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (fun y : ℝ => y / √(y ^ 2 + ε ^ 2)) (ε ^ 2 / √(y ^ 2 + ε ^ 2) ^ 3) y := by
  have hp : 0 < y ^ 2 + ε ^ 2 := by positivity
  have hs : √(y ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq := Real.sq_sqrt hp.le
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + ε ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const (ε ^ 2)
  refine ((hasDerivAt_id' y).fun_div (h1.sqrt hp.ne') hs).congr_deriv ?_
  field_simp
  rw [hsq]
  ring

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem l1_contraction {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {w : ℝ → E n → ℝ}
    {Dw J D : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} {β : ℝ → ℝ}
    (hw : EvolB Ω τ w Dw J F β) {K : ℝ}
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (hD : ∀ i, MemLp (uncurry (D i)) 2 (cylMeasure τ Ω)) {κ A L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hJ : DiffFlux Ω τ κ A L w Dw D J) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) :
    ∫ x in Ω, |w t x| ≤ (∫ x in Ω, |w s x|) + (∫ z in Ioo s t ×ˢ Ω, |F z.1 z.2|) +
      ∫ r in Ioo s t, β r := by
  -- the bound `bw` and the sign of `L` are not needed
  have _ := bw
  have _ := hL
  have := isFiniteMeasure_domain hΩ
  have := isFiniteMeasure_cylMeasure hΩ τ
  have hβ {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ τ) : IntegrableOn β (Ioo a b) :=
    hw.β_int.mono_set (Ioo_subset_Ioo ha hb)
  have hsubQ {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ τ) :
      volume.restrict (Ioo a b ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo ha hb) subset_rfl) le_rfl
  have hFa : Integrable (fun z : ℝ × E n => |F z.1 z.2|) (cylMeasure τ Ω) :=
    (hw.memF.integrable (by norm_num)).abs
  have hDi : Integrable (fun z : ℝ × E n => ∑ i, D i z.1 z.2 ^ 2) (cylMeasure τ Ω) :=
    integrable_finsetSum _ fun i _ => (hD i).integrable_sq
  have hwt {r : ℝ} (hr : r ∈ Icc 0 τ) : Integrable (fun x => |w r x|) (volume.restrict Ω) :=
    ((hw.cont.1 r hr).integrable (by norm_num)).abs
  -- the bound at an earlier time, with an error of order `ε`
  have key {b : ℝ} (hsb : s < b) (hb : b < τ) : ∫ x in Ω, |w b x| ≤
      (∫ x in Ω, |w s x|) + (∫ z in Ioo s b ×ˢ Ω, |F z.1 z.2|) + ∫ r in Ioo s b, β r := by
    let N : ℝ := volume.real Ω + L ^ 2 / (4 * κ) *
      ∫ z in Ioo s b ×ˢ Ω, ∑ i, D i z.1 z.2 ^ 2
    have hN : 0 ≤ N := add_nonneg measureReal_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _))
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    obtain ⟨ε, hε, hεN⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * N ≤ ε' :=
      ⟨ε' / (N + 1), by positivity, by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith⟩
    let j (y : ℝ) : ℝ := √(y ^ 2 + ε ^ 2)
    let g (y : ℝ) : ℝ := y / √(y ^ 2 + ε ^ 2)
    have hp (y : ℝ) : 0 < y ^ 2 + ε ^ 2 := by positivity
    have hj0 (y : ℝ) : 0 < j y := Real.sqrt_pos.mpr (hp y)
    have hjs (y : ℝ) : j y ^ 2 = y ^ 2 + ε ^ 2 := Real.sq_sqrt (hp y).le
    have hjy (y : ℝ) : |y| ≤ j y := Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])
    have hjε (y : ℝ) : ε ≤ j y := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
    have hju (y : ℝ) : j y ≤ |y| + ε := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg y, sq_abs y]
    have hg : ContDiff ℝ ∞ g := contDiff_id.div
      (((contDiff_id.pow 2).add contDiff_const).sqrt fun y => (hp y).ne') fun y => (hj0 y).ne'
    have hg1 (y : ℝ) : |g y| ≤ 1 := by
      change |y / j y| ≤ 1
      rw [abs_div, abs_of_pos (hj0 y), div_le_one (hj0 y)]
      exact hjy y
    have hgd (y : ℝ) : deriv g y = ε ^ 2 / j y ^ 3 := (contr_hasDerivAt hε y).deriv
    have hgd0 (y : ℝ) : 0 ≤ deriv g y := by
      rw [hgd]
      have := hj0 y
      positivity
    have hgdC (y : ℝ) : ‖deriv g y‖₊ ≤ (⟨1 / ε, by positivity⟩ : ℝ≥0) := by
      refine NNReal.coe_le_coe.mp ?_
      change ‖deriv g y‖ ≤ 1 / ε
      rw [Real.norm_of_nonneg (hgd0 y), hgd, div_le_div_iff₀ (pow_pos (hj0 y) 3) hε]
      have := pow_le_pow_left₀ hε.le (hjε y) 3
      nlinarith
    have hgw (y : ℝ) : deriv g y * y ^ 2 ≤ ε := by
      rw [hgd, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (hj0 y) 3)]
      have h1 : y ^ 2 ≤ j y ^ 2 := by rw [hjs]; nlinarith [sq_nonneg ε]
      have h2 : ε * y ^ 2 ≤ j y * j y ^ 2 :=
        mul_le_mul (hjε y) h1 (sq_nonneg y) (hj0 y).le
      nlinarith
    have hjg (p q : ℝ) : j p - j q ≤ (p - q) * g p := by
      change j p - j q ≤ (p - q) * (p / j p)
      rw [← mul_div_assoc, le_div_iff₀ (hj0 p)]
      have h1 : p * q + ε ^ 2 ≤ j p * j q := by
        refine le_of_sq_le_sq ?_ (mul_pos (hj0 p) (hj0 q)).le
        rw [mul_pow, hjs, hjs]
        nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (p - q))]
      nlinarith [hjs p]
    have hj (p q : ℝ) : |j p - j q| ≤ |p - q| := by
      have h1 (p q : ℝ) : j p - j q ≤ |p - q| := (hjg p q).trans ((le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg1 p)))
      refine abs_sub_le_iff.mpr ⟨h1 p q, ?_⟩
      rw [abs_sub_comm]
      exact h1 q p
    obtain ⟨hHi, hE⟩ := contr_energy hΩ hw hj hjg hg (by simp [g]) hg1 hgdC hs hsb hb
    have hle : (∫ z in Ioo s b ×ˢ Ω, (F z.1 z.2 * g (w z.1 z.2) -
        ∑ i, J i z.1 z.2 * (deriv g (w z.1 z.2) * Dw i z.1 z.2))) ≤
        (∫ z in Ioo s b ×ˢ Ω, |F z.1 z.2|) + ε * (L ^ 2 / (4 * κ)) *
          ∫ z in Ioo s b ×ˢ Ω, ∑ i, D i z.1 z.2 ^ 2 := by
      rw [← integral_const_mul, ← integral_add (hFa.mono_measure (hsubQ hs hb.le))
        ((hDi.mono_measure (hsubQ hs hb.le)).const_mul _)]
      refine integral_mono_ae hHi ((hFa.mono_measure (hsubQ hs hb.le)).add
        ((hDi.mono_measure (hsubQ hs hb.le)).const_mul _)) ?_
      filter_upwards [ae_mono (hsubQ hs hb.le) hJ] with z hz
      obtain ⟨a, c, ha, -, hc, hJz⟩ := hz
      have hFg : F z.1 z.2 * g (w z.1 z.2) ≤ |F z.1 z.2| := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg1 _))
      have hc2 : c ^ 2 ≤ L ^ 2 * w z.1 z.2 ^ 2 := by
        rw [← sq_abs c, ← sq_abs (w z.1 z.2), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg c) hc 2
      have hi (i : Fin n) : -(J i z.1 z.2 * (deriv g (w z.1 z.2) * Dw i z.1 z.2)) ≤
          ε * (L ^ 2 / (4 * κ)) * D i z.1 z.2 ^ 2 := by
        have h1 : -((a * Dw i z.1 z.2 + c * D i z.1 z.2) * Dw i z.1 z.2) ≤
            L ^ 2 * w z.1 z.2 ^ 2 / (4 * κ) * D i z.1 z.2 ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (2 * κ * Dw i z.1 z.2 + c * D i z.1 z.2),
            mul_le_mul_of_nonneg_right hc2 (sq_nonneg (D i z.1 z.2)),
            mul_nonneg hκ.le (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (Dw i z.1 z.2)))]
        have h2 := mul_le_mul_of_nonneg_left h1 (hgd0 (w z.1 z.2))
        have h3 : deriv g (w z.1 z.2) * w z.1 z.2 ^ 2 * (L ^ 2 / (4 * κ) * D i z.1 z.2 ^ 2) ≤
            ε * (L ^ 2 / (4 * κ) * D i z.1 z.2 ^ 2) :=
          mul_le_mul_of_nonneg_right (hgw _) (by positivity)
        rw [hJz]
        calc _ = deriv g (w z.1 z.2) *
              -((a * Dw i z.1 z.2 + c * D i z.1 z.2) * Dw i z.1 z.2) := by ring
          _ ≤ _ := h2
          _ = deriv g (w z.1 z.2) * w z.1 z.2 ^ 2 * (L ^ 2 / (4 * κ) * D i z.1 z.2 ^ 2) := by ring
          _ ≤ _ := h3
          _ = _ := by ring
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact add_le_add hFg (Finset.sum_le_sum fun i _ => hi i)
    have hs' : s ∈ Icc 0 τ := ⟨hs, by linarith⟩
    have hb' : b ∈ Icc 0 τ := ⟨by linarith, hb.le⟩
    have h1 : ∫ x in Ω, |w b x| ≤ ∫ x in Ω, j (w b x) :=
      integral_mono (hwt hb') (contr_integrable hj (hw.cont.1 b hb')) fun x => hjy _
    have h2 : ∫ x in Ω, j (w s x) ≤ (∫ x in Ω, |w s x|) + ε * volume.real Ω := by
      have h : ∫ x in Ω, (|w s x| + ε) = (∫ x in Ω, |w s x|) + ε * volume.real Ω := by
        rw [integral_add (hwt hs') (integrable_const ε), integral_const, smul_eq_mul,
          measureReal_restrict_apply_univ, mul_comm]
      rw [← h]
      exact integral_mono (contr_integrable hj (hw.cont.1 s hs')) ((hwt hs').add
        (integrable_const ε)) fun x => hju _
    have h3 : ε * N = ε * volume.real Ω + ε * (L ^ 2 / (4 * κ)) *
        ∫ z in Ioo s b ×ˢ Ω, ∑ i, D i z.1 z.2 ^ 2 := by simp only [N]; ring
    linarith
  -- the bound at every time, by continuity
  have hR {b : ℝ} (hbt : b ≤ t) :
      (∫ x in Ω, |w s x|) + (∫ z in Ioo s b ×ˢ Ω, |F z.1 z.2|) + ∫ r in Ioo s b, β r ≤
      (∫ x in Ω, |w s x|) + (∫ z in Ioo s t ×ˢ Ω, |F z.1 z.2|) + ∫ r in Ioo s t, β r := by
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · exact setIntegral_mono_set (hFa.mono_measure (hsubQ hs ht))
        (ae_of_all _ fun z => abs_nonneg _)
        (prod_mono (Ioo_subset_Ioo_right hbt) subset_rfl).eventuallySubset
    · exact setIntegral_mono_set (hβ hs ht) (ae_of_all _ fun r => hw.β_nonneg r)
        (Ioo_subset_Ioo_right hbt).eventuallySubset
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hcont := contr_continuousOn hw.cont (j := fun y => |y|)
    (fun a b => abs_abs_sub_abs_le_abs_sub a b)
  have hlim : Tendsto (fun b => ∫ x in Ω, |w b x|) (𝓝[<] t) (𝓝 (∫ x in Ω, |w t x|)) := by
    refine (hcont t ⟨hs.trans hst, ht⟩).mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT hlt] with b hb
    exact ⟨hs.trans hb.1.le, hb.2.le.trans ht⟩
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with b hb
  exact (key hb.1 (hb.2.trans_le ht)).trans (hR hb.2.le)

/-- A smooth bounded field that points into `Ω` along its boundary. -/
private theorem shift_field (hΩ : IsSmoothBoundedDomain Ω) : ∃ V : E n → E n, ContDiff ℝ ∞ V ∧
    HasCompactSupport V ∧ ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧
      ∀ x ∈ Ω, ∀ e : E n, ‖e‖ ≤ c → ∀ s ∈ Icc 0 s₀, x + s • (V x + e) ∈ Ω := by
  obtain ⟨ρ, hρ, hΩρ, hreg⟩ := hΩ.exists_definingFunction
  obtain ⟨R, hR, hsub⟩ := hΩ.isBounded.closure.subset_ball_lt 0 0
  let χ : ContDiffBump (0 : E n) := ⟨R, R + 1, hR, by linarith⟩
  let G : E n → E n := fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ ρ x)
  have hD : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
  have hG : ContDiff ℝ ∞ G :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp hD
  let V : E n → E n := fun x => χ x • -G x
  have hV : ContDiff ℝ ∞ V := χ.contDiff.smul hG.neg
  have hVc : HasCompactSupport V := χ.hasCompactSupport.smul_right
  have hloc : ∀ y ∈ closure Ω, ∀ᶠ z : (ℝ × E n) × E n in 𝓝 ((0, 0), y),
      z.2 ∈ Ω → 0 ≤ z.1.1 → z.2 + z.1.1 • (V z.2 + z.1.2) ∈ Ω := by
    intro y hy
    have hle : ρ y ≤ 0 := closure_minimal (fun x hx => (show ρ x < 0 by rwa [hΩρ] at hx).le)
      (isClosed_le hρ.continuous continuous_const) hy
    have hmove : Continuous fun z : (ℝ × E n) × E n => z.2 + z.1.1 • (V z.2 + z.1.2) :=
      continuous_snd.add ((continuous_fst.fst).smul
        ((hV.continuous.comp continuous_snd).add continuous_fst.snd))
    rcases hle.lt_or_eq with hlt | heq
    · have hev := ((hρ.continuous.comp hmove).tendsto ((0, 0), y)).eventually_lt_const
        (show (ρ ∘ fun z : (ℝ × E n) × E n => z.2 + z.1.1 • (V z.2 + z.1.2)) ((0, 0), y) < 0 by
          simpa using hlt)
      filter_upwards [hev] with z hz _ _
      rw [hΩρ]
      exact hz
    · have hcont : Continuous fun q : E n × E n × E n => fderiv ℝ ρ q.1 (V q.2.1 + q.2.2) :=
        (hD.continuous.comp continuous_fst).clm_apply
          ((hV.continuous.comp continuous_snd.fst).add continuous_snd.snd)
      have hχ : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall (hsub hy))
      have hneg : fderiv ℝ ρ y (V y + 0) < 0 := by
        have h1 : fderiv ℝ ρ y (G y) = ‖G y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
          simp [G]
        have h2 : G y ≠ 0 := by
          simpa [G] using hreg y heq
        have h3 : 0 < ‖G y‖ := norm_pos_iff.mpr h2
        simp only [V, hχ, one_smul, add_zero, map_neg, h1]
        have := pow_pos h3 2
        linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hcont.tendsto (y, y, 0)).eventually_lt_const hneg)
      have h1 : ∀ᶠ z : (ℝ × E n) × E n in 𝓝 ((0, 0), y),
          z.2 + z.1.1 • (V z.2 + z.1.2) ∈ ball y δ :=
        (hmove.tendsto ((0, 0), y)).eventually (by
          simp only [zero_smul, add_zero]
          exact ball_mem_nhds y hδ)
      have h2 : ∀ᶠ z : (ℝ × E n) × E n in 𝓝 ((0, 0), y), z.2 ∈ ball y δ :=
        continuous_snd.continuousAt.eventually (ball_mem_nhds y hδ)
      have h3 : ∀ᶠ z : (ℝ × E n) × E n in 𝓝 ((0, 0), y), z.1.2 ∈ ball (0 : E n) δ :=
        continuous_fst.snd.continuousAt.eventually (ball_mem_nhds _ hδ)
      filter_upwards [h1, h2, h3] with z hz1 hz2 hz3 hzΩ hz0
      set x := z.2
      set v := V z.2 + z.1.2 with hv
      have hanti : AntitoneOn (fun a : ℝ => ρ (x + a • v)) (Icc 0 z.1.1) := by
        have hder (a : ℝ) : HasDerivAt (fun a : ℝ => ρ (x + a • v))
            (fderiv ℝ ρ (x + a • v) v) a := by
          have h4 : HasDerivAt (fun a : ℝ => x + a • v) v a := by
            simpa using ((hasDerivAt_id a).smul_const v).const_add x
          exact (hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a h4
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun a _ => (hder a).continuousAt.continuousWithinAt)
          (fun a _ => (hder a).differentiableAt.differentiableWithinAt) fun a ha => ?_
        rw [interior_Icc] at ha
        rw [(hder a).deriv]
        have hmem : x + a • v ∈ ball y δ := by
          have hc := (convex_ball y δ).segment_subset hz2 hz1
          refine hc ?_
          rw [segment_eq_image']
          refine ⟨a / z.1.1, ⟨div_nonneg ha.1.le hz0, div_le_one_of_le₀ ha.2.le hz0⟩, ?_⟩
          have hne : z.1.1 ≠ 0 := (ha.1.trans ha.2).ne'
          simp only [add_sub_cancel_left, smul_smul]
          rw [div_mul_cancel₀ _ hne]
        have h5 := @hball (x + a • v, x, z.1.2) (by
          rw [Prod.dist_eq, Prod.dist_eq]
          exact max_lt hmem (max_lt hz2 hz3))
        exact h5.le
      have h6 := hanti (left_mem_Icc.mpr hz0) (right_mem_Icc.mpr hz0) hz0
      have h7 : ρ x < 0 := by
        have h8 := hzΩ
        rwa [hΩρ] at h8
      rw [hΩρ]
      simp only [zero_smul, add_zero] at h6
      exact h6.trans_lt h7
  have hev := hΩ.isBounded.isCompact_closure.eventually_forall_of_forall_eventually
    (P := fun (p : ℝ × E n) (y : E n) => y ∈ Ω → 0 ≤ p.1 → y + p.1 • (V y + p.2) ∈ Ω) hloc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨V, hV, hVc, δ / 2, δ / 2, half_pos hδ, half_pos hδ, fun x hx e he s hs => ?_⟩
  refine @hball (s, e) ?_ x (subset_closure hx) hx hs.1
  rw [Prod.dist_eq]
  refine max_lt ?_ ?_
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2]
  · rw [dist_zero_right]
    linarith

/-- A map that does not contract distances by more than `1 / 2` increases volumes at most by
`2 ^ n` under pushforward. -/
private theorem shift_map_le {T : E n → E n} (hT : Continuous T) (ha : AntilipschitzWith 2 T) :
    volume.map T ≤ (2 ^ n : ℝ≥0∞) • (volume : Measure (E n)) := by
  have h1 : (Measure.hausdorffMeasure (n : ℝ) : Measure (E n)).IsAddHaarMeasure := by
    have := MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E n)
    simpa using this
  have h2 := Measure.isAddLeftInvariant_eq_smul (volume : Measure (E n))
    (Measure.hausdorffMeasure (n : ℝ))
  rw [h2]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hT.measurable hs, smul_apply, smul_apply, smul_apply]
  have h3 := ha.hausdorffMeasure_preimage_le (d := (n : ℝ)) (Nat.cast_nonneg n) s
  simp only [ENNReal.rpow_natCast, ENNReal.coe_ofNat] at h3
  rw [smul_comm]
  gcongr
  exact h3

/-- Cauchy–Schwarz for the derivative in coordinates. -/
private theorem shift_fderiv_sq (φ : E n → ℝ) (z v : E n) :
    fderiv ℝ φ z v ^ 2 ≤ ‖v‖ ^ 2 * ∑ i, partialDeriv i φ z ^ 2 := by
  have h1 : fderiv ℝ φ z v = ∑ i, v i * partialDeriv i φ z := by
    have h2 : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2]
    simp [map_sum, partialDeriv]
  rw [h1, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- One shift, pointwise: the increment is bounded by an average of the squared gradient. -/
private theorem shift_pointwise {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (x v : E n) (s : ℝ) :
    ENNReal.ofReal ((φ (x + s • v) - φ x) ^ 2) ≤ ENNReal.ofReal (s ^ 2 * ‖v‖ ^ 2) *
      ∫⁻ a in Ioo (0 : ℝ) 1, ENNReal.ofReal (∑ i, partialDeriv i φ (x + (a * s) • v) ^ 2) := by
  have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hp (i : Fin n) : Continuous (partialDeriv i φ) := hD.clm_apply continuous_const
  have hline : Continuous fun a : ℝ => x + (a * s) • v := by fun_prop
  have hder (a : ℝ) : HasDerivAt (fun a : ℝ => φ (x + (a * s) • v))
      (fderiv ℝ φ (x + (a * s) • v) (s • v)) a := by
    have h4 : HasDerivAt (fun a : ℝ => x + (a * s) • v) (s • v) a := by
      simpa using (((hasDerivAt_id a).mul_const s).smul_const v).const_add x
    exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a h4
  let f (a : ℝ) := fderiv ℝ φ (x + (a * s) • v) (s • v)
  have hf : Continuous f := (hD.comp hline).clm_apply continuous_const
  have hint : φ (x + s • v) - φ x = ∫ a in Ioo (0 : ℝ) 1, f a := by
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun a _ => hder a) (hf.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h5
    simp only [one_mul, zero_mul, zero_smul, add_zero] at h5
    exact h5.symm
  have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hfi : IntegrableOn f (Ioo 0 1) :=
    (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hf2 : IntegrableOn (fun a => f a ^ 2) (Ioo 0 1) :=
    ((hf.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hjen : (∫ a in Ioo (0 : ℝ) 1, f a) ^ 2 ≤ ∫ a in Ioo (0 : ℝ) 1, f a ^ 2 :=
    ConvexOn.map_integral_le (g := fun y : ℝ => y ^ 2) (Even.convexOn_pow even_two)
      (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hfi hf2
  rw [hint]
  refine (ENNReal.ofReal_le_ofReal hjen).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun a => sq_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((shift_fderiv_sq φ _ _).trans_eq ?_)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Interior cone directions `V x + e`, and the `L²` bound of the corresponding shifts. -/
private theorem shift_l2 (hΩ : IsSmoothBoundedDomain Ω) : ∃ (V : E n → E n) (c s₀ B : ℝ),
    0 < c ∧ 0 < s₀ ∧ 1 ≤ B ∧ c ≤ B ∧ ContDiff ℝ ∞ V ∧ (∀ x, ‖V x‖ ≤ B) ∧
    (∀ x y, ‖V x - V y‖ ≤ B * ‖x - y‖) ∧
    (∀ x ∈ Ω, ∀ e : E n, ‖e‖ ≤ c → ∀ s ∈ Icc 0 s₀, x + s • (V x + e) ∈ Ω) ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ (x₀ : E n) (r s : ℝ) (e : E n),
      0 < s → s ≤ s₀ → ‖e‖ ≤ c →
      ∫ x in Ω ∩ ball x₀ r, (φ (x + s • (V x + e)) - φ x) ^ 2 ≤
        B * s ^ 2 * ∫ x in Ω ∩ ball x₀ (r + 2 * B * s), ∑ i, partialDeriv i φ x ^ 2 := by
  obtain ⟨V, hV, hVc, c, s₁, hc, hs₁, hcone⟩ := shift_field hΩ
  obtain ⟨L, hL⟩ := hV.lipschitzWith_of_hasCompactSupport hVc (by simp)
  obtain ⟨M, hM⟩ := hV.continuous.bounded_above_of_compact_support hVc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have ho : IsOpen Ω := by
    obtain ⟨ρ, hρ, h, -⟩ := hΩ.exists_definingFunction
    exact h ▸ isOpen_lt hρ.continuous continuous_const
  let B₀ : ℝ := 1 + c + M + L
  have hB₀ : 1 ≤ B₀ := by
    have := L.coe_nonneg
    simp only [B₀]
    linarith
  let B : ℝ := 2 ^ n * B₀ ^ 2
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hBB : B₀ ≤ B := by
    simp only [B]
    nlinarith [mul_le_mul_of_nonneg_right h2n (sq_nonneg B₀)]
  have hL0 := L.coe_nonneg
  refine ⟨V, c, min s₁ (1 / (2 * B₀)), B, hc, lt_min hs₁ (by positivity), hB₀.trans hBB,
    le_trans (by simp only [B₀]; linarith) hBB, hV,
    fun x => (hM x).trans (le_trans (by simp only [B₀]; linarith) hBB), fun x y => ?_,
    fun x hx e he s hs => hcone x hx e he s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩, ?_⟩
  · refine (hL.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_trans (by simp only [B₀]; linarith) hBB
  intro φ hφ hφc x₀ r s e hs hs' he
  let g : E n → ℝ := fun x => ∑ i, partialDeriv i φ x ^ 2
  have hp (i : Fin n) : Continuous (partialDeriv i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg : Continuous g := continuous_finsetSum _ fun i _ => (hp i).pow 2
  have hg0 (x : E n) : 0 ≤ g x := Finset.sum_nonneg fun i _ => sq_nonneg _
  let A := Ω ∩ ball x₀ r
  let A' := Ω ∩ ball x₀ (r + 2 * B * s)
  have hA : MeasurableSet A := (ho.inter isOpen_ball).measurableSet
  have hA' : MeasurableSet A' := (ho.inter isOpen_ball).measurableSet
  have hv (x : E n) : ‖V x + e‖ ≤ B₀ := (norm_add_le _ _).trans (by
    have := hM x
    simp only [B₀]
    linarith)
  let T (a : ℝ) (x : E n) : E n := x + (a * s) • (V x + e)
  have hTc : Continuous (uncurry T) := by
    have := hV.continuous
    simp only [T, uncurry_def]
    fun_prop
  have hsB : s * B₀ ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (hs'.trans (min_le_right _ _)) (by positivity : 0 ≤ B₀)
    calc s * B₀ ≤ 1 / (2 * B₀) * B₀ := h1
      _ = 1 / 2 := by field_simp
  have hTa {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : AntilipschitzWith 2 (T a) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h1 : x - y = (T a x - T a y) - (a * s) • (V x - V y) := by
      simp only [T]
      module
    have h2 : ‖(a * s) • (V x - V y)‖ ≤ 1 / 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ha.1.le hs.le)]
      calc a * s * ‖V x - V y‖ ≤ 1 * s * (B₀ * ‖x - y‖) := by
            gcongr
            · exact ha.2.le
            · refine (hL.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
              simp only [B₀]
              linarith
        _ = s * B₀ * ‖x - y‖ := by ring
        _ ≤ 1 / 2 * ‖x - y‖ := by gcongr
    have h3 : ‖x - y‖ ≤ ‖T a x - T a y‖ + 1 / 2 * ‖x - y‖ := by
      conv_lhs => rw [h1]
      exact (norm_sub_le _ _).trans (by gcongr)
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    linarith
  have hTm {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {x : E n} (hx : x ∈ A) : T a x ∈ A' := by
    have has : 0 ≤ a * s := mul_nonneg ha.1.le hs.le
    have has' : a * s ≤ s := by nlinarith [ha.2]
    refine ⟨hcone x hx.1 e he _ ⟨has, has'.trans (hs'.trans (min_le_left _ _))⟩, ?_⟩
    have h1 : dist x x₀ < r := hx.2
    rw [mem_ball]
    calc dist (T a x) x₀ ≤ dist (T a x) x + dist x x₀ := dist_triangle _ _ _
      _ < B * s + r := by
        refine add_lt_add_of_le_of_lt ?_ h1
        simp only [T]
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg has]
        calc a * s * ‖V x + e‖ ≤ s * B := by
              gcongr
              exact (hv x).trans hBB
          _ = B * s := mul_comm _ _
      _ ≤ r + 2 * B * s := by
        have : 0 ≤ B * s := by positivity
        linarith
  have hslice {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ x in A, ENNReal.ofReal (g (T a x)) ≤ 2 ^ n * ∫⁻ x in A', ENNReal.ofReal (g x) := by
    have hTa' : Continuous (T a) := hTc.comp (Continuous.prodMk_right a)
    calc ∫⁻ x in A, ENNReal.ofReal (g (T a x))
        ≤ ∫⁻ x in T a ⁻¹' A', ENNReal.ofReal (g (T a x)) :=
          lintegral_mono_set fun x hx => hTm ha hx
      _ = ∫⁻ x in A', ENNReal.ofReal (g x) ∂volume.map (T a) :=
          (setLIntegral_map hA' hg.measurable.ennreal_ofReal hTa'.measurable).symm
      _ ≤ ∫⁻ x in A', ENNReal.ofReal (g x) ∂((2 ^ n : ℝ≥0∞) • volume) :=
          lintegral_mono' (Measure.restrict_mono le_rfl (shift_map_le hTa' (hTa ha))) le_rfl
      _ = 2 ^ n * ∫⁻ x in A', ENNReal.ofReal (g x) := by
          rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hbound : ∫⁻ x in A, ENNReal.ofReal ((φ (x + s • (V x + e)) - φ x) ^ 2) ≤
      ENNReal.ofReal (B * s ^ 2) * ∫⁻ x in A', ENNReal.ofReal (g x) := by
    calc ∫⁻ x in A, ENNReal.ofReal ((φ (x + s • (V x + e)) - φ x) ^ 2)
        ≤ ∫⁻ x in A, ENNReal.ofReal (s ^ 2 * B₀ ^ 2) *
            ∫⁻ a in Ioo (0 : ℝ) 1, ENNReal.ofReal (g (T a x)) := by
          refine lintegral_mono fun x => (shift_pointwise hφ x (V x + e) s).trans ?_
          gcongr
          exact hv x
      _ = ENNReal.ofReal (s ^ 2 * B₀ ^ 2) *
            ∫⁻ a in Ioo (0 : ℝ) 1, ∫⁻ x in A, ENNReal.ofReal (g (T a x)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap]
          exact ((hg.comp (hTc.comp continuous_swap)).measurable.ennreal_ofReal).aemeasurable
      _ ≤ ENNReal.ofReal (s ^ 2 * B₀ ^ 2) *
            ∫⁻ _ in Ioo (0 : ℝ) 1, 2 ^ n * ∫⁻ x in A', ENNReal.ofReal (g x) := by
          gcongr 1
          exact setLIntegral_mono' measurableSet_Ioo fun a ha => hslice ha
      _ = ENNReal.ofReal (B * s ^ 2) * ∫⁻ x in A', ENNReal.ofReal (g x) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
            ← mul_assoc]
          congr 1
          rw [show B * s ^ 2 = s ^ 2 * B₀ ^ 2 * 2 ^ n by simp only [B]; ring,
            ENNReal.ofReal_mul (p := s ^ 2 * B₀ ^ 2) (by positivity)]
          congr 1
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  have hbdd : Bornology.IsBounded A' := hΩ.isBounded.subset inter_subset_left
  have hgi : IntegrableOn g A' :=
    (hg.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hfin : ∫⁻ x in A', ENNReal.ofReal (g x) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
    exact ENNReal.ofReal_ne_top
  have hmeas : Continuous fun x => (φ (x + s • (V x + e)) - φ x) ^ 2 := by
    have := hV.continuous
    have := hφ.continuous
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    hmeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable]
  have h9 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hbound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h9

private theorem volume_lower (hΩ : IsSmoothBoundedDomain Ω) : ∃ c ρ₀ : ℝ, 0 < c ∧ 0 < ρ₀ ∧
    ∀ x₀ ∈ Ω, ∀ r, 0 < r → r ≤ ρ₀ → c * r ^ n ≤ volume.real (Ω ∩ ball x₀ r) := by
  obtain ⟨V, hV, hVc, c, s₁, hc, hs₁, hcone⟩ := shift_field hΩ
  obtain ⟨M, hM⟩ := hV.continuous.bounded_above_of_compact_support hVc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let B := M + c
  have hB : 0 < B := by positivity
  refine ⟨(c / (2 * B)) ^ n * volume.real (ball (0 : E n) 1), 2 * B * s₁, ?_, by positivity,
    fun x₀ hx₀ r hr hr' => ?_⟩
  · have : 0 < volume.real (ball (0 : E n) 1) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  let s := r / (2 * B)
  have hs : 0 < s := by positivity
  have hss : s ≤ s₁ := by
    simp only [s]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsub : ball (x₀ + s • V x₀) (c * s) ⊆ Ω ∩ ball x₀ r := by
    intro y hy
    let e : E n := s⁻¹ • (y - (x₀ + s • V x₀))
    have he : ‖e‖ ≤ c := by
      simp only [e]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← dist_eq_norm, inv_mul_le_iff₀ hs]
      rw [mem_ball] at hy
      linarith
    have hye : y = x₀ + s • (V x₀ + e) := by
      simp only [e]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      abel
    refine ⟨hye ▸ hcone x₀ hx₀ e he s ⟨hs.le, hss⟩, ?_⟩
    rw [hye, mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖V x₀ + e‖ ≤ s * B := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add (hM x₀) he)
      _ = r / 2 := by
          simp only [s]
          field_simp
      _ < r := half_lt_self hr
  have hfin : volume (Ω ∩ ball x₀ r) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  refine le_trans (le_of_eq ?_) (measureReal_mono hsub hfin)
  have hcs : 0 < c * s := by positivity
  have he : volume.real (ball (x₀ + s • V x₀) (c * s)) =
      (c * s) ^ n * volume.real (ball (0 : E n) 1) := by
    simp only [measureReal_def]
    rw [Measure.addHaar_ball_of_pos volume (x₀ + s • V x₀) hcs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  rw [he, show c * s = c / (2 * B) * r by simp only [s]; ring, mul_pow]
  ring

private theorem nash_norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  simp [sq]

private theorem nash_tendsto_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f k x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) := by
  have h1 : Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr h
  simpa only [nash_norm_toLp_sq] using h1.norm.pow 2

private theorem nash_tendsto_abs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, |f k x| ∂μ) atTop (𝓝 (∫ x, |g x| ∂μ)) := by
  have hi {u : α → ℝ} (hu : MemLp u 2 μ) : Integrable (fun x => |u x|) μ :=
    (hu.integrable (by norm_num)).abs
  refine tendsto_integral_of_L1' _
    (Eventually.of_forall fun k => hi (hf k)) ?_
  have hc : μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h0 : Tendsto (fun k => eLpNorm (f k - g) 2 μ *
      μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => bot_le) fun k => ?_
  refine le_trans (eLpNorm_mono
    ((hi (hf k)).sub (hi hg)).aestronglyMeasurable fun x => ?_)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num)
      ((hf k).sub hg).aestronglyMeasurable)
  simpa using abs_abs_sub_abs_le_abs_sub (f k x) (g x)

open scoped Pointwise in
private theorem nash_average {φ : E n → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ho : MeasurableSet Ω) {a : E n} {ρ c : ℝ} (hρ : 0 < ρ)
    (hin : ∀ e : E n, ‖e‖ ≤ c → a + ρ • e ∈ Ω) :
    ∫ e in closedBall (0 : E n) c, |φ (a + ρ • e)| ≤ (ρ ^ n)⁻¹ * ∫ x in Ω, |φ x| := by
  have hi : Integrable (fun x => |φ x|) := (hφ.integrable_of_hasCompactSupport hc).abs
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (E n))
    (fun y => |φ (a + y)|) (closedBall (0 : E n) c) hρ
  rw [h1, finrank_euclideanSpace_fin, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hm : MeasurableSet (ρ • closedBall (0 : E n) c) :=
    measurableSet_closedBall.const_smul_of_ne_zero hρ.ne'
  rw [← integral_indicator hm, ← integral_indicator ho,
    ← integral_add_left_eq_self (Ω.indicator fun x => |φ x|) a]
  refine integral_mono ((hi.comp_add_left a).indicator hm)
    ((hi.indicator ho).comp_add_left a) fun y => ?_
  by_cases hy : y ∈ ρ • closedBall (0 : E n) c
  · obtain ⟨e, he, rfl⟩ := hy
    have hmem : a + ρ • e ∈ Ω := hin e (by simpa using he)
    simp only [indicator_of_mem (smul_mem_smul_set he), indicator_of_mem hmem, le_refl]
  · rw [indicator_of_notMem hy]
    exact indicator_nonneg (fun _ _ => abs_nonneg _) _

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (smoothDomain_isOpen isFiniteMeasure_domain) in
private theorem nash_smooth (hΩ : IsSmoothBoundedDomain Ω) : ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧
    ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x in Ω, φ x ^ 2 ≤ C * ρ ^ 2 * (∫ x in Ω, ∑ i, partialDeriv i φ x ^ 2) +
        C / ρ ^ n * (∫ x in Ω, |φ x|) ^ 2 := by
  obtain ⟨V, c, s₀, B, hc, hs₀, hB, -, hV, -, -, hcone, hshift⟩ := shift_l2 hΩ
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have := isFiniteMeasure_domain hΩ
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_ball (0 : E n)
  let m : ℝ := volume.real (closedBall (0 : E n) c)
  have hm : 0 < m := ENNReal.toReal_pos (measure_closedBall_pos _ _ hc).ne'
    measure_closedBall_lt_top.ne
  have hfin : IsFiniteMeasure ((volume : Measure (E n)).restrict (closedBall 0 c)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  refine ⟨B + 2 / m, s₀, by positivity, hs₀, fun ρ hρ hρs φ hφ hφc => ?_⟩
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hφ' := hφ.continuous
  have hV' := hV.continuous
  let f : E n → E n → ℝ := fun x e => (φ (x + ρ • (V x + e)) - φ x) ^ 2
  have hf : Continuous (uncurry f) := by
    simp only [f, uncurry_def]
    fun_prop
  have hfb (x e : E n) : ‖f x e‖ ≤ (2 * M) ^ 2 := by
    simp only [f, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖φ (x + ρ • (V x + e)) - φ x‖ ≤ ‖φ (x + ρ • (V x + e))‖ + ‖φ x‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM x, hM (x + ρ • (V x + e))]
  have hfi : Integrable (uncurry f)
      ((volume.restrict Ω).prod (volume.restrict (closedBall (0 : E n) c))) :=
    Integrable.of_bound hf.aestronglyMeasurable ((2 * M) ^ 2) (ae_of_all _ fun p => hfb p.1 p.2)
  have hφi : Integrable (fun x => |φ x|) (volume.restrict Ω) :=
    ((hφ'.integrable_of_hasCompactSupport hφc).restrict).abs
  have hφ2 : Integrable (fun x => φ x ^ 2) (volume.restrict Ω) :=
    ((hφ'.memLp_of_hasCompactSupport hφc).restrict Ω).integrable_sq
  set I₁ := ∫ x in Ω, |φ x|
  set I₂ := ∫ x in Ω, ∑ i, partialDeriv i φ x ^ 2
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun x => abs_nonneg _
  have hpt : ∀ x ∈ Ω, m * φ x ^ 2 ≤
      (∫ e in closedBall (0 : E n) c, f x e) + 2 * |φ x| * ((ρ ^ n)⁻¹ * I₁) := by
    intro x hx
    have ha : ∫ e in closedBall (0 : E n) c, |φ (x + ρ • V x + ρ • e)| ≤ (ρ ^ n)⁻¹ * I₁ :=
      nash_average hφ' hφc ho hρ fun e he => by
        simpa only [smul_add, add_assoc] using hcone x hx e he ρ ⟨hρ.le, hρs⟩
    have hi1 : Integrable (fun e => f x e) (volume.restrict (closedBall (0 : E n) c)) :=
      Integrable.of_bound (by simp only [f]; fun_prop) ((2 * M) ^ 2) (ae_of_all _ fun e => hfb x e)
    have hi2 : Integrable (fun e => |φ (x + ρ • V x + ρ • e)|)
        (volume.restrict (closedBall (0 : E n) c)) :=
      Integrable.of_bound (by fun_prop) M (ae_of_all _ fun e => by simpa using hM _)
    calc m * φ x ^ 2 = ∫ _ in closedBall (0 : E n) c, φ x ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ e in closedBall (0 : E n) c, (f x e + 2 * |φ x| * |φ (x + ρ • V x + ρ • e)|) := by
          refine integral_mono (integrable_const _) (hi1.add (hi2.const_mul _)) fun e => ?_
          have h1 : x + ρ • V x + ρ • e = x + ρ • (V x + e) := by rw [smul_add, add_assoc]
          have h2 := le_abs_self (φ x * φ (x + ρ • (V x + e)))
          rw [abs_mul] at h2
          simp only [f, h1]
          nlinarith [sq_nonneg (φ (x + ρ • (V x + e)))]
      _ = (∫ e in closedBall (0 : E n) c, f x e) +
          2 * |φ x| * ∫ e in closedBall (0 : E n) c, |φ (x + ρ • V x + ρ • e)| := by
          rw [integral_add hi1 (hi2.const_mul _), integral_const_mul]
      _ ≤ _ := by gcongr
  have h1 : m * ∫ x in Ω, φ x ^ 2 ≤
      (∫ x in Ω, ∫ e in closedBall (0 : E n) c, f x e) + 2 * ((ρ ^ n)⁻¹ * I₁) * I₁ := by
    calc m * ∫ x in Ω, φ x ^ 2 = ∫ x in Ω, m * φ x ^ 2 := (integral_const_mul _ _).symm
      _ ≤ ∫ x in Ω, ((∫ e in closedBall (0 : E n) c, f x e) +
          2 * ((ρ ^ n)⁻¹ * I₁) * |φ x|) := by
          refine setIntegral_mono_on (hφ2.const_mul m)
            (hfi.integral_prod_left.add (hφi.const_mul _)) ho fun x hx => ?_
          exact (hpt x hx).trans_eq (by ring)
      _ = _ := by
          have h6 : Integrable (fun x => ∫ e in closedBall (0 : E n) c, f x e)
              (volume.restrict Ω) := hfi.integral_prod_left
          rw [integral_add h6 (hφi.const_mul _), integral_const_mul]
  have h2 : ∫ x in Ω, ∫ e in closedBall (0 : E n) c, f x e ≤ m * (B * ρ ^ 2 * I₂) := by
    rw [integral_integral_swap hfi]
    calc ∫ e in closedBall (0 : E n) c, ∫ x in Ω, f x e
        ≤ ∫ _ in closedBall (0 : E n) c, B * ρ ^ 2 * I₂ := by
          refine setIntegral_mono_on hfi.integral_prod_right (integrable_const _)
            measurableSet_closedBall fun e he => ?_
          have h3 := hshift φ hφ hφc 0 R ρ e hρ hρs (by simpa using he)
          have h4 : Ω ∩ ball (0 : E n) (R + 2 * B * ρ) = Ω :=
            inter_eq_left.mpr (hR.trans (ball_subset_ball (by nlinarith)))
          rwa [inter_eq_left.mpr hR, h4] at h3
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have h3 : ∫ x in Ω, φ x ^ 2 ≤ B * ρ ^ 2 * I₂ + 2 / m * ((ρ ^ n)⁻¹ * I₁ ^ 2) := by
    refine le_of_mul_le_mul_left ((h1.trans (add_le_add_left h2 _)).trans_eq ?_) hm
    field_simp
  refine h3.trans ?_
  have h4 : 0 ≤ 2 / m * ρ ^ 2 * I₂ := by positivity
  have h5 : 0 ≤ B * ((ρ ^ n)⁻¹ * I₁ ^ 2) := by positivity
  rw [div_eq_mul_inv (B + 2 / m)]
  nlinarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (isFiniteMeasure_domain exists_smooth_approx partialDeriv_continuous partialDeriv_compact) in
private theorem nash (hΩ : IsSmoothBoundedDomain Ω) : ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧
    ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ (v : E n → ℝ) (Dv : Fin n → E n → ℝ), IsH1 Ω v Dv →
      ∫ x in Ω, v x ^ 2 ≤ C * ρ ^ 2 * (∫ x in Ω, ∑ i, Dv i x ^ 2) +
        C / ρ ^ n * (∫ x in Ω, |v x|) ^ 2 := by
  obtain ⟨C, ρ₀, hC, hρ₀, h⟩ := nash_smooth hΩ
  refine ⟨C, ρ₀, hC, hρ₀, fun ρ hρ hρ' v Dv hv => ?_⟩
  have := isFiniteMeasure_domain hΩ
  obtain ⟨φ, hφ, hφv, hφD⟩ := exists_smooth_approx hΩ hv
  have h2 (k : ℕ) : MemLp (φ k) 2 (volume.restrict Ω) :=
    ((hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2).restrict Ω
  have h2D (i : Fin n) (k : ℕ) : MemLp (partialDeriv i (φ k)) 2 (volume.restrict Ω) :=
    ((partialDeriv_continuous (hφ k).1 i).memLp_of_hasCompactSupport
      (partialDeriv_compact (hφ k).2 i)).restrict Ω
  have hD : Tendsto (fun k => ∫ x in Ω, ∑ i, partialDeriv i (φ k) x ^ 2) atTop
      (𝓝 (∫ x in Ω, ∑ i, Dv i x ^ 2)) := by
    rw [integral_finsetSum _ fun i _ => (hv.2 i).1.integrable_sq]
    simp_rw [fun k => integral_finsetSum (μ := volume.restrict Ω) Finset.univ
      (f := fun i x => partialDeriv i (φ k) x ^ 2) fun i _ => (h2D i k).integrable_sq]
    exact tendsto_finsetSum _ fun i _ => nash_tendsto_sq (h2D i) (hv.2 i).1 (hφD i)
  exact le_of_tendsto_of_tendsto' (nash_tendsto_sq h2 hv.1 hφv)
    ((hD.const_mul _).add (((nash_tendsto_abs h2 hv.1 hφv).pow 2).const_mul _))
    fun k => h ρ hρ hρ' (φ k) (hφ k).1 (hφ k).2

/-- The mean value minimizes the squared distance, up to the total mass. -/
private theorem poin_mean {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) (h0 : 0 < μ.real univ) (a : ℝ) :
    μ.real univ * (a - (∫ x, f x ∂μ) / μ.real univ) ^ 2 ≤ ∫ x, (f x - a) ^ 2 ∂μ := by
  have key (b : ℝ) : ∫ x, (f x - b) ^ 2 ∂μ =
      (∫ x, f x ^ 2 ∂μ) - 2 * b * (∫ x, f x ∂μ) + b ^ 2 * μ.real univ := by
    have h1 : (fun x => (f x - b) ^ 2) = fun x => f x ^ 2 - 2 * b * f x + b ^ 2 := by
      funext x
      ring
    have h2 : Integrable (fun x => f x ^ 2 - 2 * b * f x) μ := hf2.sub (hf.const_mul _)
    rw [h1, integral_add h2 (integrable_const _),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
    ring
  have hm := integral_nonneg (μ := μ)
    fun x => sq_nonneg (f x - (∫ x, f x ∂μ) / μ.real univ)
  change 0 ≤ ∫ x, (f x - (∫ x, f x ∂μ) / μ.real univ) ^ 2 ∂μ at hm
  rw [key] at hm ⊢
  have h2 : (∫ x, f x ∂μ) / μ.real univ * μ.real univ = ∫ x, f x ∂μ := div_mul_cancel₀ _ h0.ne'
  set I := ∫ x, f x ∂μ
  set m := I / μ.real univ
  have h3 : μ.real univ * (a - m) ^ 2 =
      a ^ 2 * μ.real univ - 2 * a * (m * μ.real univ) + m * (m * μ.real univ) := by ring
  have h4 : m ^ 2 * μ.real univ = m * (m * μ.real univ) := by ring
  rw [h4, h2] at hm
  rw [h3, h2]
  linarith

/-- The oscillation over a ball is controlled by the shifts that cover it. -/
private theorem poin_cover {V : E n → E n} {c B s r : ℝ} (hs : 0 < s)
    (hrs : r = c / 4 * s) (hBr : B * r ≤ c / 4) (hB : 0 ≤ B)
    (hL : ∀ x y, ‖V x - V y‖ ≤ B * ‖x - y‖) {φ : E n → ℝ} (hφ : Continuous φ) {x₀ x : E n}
    (hx : x ∈ ball x₀ r) :
    ∫ z in ball (x₀ + s • V x₀) (s * (c / 2)), (φ z - φ x) ^ 2 ≤
      s ^ n * ∫ e in closedBall (0 : E n) c, (φ (x + s • (V x + e)) - φ x) ^ 2 := by
  let G (z : E n) : ℝ := (φ z - φ x) ^ 2
  have hG : Continuous G := by fun_prop
  let B' := ball (x₀ + s • V x₀) (s * (c / 2))
  have h1 : ∫ z in B', G z = s ^ n * ∫ e : E n, B'.indicator G (x + s • V x + s • e) := by
    rw [Measure.integral_comp_smul_of_nonneg volume
      (fun z => B'.indicator G (x + s • V x + z)) s (hR := hs.le),
      integral_add_left_eq_self (fun z => B'.indicator G z), integral_indicator measurableSet_ball,
      finrank_euclideanSpace_fin, smul_eq_mul, mul_inv_cancel_left₀ (pow_pos hs n).ne']
  change ∫ z in B', G z ≤ _
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos hs n).le
  rw [← integral_indicator measurableSet_closedBall]
  have hcont : Continuous fun e : E n => (φ (x + s • (V x + e)) - φ x) ^ 2 := by fun_prop
  refine integral_mono_of_nonneg (ae_of_all _ fun e => indicator_nonneg (fun z _ => sq_nonneg _) _)
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 c)))
    (ae_of_all _ fun e => ?_)
  change B'.indicator G (x + s • V x + s • e) ≤
    (closedBall (0 : E n) c).indicator (fun e => (φ (x + s • (V x + e)) - φ x) ^ 2) e
  by_cases he : x + s • V x + s • e ∈ B'
  · have hec : e ∈ closedBall (0 : E n) c := by
      rw [mem_closedBall_zero_iff]
      rw [mem_ball_iff_norm] at he hx
      have h2 := hL x₀ x
      have h3 : s • e = (x + s • V x + s • e - (x₀ + s • V x₀)) - (x - x₀) +
          s • (V x₀ - V x) := by
        module
      have h4 : s * ‖e‖ ≤ s * (c / 2) + r + s * (B * ‖x₀ - x‖) := by
        calc s * ‖e‖ = ‖s • e‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
          _ ≤ ‖x + s • V x + s • e - (x₀ + s • V x₀)‖ + ‖x - x₀‖ + ‖s • (V x₀ - V x)‖ := by
            refine (congrArg norm h3).le.trans ((norm_add_le _ _).trans ?_)
            gcongr
            exact norm_sub_le _ _
          _ ≤ _ := by
            rw [norm_smul, Real.norm_of_nonneg hs.le]
            exact add_le_add (add_le_add he.le hx.le) (mul_le_mul_of_nonneg_left h2 hs.le)
      have h5 : B * ‖x₀ - x‖ ≤ c / 4 := by
        rw [norm_sub_rev]
        exact (mul_le_mul_of_nonneg_left hx.le hB).trans hBr
      have h6 : s * ‖e‖ ≤ s * c := by
        have := mul_le_mul_of_nonneg_left h5 hs.le
        nlinarith
      exact le_of_mul_le_mul_left h6 hs
    rw [indicator_of_mem he, indicator_of_mem hec, smul_add, ← add_assoc]
  · rw [indicator_of_notMem he]
    exact indicator_nonneg (fun z _ => sq_nonneg _) _

/-- Smooth functions are close in `L²(Ω ∩ B(x₀, r))` to a constant. -/
private theorem poin_smooth {V : E n → E n} {c B s₀ : ℝ} (hc : 0 < c) (hB : 1 ≤ B)
    (hV : Continuous V)
    (hΩ : MeasurableSet Ω) (hL : ∀ x y, ‖V x - V y‖ ≤ B * ‖x - y‖) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hsh : ∀ (x₀ : E n) (r s : ℝ) (e : E n), 0 < s → s ≤ s₀ → ‖e‖ ≤ c →
      ∫ x in Ω ∩ ball x₀ r, (φ (x + s • (V x + e)) - φ x) ^ 2 ≤
        B * s ^ 2 * ∫ x in Ω ∩ ball x₀ (r + 2 * B * s), ∑ i, partialDeriv i φ x ^ 2)
    {x₀ : E n} {s r : ℝ} (hs : 0 < s) (hs₀ : s ≤ s₀) (hrs : r = c / 4 * s) (hBr : B * r ≤ c / 4) :
    ∃ m : ℝ, ∫ x in Ω ∩ ball x₀ r, (φ x - m) ^ 2 ≤
      volume.real (closedBall (0 : E n) c) / volume.real (ball (0 : E n) (c / 2)) * B * s ^ 2 *
        ∫ x in Ω ∩ ball x₀ (r + 2 * B * s), ∑ i, partialDeriv i φ x ^ 2 := by
  let μ := volume.restrict (ball (x₀ + s • V x₀) (s * (c / 2)))
  let A := Ω ∩ ball x₀ r
  let G := ∫ x in Ω ∩ ball x₀ (r + 2 * B * s), ∑ i, partialDeriv i φ x ^ 2
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : E n) c)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  obtain ⟨Cφ, hCφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hb0 : 0 < volume.real (ball (0 : E n) (c / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (half_pos hc)).ne' measure_ball_lt_top.ne
  have hμ : μ.real univ = s ^ n * volume.real (ball (0 : E n) (c / 2)) := by
    rw [measureReal_restrict_apply_univ, Measure.real, Measure.addHaar_ball_mul_of_pos volume _ hs,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hs n).le]
    rfl
  have hμ0 : 0 < μ.real univ := hμ ▸ mul_pos (pow_pos hs n) hb0
  have hφc' := hφ.continuous
  let m := (∫ z, φ z ∂μ) / μ.real univ
  refine ⟨m, ?_⟩
  have h1 : ∀ x ∈ A, (μ.real univ * (φ x - m) ^ 2) ≤
      s ^ n * ∫ e in closedBall (0 : E n) c, (φ (x + s • (V x + e)) - φ x) ^ 2 := fun x hx =>
    (poin_mean (hφc'.integrable_of_hasCompactSupport hφc).restrict
      (Integrable.of_bound (hφc'.pow 2).aestronglyMeasurable (Cφ ^ 2) (ae_of_all _ fun z => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hCφ z) 2)) hμ0 (φ x)).trans
      (poin_cover hs hrs hBr (by linarith) hL hφc' hx.2)
  have hjoint : Integrable (uncurry fun (x e : E n) => (φ (x + s • (V x + e)) - φ x) ^ 2)
      ((volume.restrict A).prod (volume.restrict (closedBall (0 : E n) c))) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) ((Cφ + Cφ) ^ 2)
      (ae_of_all _ fun p => ?_)
    · simp only [uncurry_def]
      fun_prop
    · simp only [uncurry_def, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hCφ _) (hCφ _))) 2
  have hAm : MeasurableSet A := hΩ.inter measurableSet_ball
  have h2 : μ.real univ * ∫ x in A, (φ x - m) ^ 2 ≤
      s ^ n * (volume.real (closedBall (0 : E n) c) * (B * s ^ 2 * G)) := by
    calc μ.real univ * ∫ x in A, (φ x - m) ^ 2 = ∫ x in A, μ.real univ * (φ x - m) ^ 2 :=
        (integral_const_mul _ _).symm
      _ ≤ ∫ x in A, s ^ n * ∫ e in closedBall (0 : E n) c, (φ (x + s • (V x + e)) - φ x) ^ 2 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          (hjoint.integral_prod_left.const_mul _) ?_
        filter_upwards [ae_restrict_mem hAm] with x hx using h1 x hx
      _ = s ^ n * ∫ e in closedBall (0 : E n) c, ∫ x in A, (φ (x + s • (V x + e)) - φ x) ^ 2 := by
        rw [integral_const_mul, integral_integral_swap hjoint]
      _ ≤ s ^ n * ∫ _ in closedBall (0 : E n) c, B * s ^ 2 * G := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_pos hs n).le
        refine integral_mono_of_nonneg (ae_of_all _ fun e => integral_nonneg fun x => sq_nonneg _)
          (integrable_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with e he
        exact hsh x₀ r s e hs hs₀ (mem_closedBall_zero_iff.mp he)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  rw [hμ, mul_assoc] at h2
  have h3 := le_of_mul_le_mul_left h2 (pow_pos hs n)
  change ∫ x in A, (φ x - m) ^ 2 ≤ _ * G
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hb0]
  linarith

/-- Convergence to `0` in `L²` in terms of the integral of the square. -/
private theorem poin_sq_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (h0 : Tendsto (fun k => eLpNorm (f k) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f k x ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (eLpNorm (f k) 2 μ ^ 2).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (ENNReal.pow_ne_top ENNReal.zero_ne_top (n := 2))).comp
      (((ENNReal.continuous_pow 2).tendsto 0).comp h0)
    rw [zero_pow two_ne_zero, ENNReal.toReal_zero] at this
    exact this
  refine h1.congr fun k => ?_
  have h3 : ∀ x, f k x ^ 2 = ‖f k x ^ 2‖ := fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm
  rw [integral_congr_ae (ae_of_all _ h3), integral_norm_eq_lintegral_eNorm (f := fun x => f k x ^ 2)
      ((hf k).aestronglyMeasurable.pow 2),
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.sq_eLpNorm
      (hf k).aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun x => (eNorm_pow _ _).symm

/-- The local estimate for one smooth approximation. -/
private theorem poin_step {A : Set (E n)} {v φ : E n → ℝ} {δ g R r W c₀ m : ℝ}
    [IsFiniteMeasure (volume.restrict A)]
    (hv : MemLp v 2 (volume.restrict A)) (hφ : MemLp φ 2 (volume.restrict A))
    (hr : 0 < r) (hc₀ : 0 < c₀)
    (h1 : ∫ x in A, (φ x - v x) ^ 2 ≤ δ) (h2 : ∫ x in A, (φ x - m) ^ 2 ≤ g)
    (hR : 2 * δ + 2 * g ≤ R)
    (hW : volume.real A ≤ W * r ^ n)
    (hE : c₀ * r ^ n ≤ (volume.restrict A).real {x | v x = 0}) :
    ∫ x in A, v x ^ 2 ≤ 4 * W / c₀ * R := by
  have hm : MemLp (fun _ : E n => m) 2 (volume.restrict A) := memLp_const m
  have i1 : Integrable (fun x => (φ x - v x) ^ 2) (volume.restrict A) := (hφ.sub hv).integrable_sq
  have i2 : Integrable (fun x => (φ x - m) ^ 2) (volume.restrict A) := (hφ.sub hm).integrable_sq
  have i3 : Integrable (fun x => (v x - m) ^ 2) (volume.restrict A) := (hv.sub hm).integrable_sq
  have hrn : 0 < r ^ n := pow_pos hr n
  have h3 : ∫ x in A, (v x - m) ^ 2 ≤ R := by
    calc ∫ x in A, (v x - m) ^ 2 ≤ ∫ x in A, (2 * (φ x - v x) ^ 2 + 2 * (φ x - m) ^ 2) :=
        integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun x => by
          change (v x - m) ^ 2 ≤ 2 * (φ x - v x) ^ 2 + 2 * (φ x - m) ^ 2
          nlinarith [sq_nonneg ((φ x - v x) + (φ x - m))]
      _ = 2 * (∫ x in A, (φ x - v x) ^ 2) + 2 * ∫ x in A, (φ x - m) ^ 2 := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ R := by linarith
  have hEA : (volume.restrict A).real {x | v x = 0} ≤ volume.real A := by
    rw [← measureReal_restrict_apply_univ A]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  have hcW : c₀ ≤ W := le_of_mul_le_mul_right (hE.trans (hEA.trans hW)) hrn
  have h4 : c₀ * r ^ n * m ^ 2 ≤ R := by
    have hsub : {x | v x = 0} ⊆ {x | m ^ 2 ≤ (v x - m) ^ 2} := fun x (hx : v x = 0) => by
      change m ^ 2 ≤ (v x - m) ^ 2
      rw [hx]
      nlinarith
    calc c₀ * r ^ n * m ^ 2 ≤ (volume.restrict A).real {x | v x = 0} * m ^ 2 :=
        mul_le_mul_of_nonneg_right hE (sq_nonneg m)
      _ ≤ m ^ 2 * (volume.restrict A).real {x | m ^ 2 ≤ (v x - m) ^ 2} := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (sq_nonneg m)
      _ ≤ ∫ x in A, (v x - m) ^ 2 :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg _) i3 _
      _ ≤ R := h3
  have hR0 : 0 ≤ R := (integral_nonneg fun x => sq_nonneg _).trans h3
  have h5 : ∫ x in A, v x ^ 2 ≤ 2 * R + 2 * (volume.real A * m ^ 2) := by
    calc ∫ x in A, v x ^ 2 ≤ ∫ x in A, (2 * (v x - m) ^ 2 + 2 * m ^ 2) :=
        integral_mono hv.integrable_sq ((i3.const_mul 2).add (integrable_const _)) fun x => by
          change v x ^ 2 ≤ 2 * (v x - m) ^ 2 + 2 * m ^ 2
          nlinarith [sq_nonneg (v x - m - m)]
      _ = 2 * (∫ x in A, (v x - m) ^ 2) + 2 * (volume.real A * m ^ 2) := by
        rw [integral_add (i3.const_mul 2) (integrable_const _), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
      _ ≤ _ := by linarith
  have h6 : volume.real A * m ^ 2 ≤ W / c₀ * R := by
    calc volume.real A * m ^ 2 ≤ W * r ^ n * m ^ 2 :=
        mul_le_mul_of_nonneg_right hW (sq_nonneg m)
      _ = W / c₀ * (c₀ * r ^ n * m ^ 2) := by
        field_simp
      _ ≤ W / c₀ * R := mul_le_mul_of_nonneg_left h4 (div_nonneg (hc₀.le.trans hcW) hc₀.le)
  have h7 : R ≤ W / c₀ * R := le_mul_of_one_le_left hR0 ((one_le_div hc₀).mpr hcW)
  calc ∫ x in A, v x ^ 2 ≤ 2 * (W / c₀ * R) + 2 * (W / c₀ * R) := by linarith
    _ = _ := by ring

private theorem poincare_vanish (hΩ : IsSmoothBoundedDomain Ω) : ∃ C Λ ρ₀
    : ℝ, 0 < C ∧ 1 ≤ Λ ∧ 0 < ρ₀ ∧
    ∀ x₀ ∈ Ω, ∀ r, 0 < r → r ≤ ρ₀ → ∀ (v : E n → ℝ) (Dv : Fin n → E n → ℝ), IsH1 Ω v Dv →
      ∀ c₀, 0 < c₀ → c₀ * r ^ n ≤ (volume.restrict (Ω ∩ ball x₀ r)).real {x | v x = 0} →
        ∫ x in Ω ∩ ball x₀ r, v x ^ 2 ≤
          C / c₀ * r ^ 2 * ∫ x in Ω ∩ ball x₀ (Λ * r), ∑ i, Dv i x ^ 2 := by
  obtain ⟨V, c, s₀, B, hc, hs₀, hB, -, hV, -, hL, -, hsh⟩ := shift_l2 hΩ
  have hB0 : 0 < B := by linarith
  have ho : MeasurableSet Ω :=
    (WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.smoothDomain_isOpen
      hΩ).measurableSet
  have hpos : ∀ ρ : ℝ, 0 < ρ → 0 < volume.real (ball (0 : E n) ρ) := fun ρ hρ =>
    ENNReal.toReal_pos (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne
  have hcb : 0 < volume.real (closedBall (0 : E n) c) :=
    (hpos c hc).trans_le (measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne)
  set C₁ := volume.real (closedBall (0 : E n) c) / volume.real (ball (0 : E n) (c / 2)) * B
  have hC₁ : 0 < C₁ := mul_pos (div_pos hcb (hpos _ (half_pos hc))) hB0
  set W' := volume.real (ball (0 : E n) 1)
  have hW' : 0 < W' := hpos 1 one_pos
  refine ⟨16 * W' * C₁ * (4 / c) ^ 2, 1 + 2 * B * (4 / c), min (c / 4 * s₀) (c / (4 * B)),
    by positivity, le_add_of_nonneg_right (by positivity), lt_min (by positivity) (by positivity),
    fun x₀ hx₀ r hr hrρ v Dv hv c₀ hc₀ hE => ?_⟩
  have hs : 0 < 4 / c * r := by positivity
  have hrs : r = c / 4 * (4 / c * r) := by field_simp
  have hs' : 4 / c * r ≤ s₀ := by
    have h1 : r ≤ c / 4 * s₀ := hrρ.trans (min_le_left _ _)
    rw [hrs] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hBr : B * r ≤ c / 4 := by
    have h1 : r ≤ c / (4 * B) := hrρ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨φ, hφ, hφv, hφD⟩ :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.exists_smooth_approx hΩ hv
  have hΛ : r + 2 * B * (4 / c * r) = (1 + 2 * B * (4 / c)) * r := by ring
  choose m hm using fun k => poin_smooth (x₀ := x₀) hc hB hV.continuous ho hL (hφ k).1 (hφ k).2
    (hsh (φ k) (hφ k).1 (hφ k).2) hs hs' hrs hBr
  rw [hΛ] at hm
  set A := Ω ∩ ball x₀ r
  set A' := Ω ∩ ball x₀ ((1 + 2 * B * (4 / c)) * r)
  have hAΩ : volume.restrict A ≤ volume.restrict Ω := Measure.restrict_mono_set _ inter_subset_left
  have hA'Ω : volume.restrict A' ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ inter_subset_left
  have hfin : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hφ2 (k : ℕ) : MemLp (φ k) 2 (volume.restrict Ω) :=
    ((hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2)
  have hD2 (k : ℕ) (i : Fin n) : MemLp (partialDeriv i (φ k)) 2 (volume.restrict Ω) :=
    (WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.partialDeriv_continuous
      (hφ k).1 i).memLp_of_hasCompactSupport
      (WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.partialDeriv_compact
        (hφ k).2 i)
  let δ (k : ℕ) : ℝ := ∫ x in Ω, (φ k x - v x) ^ 2
  let δ' (k : ℕ) : ℝ := ∑ i, ∫ x in Ω, (partialDeriv i (φ k) x - Dv i x) ^ 2
  let G := ∫ x in A', ∑ i, Dv i x ^ 2
  have hδ : Tendsto δ atTop (𝓝 0) := poin_sq_tendsto (fun k => (hφ2 k).sub hv.1) hφv
  have hδ' : Tendsto δ' atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ =>
      poin_sq_tendsto (fun k => (hD2 k i).sub (hv.2 i).1) (hφD i)
    simpa using this
  have hG (k : ℕ) : ∫ x in A', ∑ i, partialDeriv i (φ k) x ^ 2 ≤ 2 * G + 2 * δ' k := by
    have j1 (i : Fin n) : Integrable (fun x => (partialDeriv i (φ k) x - Dv i x) ^ 2)
        (volume.restrict Ω) := ((hD2 k i).sub (hv.2 i).1).integrable_sq
    have j2 (i : Fin n) : Integrable (fun x => Dv i x ^ 2) (volume.restrict A') :=
      (hv.2 i).1.integrable_sq.mono_measure hA'Ω
    have j3 (i : Fin n) : Integrable (fun x => partialDeriv i (φ k) x ^ 2) (volume.restrict A') :=
      (hD2 k i).integrable_sq.mono_measure hA'Ω
    have hle (i : Fin n) : ∫ x in A', partialDeriv i (φ k) x ^ 2 ≤
        2 * (∫ x in A', Dv i x ^ 2) + 2 * ∫ x in Ω, (partialDeriv i (φ k) x - Dv i x) ^ 2 := by
      calc ∫ x in A', partialDeriv i (φ k) x ^ 2 ≤
          ∫ x in A', (2 * Dv i x ^ 2 + 2 * (partialDeriv i (φ k) x - Dv i x) ^ 2) :=
          integral_mono (j3 i) (((j2 i).const_mul 2).add
            (((j1 i).mono_measure hA'Ω).const_mul 2)) fun x => by
              change partialDeriv i (φ k) x ^ 2 ≤
                2 * Dv i x ^ 2 + 2 * (partialDeriv i (φ k) x - Dv i x) ^ 2
              nlinarith [sq_nonneg (partialDeriv i (φ k) x - Dv i x - Dv i x)]
        _ = 2 * (∫ x in A', Dv i x ^ 2) +
            2 * ∫ x in A', (partialDeriv i (φ k) x - Dv i x) ^ 2 := by
          rw [integral_add ((j2 i).const_mul 2) (((j1 i).mono_measure hA'Ω).const_mul 2),
            integral_const_mul, integral_const_mul]
        _ ≤ _ := by
          have := integral_mono_measure hA'Ω (ae_of_all _ fun x => sq_nonneg _) (j1 i)
          linarith
    calc ∫ x in A', ∑ i, partialDeriv i (φ k) x ^ 2 =
        ∑ i, ∫ x in A', partialDeriv i (φ k) x ^ 2 := integral_finsetSum _ fun i _ => j3 i
      _ ≤ ∑ i, (2 * (∫ x in A', Dv i x ^ 2) +
          2 * ∫ x in Ω, (partialDeriv i (φ k) x - Dv i x) ^ 2) := Finset.sum_le_sum fun i _ => hle i
      _ = 2 * G + 2 * δ' k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← integral_finsetSum _ fun i _ => j2 i]
  have hWA : volume.real A ≤ W' * r ^ n := by
    refine (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans (le_of_eq ?_)
    rw [Measure.real, Measure.addHaar_ball_of_pos volume _ hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_pos hr n).le, mul_comm]
    rfl
  have hstep (k : ℕ) : ∫ x in A, v x ^ 2 ≤
      4 * W' / c₀ * (2 * δ k + 2 * (C₁ * (4 / c * r) ^ 2 * (2 * G + 2 * δ' k))) :=
    poin_step (hv.1.mono_measure hAΩ) ((hφ2 k).mono_measure hAΩ) hr hc₀
      (integral_mono_measure hAΩ (ae_of_all _ fun x => sq_nonneg _)
        ((hφ2 k).sub hv.1).integrable_sq)
      ((hm k).trans (mul_le_mul_of_nonneg_left (hG k) (by positivity))) le_rfl hWA hE
  have hlim : Tendsto (fun k => 4 * W' / c₀ *
      (2 * δ k + 2 * (C₁ * (4 / c * r) ^ 2 * (2 * G + 2 * δ' k)))) atTop
      (𝓝 (4 * W' / c₀ * (2 * 0 + 2 * (C₁ * (4 / c * r) ^ 2 * (2 * G + 2 * 0))))) :=
    ((hδ.const_mul 2).add ((((hδ'.const_mul 2).const_add _).const_mul _).const_mul 2)).const_mul _
  refine (ge_of_tendsto' hlim hstep).trans (le_of_eq ?_)
  change _ = 16 * W' * C₁ * (4 / c) ^ 2 / c₀ * r ^ 2 * G
  ring

/-- A `C¹` chart that flattens the boundary near `x`. -/
private theorem trace_chart (hΩ : IsSmoothBoundedDomain Ω) {x : E n} (hx : x ∈ frontier Ω) :
    ∃ (L : E n →L[ℝ] ℝ) (u : E n) (F G : E n → E n) (F' : E n → E n →L[ℝ] E n) (W : Set (E n))
      (r : ℝ) (K : ℝ≥0), L u = 1 ∧ IsOpen W ∧ x ∈ W ∧ Continuous F ∧
      (∀ y ∈ W, HasFDerivAt F (F' y) y ∧ |(F' y).det| ≤ 2 ∧ G (F y) = y) ∧
      (∀ y ∈ frontier Ω, L (F y) = 0) ∧ (∀ y, L (F y) < 0 → y ∈ Ω) ∧
      (∀ V ⊆ W, IsOpen V → IsOpen (F '' V)) ∧ 0 < r ∧ ball (F x) r ⊆ F '' W ∧
      ContinuousOn G (F '' W) ∧ ContDiffOn ℝ 1 G (ball (F x) r) ∧
      ∀ z ∈ ball (F x) r, ‖fderiv ℝ G z‖₊ ≤ K := by
  obtain ⟨ρ, hρ, heq, hreg⟩ := hΩ.exists_definingFunction
  have hz : ∀ y ∈ frontier Ω, ρ y = 0 := by
    rw [heq]
    exact frontier_lt_subset_eq hρ.continuous continuous_const
  let L := fderiv ℝ ρ x
  have hn : L.toLinearMap ≠ 0 := fun e => hreg x (hz x hx)
    (ContinuousLinearMap.ext fun y => LinearMap.congr_fun e y)
  obtain ⟨u, hu⟩ := LinearMap.surjective_iff_ne_zero.mpr hn 1
  change L u = 1 at hu
  let F : E n → E n := fun y => y + (ρ y - L y) • u
  have hFs : ContDiff ℝ ∞ F := contDiff_id.add ((hρ.sub L.contDiff).smul contDiff_const)
  have hLF (y : E n) : L (F y) = ρ y := by simp [F, hu]
  have hF : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ (E n) : E n →L[ℝ] E n) x := by
    have hd : HasStrictFDerivAt ρ L x := hρ.hasStrictFDerivAt (by simp)
    have h0 := (hasStrictFDerivAt_id (𝕜 := ℝ) x).add ((hd.sub L.hasStrictFDerivAt).smul_const u)
    rw [sub_self, ContinuousLinearMap.zero_smulRight, add_zero] at h0
    exact h0
  let e := hFs.contDiffAt.toOpenPartialHomeomorph F hF.hasFDerivAt (by simp)
  have he : ⇑e = F := rfl
  have hxs : x ∈ e.source := hFs.contDiffAt.mem_toOpenPartialHomeomorph_source hF.hasFDerivAt
    (by simp)
  have hdet : Continuous fun y => |(fderiv ℝ F y).det| :=
    (ContinuousLinearMap.continuous_det.comp (hFs.continuous_fderiv (by simp))).abs
  let W := e.source ∩ {y | |(fderiv ℝ F y).det| < 2}
  have hW : IsOpen W := e.open_source.inter (isOpen_lt hdet continuous_const)
  have hxW : x ∈ W := by
    refine ⟨hxs, ?_⟩
    change |(fderiv ℝ F x).det| < 2
    rw [hF.hasFDerivAt.fderiv]
    have : ((ContinuousLinearEquiv.refl ℝ (E n) : E n →L[ℝ] E n)).det = 1 := by
      change LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n) = 1
      exact LinearMap.det_id
    rw [this]
    norm_num
  have hopen : ∀ V ⊆ W, IsOpen V → IsOpen (F '' V) := fun V hV hVo =>
    e.isOpen_image_of_subset_source hVo fun y hy => (hV hy).1
  have hG : ContDiffAt ℝ 1 e.symm (F x) :=
    (hFs.contDiffAt.to_localInverse hF.hasFDerivAt (by simp)).of_le (by simp)
  have hev : ∀ᶠ z in 𝓝 (F x), ContDiffAt ℝ 1 e.symm z := hG.eventually (by simp)
  have hcf : ContinuousAt (fderiv ℝ e.symm) (F x) := hG.continuousAt_fderiv (by simp)
  have hbd : ∀ᶠ z in 𝓝 (F x), ‖fderiv ℝ e.symm z‖₊ < ‖fderiv ℝ e.symm (F x)‖₊ + 1 :=
    hcf.nnNorm.eventually_lt_const (lt_add_of_pos_right _ one_pos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hev.and hbd).and ((hopen W subset_rfl hW).mem_nhds (mem_image_of_mem F hxW)))
  refine ⟨L, u, F, e.symm, fderiv ℝ F, W, r, ‖fderiv ℝ e.symm (F x)‖₊ + 1, hu, hW, hxW,
    hFs.continuous, fun y hy => ⟨(hFs.differentiable (by simp) y).hasFDerivAt, hy.2.le,
      e.left_inv hy.1⟩, fun y hy => by rw [hLF, hz y hy], fun y hy => by
        rw [heq]
        exact (hLF y).symm.trans_lt hy, hopen, hr, fun z hz => (hball z hz).2, ?_, ?_, ?_⟩
  · refine e.continuousOn_symm.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source hy.1
  · exact fun z hz => (hball z hz).1.1.contDiffWithinAt
  · exact fun z hz => (hball z hz).1.2.le

/-- Fubini in the coordinates `z = p - t u`, `p ∈ ker L`, with the Hausdorff measure on `ker L`. -/
private theorem trace_fubini {L : E n →L[ℝ] ℝ} {u : E n} (hu : L u = 1) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ f : E n → ℝ≥0∞, Measurable f →
      ∫⁻ p : LinearMap.ker L.toLinearMap, (∫⁻ t : ℝ, f ((p : E n) - t • u))
        ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) ≤ c * ∫⁻ z, f z := by
  let P := LinearMap.ker L.toLinearMap
  have hn : L.toLinearMap ≠ 0 := fun e => by
    have := LinearMap.congr_fun e u
    change L u = 0 at this
    rw [hu] at this
    exact one_ne_zero this
  have hdim : (Module.finrank ℝ P : ℝ) = n - 1 := by
    have hd : Module.finrank ℝ P + 1 = n := by
      simpa [E, P] using Module.Dual.finrank_ker_add_one_of_ne_zero hn
    exact eq_sub_of_add_eq (by exact_mod_cast hd)
  let μ : Measure P := Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ)
  let T : (P × ℝ) ≃ₗ[ℝ] E n :=
    { toFun := fun q => (q.1 : E n) - q.2 • u
      map_add' := fun q q' => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun a q => by
        simp [smul_sub, mul_smul]
      invFun := fun z => (⟨z - L z • u, by
        change L (z - L z • u) = 0
        simp [hu]⟩, -L z)
      left_inv := fun q => by
        have hq : L (q.1 : E n) = 0 := q.1.2
        refine Prod.ext (Subtype.ext ?_) ?_
        · simp [hu, hq]
        · simp [hu, hq]
      right_inv := fun z => by simp }
  let T' := T.toContinuousLinearEquiv
  have hT' (q : P × ℝ) : T' q = (q.1 : E n) - q.2 • u := rfl
  have hmap : ((μ.prod volume).map T').IsAddHaarMeasure := T'.isAddHaarMeasure_map _
  refine ⟨Measure.addHaarScalarFactor ((μ.prod volume).map T') (volume : Measure (E n)),
    ENNReal.coe_ne_top, fun f hf => ?_⟩
  rw [← hdim]
  have h1 : ∫⁻ p : P, (∫⁻ t : ℝ, f ((p : E n) - t • u)) ∂μ = ∫⁻ q, f (T' q) ∂(μ.prod volume) := by
    exact (lintegral_prod (fun q => f (T' q)) (hf.comp T'.continuous.measurable).aemeasurable).symm
  change ∫⁻ p : P, (∫⁻ t : ℝ, f ((p : E n) - t • u)) ∂μ ≤ _
  rw [h1, ← lintegral_map hf T'.continuous.measurable]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ((μ.prod volume).map T') volume]
  rw [lintegral_smul_measure]
  rfl

/-- The value at an endpoint is at most the average over the interval plus the variation. -/
private theorem trace_average {ψ ψ' q : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hψ : ∀ t ∈ Icc 0 δ, HasDerivAt ψ (ψ' t) t) (hψ' : ContinuousOn ψ' (Icc 0 δ))
    (hq : ContinuousOn q (Icc 0 δ)) (hle : ∀ t ∈ Icc 0 δ, |ψ' t| ≤ q t) :
    ENNReal.ofReal δ * ENNReal.ofReal |ψ 0| ≤
      ∫⁻ t in Ioo 0 δ, ENNReal.ofReal (|ψ t| + δ * q t) := by
  have hc : ContinuousOn ψ (Icc 0 δ) := fun t ht => (hψ t ht).continuousAt.continuousWithinAt
  have hu : uIcc 0 δ = Icc 0 δ := uIcc_of_le hδ.le
  have hqi : IntervalIntegrable q volume 0 δ := (hu ▸ hq).intervalIntegrable
  have hci : IntervalIntegrable (fun t => |ψ t|) volume 0 δ := (hu ▸ hc.abs).intervalIntegrable
  have hq0 : ∀ t ∈ Icc 0 δ, 0 ≤ q t := fun t ht => (abs_nonneg _).trans (hle t ht)
  have hpt : ∀ t ∈ Icc 0 δ, |ψ 0| ≤ |ψ t| + ∫ s in (0 : ℝ)..δ, q s := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 δ := Icc_subset_Icc le_rfl ht.2
    have hut : uIcc 0 t = Icc 0 t := uIcc_of_le ht.1
    have hi' : IntervalIntegrable ψ' volume 0 t := (hut ▸ hψ'.mono hsub).intervalIntegrable
    have h1 : ∫ s in (0 : ℝ)..t, ψ' s = ψ t - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hψ s (hsub (hut ▸ hs))) hi'
    have h2 : |∫ s in (0 : ℝ)..t, ψ' s| ≤ ∫ s in (0 : ℝ)..t, q s :=
      intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := ψ') ht.1
        (ae_of_all _ fun s hs => hle s (hsub ⟨hs.1.le, hs.2⟩))
        (hut ▸ hq.mono hsub).intervalIntegrable
    have h3 : ∫ s in (0 : ℝ)..t, q s ≤ ∫ s in (0 : ℝ)..δ, q s :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hq0 s ⟨hs.1.le, hs.2⟩) hqi
    rw [h1] at h2
    have h4 := abs_sub_abs_le_abs_sub (ψ 0) (ψ t)
    rw [abs_sub_comm] at h4
    linarith
  have hint : δ * |ψ 0| ≤ ∫ t in (0 : ℝ)..δ, (|ψ t| + δ * q t) := by
    have h1 : ∫ _ in (0 : ℝ)..δ, |ψ 0| ≤ ∫ t in (0 : ℝ)..δ, (|ψ t| + ∫ s in (0 : ℝ)..δ, q s) :=
      intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
        (hci.add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hci intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul] at h1
    rwa [intervalIntegral.integral_add hci (hqi.const_mul δ), intervalIntegral.integral_const_mul]
  rw [← ENNReal.ofReal_mul hδ.le]
  refine (ENNReal.ofReal_le_ofReal hint).trans_eq ?_
  rw [intervalIntegral.integral_of_le hδ.le, integral_Ioc_eq_integral_Ioo]
  refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp
      (hci.add (hqi.const_mul δ)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    exact add_nonneg (abs_nonneg _) (mul_nonneg hδ.le (hq0 t ht'))

/-- A surface measure is at most the image of the flat measure under a Lipschitz map. -/
private theorem trace_surface (P : Submodule ℝ (E n)) {d : ℝ} (hd : 0 ≤ d) {G : E n → E n} {K : ℝ≥0}
    {V : Set (E n)} (hlip : LipschitzOnWith K G V) {B : Set P} (hB : IsOpen B)
    (hBV : ∀ p ∈ B, (p : E n) ∈ V) {A : Set (E n)} (hA : ∀ y ∈ A, ∃ p ∈ B, G (p : E n) = y)
    {f : E n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in A, f y ∂(Measure.hausdorffMeasure d) ≤
      (K : ℝ≥0∞) ^ d * ∫⁻ p in B, f (G p) ∂(Measure.hausdorffMeasure d : Measure P) := by
  let μ : Measure P := Measure.hausdorffMeasure d
  have hGB : ContinuousOn (fun p : P => G p) B :=
    hlip.continuousOn.comp continuous_subtype_val.continuousOn fun p hp => hBV p hp
  have hm : AEMeasurable (fun p : P => G p) (μ.restrict B) := hGB.aemeasurable hB.measurableSet
  rw [← lintegral_map' hf.aemeasurable hm, ← smul_eq_mul, ← lintegral_smul_measure]
  refine lintegral_mono' (Measure.le_iff.mpr fun Y hY => ?_) le_rfl
  rw [Measure.restrict_apply hY, smul_apply, Measure.map_apply_of_aemeasurable hm hY,
    smul_eq_mul]
  have hsub : Y ∩ A ⊆ G '' (Subtype.val '' ((fun p : P => G p) ⁻¹' Y ∩ B)) := by
    rintro y ⟨hyY, hyA⟩
    obtain ⟨p, hp, rfl⟩ := hA y hyA
    exact ⟨p, ⟨p, ⟨hyY, hp⟩, rfl⟩, rfl⟩
  refine (measure_mono hsub).trans (((hlip.mono ?_).hausdorffMeasure_image_le hd).trans ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact hBV p hp.2
  · have hi : Isometry (Subtype.val : P → E n) := fun _ _ => rfl
    rw [hi.hausdorffMeasure_image (.inl hd), Measure.restrict_apply₀']
    exact hB.measurableSet.nullMeasurableSet

/-- The average along the segments `p - t u` in a `C¹` chart. -/
private theorem trace_ray {G : E n → E n} {V : Set (E n)} (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G V)
    {K : ℝ≥0} (hK : ∀ z ∈ V, ‖fderiv ℝ G z‖₊ ≤ K) {p u : E n} {δ : ℝ} (hδ : 0 < δ)
    (hseg : ∀ t ∈ Icc 0 δ, p - t • u ∈ V) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ENNReal.ofReal δ * ENNReal.ofReal |φ (G p)| ≤ ∫⁻ t in Ioo 0 δ,
      ENNReal.ofReal (1 + δ * (K * ‖u‖)) * (ENNReal.ofReal |φ (G (p - t • u))| +
        ENNReal.ofReal ‖fderiv ℝ φ (G (p - t • u))‖) := by
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  let l : ℝ → E n := fun t => p - t • u
  have hl (t : ℝ) : HasDerivAt l (-u) t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_sub p
  have hlc : Continuous l := by fun_prop
  have hGf : ContinuousOn (fderiv ℝ G) V := hG.continuousOn_fderiv_of_isOpen hV le_rfl
  have hGl : ContinuousOn (fun t => G (l t)) (Icc 0 δ) :=
    hG.continuousOn.comp hlc.continuousOn hseg
  have h1 := trace_average (ψ := fun t => φ (G (l t)))
    (ψ' := fun t => fderiv ℝ φ (G (l t)) (fderiv ℝ G (l t) (-u)))
    (q := fun t => K * ‖u‖ * ‖fderiv ℝ φ (G (l t))‖) hδ ?_ ?_ ?_ ?_
  · have h0 : l 0 = p := by simp [l]
    simp only [h0] at h1
    refine h1.trans (lintegral_mono fun t => ?_)
    have hM : 0 ≤ δ * (K * ‖u‖) := by positivity
    rw [← ENNReal.ofReal_add (abs_nonneg _) (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha := abs_nonneg (φ (G (l t)))
    have hb' := norm_nonneg (fderiv ℝ φ (G (l t)))
    have := mul_nonneg hM ha
    change _ ≤ (1 + δ * (K * ‖u‖)) * (|φ (G (l t))| + ‖fderiv ℝ φ (G (l t))‖)
    nlinarith
  · intro t ht
    have hGt : HasFDerivAt G (fderiv ℝ G (l t)) (l t) :=
      ((hG.contDiffAt (hV.mem_nhds (hseg t ht))).differentiableAt (by simp)).hasFDerivAt
    have hφt : HasFDerivAt φ (fderiv ℝ φ (G (l t))) (G (l t)) :=
      (hφ.differentiable (by simp) _).hasFDerivAt
    exact hφt.comp_hasDerivAt t (hGt.comp_hasDerivAt t (hl t))
  · exact (hφ'.comp_continuousOn hGl).clm_apply
      ((hGf.comp hlc.continuousOn hseg).clm_apply continuousOn_const)
  · exact continuousOn_const.mul (hφ'.comp_continuousOn hGl).norm
  · intro t ht
    have h2 : ‖fderiv ℝ G (l t) (-u)‖ ≤ K * ‖u‖ := by
      refine ((fderiv ℝ G (l t)).le_opNorm _).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right (hK _ (hseg t ht)) (norm_nonneg _)
    calc |fderiv ℝ φ (G (l t)) (fderiv ℝ G (l t) (-u))| ≤
        ‖fderiv ℝ φ (G (l t))‖ * ‖fderiv ℝ G (l t) (-u)‖ := (fderiv ℝ φ (G (l t))).le_opNorm _
      _ ≤ ‖fderiv ℝ φ (G (l t))‖ * (K * ‖u‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = K * ‖u‖ * ‖fderiv ℝ φ (G (l t))‖ := mul_comm _ _

/-- Measurability of a function read in the chart and extended by zero. -/
private theorem trace_measurable {G : E n → E n} {V : Set (E n)} (hV : IsOpen V)
    (hG : ContinuousOn G V)
    {h : E n → ℝ≥0∞} (hh : Continuous h) : Measurable (V.indicator fun z => h (G z)) := by
  classical
  have := (hh.comp_continuousOn hG).measurable_piecewise (g := fun _ => (0 : ℝ≥0∞))
    continuousOn_const hV.measurableSet
  rw [← piecewise_eq_indicator]
  exact this

/-- `trace_ray` for the function extended by zero outside `V`. -/
private theorem trace_ray' {G : E n → E n} {V' V : Set (E n)} (hV' : IsOpen V')
    (hG : ContDiffOn ℝ 1 G V')
    {K : ℝ≥0} (hK : ∀ z ∈ V', ‖fderiv ℝ G z‖₊ ≤ K) {p u : E n} {δ : ℝ} (hδ : 0 < δ)
    (hseg : ∀ t ∈ Icc 0 δ, p - t • u ∈ V') (hseg' : ∀ t ∈ Ioo 0 δ, p - t • u ∈ V) {φ : E n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ENNReal.ofReal δ * ENNReal.ofReal |φ (G p)| ≤
      ENNReal.ofReal (1 + δ * (K * ‖u‖)) * ∫⁻ t : ℝ, V.indicator (fun z =>
        ENNReal.ofReal |φ (G z)| + ENNReal.ofReal ‖fderiv ℝ φ (G z)‖) (p - t • u) := by
  refine (trace_ray hV' hG hK hδ hseg hφ).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ Ioo 0 δ
  · rw [indicator_of_mem ht, indicator_of_mem (hseg' t ht)]
  · rw [indicator_of_notMem ht]
    exact zero_le

/-- Change of variables from the chart back to `Ω`. -/
private theorem trace_back {F G : E n → E n} {F' : E n → E n →L[ℝ] E n} {W : Set (E n)}
    (hm : MeasurableSet (W ∩ Ω))
    (hWF : ∀ y ∈ W, HasFDerivAt F (F' y) y ∧ |(F' y).det| ≤ 2 ∧ G (F y) = y)
    {h : E n → ℝ≥0∞} (hh : Continuous h) :
    ∫⁻ z in F '' (W ∩ Ω), h (G z) ≤ 2 * ∫⁻ y in Ω, h y := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun y hy => (hWF y hy.1).1.hasFDerivWithinAt) (fun y hy y' hy' he => by
      rw [← (hWF y hy.1).2.2, he, (hWF y' hy'.1).2.2])]
  calc ∫⁻ y in W ∩ Ω, ENNReal.ofReal |(F' y).det| * h (G (F y)) ≤ ∫⁻ y in W ∩ Ω, 2 * h y := by
        refine setLIntegral_mono' hm fun y hy => ?_
        rw [(hWF y hy.1).2.2]
        gcongr
        exact (ENNReal.ofReal_le_ofReal (hWF y hy.1).2.1).trans (by simp)
    _ ≤ ∫⁻ y in Ω, 2 * h y := lintegral_mono_set inter_subset_right
    _ = 2 * ∫⁻ y in Ω, h y := lintegral_const_mul _ hh.measurable

/-- The arithmetic of the local trace inequality. -/
private theorem trace_assemble {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}
    (hB : MeasurableSet B) {a b : α → ℝ≥0∞} {I J k d m c : ℝ≥0∞} (hd : d ≠ 0) (hd' : d ≠ ⊤)
    (hm : m ≠ ⊤) (h1 : I ≤ k * ∫⁻ p in B, a p ∂μ) (h2 : ∀ p ∈ B, d * a p ≤ m * b p)
    (h3 : ∫⁻ p, b p ∂μ ≤ c * (2 * J)) : I ≤ d⁻¹ * (k * (m * (c * 2))) * J := by
  have h4 : ∫⁻ p in B, a p ∂μ ≤ d⁻¹ * (m * (c * (2 * J))) := by
    rw [← ENNReal.mul_le_iff_le_inv hd hd', ← lintegral_const_mul' _ _ hd']
    calc ∫⁻ p in B, d * a p ∂μ ≤ ∫⁻ p in B, m * b p ∂μ := setLIntegral_mono' hB h2
      _ ≤ ∫⁻ p, m * b p ∂μ := setLIntegral_le_lintegral _ _
      _ = m * ∫⁻ p, b p ∂μ := lintegral_const_mul' _ _ hm
      _ ≤ m * (c * (2 * J)) := by gcongr
  calc I ≤ k * (d⁻¹ * (m * (c * (2 * J)))) := h1.trans (by gcongr)
    _ = _ := by ring

/-- The trace inequality near a boundary point. -/
private theorem trace_local (hΩ : IsSmoothBoundedDomain Ω) {x : E n} (hx : x ∈ frontier Ω) :
    ∃ W ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ →
      ∫⁻ y in frontier Ω ∩ W, ENNReal.ofReal |φ y| ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) ≤
        C * ∫⁻ y in Ω, (ENNReal.ofReal |φ y| + ENNReal.ofReal ‖fderiv ℝ φ y‖) := by
  obtain ⟨L, u, F, G, F', W, r, K, hu, hW, hxW, hFc, hWF, hfr, hneg, hop, hr, hbW, hGc, hGd, hGK⟩ :=
    trace_chart hΩ hx
  obtain ⟨c, hc, hfub⟩ := trace_fubini hu
  have hΩo : IsOpen Ω := by
    obtain ⟨ρ, hρ, heq, -⟩ := hΩ.exists_definingFunction
    exact heq ▸ isOpen_lt hρ.continuous continuous_const
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : n ≠ 0 := by
      rintro rfl
      have h0 : u = 0 := Subsingleton.elim _ _
      rw [h0, map_zero] at hu
      exact zero_ne_one hu
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    linarith
  let P := LinearMap.ker L.toLinearMap
  let μ : Measure P := Measure.hausdorffMeasure ((n : ℝ) - 1)
  let B : Set P := Subtype.val ⁻¹' ball (F x) (r / 2)
  have hBo : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  obtain ⟨δ, hδ, hδu⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖u‖ < r / 2 := by
    refine ⟨r / 2 / (‖u‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]
  have hzb {p : P} (hp : p ∈ B) {t : ℝ} (ht : t ∈ Icc 0 δ) :
      (p : E n) - t • u ∈ ball (F x) r := by
    have h1 : dist (p : E n) (F x) < r / 2 := hp
    have h2 : dist ((p : E n) - t • u) p ≤ δ * ‖u‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    have h3 := dist_triangle ((p : E n) - t • u) p (F x)
    exact mem_ball.mpr (by linarith)
  have hlip : LipschitzOnWith K G (ball (F x) r) :=
    (convex_ball (F x) r).lipschitzOnWith_of_nnNorm_fderivWithin_le
      (hGd.differentiableOn (by simp)) fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_ball hz]
        exact hGK z hz
  have hBr {p : P} (hp : p ∈ B) : (p : E n) ∈ ball (F x) r := by
    simpa using hzb hp (t := 0) ⟨le_rfl, hδ.le⟩
  have hcov : ∀ y ∈ frontier Ω ∩ (W ∩ F ⁻¹' ball (F x) (r / 2)), ∃ p ∈ B, G (p : E n) = y := by
    rintro y ⟨hyS, hyW, hyb⟩
    exact ⟨⟨F y, hfr y hyS⟩, hyb, (hWF y hyW).2.2⟩
  have hsurf : ∀ f : E n → ℝ≥0∞, Measurable f →
      ∫⁻ y in frontier Ω ∩ (W ∩ F ⁻¹' ball (F x) (r / 2)), f y
        ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) ≤
      (K : ℝ≥0∞) ^ ((n : ℝ) - 1) * ∫⁻ p in B, f (G p) ∂μ := fun f hf =>
    trace_surface P hn1 hlip hBo (fun p hp => hBr hp) hcov hf
  let M : ℝ := 1 + δ * (K * ‖u‖)
  have hnhds : W ∩ F ⁻¹' ball (F x) (r / 2) ∈ 𝓝 x := by
    refine inter_mem (hW.mem_nhds hxW) (hFc.continuousAt.preimage_mem_nhds ?_)
    exact ball_mem_nhds _ (half_pos hr)
  have hKt : (K : ℝ≥0∞) ^ ((n : ℝ) - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hn1 ENNReal.coe_ne_top
  have hδi : (ENNReal.ofReal δ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hδ).ne'
  have hC : (ENNReal.ofReal δ)⁻¹ *
      ((K : ℝ≥0∞) ^ ((n : ℝ) - 1) * (ENNReal.ofReal M * (c * 2))) ≠ ⊤ :=
    ENNReal.mul_ne_top hδi (ENNReal.mul_ne_top hKt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hc ENNReal.ofNat_ne_top)))
  refine ⟨_, hnhds, _, hC, ?_⟩
  intro φ hφ
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  let h : E n → ℝ≥0∞ := fun y => ENNReal.ofReal |φ y| + ENNReal.ofReal ‖fderiv ℝ φ y‖
  have hh : Continuous h := (ENNReal.continuous_ofReal.comp hφ.continuous.abs).add
    (ENNReal.continuous_ofReal.comp hφ'.norm)
  have hVo : IsOpen (F '' (W ∩ Ω)) := hop _ inter_subset_left (hW.inter hΩo)
  let f : E n → ℝ≥0∞ := (F '' (W ∩ Ω)).indicator fun z => h (G z)
  have hf : Measurable f :=
    trace_measurable hVo (hGc.mono (image_mono inter_subset_left)) hh
  have hpt : ∀ p ∈ B, ENNReal.ofReal δ * ENNReal.ofReal |φ (G p)| ≤
      ENNReal.ofReal M * ∫⁻ t : ℝ, f ((p : E n) - t • u) := fun p hp =>
    trace_ray' isOpen_ball hGd hGK hδ (fun t ht => hzb hp ht) (fun t ht => by
      obtain ⟨y, hyW, hy⟩ := hbW (hzb hp (Ioo_subset_Icc_self ht))
      have hLy : L (F y) < 0 := by
        rw [hy]
        have hp0 : L (p : E n) = 0 := p.2
        simpa [hu, hp0] using ht.1
      exact ⟨y, ⟨hyW, hneg y hLy⟩, hy⟩) hφ
  have hback : ∫⁻ z, f z ≤ 2 * ∫⁻ y in Ω, h y := by
    rw [lintegral_indicator hVo.measurableSet]
    exact trace_back (hW.inter hΩo).measurableSet hWF hh
  have hφm : Measurable fun y => ENNReal.ofReal |φ y| :=
    (ENNReal.continuous_ofReal.comp hφ.continuous.abs).measurable
  exact trace_assemble hBo.measurableSet (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top (hsurf _ hφm) hpt ((hfub f hf).trans (mul_le_mul_right hback c))

/-- The trace inequality for smooth functions. -/
private theorem trace_smooth (hΩ : IsSmoothBoundedDomain Ω) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ →
      eLpNorm φ 1 (surfaceMeasure Ω) ≤ C * (eLpNorm φ 1 (volume.restrict Ω) +
        ∑ i, eLpNorm (partialDeriv i φ) 1 (volume.restrict Ω)) := by
  have hc : IsCompact (frontier Ω) := hΩ.isBounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC, h⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ →
      ∫⁻ y in frontier Ω, ENNReal.ofReal |φ y| ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) ≤
        C * ∫⁻ y in Ω, (ENNReal.ofReal |φ y| + ENNReal.ofReal ‖fderiv ℝ φ y‖) := by
    refine hc.induction_on (p := fun s => ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ →
      ∫⁻ y in s, ENNReal.ofReal |φ y| ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) ≤
        C * ∫⁻ y in Ω, (ENNReal.ofReal |φ y| + ENNReal.ofReal ‖fderiv ℝ φ y‖))
      ⟨0, by simp, fun φ _ => by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC, h⟩
      exact ⟨C, hC, fun φ hφ => (lintegral_mono_set hst).trans (h φ hφ)⟩
    · rintro s t ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨C + C', ENNReal.add_ne_top.mpr ⟨hC, hC'⟩, fun φ hφ => ?_⟩
      rw [add_mul]
      exact (lintegral_union_le _ _ _).trans (add_le_add (h φ hφ) (h' φ hφ))
    · intro x hx
      obtain ⟨W, hW, C, hC, h⟩ := trace_local hΩ hx
      exact ⟨frontier Ω ∩ W, inter_mem_nhdsWithin _ hW, C, hC, h⟩
  let k : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ (((n : ℝ) - 1) / 2) /
    Real.Gamma (((n : ℝ) - 1) / 2 + 1) / 2 ^ ((n : ℝ) - 1))
  refine ⟨k * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun φ hφ => ?_⟩
  have he (a : ℝ) : ‖a‖ₑ = ENNReal.ofReal |a| := by
    rw [← ofReal_norm, Real.norm_eq_abs]
  have hm (i : Fin n) : Measurable fun y => ‖partialDeriv i φ y‖ₑ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).eNorm.measurable
  have hdm (i : Fin n) : AEStronglyMeasurable (partialDeriv i φ) (volume.restrict Ω) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hφ.continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hφ.continuous.aestronglyMeasurable, surfaceMeasure,
    lintegral_smul_measure, smul_eq_mul, mul_assoc,
    Finset.sum_congr rfl fun i _ => eLpNorm_one_eq_lintegral_eNorm (hdm i)]
  rw [← lintegral_finsetSum _ fun i _ => hm i,
    ← lintegral_add_left hφ.continuous.eNorm.measurable]
  refine mul_le_mul_right ?_ k
  simp only [he] at *
  refine (h φ hφ).trans (mul_le_mul_right (lintegral_mono fun y => ?_) C)
  refine add_le_add le_rfl ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => abs_nonneg _) fun z => ?_)
  have hz : z = ∑ i, z i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z i) (abs_nonneg _)

private theorem trace_l1 (hΩ : IsSmoothBoundedDomain Ω) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v : E n → ℝ) (Dv : Fin n → E n → ℝ) (γ : E n → ℝ), IsH1 Ω v Dv → IsTrace Ω v Dv γ →
      ∫ x, |γ x| ∂surfaceMeasure Ω ≤ C * ((∫ x in Ω, |v x|) + ∑ i, ∫ x in Ω, |Dv i x|) := by
  obtain ⟨C, hC, h⟩ := trace_smooth hΩ
  have : IsFiniteMeasure (surfaceMeasure Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.finiteSurface hΩ
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun v Dv γ hv ⟨hγ, φ, hφ, h0, h1, h2⟩ => ?_⟩
  -- convergence in `L²` implies convergence in `L¹`
  have hto {ν : Measure (E n)} [IsFiniteMeasure ν] {f : ℕ → E n → ℝ}
      (hm : ∀ k, AEStronglyMeasurable (f k) ν)
      (hf : Tendsto (fun k => eLpNorm (f k) 2 ν) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm (f k) 1 ν) atTop (𝓝 0) := by
    have hb : ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have h3 := ENNReal.Tendsto.mul_const hf (Or.inr hb)
    rw [zero_mul] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun k => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hm k)
  have hφm (k : ℕ) (ν : Measure (E n)) : AEStronglyMeasurable (φ k) ν :=
    (hφ k).1.continuous.aestronglyMeasurable
  have hdm (k : ℕ) (i : Fin n) (ν : Measure (E n)) :
      AEStronglyMeasurable (partialDeriv i (φ k)) ν :=
    (((hφ k).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have h0' := hto (fun k => (hφm k _).sub hv.1.aestronglyMeasurable) h0
  have h1' (i : Fin n) := hto (fun k => (hdm k i _).sub (hv.2 i).1.aestronglyMeasurable) (h1 i)
  have h2' := hto (fun k => (hφm k _).sub hγ.aestronglyMeasurable) h2
  have hle (k : ℕ) : eLpNorm γ 1 (surfaceMeasure Ω) ≤
      eLpNorm (φ k - γ) 1 (surfaceMeasure Ω) +
        C * ((eLpNorm (φ k - v) 1 (volume.restrict Ω) + eLpNorm v 1 (volume.restrict Ω)) +
          ∑ i, (eLpNorm (partialDeriv i (φ k) - Dv i) 1 (volume.restrict Ω) +
            eLpNorm (Dv i) 1 (volume.restrict Ω))) := by
    have htri {ν : Measure (E n)} {a b : E n → ℝ} (ha : AEStronglyMeasurable a ν)
        (hb : AEStronglyMeasurable b ν) : eLpNorm a 1 ν ≤ eLpNorm (a - b) 1 ν + eLpNorm b 1 ν := by
      simpa using eLpNorm_add_le (f := a - b) (g := b) (μ := ν) (p := 1) le_rfl
    have h3 : eLpNorm γ 1 (surfaceMeasure Ω) ≤
        eLpNorm (φ k - γ) 1 (surfaceMeasure Ω) + eLpNorm (φ k) 1 (surfaceMeasure Ω) := by
      rw [← eLpNorm_sub_comm]
      exact htri hγ.aestronglyMeasurable (hφm k _)
    refine h3.trans (add_le_add le_rfl ((h (φ k) (hφ k).1).trans (mul_le_mul_right ?_ C)))
    exact add_le_add (htri (hφm k _) hv.1.aestronglyMeasurable) (Finset.sum_le_sum fun i _ =>
      htri (hdm k i _) (hv.2 i).1.aestronglyMeasurable)
  have hlim : eLpNorm γ 1 (surfaceMeasure Ω) ≤ C * (eLpNorm v 1 (volume.restrict Ω) +
      ∑ i, eLpNorm (Dv i) 1 (volume.restrict Ω)) := by
    refine ge_of_tendsto' (x := atTop) ?_ hle
    have h4 := h2'.add (ENNReal.Tendsto.const_mul ((h0'.add_const (eLpNorm v 1
      (volume.restrict Ω))).add (tendsto_finsetSum Finset.univ fun i _ =>
        (h1' i).add_const (eLpNorm (Dv i) 1 (volume.restrict Ω)))) (Or.inr hC))
    simpa only [zero_add] using h4
  have hr {ν : Measure (E n)} [IsFiniteMeasure ν] {f : E n → ℝ} (hf : MemLp f 2 ν) :
      ∫ x, |f x| ∂ν = (eLpNorm f 1 ν).toReal ∧ eLpNorm f 1 ν ≠ ⊤ := by
    have h1 : MemLp f 1 ν := hf.mono_exponent (by norm_num)
    refine ⟨?_, h1.ne⟩
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable
  rw [(hr hγ).1, (hr hv.1).1, Finset.sum_congr rfl fun i _ => (hr (hv.2 i).1).1,
    ← ENNReal.toReal_sum fun i _ => (hr (hv.2 i).1).2, ← ENNReal.toReal_add (hr hv.1).2
      (ENNReal.sum_ne_top.mpr fun i _ => (hr (hv.2 i).1).2), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨(hr hv.1).2,
    ENNReal.sum_ne_top.mpr fun i _ => (hr (hv.2 i).1).2⟩)) hlim

private theorem funcs_deriv_eq_zero {y : ℝ} (hy : y ≤ 0) : deriv Real.smoothTransition y = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => by
    rw [Real.smoothTransition.zero_of_nonpos hy]
    exact Real.smoothTransition.nonneg z)

private theorem funcs_deriv_bound : ∃ C : ℝ≥0, ∀ s, ‖deriv Real.smoothTransition s‖₊ ≤ C :=
  WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.deriv_smoothTransition_bound

private theorem exists_cutoff (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E n) (r R : ℝ), 0 < r → r < R →
    ∃ η : E n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ ball x₀ r, η x = 1) ∧
      (∀ x, x ∉ ball x₀ R → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) ∧
      ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ C / (R - r) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := funcs_deriv_bound
  refine ⟨4 * (C₀ + 1) ^ 2, by positivity, fun x₀ r R hr hrR => ?_⟩
  have hR : 0 < R := hr.trans hrR
  have hD : 0 < R ^ 2 - r ^ 2 := by nlinarith
  let q : E n → ℝ := fun x => (R ^ 2 - ‖x - x₀‖ ^ 2) / (R ^ 2 - r ^ 2)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _
  have hqd (x : E n) (i : Fin n) :
      fderiv ℝ q x (EuclideanSpace.single i 1) = -(2 * (x - x₀) i) / (R ^ 2 - r ^ 2) := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀).norm_sq
    have h2 := (h1.const_sub (R ^ 2)).const_mul (R ^ 2 - r ^ 2)⁻¹
    have h3 : q = fun y => (R ^ 2 - r ^ 2)⁻¹ * (R ^ 2 - ‖id y - x₀‖ ^ 2) :=
      funext fun y => div_eq_inv_mul _ _
    rw [h3, h2.fderiv]
    simp [EuclideanSpace.inner_single_right, div_eq_inv_mul]
  have hηd (x : E n) (i : Fin n) : partialDeriv i (fun x => Real.smoothTransition (q x)) x =
      deriv Real.smoothTransition (q x) * (-(2 * (x - x₀) i) / (R ^ 2 - r ^ 2)) := by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q x)) (q x) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have h2 := h1.comp_hasFDerivAt x ((hq.differentiable (by simp)) x).hasFDerivAt
    rw [partialDeriv, show (fun x => Real.smoothTransition (q x)) =
      Real.smoothTransition ∘ q from rfl, h2.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, hqd]
  have hout (x : E n) (hx : x ∉ ball x₀ R) : q x ≤ 0 := by
    rw [mem_ball_iff_norm, not_lt] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD.le
  refine ⟨fun x => Real.smoothTransition (q x), Real.smoothTransition.contDiff.comp hq, ?_,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x hx => ?_,
    fun x hx => ⟨Real.smoothTransition.zero_of_nonpos (hout x hx), fun i => ?_⟩, fun x => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall x₀ R) fun x hx => ?_
    exact Real.smoothTransition.zero_of_nonpos (hout x fun h => hx (ball_subset_closedBall h))
  · refine Real.smoothTransition.one_of_one_le ((one_le_div hD).mpr ?_)
    rw [mem_ball_iff_norm] at hx
    nlinarith [norm_nonneg (x - x₀)]
  · rw [hηd, funcs_deriv_eq_zero (hout x hx), zero_mul]
  · by_cases hx : x ∈ ball x₀ R
    · rw [mem_ball_iff_norm] at hx
      have h1 : ∑ i, partialDeriv i (fun x => Real.smoothTransition (q x)) x ^ 2 =
          (deriv Real.smoothTransition (q x)) ^ 2 * (4 * ‖x - x₀‖ ^ 2 / (R ^ 2 - r ^ 2) ^ 2) := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hηd, mul_pow, div_pow, neg_sq, mul_pow]
        norm_num
      have h2 : (deriv Real.smoothTransition (q x)) ^ 2 ≤ (C₀ + 1 : ℝ) ^ 2 := by
        have h3 : |deriv Real.smoothTransition (q x)| ≤ C₀ := by
          have := hC₀ (q x)
          rwa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at this
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h3.trans (by linarith)) 2
      have h4 : 4 * ‖x - x₀‖ ^ 2 / (R ^ 2 - r ^ 2) ^ 2 ≤ 4 / (R - r) ^ 2 := by
        have h5 : 0 < R - r := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h6 : (R ^ 2 - r ^ 2) ^ 2 = (R + r) ^ 2 * (R - r) ^ 2 := by ring
        have h7 : ‖x - x₀‖ ^ 2 ≤ (R + r) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        rw [h6]
        nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg (R - r))]
      rw [h1]
      calc _ ≤ (C₀ + 1 : ℝ) ^ 2 * (4 / (R - r) ^ 2) := by gcongr
        _ = 4 * (C₀ + 1) ^ 2 / (R - r) ^ 2 := by ring
    · simp only [hηd, funcs_deriv_eq_zero (hout x hx), zero_mul]
      have : 0 < (R - r) ^ 2 := by nlinarith
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity

private theorem funcs_card_le {r : ℝ} (hr : 0 < r) (Q : Finset (E n)) (x : E n)
    (hQ : ∀ p ∈ Q, dist p x < 2 * r) (hs : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → r / 2 < dist p q) :
    Q.card ≤ 9 ^ n := by
  have hv : 0 < volume.real (ball (0 : E n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hb (p : E n) {ρ : ℝ} (hρ : 0 < ρ) :
      volume.real (ball p ρ) = ρ ^ n * volume.real (ball (0 : E n) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def]
  have hd : (Q : Set (E n)).PairwiseDisjoint fun p => ball p (r / 4) := fun p hp q hq hpq =>
    ball_disjoint_ball (by linarith [hs p hp q hq hpq])
  have h1 : volume.real (⋃ p ∈ Q, ball p (r / 4)) =
      Q.card * ((r / 4) ^ n * volume.real (ball (0 : E n) 1)) := by
    rw [measureReal_biUnion_finset hd fun p _ => measurableSet_ball]
    simp [hb _ (show 0 < r / 4 by positivity)]
  have h2 : volume.real (⋃ p ∈ Q, ball p (r / 4)) ≤ volume.real (ball x (9 * (r / 4))) := by
    refine measureReal_mono (iUnion₂_subset fun p hp => ball_subset_ball' ?_)
      measure_ball_lt_top.ne
    linarith [hQ p hp]
  rw [h1, hb x (by positivity), mul_pow, mul_assoc] at h2
  have h3 : (Q.card : ℝ) ≤ 9 ^ n := le_of_mul_le_mul_right h2 (by positivity)
  exact_mod_cast h3

open Classical in
private theorem exists_cover (n : ℕ) : ∃ N : ℕ, ∀ Ω : Set (E n), Bornology.IsBounded Ω → ∀ r
    : ℝ, 0 < r →
    ∃ P : Finset (E n), (∀ p ∈ P, p ∈ Ω) ∧ Ω ⊆ ⋃ p ∈ P, ball p r ∧
      ∀ x, ∑ p ∈ P, (ball p (2 * r)).indicator (fun _ => (1 : ℝ)) x ≤ N := by
  refine ⟨9 ^ n, fun Ω hΩ r hr => ?_⟩
  lift r to ℝ≥0 using hr.le
  have hr' : r / 4 ≠ 0 := by
    have : r ≠ 0 := by
      rintro rfl
      simp at hr
    positivity
  obtain ⟨T, -, hT, hcov⟩ := exists_finite_isCover_of_isCompact_closure hr' hΩ.isCompact_closure
  have h2 : 2 * (r / 4) = r / 2 := by
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have hfin : packingNumber (r / 2) Ω ≠ ⊤ := by
    rw [← h2]
    exact ne_top_of_le_ne_top hT.encard_lt_top.ne
      ((packingNumber_two_mul_le_externalCoveringNumber _ _).trans
        hcov.externalCoveringNumber_le_encard)
  have hPf : (maximalSeparatedSet (r / 2) Ω).Finite := by
    rw [← encard_lt_top_iff, encard_maximalSeparatedSet hfin]
    exact lt_top_iff_ne_top.mpr hfin
  have hsep := isSeparated_maximalSeparatedSet (ε := r / 2) (A := Ω)
  refine ⟨hPf.toFinset, fun p hp => maximalSeparatedSet_subset (hPf.mem_toFinset.mp hp),
    fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp
      (isCover_iff_subset_iUnion_closedBall.mp (isCover_maximalSeparatedSet hfin) hx)
    refine mem_iUnion₂.mpr ⟨p, hPf.mem_toFinset.mpr hp, ?_⟩
    rw [mem_closedBall] at hxp
    rw [mem_ball]
    push_cast at hxp
    linarith
  · simp only [indicator_apply, Finset.sum_boole]
    refine Nat.cast_le.mpr (funcs_card_le hr _ x (fun p hp => ?_) fun p hp q hq hpq => ?_)
    · rw [dist_comm]
      exact (Finset.mem_filter.mp hp).2
    · have := hsep (hPf.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
        (hPf.mem_toFinset.mp (Finset.mem_filter.mp hq).1) hpq
      change ((r / 2 : ℝ≥0) : ℝ≥0∞) < edist p q at this
      rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at this
      simpa using this

private theorem exists_isLog {h : ℝ} (h0 : 0 < h) : ∃ g, IsLog h g := by
  let χ : ℝ → ℝ := fun y => Real.smoothTransition ((4 * y + 3 * h) / (2 * h))
  let l : ℝ → ℝ := fun y => Real.log (1 + h) - Real.log (y + h)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hl {y : ℝ} (hy : -h < y) : ContDiffAt ℝ ∞ l y :=
    contDiffAt_const.sub ((contDiffAt_id.add contDiffAt_const).log (by
      change y + h ≠ 0
      linarith))
  have hl1 {y : ℝ} (hy : -h < y) : HasDerivAt l (-(1 / (y + h))) y := by
    have h1 := (((hasDerivAt_id y).add_const h).log (by
      change y + h ≠ 0
      linarith)).const_sub (Real.log (1 + h))
    exact h1
  have hl2 {y : ℝ} (hy : -h < y) : HasDerivAt (fun y => -(1 / (y + h))) (1 / (y + h) ^ 2) y := by
    have hne : y + h ≠ 0 := by linarith
    have h1 := (((hasDerivAt_id y).add_const h).fun_inv hne).fun_neg
    simpa [one_div, neg_div] using h1
  have he {y : ℝ} (hy : -h / 4 < y) : (fun y => χ y * l y) =ᶠ[𝓝 y] l := by
    filter_upwards [lt_mem_nhds hy] with z hz
    have : χ z = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by positivity)).mpr (by linarith))
    rw [this, one_mul]
  have he1 {y : ℝ} (hy : -h / 4 < y) :
      deriv (fun y => χ y * l y) =ᶠ[𝓝 y] fun y => -(1 / (y + h)) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    rw [(he hz).deriv_eq, (hl1 (by linarith)).deriv]
  refine ⟨fun y => χ y * l y, contDiff_iff_contDiffAt.mpr fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : -h < y
    · exact hχ.contDiffAt.mul (hl hy)
    · have h0' : (fun y => χ y * l y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show y < -(3 * h / 4) by linarith)] with z hz
        have : χ z = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0'
  · have hy' : -h / 4 < y := by linarith [hy.1]
    refine ⟨?_, (he1 hy').eq_of_nhds, ?_⟩
    · refine (he hy').eq_of_nhds.trans ?_
      rw [Real.log_div (by positivity) (by linarith [hy.1])]
    · rw [(he1 hy').deriv_eq, (hl2 (by linarith)).deriv]

private theorem ramp_props : ContDiff ℝ ∞ ramp ∧ (∀ y, 0 ≤ ramp y) ∧ (∀ y, y ≤ 0 → ramp y = 0) ∧
    (∀ y, y - 1 ≤ ramp y) ∧ (∀ y, ramp y ≤ max y 0) ∧ (∀ y, 0 ≤ deriv ramp y) ∧
    (∀ y, deriv ramp y ≤ 1) ∧ ∀ y, 0 ≤ deriv (deriv ramp) y := by
  have hd (y : ℝ) : HasDerivAt ramp (Real.smoothTransition y) y :=
    (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hd' : deriv ramp = Real.smoothTransition := funext fun y => (hd y).deriv
  have hnp (y : ℝ) (hy : y ≤ 0) : ramp y = 0 :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.prim_of_nonpos hy
  have hnn (y : ℝ) : 0 ≤ ramp y :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.prim_nonneg y
  have hsub (y w : ℝ) : ramp y - ramp w ≤ Real.smoothTransition y * (y - w) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.prim_sub_le y w
  have hc : ContDiff ℝ ∞ ramp := by
    rw [contDiff_infty_iff_deriv, hd']
    exact ⟨fun y => (hd y).differentiableAt, Real.smoothTransition.contDiff⟩
  refine ⟨hc, hnn, hnp, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rcases le_total y 1 with hy | hy
    · linarith [hnn y]
    · have h1 := hsub 1 y
      rw [Real.smoothTransition.one_of_one_le le_rfl] at h1
      linarith [hnn 1]
  · rcases le_total y 0 with hy | hy
    · rw [hnp y hy]
      exact le_max_right _ _
    · have h1 := hsub y 0
      rw [hnp 0 le_rfl] at h1
      rw [max_eq_left hy]
      nlinarith [Real.smoothTransition.le_one y]
  · rw [hd']
    exact Real.smoothTransition.nonneg y
  · rw [hd']
    exact Real.smoothTransition.le_one y
  · rw [hd']
    exact Real.smoothTransition.monotone.deriv_nonneg

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem energy_bdd {τ K : ℝ} {u : ℝ → E n → ℝ}
    (hm : AEStronglyMeasurable (uncurry u) (cylMeasure τ Ω))
    (hb : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |u t x| ≤ K) :
    ∀ᵐ z ∂cylMeasure τ Ω, |u z.1 z.2| ≤ K :=
  ae_cylMeasure_of_slices (nullMeasurableSet_le
    (continuous_abs.measurable.comp_aemeasurable hm.aemeasurable) aemeasurable_const)
    fun t ht => hb t (Ioo_subset_Icc_self ht)

private theorem energy_ac {τ s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) :
    (volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω) ≤ cylMeasure τ Ω :=
  Measure.restrict_mono (prod_mono (Ioo_subset_Ioo hs ht) subset_rfl) le_rfl

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem energy_range {τ s t : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {u : ℝ → E n → ℝ}
    (hm : AEStronglyMeasurable (uncurry u) (cylMeasure τ Ω)) {η : E n → ℝ}
    (hη : ContDiff ℝ ∞ η) {U : Set (E n)}
    (hηU : ∀ x, x ∉ U → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) (hs : 0 ≤ s) (ht : t ≤ τ)
    (hu : ∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, x ∈ U → u r x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ z ∂(volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω),
      (η z.2 = 0 ∧ ∀ i, partialDeriv i η z.2 = 0) ∨ u z.1 z.2 ∈ Icc (0 : ℝ) 1 := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have h : ∀ᵐ z ∂cylMeasure τ Ω, z.1 ∉ Ioo s t ∨
      (η z.2 = 0 ∧ ∀ i, partialDeriv i η z.2 = 0) ∨ u z.1 z.2 ∈ Icc (0 : ℝ) 1 := by
    refine ae_cylMeasure_of_slices ?_ fun r hr => ?_
    · have h1 : MeasurableSet {z : ℝ × E n | z.1 ∉ Ioo s t} :=
        (measurableSet_Ioo.preimage measurable_fst).compl
      have h2 : MeasurableSet {z : ℝ × E n | η z.2 = 0 ∧ ∀ i, partialDeriv i η z.2 = 0} := by
        have h4 : IsClosed {z : ℝ × E n | η z.2 = 0} :=
          isClosed_eq (hη.continuous.comp continuous_snd) continuous_const
        have h5 : IsClosed {z : ℝ × E n | ∀ i, partialDeriv i η z.2 = 0} := by
          simp only [ofPred_forall]
          exact isClosed_iInter fun i => isClosed_eq
            ((partialDeriv_continuous hη i).comp continuous_snd) continuous_const
        exact (h4.inter h5).measurableSet
      have h3 : NullMeasurableSet {z : ℝ × E n | u z.1 z.2 ∈ Icc (0 : ℝ) 1} (cylMeasure τ Ω) :=
        hm.aemeasurable.nullMeasurableSet_preimage measurableSet_Icc
      exact h1.nullMeasurableSet.union (h2.nullMeasurableSet.union h3)
    · by_cases hrs : r ∈ Ioo s t
      · filter_upwards [hu r (Ioo_subset_Icc_self hrs)] with x hx
        by_cases hxU : x ∈ U
        · exact Or.inr (Or.inr (hx hxU))
        · exact Or.inr (Or.inl (hηU x hxU))
      · exact ae_of_all _ fun x => Or.inl hrs
  filter_upwards [ae_mono (energy_ac hs ht) h, ae_restrict_mem (measurableSet_Ioo.prod ho)]
    with z hz hzm
  exact hz.resolve_left (not_not_intro hzm.1)

private theorem energy_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : α → ℝ} (hv : AEStronglyMeasurable v μ) {K : ℝ} (hb : ∀ᵐ z ∂μ, |v z| ≤ K) {g : ℝ → ℝ}
    (hg : Continuous g) : MemLp (fun z => g (v z)) ⊤ μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hg.continuousOn
  refine memLp_top_of_bound (hg.comp_aestronglyMeasurable hv) C ?_
  filter_upwards [hb] with z hz
  exact hC _ (abs_le.mp hz)

private theorem energy_cont {f : E n → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (μ : Measure (ℝ × E n)) : MemLp (fun z => f z.2) ⊤ μ := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  exact memLp_top_of_bound (hf.comp continuous_snd).aestronglyMeasurable C
    (ae_of_all _ fun z => hC z.2)

private theorem energy_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} {f g : α → ℝ}
    (hf : MemLp f ⊤ μ) (hg : MemLp g p μ) : MemLp (fun z => f z * g z) p μ :=
  hf.mul hg

private theorem energy_pd {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (i : Fin n) (x : E n) :
    partialDeriv i (fun y => η y ^ 2) x = 2 * η x * partialDeriv i η x := by
  have hd : HasFDerivAt η (fderiv ℝ η x) x := (hη.differentiable (by simp) x).hasFDerivAt
  have := (hd.pow 2).fderiv
  simp only [partialDeriv]
  rw [this]
  simp

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted in
private theorem energy_core {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω)
    {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hS : Sol Ω τ κ A F₀ K u Du J F) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ) {R : ℝ × E n → ℝ}
    (hR : Integrable R ((volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω)))
    (hle : ∀ᵐ z ∂(volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω),
      η z.2 ^ 2 * (F z.1 z.2 * deriv G (u z.1 z.2)) -
        ∑ i, J i z.1 z.2 * (2 * η z.2 * partialDeriv i η z.2 * deriv G (u z.1 z.2) +
          η z.2 ^ 2 * (deriv (deriv G) (u z.1 z.2) * Du i z.1 z.2)) ≤ R z) :
    (∫ x in Ω, η x ^ 2 * G (u t x)) ≤ (∫ x in Ω, η x ^ 2 * G (u s x)) +
      ∫ z in Ioo s t ×ˢ Ω, R z := by
  have hη2 : ContDiff ℝ ∞ fun x => η x ^ 2 := hη.pow 2
  have hη2c : HasCompactSupport fun x => η x ^ 2 :=
    hηc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have h := chain_rule hΩ hS.evol hS.evol hS.bdd hS.bdd hG (contDiff_const (c := (1 : ℝ))) hη2
    hη2c hs hst ht
  simp only [mul_one, deriv_const', deriv_const, mul_zero, zero_mul, add_zero] at h
  rw [← sub_le_iff_le_add', h]
  have := isFiniteMeasure_cylMeasure hΩ τ
  have := isFiniteMeasure_domain hΩ
  have hac := energy_ac (n := n) (Ω := Ω) hs ht
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω)) :=
    ⟨(hac _).trans_lt (measure_lt_top _ _)⟩
  have hum := hS.evol.l2h1.1.aestronglyMeasurable
  have hub := ae_mono hac (energy_bdd hum hS.bdd)
  have hum' := hum.mono_measure hac
  have hG1 : Continuous (deriv G) := hG.continuous_deriv (by simp)
  have hG2 : Continuous (deriv (deriv G)) :=
    ((contDiff_infty_iff_deriv.mp hG).2).continuous_deriv (by simp)
  have hd (i : Fin n) := partialDeriv_continuous hη i
  refine integral_mono_ae ?_ hR ?_
  · refine Integrable.sub ?_ (integrable_finsetSum _ fun i _ => ?_)
    · refine ((energy_mul (energy_cont hη2.continuous hη2c _) (energy_mul
        (energy_comp hum' hub hG1) (hS.evol.memF.mono_measure hac))).integrable one_le_two).congr
        (ae_of_all _ fun z => ?_)
      simp only [uncurry]
      ring
    · have h1 := energy_mul (energy_mul (energy_cont (partialDeriv_continuous hη2 i)
        (partialDeriv_compact hη2c i) _) (energy_comp hum' hub hG1))
        ((hS.evol.memJ i).mono_measure hac)
      have h2 := energy_mul (energy_mul (energy_cont hη2.continuous hη2c _)
        (energy_comp hum' hub hG2)) ((hS.evol.memJ i).mono_measure hac)
      refine ((h1.integrable one_le_two).add
        (h2.integrable_mul ((hS.evol.l2h1.2.1 i).mono_measure hac))).congr
        (ae_of_all _ fun z => ?_)
      simp only [uncurry, Pi.add_apply, Pi.mul_apply]
      ring
  · filter_upwards [hle] with z hz
    simpa only [energy_pd hη] using hz

private theorem energy_young {κ A a η p d e : ℝ} (hκ : 0 < κ) (h1 : κ ≤ a) (h2 : a ≤ A) :
    -(a * (η ^ 2 * d ^ 2)) - 2 * a * (η * p * d * e) ≤
      -(κ / 2 * (η ^ 2 * d ^ 2)) + 2 * A ^ 2 / κ * (e ^ 2 * p ^ 2) := by
  have ha : 0 < a := hκ.trans_le h1
  have h3 : 2 * A ^ 2 / κ * (e ^ 2 * p ^ 2) - 2 * a ^ 2 / κ * (e ^ 2 * p ^ 2) ≥ 0 := by
    rw [← sub_mul, ← sub_div]
    exact mul_nonneg (div_nonneg (by nlinarith) hκ.le) (by positivity)
  have h4 : κ / 2 * (η * d + 2 * a / κ * (e * p)) ^ 2 = κ / 2 * (η ^ 2 * d ^ 2) +
      2 * a * (η * p * d * e) + 2 * a ^ 2 / κ * (e ^ 2 * p ^ 2) := by
    field_simp
    ring
  have h5 : 0 ≤ κ / 2 * (η * d + 2 * a / κ * (e * p)) ^ 2 := by positivity
  have h6 : κ * (η ^ 2 * d ^ 2) ≤ a * (η ^ 2 * d ^ 2) := by gcongr
  linarith

/-- The pointwise energy inequality. -/
private theorem energy_point {κ A F₀ M a η p f g₁ g₂ q : ℝ} {D J e : Fin n → ℝ} (hκ : 0 < κ)
    (h1 : κ ≤ a)
    (h2 : a ≤ A) (hJ : ∀ i, J i = a * D i) (hf : |f| ≤ F₀) (hp : 0 ≤ p) (hq : |q| ≤ M)
    (hg₁ : g₁ = p * q) (hg₂ : q ^ 2 ≤ g₂) :
    η ^ 2 * (f * g₁) - ∑ i, J i * (2 * η * e i * g₁ + η ^ 2 * (g₂ * D i)) ≤
      -(κ / 2 * (η ^ 2 * ∑ i, (q * D i) ^ 2)) + 2 * A ^ 2 / κ * ((∑ i, e i ^ 2) * p ^ 2) +
        M * F₀ * (η ^ 2 * p) := by
  have ha : 0 < a := hκ.trans_le h1
  have hs : -∑ i, J i * (2 * η * e i * g₁ + η ^ 2 * (g₂ * D i)) ≤
      ∑ i, (-(κ / 2 * (η ^ 2 * (q * D i) ^ 2)) + 2 * A ^ 2 / κ * (e i ^ 2 * p ^ 2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy := energy_young (η := η) (p := p) (d := q * D i) (e := e i) hκ h1 h2
    have h3 : a * η ^ 2 * D i ^ 2 * q ^ 2 ≤ a * η ^ 2 * D i ^ 2 * g₂ := by gcongr
    rw [hJ, hg₁]
    nlinarith
  have hs' : ∑ i, (-(κ / 2 * (η ^ 2 * (q * D i) ^ 2)) + 2 * A ^ 2 / κ * (e i ^ 2 * p ^ 2)) =
      -(κ / 2 * (η ^ 2 * ∑ i, (q * D i) ^ 2)) + 2 * A ^ 2 / κ * ((∑ i, e i ^ 2) * p ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
  have hfq : f * q ≤ M * F₀ := by
    have h4 : |f * q| ≤ F₀ * M := by
      rw [abs_mul]
      exact mul_le_mul hf hq (abs_nonneg _) ((abs_nonneg _).trans hf)
    linarith [le_abs_self (f * q)]
  have h5 : η ^ 2 * (f * g₁) ≤ M * F₀ * (η ^ 2 * p) := by
    rw [hg₁]
    have h6 : 0 ≤ η ^ 2 * p := by positivity
    nlinarith
  linarith

/-- Both energy inequalities from the pointwise one. -/
private theorem energy_final {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hκ : 0 < κ)
    {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hS : Sol Ω τ κ A F₀ K u Du J F) {G p q : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hpc : Continuous p)
    (hqc : Continuous q) {M : ℝ}
    (hpq : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ p y ∧ |q y| ≤ M ∧ deriv G y = p y * q y ∧
      q y ^ 2 ≤ deriv (deriv G) y)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {U : Set (E n)}
    (hηU : ∀ x, x ∉ U → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ)
    (hu : ∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, x ∈ U → u r x ∈ Icc (0 : ℝ) 1) :
    (∫ x in Ω, η x ^ 2 * G (u t x)) +
        κ / 2 * (∫ z in Ioo s t ×ˢ Ω,
          η z.2 ^ 2 * ∑ i, (q (u z.1 z.2) * Du i z.1 z.2) ^ 2) ≤
      (∫ x in Ω, η x ^ 2 * G (u s x)) +
        2 * A ^ 2 / κ * (∫ z in Ioo s t ×ˢ Ω,
          (∑ i, partialDeriv i η z.2 ^ 2) * p (u z.1 z.2) ^ 2) +
        M * F₀ * ∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 * p (u z.1 z.2) := by
  have := WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_cylMeasure
    hΩ τ
  have := WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_domain hΩ
  have hac := energy_ac (n := n) (Ω := Ω) hs ht
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω)) :=
    ⟨(hac _).trans_lt (measure_lt_top _ _)⟩
  have hum := hS.evol.l2h1.1.aestronglyMeasurable
  have hub := ae_mono hac (energy_bdd hum hS.bdd)
  have hum' := hum.mono_measure hac
  have hη2c : HasCompactSupport fun x => η x ^ 2 :=
    hηc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hη2 := energy_cont (hη.pow 2).continuous hη2c
    ((volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω))
  have iQ : Integrable (fun z : ℝ × E n => η z.2 ^ 2 *
      ∑ i, (q (u z.1 z.2) * Du i z.1 z.2) ^ 2) (volume.restrict (Ioo s t ×ˢ Ω)) := by
    refine memLp_one_iff_integrable.mp (energy_mul hη2 (memLp_one_iff_integrable.mpr
      (integrable_finsetSum _ fun i _ => ?_)))
    exact (energy_mul (energy_comp hum' hub hqc)
      ((hS.evol.l2h1.2.1 i).mono_measure hac)).integrable_sq
  have iC : Integrable (fun z : ℝ × E n => (∑ i, partialDeriv i η z.2 ^ 2) *
      p (u z.1 z.2) ^ 2) (volume.restrict (Ioo s t ×ˢ Ω)) := by
    simp only [Finset.sum_mul]
    refine integrable_finsetSum _ fun i _ => ?_
    have h1 := energy_mul (energy_cont
      (WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.partialDeriv_continuous hη i)
      (WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.partialDeriv_compact hηc i)
      ((volume : Measure (ℝ × E n)).restrict (Ioo s t ×ˢ Ω))) (energy_comp hum' hub hpc)
    refine ((h1.mono_exponent (p := 2) le_top).integrable_sq).congr (ae_of_all _ fun z => ?_)
    exact mul_pow _ _ _
  have iB : Integrable (fun z : ℝ × E n => η z.2 ^ 2 * p (u z.1 z.2))
      (volume.restrict (Ioo s t ×ˢ Ω)) :=
    (energy_mul hη2 (energy_comp hum' hub hpc)).integrable le_top
  have jQ := (iQ.const_mul (κ / 2)).neg
  have jC := iC.const_mul (2 * A ^ 2 / κ)
  have jB := iB.const_mul (M * F₀)
  have h := energy_core hΩ hS hG hη hηc hs hst ht ((jQ.add jC).add jB) ?_
  · rw [integral_add' (jQ.add jC) jB, integral_add' jQ jC, integral_neg', integral_const_mul,
      integral_const_mul, integral_const_mul] at h
    linarith
  · filter_upwards [energy_range hΩ hum hη hηU hs ht hu, ae_mono hac hS.flux,
      ae_mono hac hS.src] with z hz hJ hF
    simp only [Pi.add_apply, Pi.neg_apply]
    rcases hz with ⟨h0, h0'⟩ | hz
    · simp [h0, h0']
    · obtain ⟨a, h1, h2, hJ⟩ := hJ
      obtain ⟨hp, hq, hg1, hg2⟩ := hpq _ hz
      exact energy_point hκ h1 h2 hJ hF hp hq hg1 hg2

set_option linter.unusedVariables false in
private theorem energy_sub {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hκ : 0 < κ)
    (hκA : κ ≤ A)
    {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hS : Sol Ω τ κ A F₀ K u Du J F) {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) {M : ℝ}
    (hP0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ P y ∧ 0 ≤ deriv (deriv P) y ∧ |deriv P y| ≤ M)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {U : Set (E n)}
    (hηU : ∀ x, x ∉ U → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ)
    (hu : ∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, x ∈ U → u r x ∈ Icc (0 : ℝ) 1) :
    1 / 2 * (∫ x in Ω, η x ^ 2 * P (u t x) ^ 2) +
        κ / 2 * (∫ z in Ioo s t ×ˢ Ω,
          η z.2 ^ 2 * ∑ i, (deriv P (u z.1 z.2) * Du i z.1 z.2) ^ 2) ≤
      1 / 2 * (∫ x in Ω, η x ^ 2 * P (u s x) ^ 2) +
        2 * A ^ 2 / κ * (∫ z in Ioo s t ×ˢ Ω,
          (∑ i, partialDeriv i η z.2 ^ 2) * P (u z.1 z.2) ^ 2) +
        M * F₀ * ∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 * P (u z.1 z.2) := by
  have hPd : Differentiable ℝ P := hP.differentiable (by simp)
  have hP' : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.mp hP).2
  have hPd' : Differentiable ℝ (deriv P) := hP'.differentiable (by simp)
  have hG1 : deriv (fun y => 1 / 2 * P y ^ 2) = fun y => P y * deriv P y := by
    funext y
    have := (((hPd y).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).deriv
    rw [show (fun y => 1 / 2 * P y ^ 2) = fun y => 1 / 2 * (P ^ 2) y from rfl, this]
    simp
    ring
  have h := energy_final hΩ hκ hS (G := fun y => 1 / 2 * P y ^ 2) (p := P) (q := deriv P)
    (contDiff_const.mul (hP.pow 2)) hP.continuous hP'.continuous (M := M) (fun y hy => ?_) hη hηc
    hηU hs hst ht hu
  · simp only [mul_left_comm _ (1 / 2 : ℝ), integral_const_mul] at h
    exact h
  · obtain ⟨h1, h2, h3⟩ := hP0 y hy
    refine ⟨h1, h3, by rw [hG1], ?_⟩
    have h4 := ((hPd y).hasDerivAt.mul (hPd' y).hasDerivAt).deriv
    rw [hG1, show (fun y => P y * deriv P y) = P * deriv P from rfl, h4]
    nlinarith [mul_nonneg h1 h2]

set_option linter.unusedVariables false in
private theorem energy_log {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hκ : 0 < κ)
    (hκA : κ ≤ A)
    {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hS : Sol Ω τ κ A F₀ K u Du J F) {g : ℝ → ℝ} {h : ℝ} (h0 : 0 < h) (hg : IsLog h g)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {U : Set (E n)}
    (hηU : ∀ x, x ∉ U → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ)
    (hu : ∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, x ∈ U → u r x ∈ Icc (0 : ℝ) 1) :
    (∫ x in Ω, η x ^ 2 * g (u t x)) +
        κ / 2 * (∫ z in Ioo s t ×ˢ Ω,
          η z.2 ^ 2 * ∑ i, (deriv g (u z.1 z.2) * Du i z.1 z.2) ^ 2) ≤
      (∫ x in Ω, η x ^ 2 * g (u s x)) +
        2 * A ^ 2 / κ * (∫ z in Ioo s t ×ˢ Ω, ∑ i, partialDeriv i η z.2 ^ 2) +
        1 / h * F₀ * ∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 := by
  have h := energy_final hΩ hκ hS (G := g) (p := fun _ => 1) (q := deriv g) hg.1 continuous_const
    (hg.1.continuous_deriv (by simp)) (M := 1 / h) (fun y hy => ?_) hη hηc hηU hs hst ht hu
  · simpa only [one_pow, mul_one] using h
  · obtain ⟨-, h1, h2⟩ := hg.2 y hy
    have hy0 : 0 < y + h := by linarith [hy.1]
    refine ⟨zero_le_one, ?_, (one_mul _).symm, ?_⟩
    · rw [h1, abs_neg, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le h0 (by linarith [hy.1])
    · rw [h1, h2, neg_sq, div_pow, one_pow]

/-- The truncation `ε ramp ((g - k) / ε)`, a smooth version of `(g - k)₊`. -/
private noncomputable def maxP (g : ℝ → ℝ) (k ε y : ℝ) : ℝ := ε * ramp ((g y - k) / ε)

private theorem maxP_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k ε : ℝ) :
    ContDiff ℝ ∞ (maxP g k ε) :=
  contDiff_const.mul (ramp_props.1.comp ((hg.sub contDiff_const).div_const ε))

private theorem maxP_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℝ) {ε : ℝ} (hε : 0 < ε) :
    deriv (maxP g k ε) = fun y => deriv ramp ((g y - k) / ε) * deriv g y := by
  funext y
  have h1 : HasDerivAt g (deriv g y) y := (hg.differentiable (by simp) y).hasDerivAt
  have h2 : HasDerivAt ramp (deriv ramp ((g y - k) / ε)) ((g y - k) / ε) :=
    (ramp_props.1.differentiable (by simp) _).hasDerivAt
  have h3 := (h2.comp y ((h1.sub_const k).div_const ε)).const_mul ε
  refine h3.deriv.trans ?_
  field_simp

private theorem maxP_deriv2 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    deriv (deriv (maxP g k ε)) y = deriv (deriv ramp) ((g y - k) / ε) * (deriv g y ^ 2 / ε) +
      deriv ramp ((g y - k) / ε) * deriv (deriv g) y := by
  rw [maxP_deriv hg k hε]
  have h1 : HasDerivAt g (deriv g y) y := (hg.differentiable (by simp) y).hasDerivAt
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hr' : ContDiff ℝ ∞ (deriv ramp) := (contDiff_infty_iff_deriv.mp ramp_props.1).2
  have h1' : HasDerivAt (deriv g) (deriv (deriv g) y) y :=
    (hg'.differentiable (by simp) y).hasDerivAt
  have h2 : HasDerivAt (deriv ramp) (deriv (deriv ramp) ((g y - k) / ε)) ((g y - k) / ε) :=
    (hr'.differentiable (by simp) _).hasDerivAt
  have h3 := (h2.comp y ((h1.sub_const k).div_const ε)).mul h1'
  refine h3.deriv.trans ?_
  simp only [comp_apply]
  ring

private theorem maxP_nonneg (g : ℝ → ℝ) (k : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 ≤ maxP g k ε y :=
  mul_nonneg hε.le (ramp_props.2.1 _)

private theorem maxP_zero {g : ℝ → ℝ} {k ε : ℝ} (hε : 0 < ε) {y : ℝ} (h : g y ≤ k) :
    maxP g k ε y = 0 := by
  rw [maxP, ramp_props.2.2.1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]

private theorem maxP_ge (g : ℝ → ℝ) (k : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    g y - k - ε ≤ maxP g k ε y := by
  have h := mul_le_mul_of_nonneg_left (ramp_props.2.2.2.1 ((g y - k) / ε)) hε.le
  have h2 : ε * ((g y - k) / ε - 1) = g y - k - ε := by field_simp
  rw [h2] at h
  exact h

private theorem maxP_le {g : ℝ → ℝ} {k ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : k ≤ g y) :
    maxP g k ε y ≤ g y - k := by
  have h := mul_le_mul_of_nonneg_left (ramp_props.2.2.2.2.1 ((g y - k) / ε)) hε.le
  rw [max_eq_left (div_nonneg (by linarith) hε.le)] at h
  have h2 : ε * ((g y - k) / ε) = g y - k := by field_simp
  rw [h2] at h
  exact h

private theorem maxP_energy {g : ℝ → ℝ} {h : ℝ} (h0 : 0 < h) (hg : IsLog h g) (k : ℝ) {ε : ℝ}
    (hε : 0 < ε) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ maxP g k ε y ∧ 0 ≤ deriv (deriv (maxP g k ε)) y ∧ |deriv (maxP g k ε) y| ≤ 1 / h := by
  obtain ⟨-, h1, h2⟩ := hg.2 y hy
  have hyh : 0 < y + h := by linarith [hy.1]
  refine ⟨maxP_nonneg g k hε y, ?_, ?_⟩
  · rw [maxP_deriv2 hg.1 k hε, h2]
    exact add_nonneg (mul_nonneg (ramp_props.2.2.2.2.2.2.2 _) (by positivity))
      (mul_nonneg (ramp_props.2.2.2.2.2.1 _) (by positivity))
  · rw [maxP_deriv hg.1 k hε]
    change |deriv ramp ((g y - k) / ε) * deriv g y| ≤ 1 / h
    rw [h1, abs_mul, abs_neg, abs_of_nonneg (ramp_props.2.2.2.2.2.1 _),
      abs_of_pos (by positivity : 0 < 1 / (y + h))]
    calc _ ≤ 1 * (1 / (y + h)) :=
          mul_le_mul_of_nonneg_right (ramp_props.2.2.2.2.2.2.1 _) (by positivity)
      _ ≤ 1 / h := by
          rw [one_mul]
          exact one_div_le_one_div_of_le h0 (by linarith [hy.1])

/-- Comparison of two truncations with a gap between the levels. -/
private theorem maxP_compare (g : ℝ → ℝ) {k₁ ε₁ k₂ ε₂ δ : ℝ} (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hδ : 0 < δ)
    (hk : k₁ + ε₁ + δ ≤ k₂) (y : ℝ) : 0 ≤ maxP g k₁ ε₁ y ∧ maxP g k₂ ε₂ y ≤ maxP g k₁ ε₁ y ∧
      (maxP g k₂ ε₂ y ≠ 0 → δ ≤ maxP g k₁ ε₁ y) := by
  have h3 := maxP_nonneg g k₁ h1 y
  rcases le_total (g y) k₂ with h | h
  · rw [maxP_zero h2 h]
    exact ⟨h3, h3, fun h => (h rfl).elim⟩
  · have h4 := maxP_ge g k₁ h1 y
    have h5 := maxP_le h2 h
    exact ⟨h3, by linarith, fun _ => by linarith⟩

private theorem max_prod (a b : ℝ) (Ω : Set (E n)) : (volume : Measure (ℝ × E n)).restrict
    (Ioo a b ×ˢ Ω) =
    (volume.restrict (Ioo a b)).prod (volume.restrict Ω) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

private theorem max_subset_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
    (h : s ⊆ t) :
    s ≤ᵐ[μ] t :=
  Eventually.of_forall fun _ hx => h hx

private theorem max_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ}
    {K : ℝ} (hf : AEStronglyMeasurable f μ) (hK : ∀ᵐ a ∂μ, |f a| ≤ K) {q : α → ℝ} {B : ℝ}
    (hq : AEStronglyMeasurable q μ) (hB : ∀ a, |q a| ≤ B) {R : ℝ → ℝ} (hR : Continuous R) :
    Integrable (fun a => q a * R (f a)) μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn hR.continuousOn
  refine Integrable.of_bound (hq.mul (hR.comp_aestronglyMeasurable hf)) (B * M) ?_
  filter_upwards [hK] with a ha
  rw [norm_mul]
  exact mul_le_mul (hB a) (hM _ (abs_le.mp ha)) (norm_nonneg _) ((abs_nonneg _).trans (hB a))

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (ae_cylMeasure_of_slices) in
private theorem max_bdd_cyl {τ K : ℝ} {u : ℝ → E n → ℝ}
    (hm : AEStronglyMeasurable (uncurry u) (cylMeasure τ Ω))
    (hK : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |u t x| ≤ K) :
    ∀ᵐ z ∂cylMeasure τ Ω, |u z.1 z.2| ≤ K :=
  ae_cylMeasure_of_slices (p := fun z => |u z.1 z.2| ≤ K)
    (nullMeasurableSet_le (continuous_abs.comp_aestronglyMeasurable hm).aemeasurable
      aemeasurable_const) fun t ht => hK t (Ioo_subset_Icc_self ht)

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (ae_cylMeasure_of_slices) in
private theorem max_unit_cyl {τ a b : ℝ} {u : ℝ → E n → ℝ} {U : Set (E n)} (hU : MeasurableSet U)
    (hm : AEStronglyMeasurable (uncurry u) (cylMeasure τ Ω))
    (hu : ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict Ω, x ∈ U → u t x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ z ∂cylMeasure τ Ω, z.1 ∈ Icc a b → z.2 ∈ U → u z.1 z.2 ∈ Icc (0 : ℝ) 1 := by
  refine ae_cylMeasure_of_slices
    (p := fun z => z.1 ∈ Icc a b → z.2 ∈ U → u z.1 z.2 ∈ Icc (0 : ℝ) 1) ?_ fun t _ => ?_
  · have h1 : NullMeasurableSet {z : ℝ × E n | z.1 ∈ Icc a b} (cylMeasure τ Ω) :=
      (measurable_fst measurableSet_Icc).nullMeasurableSet
    have h2 : NullMeasurableSet {z : ℝ × E n | z.2 ∈ U} (cylMeasure τ Ω) :=
      (measurable_snd hU).nullMeasurableSet
    have h3 : NullMeasurableSet {z : ℝ × E n | u z.1 z.2 ∈ Icc (0 : ℝ) 1} (cylMeasure τ Ω) :=
      hm.aemeasurable.nullMeasurable measurableSet_Icc
    convert h1.compl.union (h2.compl.union h3) using 1
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  · by_cases ht : t ∈ Icc a b
    · filter_upwards [hu t ht] with x hx _ using hx
    · exact ae_of_all _ fun x h => (ht h).elim

/-- The hypotheses shared by the steps of the iteration. -/
private structure MaxStep (Ω : Set (E n)) (u : ℝ → E n → ℝ) (x₀ : E n) (T₁ T r₁ d Cc δ : ℝ)
    (η : E n → ℝ) (V P : ℝ → ℝ) : Prop where
  hu : ∀ t ∈ Icc T₁ T, ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ r₁ → u t x ∈ Icc (0 : ℝ) 1
  hη : ContDiff ℝ ∞ η
  hηc : HasCompactSupport η
  hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1
  hηU : ∀ x, x ∉ ball x₀ r₁ → η x = 0 ∧ ∀ i, partialDeriv i η x = 0
  hηD : ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ Cc / d ^ 2
  hV : ContDiff ℝ ∞ V
  hP : ContDiff ℝ ∞ P
  hVP : ∀ y, 0 ≤ P y ∧ 0 ≤ V y ∧ P y ≤ V y ∧ (P y ≠ 0 → δ ≤ V y)
  hδ : 0 < δ

/-- The local `L²` norm of the truncation `V` of `u`. -/
private noncomputable def maxA (Ω : Set (E n)) (u : ℝ → E n → ℝ) (x₀ : E n) (V : ℝ → ℝ)
    (T₁ T r₁ : ℝ) : ℝ :=
  ∫ z in Ioo T₁ T ×ˢ Ω, (ball x₀ r₁).indicator (fun _ => (1 : ℝ)) z.2 * V (u z.1 z.2) ^ 2

private theorem max_chi_le (x₀ : E n) (r : ℝ) (x : E n) :
    |(ball x₀ r).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ ball x₀ r <;> simp [h]

private theorem max_chi_meas (x₀ : E n) (r : ℝ) :
    Measurable ((ball x₀ r).indicator fun _ => (1 : ℝ)) :=
  measurable_const.indicator measurableSet_ball

private theorem max_point1 {u : ℝ → E n → ℝ} {x₀ : E n} {T₁ T r₁ d Cc δ : ℝ} {η : E n → ℝ}
    {V P : ℝ → ℝ} (H : MaxStep Ω u x₀ T₁ T r₁ d Cc δ η V P) (x : E n) (y : ℝ) :
    η x ^ 2 * P y ^ 2 ≤ (ball x₀ r₁).indicator (fun _ => (1 : ℝ)) x * V y ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := H.hVP y
  by_cases hx : x ∈ ball x₀ r₁
  · rw [indicator_of_mem hx]
    exact mul_le_mul (pow_le_one₀ (H.hη1 x).1 (H.hη1 x).2) (pow_le_pow_left₀ h1 h3 2)
      (sq_nonneg _) zero_le_one
  · rw [indicator_of_notMem hx, (H.hηU x hx).1]
    simp

private theorem max_point2 {u : ℝ → E n → ℝ} {x₀ : E n} {T₁ T r₁ d Cc δ : ℝ} {η : E n → ℝ}
    {V P : ℝ → ℝ} (H : MaxStep Ω u x₀ T₁ T r₁ d Cc δ η V P) (x : E n) (y : ℝ) :
    (∑ i, partialDeriv i η x ^ 2) * P y ^ 2 ≤
      Cc / d ^ 2 * ((ball x₀ r₁).indicator (fun _ => (1 : ℝ)) x * V y ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := H.hVP y
  by_cases hx : x ∈ ball x₀ r₁
  · rw [indicator_of_mem hx, one_mul]
    exact mul_le_mul (H.hηD x) (pow_le_pow_left₀ h1 h3 2) (sq_nonneg _)
      ((Finset.sum_nonneg fun i _ => sq_nonneg _).trans (H.hηD x))
  · rw [indicator_of_notMem hx, Finset.sum_eq_zero fun i _ => by rw [(H.hηU x hx).2 i]; simp]
    simp

private theorem max_point3 {u : ℝ → E n → ℝ} {x₀ : E n} {T₁ T r₁ d Cc δ : ℝ} {η : E n → ℝ}
    {V P : ℝ → ℝ} (H : MaxStep Ω u x₀ T₁ T r₁ d Cc δ η V P) (x : E n) (y : ℝ) :
    η x ^ 2 * P y ≤ 1 / δ * ((ball x₀ r₁).indicator (fun _ => (1 : ℝ)) x * V y ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := H.hVP y
  have hδ := H.hδ
  by_cases hx : x ∈ ball x₀ r₁
  · rw [indicator_of_mem hx, one_mul]
    have h5 : P y ≤ 1 / δ * V y ^ 2 := by
      by_cases h0 : P y = 0
      · rw [h0]
        positivity
      · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]
        nlinarith [h4 h0]
    exact (mul_le_of_le_one_left h1 (pow_le_one₀ (H.hη1 x).1 (H.hη1 x).2)).trans h5
  · rw [indicator_of_notMem hx, (H.hηU x hx).1]
    simp

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (isFiniteMeasure_domain
  isFiniteMeasure_cylMeasure partialDeriv_continuous) in
/-- Energy bound of one step. -/
private theorem max_step_energy (hΩ : IsSmoothBoundedDomain Ω) {τ κ A F₀ K : ℝ} (hκ : 0 < κ)
    (hκA : κ ≤ A) {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ}
    {F : ℝ → E n → ℝ} (hS : Sol Ω τ κ A F₀ K u Du J F) {x₀ : E n}
    {T₁ T₂ T r₁ d Cc δ h r : ℝ} {η : E n → ℝ} {V P : ℝ → ℝ}
    (H : MaxStep Ω u x₀ T₁ T r₁ d Cc δ η V P) (h0 : 0 < h) (hr : 0 < r) (hFr : F₀ * r ^ 2 ≤ h)
    (hPe : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ P y ∧ 0 ≤ deriv (deriv P) y ∧ |deriv P y| ≤ 1 / h)
    (hT₁ : 0 ≤ T₁) (hT : T₁ < T₂) (hT₂ : T₂ ≤ T) (hτ : T ≤ τ) (t : ℝ) (ht : t ∈ Icc T₂ T) :
    (∫ x in Ω, η x ^ 2 * P (u t x) ^ 2) +
        κ * (∫ z in Ioo T₂ t ×ˢ Ω, η z.2 ^ 2 * ∑ i, (deriv P (u z.1 z.2) * Du i z.1 z.2) ^ 2) ≤
      maxA Ω u x₀ V T₁ T r₁ *
        (1 / (T₂ - T₁) + 4 * A ^ 2 * Cc / (κ * d ^ 2) + 2 / (δ * r ^ 2)) := by
  have := isFiniteMeasure_domain hΩ
  have := isFiniteMeasure_cylMeasure hΩ τ
  have hum : AEStronglyMeasurable (uncurry u) (cylMeasure τ Ω) :=
    hS.evol.l2h1.1.aestronglyMeasurable
  have hub := max_bdd_cyl hum hS.bdd
  let χ : E n → ℝ := (ball x₀ r₁).indicator fun _ => (1 : ℝ)
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ τ) :
      (volume : Measure (ℝ × E n)).restrict (Ioo a b ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo ha hb) subset_rfl) le_rfl
  have hVc : Continuous fun y => V y ^ 2 := H.hV.continuous.pow 2
  have hPc : Continuous fun y => P y ^ 2 := H.hP.continuous.pow 2
  have hηc : Continuous fun x => η x ^ 2 := H.hη.continuous.pow 2
  have hη1 (x : E n) : |η x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (H.hη1 x).1 (H.hη1 x).2
  have hDc : Continuous fun x => ∑ i, partialDeriv i η x ^ 2 :=
    continuous_finsetSum _ fun i _ => (partialDeriv_continuous H.hη i).pow 2
  have hD1 (x : E n) : |∑ i, partialDeriv i η x ^ 2| ≤ Cc / d ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact H.hηD x
  have iG : Integrable (fun z : ℝ × E n => χ z.2 * V (u z.1 z.2) ^ 2) (cylMeasure τ Ω) :=
    max_int hum hub ((max_chi_meas x₀ r₁).comp measurable_snd).aestronglyMeasurable
      (fun z => max_chi_le x₀ r₁ z.2) hVc
  have iN : Integrable (fun z : ℝ × E n => (∑ i, partialDeriv i η z.2 ^ 2) * P (u z.1 z.2) ^ 2)
      (cylMeasure τ Ω) :=
    max_int hum hub (hDc.comp continuous_snd).aestronglyMeasurable (fun z => hD1 z.2) hPc
  have iL : Integrable (fun z : ℝ × E n => η z.2 ^ 2 * P (u z.1 z.2)) (cylMeasure τ Ω) :=
    max_int hum hub (hηc.comp continuous_snd).aestronglyMeasurable (fun z => hη1 z.2)
      H.hP.continuous
  have iD : Integrable (fun z : ℝ × E n =>
      η z.2 ^ 2 * ∑ i, (deriv P (u z.1 z.2) * Du i z.1 z.2) ^ 2) (cylMeasure τ Ω) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (H.hP.continuous_deriv (by simp)).continuousOn
    have h1 (i : Fin n) : MemLp (fun z : ℝ × E n => deriv P (u z.1 z.2) * Du i z.1 z.2) 2
        (cylMeasure τ Ω) := by
      refine (hS.evol.l2h1.2.1 i).of_le_mul (c := M)
        (((H.hP.continuous_deriv (by simp)).comp_aestronglyMeasurable hum).mul
          (hS.evol.l2h1.2.1 i).aestronglyMeasurable) ?_
      filter_upwards [hub] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _ (abs_le.mp hz)) (norm_nonneg _)
    refine Integrable.bdd_mul (c := 1) (integrable_finsetSum _ fun i _ => (h1 i).integrable_sq)
      (hηc.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun z => hη1 z.2)
  -- choice of the starting time
  let f : ℝ → ℝ := fun s => ∫ x in Ω, χ x * V (u s x) ^ 2
  have hT0 : 0 ≤ T₂ := hT₁.trans hT.le
  have iG' : Integrable (fun z : ℝ × E n => χ z.2 * V (u z.1 z.2) ^ 2)
      ((volume.restrict (Ioo T₁ T)).prod (volume.restrict Ω)) := by
    rw [← max_prod]
    exact iG.mono_measure (hsub hT₁ hτ)
  have hfi : IntegrableOn f (Ioo T₁ T) := iG'.integral_prod_left
  have hfa : maxA Ω u x₀ V T₁ T r₁ = ∫ s in Ioo T₁ T, f s := by
    rw [maxA, max_prod]
    exact integral_prod _ iG'
  have hf0 (s : ℝ) : 0 ≤ f s := integral_nonneg fun x =>
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  have hm : 0 < T₂ - T₁ := sub_pos.mpr hT
  obtain ⟨s, hs, hsf⟩ : ∃ s ∈ Ioo T₁ T₂, f s ≤ 1 / (T₂ - T₁) * maxA Ω u x₀ V T₁ T r₁ := by
    obtain ⟨s, hs, hsf⟩ := exists_le_setAverage (μ := volume) (s := Ioo T₁ T₂) (f := f)
      (by simp [hT]) (by simp) (hfi.mono_set (Ioo_subset_Ioo_right hT₂))
    refine ⟨s, hs, hsf.trans ?_⟩
    rw [setAverage_eq, Real.volume_real_Ioo_of_le hT.le, smul_eq_mul, one_div, hfa]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hfi (ae_of_all _ hf0)
      (max_subset_ae (Ioo_subset_Ioo_right hT₂))) (inv_nonneg.mpr hm.le)
  have hs0 : 0 ≤ s := hT₁.trans hs.1.le
  have hst : s ≤ t := hs.2.le.trans ht.1
  have htτ : t ≤ τ := ht.2.trans hτ
  have hE := energy_sub hΩ hκ hκA hS H.hP hPe H.hη H.hηc H.hη1 H.hηU hs0 hst htτ
    fun q hq => H.hu q ⟨hs.1.le.trans hq.1, hq.2.trans ht.2⟩
  have hsm : s ∈ Icc 0 τ := ⟨hs0, hst.trans htτ⟩
  have husm : AEStronglyMeasurable (u s) (volume.restrict Ω) :=
    (hS.evol.cont.1 s hsm).aestronglyMeasurable
  have hX : (∫ x in Ω, η x ^ 2 * P (u s x) ^ 2) ≤ 1 / (T₂ - T₁) * maxA Ω u x₀ V T₁ T r₁ :=
    (integral_mono (max_int husm (hS.bdd s hsm) hηc.aestronglyMeasurable hη1 hPc)
      (max_int husm (hS.bdd s hsm) (max_chi_meas x₀ r₁).aestronglyMeasurable
        (max_chi_le x₀ r₁) hVc) fun x => max_point1 H x (u s x)).trans hsf
  have hcmp {R : ℝ × E n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hR : Integrable R (cylMeasure τ Ω))
      (hle : ∀ z, R z ≤ c * (χ z.2 * V (u z.1 z.2) ^ 2)) :
      (∫ z in Ioo s t ×ˢ Ω, R z) ≤ c * maxA Ω u x₀ V T₁ T r₁ := by
    rw [maxA, ← integral_const_mul]
    have hi := (iG.mono_measure (hsub hT₁ hτ)).const_mul c
    refine (integral_mono (hR.mono_measure (hsub hs0 htτ))
      ((iG.mono_measure (hsub hs0 htτ)).const_mul c) hle).trans ?_
    exact setIntegral_mono_set hi (ae_of_all _ fun z => mul_nonneg hc
      (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)))
      (max_subset_ae (prod_mono (Ioo_subset_Ioo hs.1.le ht.2) subset_rfl))
  have hCd : 0 ≤ Cc / d ^ 2 := (abs_nonneg _).trans (hD1 x₀)
  have hδ := H.hδ
  have hN := hcmp hCd iN fun z => max_point2 H z.2 (u z.1 z.2)
  have hL := hcmp (one_div_nonneg.mpr hδ.le) iL fun z => max_point3 H z.2 (u z.1 z.2)
  have hL0 : 0 ≤ ∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 * P (u z.1 z.2) :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (H.hVP _).1
  have hFh : 1 / h * F₀ ≤ 1 / r ^ 2 := by
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ h0 (by positivity)]
    linarith
  have hD : (∫ z in Ioo T₂ t ×ˢ Ω, η z.2 ^ 2 * ∑ i, (deriv P (u z.1 z.2) * Du i z.1 z.2) ^ 2) ≤
      ∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 * ∑ i, (deriv P (u z.1 z.2) * Du i z.1 z.2) ^ 2 :=
    setIntegral_mono_set (iD.mono_measure (hsub hs0 htτ)) (ae_of_all _ fun z =>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      (max_subset_ae (prod_mono (Ioo_subset_Ioo_left hs.2.le) subset_rfl))
  have hFL := (mul_le_mul_of_nonneg_right hFh hL0).trans
    (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1 / r ^ 2))
  have hNA := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 2 * A ^ 2 / κ)
  have hκD := mul_le_mul_of_nonneg_left hD hκ.le
  have hid : maxA Ω u x₀ V T₁ T r₁ *
      (1 / (T₂ - T₁) + 4 * A ^ 2 * Cc / (κ * d ^ 2) + 2 / (δ * r ^ 2)) =
      1 / (T₂ - T₁) * maxA Ω u x₀ V T₁ T r₁ +
      2 * (2 * A ^ 2 / κ * (Cc / d ^ 2 * maxA Ω u x₀ V T₁ T r₁)) +
      2 * (1 / r ^ 2 * (1 / δ * maxA Ω u x₀ V T₁ T r₁)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hid]
  linarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (abs_integral_mul_le) in
private theorem max_tendsto_pair {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}
    {f₀ φ : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hf₀ : MemLp f₀ 2 μ) (hφ : MemLp φ 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k - f₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f k x * φ x ∂μ) atTop (𝓝 (∫ x, f₀ x * φ x ∂μ)) := by
  have h0 : Tendsto (fun k => (eLpNorm (f k - f₀) 2 μ).toReal * (eLpNorm φ 2 μ).toReal) atTop
      (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).mul_const
      (eLpNorm φ 2 μ).toReal
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h0)
  rw [Real.dist_eq, ← integral_sub (f := fun x => f k x * φ x) (g := fun x => f₀ x * φ x)
    ((hf k).integrable_mul hφ) (hf₀.integrable_mul hφ)]
  simp only [← sub_mul]
  exact abs_integral_mul_le ((hf k).sub hf₀) hφ

private theorem max_partialDeriv_mul {η φ : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin n) (x : E n) : partialDeriv i (fun y => η y * φ y) x =
      partialDeriv i η x * φ x + η x * partialDeriv i φ x := by
  unfold partialDeriv
  rw [fderiv_fun_mul (hη.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- A truncation of a smooth function outside `[-K, K]`, with value `0` at `0`. -/
private theorem max_truncate {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (K : ℝ) : ∃ (Q : ℝ → ℝ) (C : ℝ≥0),
    ContDiff ℝ ∞ Q ∧ Q 0 = 0 ∧ (∀ s, ‖deriv Q s‖₊ ≤ C) ∧
      ∀ y, |y| ≤ K → Q y = P y - P 0 ∧ deriv Q y = deriv P y := by
  let θ : ContDiffBump (0 : ℝ) := ⟨|K| + 1, |K| + 2, by positivity, by linarith⟩
  have hc : HasCompactSupport fun y => θ y * P y := θ.hasCompactSupport.mul_right
  have hd : ContDiff ℝ ∞ fun y => θ y * P y := θ.contDiff.mul hP
  have hdc : Continuous (deriv fun y => θ y * P y) := hd.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hdc.bounded_above_of_compact_support hc.deriv
  have h1 {y : ℝ} (hy : |y| ≤ |K|) : θ y = 1 :=
    θ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      change _ ≤ |K| + 1
      linarith)
  refine ⟨fun y => θ y * P y - P 0, C.toNNReal, hd.sub contDiff_const, ?_, fun s => ?_,
    fun y hy => ⟨?_, ?_⟩⟩
  · simp [h1 (y := 0) (by simp)]
  · rw [deriv_sub_const, ← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC s).trans (Real.le_coe_toNNReal C)
  · simp [h1 (hy.trans (le_abs_self K))]
  · rw [deriv_sub_const]
    refine Filter.EventuallyEq.deriv_eq ?_
    have hb : ball (0 : ℝ) (|K| + 1) ∈ 𝓝 y := isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      linarith [le_abs_self K])
    filter_upwards [hb] with z hz
    rw [θ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (exists_smooth_comp
  test_admissible isFiniteMeasure_domain partialDeriv_continuous partialDeriv_compact) in
private theorem max_isH1_mul_comp (hΩ : IsSmoothBoundedDomain Ω) {v : E n → ℝ}
    {Dv : Fin n → E n → ℝ}
    (hv : IsH1 Ω v Dv) {K : ℝ} (hK : ∀ᵐ x ∂volume.restrict Ω, |v x| ≤ K) {P : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    IsH1 Ω (fun x => η x * P (v x)) fun i x =>
      partialDeriv i η x * P (v x) + η x * (deriv P (v x) * Dv i x) := by
  have := isFiniteMeasure_domain hΩ
  obtain ⟨Q, C, hQ, hQ0, hQC, hQP⟩ := max_truncate hP K
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_smooth_comp hΩ hv hQ hQ0 hQC
  have hLip : LipschitzWith C Q :=
    lipschitzWith_of_nnNorm_deriv_le (hQ.differentiable (by simp)) hQC
  have hQ' : Continuous (deriv Q) := hQ.continuous_deriv (by simp)
  have hQv : MemLp (fun x => Q (v x)) 2 (volume.restrict Ω) := hLip.comp_memLp hQ0 hv.1
  have hQD (i : Fin n) : MemLp (fun x => deriv Q (v x) * Dv i x) 2 (volume.restrict Ω) :=
    (hv.2 i).1.of_le_mul (c := C) ((hQ'.comp_aestronglyMeasurable hv.1.aestronglyMeasurable).mul
      (hv.2 i).1.aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQC (v x)) (norm_nonneg _))
  have hψL (k : ℕ) : MemLp (ψ k) 2 (volume.restrict Ω) := (test_admissible hΩ (hψ k).1 (hψ k).2).1.1
  have hψD (k : ℕ) (i : Fin n) : MemLp (partialDeriv i (ψ k)) 2 (volume.restrict Ω) :=
    ((test_admissible hΩ (hψ k).1 (hψ k).2).1.2 i).1
  have hweak (i : Fin n) : IsWeakPartialDerivOn Ω i (fun x => Q (v x))
      fun x => deriv Q (v x) * Dv i x := by
    intro φ hφ
    have hφL : MemLp φ 2 (volume.restrict Ω) := (test_admissible hΩ hφ.1 hφ.2.1).1.1
    have hφD : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
      ((test_admissible hΩ hφ.1 hφ.2.1).1.2 i).1
    refine tendsto_nhds_unique (max_tendsto_pair hψL hQv hφD hψ0) ?_
    have h2 := (max_tendsto_pair (hψD · i) (hQD i) hφL (hψ1 i)).neg
    refine h2.congr fun k => ?_
    exact (((test_admissible hΩ (hψ k).1 (hψ k).2).1.2 i).2 φ hφ).symm
  have hηH := (test_admissible hΩ hη hηc).1
  have hηb : ∃ B, ∀ x, ‖η x‖ ≤ B := hη.continuous.bounded_above_of_compact_support hηc
  have hηDb (i : Fin n) : ∃ B, ∀ x, ‖partialDeriv i η x‖ ≤ B :=
    (partialDeriv_continuous hη i).bounded_above_of_compact_support (partialDeriv_compact hηc i)
  have hbm {q f : E n → ℝ} (hq : Continuous q) (hb : ∃ B, ∀ x, ‖q x‖ ≤ B)
      (hf : MemLp f 2 (volume.restrict Ω)) : MemLp (fun x => q x * f x) 2 (volume.restrict Ω) := by
    obtain ⟨B, hB⟩ := hb
    exact hf.of_le_mul (c := B) (hq.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have he0 : (fun x => η x * P (v x)) =ᵐ[volume.restrict Ω]
      fun x => η x * Q (v x) + P 0 * η x := by
    filter_upwards [hK] with x hx
    rw [(hQP _ hx).1]
    ring
  have he1 (i : Fin n) : (fun x => partialDeriv i η x * P (v x) + η x * (deriv P (v x) * Dv i x))
      =ᵐ[volume.restrict Ω] fun x => partialDeriv i η x * Q (v x) +
        η x * (deriv Q (v x) * Dv i x) + P 0 * partialDeriv i η x := by
    filter_upwards [hK] with x hx
    rw [(hQP _ hx).1, (hQP _ hx).2]
    ring
  have hA := hbm hη.continuous hηb hQv
  have hB (i : Fin n) := hbm (partialDeriv_continuous hη i) (hηDb i) hQv
  have hD (i : Fin n) := hbm hη.continuous hηb (hQD i)
  refine ⟨(hA.add (hηH.1.const_mul (P 0))).ae_eq he0.symm, fun i =>
    ⟨(((hB i).add (hD i)).add ((hηH.2 i).1.const_mul (P 0))).ae_eq (he1 i).symm, fun φ hφ => ?_⟩⟩
  have hφL : MemLp φ 2 (volume.restrict Ω) := (test_admissible hΩ hφ.1 hφ.2.1).1.1
  have hφD : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
    ((test_admissible hΩ hφ.1 hφ.2.1).1.2 i).1
  have hηφ : IsTestFunctionOn Ω fun x => η x * φ x :=
    ⟨hη.mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_right).trans hφ.2.2⟩
  have h1 := hweak i _ hηφ
  have i1 : Integrable (fun x => partialDeriv i η x * Q (v x) * φ x) (volume.restrict Ω) :=
    (hB i).integrable_mul hφL
  have i2 : Integrable (fun x => η x * Q (v x) * partialDeriv i φ x) (volume.restrict Ω) :=
    hA.integrable_mul hφD
  have i3 : Integrable (fun x => η x * partialDeriv i φ x) (volume.restrict Ω) :=
    hηH.1.integrable_mul hφD
  have i4 : Integrable (fun x => partialDeriv i η x * φ x) (volume.restrict Ω) :=
    (hηH.2 i).1.integrable_mul hφL
  have h2 := (hηH.2 i).2 φ hφ
  have h3 : (∫ x in Ω, Q (v x) * partialDeriv i (fun y => η y * φ y) x) =
      (∫ x in Ω, partialDeriv i η x * Q (v x) * φ x) +
        ∫ x in Ω, η x * Q (v x) * partialDeriv i φ x := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [max_partialDeriv_mul hη hφ.1]
    ring
  rw [h3] at h1
  have h4 : (∫ x in Ω, η x * P (v x) * partialDeriv i φ x) =
      (∫ x in Ω, η x * Q (v x) * partialDeriv i φ x) +
        P 0 * ∫ x in Ω, η x * partialDeriv i φ x := by
    rw [← integral_const_mul, ← integral_add i2 (i3.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [he0] with x hx
    rw [hx]
    ring
  have h5 : (∫ x in Ω, (partialDeriv i η x * P (v x) + η x * (deriv P (v x) * Dv i x)) * φ x) =
      (∫ x in Ω, partialDeriv i η x * Q (v x) * φ x) +
        (∫ x in Ω, deriv Q (v x) * Dv i x * (η x * φ x)) +
        P 0 * ∫ x in Ω, partialDeriv i η x * φ x := by
    have hi : Integrable (fun x => deriv Q (v x) * Dv i x * (η x * φ x)) (volume.restrict Ω) :=
      ((hD i).integrable_mul hφL).congr (ae_of_all _ fun x => by
        simp only [Pi.mul_apply]
        ring)
    have i5 : Integrable (fun x => partialDeriv i η x * Q (v x) * φ x +
        deriv Q (v x) * Dv i x * (η x * φ x)) (volume.restrict Ω) := i1.add hi
    rw [← integral_const_mul, ← integral_add i1 hi, ← integral_add i5 (i4.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [he1 i] with x hx
    rw [hx]
    ring
  rw [h4, h5, h2]
  linarith

private theorem max_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  have key {p q : α → ℝ} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
      inner ℝ (hp.toLp p) (hq.toLp q) = ∫ x, p x * q x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp.coeFn_toLp, hq.coeFn_toLp] with x hx hy
    simp [hx, hy, mul_comm]
  rw [key hf hg, key hf hf, key hg hg] at h
  simpa only [sq] using h

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (isFiniteMeasure_domain
  isFiniteMeasure_cylMeasure partialDeriv_continuous memLp_slice cylMeasure_eq) in
/-- One step of the iteration. -/
private theorem max_step_nash (hΩ : IsSmoothBoundedDomain Ω) {τ κ A F₀ K : ℝ} (hκ : 0 < κ)
    (hκA : κ ≤ A) {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ}
    {F : ℝ → E n → ℝ} (hS : Sol Ω τ κ A F₀ K u Du J F) {CN ρ : ℝ} (hCN : 0 < CN) (hρ : 0 < ρ)
    (hN : ∀ (v : E n → ℝ) (Dv : Fin n → E n → ℝ), IsH1 Ω v Dv →
      ∫ x in Ω, v x ^ 2 ≤ CN * ρ ^ 2 * (∫ x in Ω, ∑ i, Dv i x ^ 2) +
        CN / ρ ^ n * (∫ x in Ω, |v x|) ^ 2) {x₀ : E n}
    {T₁ T₂ T r₁ r₂ d Cc δ E₀ : ℝ} {η : E n → ℝ} {V P : ℝ → ℝ}
    (H : MaxStep Ω u x₀ T₁ T r₁ d Cc δ η V P) (hr : ∀ x ∈ ball x₀ r₂, η x = 1)
    (hT₁ : 0 ≤ T₁) (hT : T₁ < T₂) (hT₂ : T₂ ≤ T) (hτ : T ≤ τ)
    (hE₀ : 4 * A ^ 2 * Cc / (κ * d ^ 2) * maxA Ω u x₀ V T₁ T r₁ ≤ E₀)
    (hE : ∀ t ∈ Icc T₂ T, (∫ x in Ω, η x ^ 2 * P (u t x) ^ 2) +
        κ * (∫ z in Ioo T₂ t ×ˢ Ω, η z.2 ^ 2 * ∑ i, (deriv P (u z.1 z.2) * Du i z.1 z.2) ^ 2) ≤
      E₀) :
    maxA Ω u x₀ P T₂ T r₂ ≤
      CN * E₀ * (3 * ρ ^ 2 / κ + maxA Ω u x₀ V T₁ T r₁ / (ρ ^ n * δ ^ 2)) := by
  have := isFiniteMeasure_domain hΩ
  have := isFiniteMeasure_cylMeasure hΩ τ
  have hum : AEStronglyMeasurable (uncurry u) (cylMeasure τ Ω) :=
    hS.evol.l2h1.1.aestronglyMeasurable
  have hub := max_bdd_cyl hum hS.bdd
  let χ : E n → ℝ := (ball x₀ r₁).indicator fun _ => (1 : ℝ)
  have hT0 : 0 ≤ T₂ := hT₁.trans hT.le
  let ν : Measure ℝ := volume.restrict (Ioo T₂ T)
  let μ : Measure (E n) := volume.restrict Ω
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ τ) :
      (volume : Measure (ℝ × E n)).restrict (Ioo a b ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo ha hb) subset_rfl) le_rfl
  have hsub' : ν.prod μ ≤ cylMeasure τ Ω := by
    rw [← max_prod]
    exact hsub hT0 hτ
  have hVc : Continuous fun y => V y ^ 2 := H.hV.continuous.pow 2
  have hPc : Continuous fun y => P y ^ 2 := H.hP.continuous.pow 2
  have hηc : Continuous fun x => η x ^ 2 := H.hη.continuous.pow 2
  have hη1 (x : E n) : |η x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (H.hη1 x).1 (H.hη1 x).2
  have hDc : Continuous fun x => ∑ i, partialDeriv i η x ^ 2 :=
    continuous_finsetSum _ fun i _ => (partialDeriv_continuous H.hη i).pow 2
  have hD1 (x : E n) : |∑ i, partialDeriv i η x ^ 2| ≤ Cc / d ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact H.hηD x
  let G : ℝ × E n → ℝ := fun z => χ z.2 * V (u z.1 z.2) ^ 2
  let N : ℝ × E n → ℝ := fun z => (∑ i, partialDeriv i η z.2 ^ 2) * P (u z.1 z.2) ^ 2
  let Q : ℝ × E n → ℝ := fun z => η z.2 ^ 2 * P (u z.1 z.2) ^ 2
  let D : ℝ × E n → ℝ := fun z => η z.2 ^ 2 * ∑ i, (deriv P (u z.1 z.2) * Du i z.1 z.2) ^ 2
  have iG : Integrable G (cylMeasure τ Ω) :=
    max_int hum hub ((max_chi_meas x₀ r₁).comp measurable_snd).aestronglyMeasurable
      (fun z => max_chi_le x₀ r₁ z.2) hVc
  have iN : Integrable N (cylMeasure τ Ω) :=
    max_int hum hub (hDc.comp continuous_snd).aestronglyMeasurable (fun z => hD1 z.2) hPc
  have iQ : Integrable Q (cylMeasure τ Ω) :=
    max_int hum hub (hηc.comp continuous_snd).aestronglyMeasurable (fun z => hη1 z.2) hPc
  have hPD (i : Fin n) : MemLp (fun z : ℝ × E n => deriv P (u z.1 z.2) * Du i z.1 z.2) 2
      (cylMeasure τ Ω) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      (H.hP.continuous_deriv (by simp)).continuousOn
    refine (hS.evol.l2h1.2.1 i).of_le_mul (c := M)
      (((H.hP.continuous_deriv (by simp)).comp_aestronglyMeasurable hum).mul
        (hS.evol.l2h1.2.1 i).aestronglyMeasurable) ?_
    filter_upwards [hub] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _ (abs_le.mp hz)) (norm_nonneg _)
  have iD : Integrable D (cylMeasure τ Ω) :=
    Integrable.bdd_mul (c := 1) (integrable_finsetSum _ fun i _ => (hPD i).integrable_sq)
      (hηc.comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun z => hη1 z.2)
  have hδ := H.hδ
  have hCd : 0 ≤ Cc / d ^ 2 := (abs_nonneg _).trans (hD1 x₀)
  have hχ0 (x : E n) : 0 ≤ χ x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hG0 (z : ℝ × E n) : 0 ≤ G z := mul_nonneg (hχ0 _) (sq_nonneg _)
  have hchi (x : E n) : χ x ^ 2 = χ x := by
    by_cases hx : x ∈ ball x₀ r₁ <;> simp [χ, hx]
  have hE0 : 0 ≤ E₀ := le_trans (by
    refine mul_nonneg ?_ (integral_nonneg hG0)
    have : 4 * A ^ 2 * Cc / (κ * d ^ 2) = 4 * A ^ 2 / κ * (Cc / d ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [this]
    positivity) hE₀
  -- the slices
  have hsl : ∀ᵐ t ∂ν, (∫ x, Q (t, x) ∂μ) ≤ CN * ρ ^ 2 * (2 * (∫ x, N (t, x) ∂μ) +
      2 * ∫ x, D (t, x) ∂μ) + CN / ρ ^ n * (E₀ / δ ^ 2 * ∫ x, G (t, x) ∂μ) := by
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), ∀ i, MemLp (fun x => Du i t x) 2 μ := by
      rw [ae_all_iff]
      intro i
      have := hS.evol.l2h1.2.1 i
      rw [cylMeasure_eq] at this
      exact memLp_slice this
    have h3 : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), ∀ i, MemLp (fun x => deriv P (u t x) * Du i t x) 2
        μ := by
      rw [ae_all_iff]
      intro i
      have := hPD i
      rw [cylMeasure_eq] at this
      exact memLp_slice this
    have h2 := (h1.and h3).and hS.evol.l2h1.2.2
    have h2' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hT0 hτ) h2
    filter_upwards [h2', ae_restrict_mem measurableSet_Ioo] with t ⟨⟨ht1, ht3⟩, ht2⟩ htm
    have htI : t ∈ Icc 0 τ := ⟨hT0.trans htm.1.le, htm.2.le.trans hτ⟩
    have hut := hS.evol.cont.1 t htI
    have hutm := hut.aestronglyMeasurable
    have hH1 : IsH1 Ω (u t) fun i => Du i t := ⟨hut, fun i => ⟨ht1 i, ht2 i⟩⟩
    have hv := max_isH1_mul_comp hΩ hH1 (hS.bdd t htI) H.hP H.hη H.hηc
    have h4 := hN _ _ hv
    have jQ : Integrable (fun x => η x ^ 2 * P (u t x) ^ 2) μ :=
      max_int hutm (hS.bdd t htI) hηc.aestronglyMeasurable hη1 hPc
    have jN : Integrable (fun x => (∑ i, partialDeriv i η x ^ 2) * P (u t x) ^ 2) μ :=
      max_int hutm (hS.bdd t htI) hDc.aestronglyMeasurable hD1 hPc
    have jD : Integrable (fun x => η x ^ 2 * ∑ i, (deriv P (u t x) * Du i t x) ^ 2) μ :=
      Integrable.bdd_mul (c := 1) (integrable_finsetSum _ fun i _ => (ht3 i).integrable_sq)
        hηc.aestronglyMeasurable (ae_of_all _ fun x => hη1 x)
    have h5 : (∫ x in Ω, (η x * P (u t x)) ^ 2) = ∫ x, Q (t, x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => mul_pow _ _ _)
    have h6 : (∫ x in Ω, ∑ i, (partialDeriv i η x * P (u t x) +
        η x * (deriv P (u t x) * Du i t x)) ^ 2) ≤
        2 * (∫ x, N (t, x) ∂μ) + 2 * ∫ x, D (t, x) ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (jN.const_mul 2) (jD.const_mul 2)]
      refine integral_mono (integrable_finsetSum _ fun i _ => (hv.2 i).1.integrable_sq)
        ((jN.const_mul 2).add (jD.const_mul 2)) fun x => ?_
      change _ ≤ 2 * ((∑ i, partialDeriv i η x ^ 2) * P (u t x) ^ 2) +
        2 * (η x ^ 2 * ∑ i, (deriv P (u t x) * Du i t x) ^ 2)
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (partialDeriv i η x * P (u t x) - η x * (deriv P (u t x) * Du i t x))]
    have hvL : MemLp (fun x => η x * P (u t x)) 2 μ := hv.1
    have hVm : MemLp (fun x => χ x * V (u t x)) 2 μ := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
        H.hV.continuous.continuousOn
      refine MemLp.of_bound ((max_chi_meas x₀ r₁).aestronglyMeasurable.mul
        (H.hV.continuous.comp_aestronglyMeasurable hutm)) (1 * M) ?_
      filter_upwards [hS.bdd t htI] with x hx
      rw [norm_mul]
      exact mul_le_mul (max_chi_le x₀ r₁ x) (hM _ (abs_le.mp hx)) (norm_nonneg _) zero_le_one
    have h7 : (∫ x in Ω, |η x * P (u t x)|) ≤
        1 / δ * ∫ x, η x * P (u t x) * (χ x * V (u t x)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hvL.integrable one_le_two).abs ((hvL.integrable_mul hVm).const_mul _)
        fun x => ?_
      change |η x * P (u t x)| ≤ 1 / δ * (η x * P (u t x) * (χ x * V (u t x)))
      obtain ⟨p1, p2, p3, p4⟩ := H.hVP (u t x)
      have hηx := (H.hη1 x).1
      by_cases hx : x ∈ ball x₀ r₁
      · have hχx : χ x = 1 := indicator_of_mem hx _
        rw [hχx, one_mul, abs_of_nonneg (mul_nonneg hηx p1), one_div, ← div_eq_inv_mul,
          le_div_iff₀ hδ]
        by_cases hp : P (u t x) = 0
        · simp [hp]
        · exact mul_le_mul_of_nonneg_left (p4 hp) (mul_nonneg hηx p1)
      · simp [(H.hηU x hx).1]
    have h8 : (∫ x in Ω, |η x * P (u t x)|) ^ 2 ≤ E₀ / δ ^ 2 * ∫ x, G (t, x) ∂μ := by
      have hcs := max_cs hvL hVm
      have hg : (∫ x, (χ x * V (u t x)) ^ 2 ∂μ) = ∫ x, G (t, x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => by
          change (χ x * V (u t x)) ^ 2 = χ x * V (u t x) ^ 2
          rw [mul_pow, hchi])
      have hq : (∫ x, (η x * P (u t x)) ^ 2 ∂μ) ≤ E₀ := by
        have h9 := hE t ⟨htm.1.le, htm.2.le⟩
        have h10 : 0 ≤ ∫ z in Ioo T₂ t ×ˢ Ω, D z := integral_nonneg fun z =>
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
        have h11 := mul_nonneg hκ.le h10
        refine le_trans (le_of_eq h5) ?_
        exact le_trans (le_add_of_nonneg_right h11) h9
      rw [hg] at hcs
      have hG1 : 0 ≤ ∫ x, G (t, x) ∂μ := integral_nonneg fun x => hG0 (t, x)
      calc (∫ x in Ω, |η x * P (u t x)|) ^ 2
          ≤ (1 / δ * ∫ x, η x * P (u t x) * (χ x * V (u t x)) ∂μ) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun x => abs_nonneg _) h7 2
        _ = 1 / δ ^ 2 * (∫ x, η x * P (u t x) * (χ x * V (u t x)) ∂μ) ^ 2 := by
            rw [mul_pow, div_pow, one_pow]
        _ ≤ 1 / δ ^ 2 * (E₀ * ∫ x, G (t, x) ∂μ) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hq hG1))
              (by positivity)
        _ = E₀ / δ ^ 2 * ∫ x, G (t, x) ∂μ := by ring
    rw [h5] at h4
    refine h4.trans (add_le_add (mul_le_mul_of_nonneg_left h6 (by positivity))
      (mul_le_mul_of_nonneg_left h8 (by positivity)))
  -- integration in time
  have kQ := iQ.mono_measure hsub'
  have kN := iN.mono_measure hsub'
  have kD := iD.mono_measure hsub'
  have kG := iG.mono_measure hsub'
  have hint : (∫ z, Q z ∂ν.prod μ) ≤ CN * ρ ^ 2 * (2 * (∫ z, N z ∂ν.prod μ) +
      2 * ∫ z, D z ∂ν.prod μ) + CN / ρ ^ n * (E₀ / δ ^ 2 * ∫ z, G z ∂ν.prod μ) := by
    rw [integral_prod _ kQ, integral_prod _ kN, integral_prod _ kD, integral_prod _ kG]
    have lN := kN.integral_prod_left
    have lD := kD.integral_prod_left
    have lG := kG.integral_prod_left
    have l1 : Integrable (fun t => 2 * (∫ x, N (t, x) ∂μ) + 2 * ∫ x, D (t, x) ∂μ) ν :=
      (lN.const_mul 2).add (lD.const_mul 2)
    refine (integral_mono_ae kQ.integral_prod_left ((l1.const_mul (CN * ρ ^ 2)).add
      ((lG.const_mul (E₀ / δ ^ 2)).const_mul (CN / ρ ^ n))) hsl).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (l1.const_mul (CN * ρ ^ 2))
      ((lG.const_mul (E₀ / δ ^ 2)).const_mul (CN / ρ ^ n)), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_add (lN.const_mul 2) (lD.const_mul 2), integral_const_mul,
      integral_const_mul]
  have hGa : (∫ z, G z ∂ν.prod μ) ≤ maxA Ω u x₀ V T₁ T r₁ := by
    rw [← max_prod]
    exact setIntegral_mono_set (iG.mono_measure (hsub hT₁ hτ)) (ae_of_all _ hG0)
      (max_subset_ae (prod_mono (Ioo_subset_Ioo_left hT.le) subset_rfl))
  have hNa : (∫ z, N z ∂ν.prod μ) ≤ Cc / d ^ 2 * maxA Ω u x₀ V T₁ T r₁ := by
    refine (integral_mono kN (kG.const_mul (Cc / d ^ 2)) fun z =>
      max_point2 H z.2 (u z.1 z.2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hGa hCd
  have hDa : κ * (∫ z, D z ∂ν.prod μ) ≤ E₀ := by
    have h1 := hE T ⟨hT₂, le_rfl⟩
    rw [max_prod] at h1
    refine le_trans (le_add_of_nonneg_left (integral_nonneg fun x => ?_)) h1
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hQa : maxA Ω u x₀ P T₂ T r₂ ≤ ∫ z, Q z ∂ν.prod μ := by
    rw [maxA, max_prod]
    refine integral_mono ((max_int hum hub
      ((max_chi_meas x₀ r₂).comp measurable_snd).aestronglyMeasurable
      (fun z => max_chi_le x₀ r₂ z.2) hPc).mono_measure hsub') kQ fun z => ?_
    change _ ≤ η z.2 ^ 2 * P (u z.1 z.2) ^ 2
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hz : z.2 ∈ ball x₀ r₂
    · rw [indicator_of_mem hz, hr _ hz, one_pow]
    · rw [indicator_of_notMem hz]
      exact sq_nonneg _
  have hNE : 4 * κ * (∫ z, N z ∂ν.prod μ) ≤ E₀ := by
    have ha : 0 ≤ maxA Ω u x₀ V T₁ T r₁ := integral_nonneg hG0
    have h1 : 4 * κ * (Cc / d ^ 2 * maxA Ω u x₀ V T₁ T r₁) ≤
        4 * A ^ 2 * Cc / (κ * d ^ 2) * maxA Ω u x₀ V T₁ T r₁ := by
      have h2 : κ ≤ A ^ 2 / κ := by
        rw [le_div_iff₀ hκ]
        nlinarith
      have h3 : 4 * A ^ 2 * Cc / (κ * d ^ 2) * maxA Ω u x₀ V T₁ T r₁ =
          4 * (A ^ 2 / κ) * (Cc / d ^ 2 * maxA Ω u x₀ V T₁ T r₁) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hCd ha)
    exact (mul_le_mul_of_nonneg_left hNa (by positivity)).trans (h1.trans hE₀)
  have hND : 2 * (∫ z, N z ∂ν.prod μ) + 2 * (∫ z, D z ∂ν.prod μ) ≤ 3 * E₀ / κ := by
    rw [le_div_iff₀ hκ]
    nlinarith
  refine hQa.trans (hint.trans ?_)
  have hfin : CN * E₀ * (3 * ρ ^ 2 / κ + maxA Ω u x₀ V T₁ T r₁ / (ρ ^ n * δ ^ 2)) =
      CN * ρ ^ 2 * (3 * E₀ / κ) + CN / ρ ^ n * (E₀ / δ ^ 2 * maxA Ω u x₀ V T₁ T r₁) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hfin]
  exact add_le_add (mul_le_mul_of_nonneg_left hND (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGa (by positivity)) (by positivity))

private theorem max_num_energy {A κ Cc r H x : ℝ} (hκ : 0 < κ) (hCc : 0 < Cc) (hr : 0 < r)
    (hH : 4 ≤ H)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    1 / (r ^ 2 * x / 4) + 4 * A ^ 2 * Cc / (κ * (r * x / 4) ^ 2) + 2 / (H * x / 4 * r ^ 2) ≤
      (6 + 64 * A ^ 2 * Cc / κ) / (x ^ 2 * r ^ 2) := by
  have h1 : 1 / (r ^ 2 * x / 4) = 4 * x / (x ^ 2 * r ^ 2) := by field_simp
  have h2 : 4 * A ^ 2 * Cc / (κ * (r * x / 4) ^ 2) =
      64 * A ^ 2 * Cc / κ / (x ^ 2 * r ^ 2) := by
    field_simp
    ring
  have hH0 : 0 < H := by linarith
  have h3 : 2 / (H * x / 4 * r ^ 2) = 8 / H * x / (x ^ 2 * r ^ 2) := by
    field_simp
    ring
  rw [h1, h2, h3, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h4 : 8 / H ≤ 2 := by
    rw [div_le_iff₀ hH0]
    linarith
  have h5 : 8 / H * x ≤ 2 * 1 := mul_le_mul h4 hx1 hx.le zero_le_two
  linarith

private theorem max_num_step {CN CE κ l α q r H x a : ℝ} {n : ℕ} (hCN : 0 < CN) (hCE : 0 < CE)
    (hκ : 0 < κ) (hl : 0 < l) (hr : 0 < r) (hH : 0 < H) (hx : 0 < x)
    (hl2 : 6 * CN * CE * l ^ 2 ≤ q * κ) (hα : 32 * CN * CE * α = q * l ^ n) (ha0 : 0 ≤ a)
    (ha : a ≤ α * x ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) :
    CN * (CE * a / (x ^ 2 * r ^ 2)) *
        (3 * (l * x * r) ^ 2 / κ + a / ((l * x * r) ^ n * (H * x / 4) ^ 2)) ≤ q * a := by
  have h1 : CN * (CE * a / (x ^ 2 * r ^ 2)) * (3 * (l * x * r) ^ 2 / κ) =
      a * (3 * CN * CE * l ^ 2 / κ) := by field_simp
  have h2 : CN * (CE * a / (x ^ 2 * r ^ 2)) * (a / ((l * x * r) ^ n * (H * x / 4) ^ 2)) =
      a * (16 * CN * CE * a / (l ^ n * (x ^ (n + 4) * (H ^ 2 * r ^ (n + 2))))) := by
    rw [mul_pow, mul_pow]
    field_simp
    ring
  have h3 : 3 * CN * CE * l ^ 2 / κ ≤ q / 2 := by
    rw [div_le_iff₀ hκ]
    linarith
  have h4 : 16 * CN * CE * a / (l ^ n * (x ^ (n + 4) * (H ^ 2 * r ^ (n + 2)))) ≤ q / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 16 * CN * CE)
    refine h5.trans (le_of_eq ?_)
    have h6 : 16 * CN * CE * (α * x ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) =
        32 * CN * CE * α / 2 * (x ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) := by ring
    rw [h6, hα]
    ring
  rw [mul_add, h1, h2, ← mul_add, mul_comm q a]
  exact mul_le_mul_of_nonneg_left (by linarith) ha0

private theorem max_setint {f : ℝ × E n → ℝ} (a b : ℝ) (Ω : Set (E n)) (x₀ : E n) (r : ℝ) :
    (∫ z in Ioo a b ×ˢ (Ω ∩ ball x₀ r), f z) =
      ∫ z in Ioo a b ×ˢ Ω, (ball x₀ r).indicator (fun _ => (1 : ℝ)) z.2 * f z := by
  have h1 : Ioo a b ×ˢ (Ω ∩ ball x₀ r) = (Ioo a b ×ˢ Ω) ∩ (Prod.snd ⁻¹' ball x₀ r) := by
    ext z
    simp only [mem_prod, mem_inter_iff, mem_preimage]
    tauto
  rw [h1, ← setIntegral_indicator (measurable_snd measurableSet_ball)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z.2 ∈ ball x₀ r
  · simp [indicator, hz]
  · simp [indicator, hz]

/-- The level `k + H (1 - 2⁻ʲ)`. -/
private noncomputable def maxK (k H : ℝ) (j : ℕ) : ℝ := k + H * (1 - (1 / 2) ^ j)

/-- The smoothing width of the `j`-th truncation. -/
private noncomputable def maxE (H : ℝ) (j : ℕ) : ℝ := if j = 0 then 1 else H * (1 / 2) ^ j / 4

/-- The radius `r / 2 + r 2⁻ʲ / 2`. -/
private noncomputable def maxR (r : ℝ) (j : ℕ) : ℝ := r / 2 + r * (1 / 2) ^ j / 2

/-- The initial time `t₁ + r² / 2 - r² 2⁻ʲ / 2`. -/
private noncomputable def maxT (t₁ r : ℝ) (j : ℕ) : ℝ :=
  t₁ + r ^ 2 / 2 - r ^ 2 * (1 / 2) ^ j / 2

private theorem maxE_pos {H : ℝ} (hH : 4 ≤ H) (j : ℕ) : 0 < maxE H j := by
  have : 0 < H := by linarith
  unfold maxE
  split_ifs
  · exact one_pos
  · positivity

private theorem maxE_le {H : ℝ} (hH : 4 ≤ H) (j : ℕ) : maxE H j ≤ H * (1 / 2) ^ j / 4 := by
  unfold maxE
  split_ifs with h
  · rw [h, pow_zero]
    linarith
  · exact le_rfl

private theorem max_half_pos (j : ℕ) : (0 : ℝ) < (1 / 2) ^ j := by positivity

private theorem max_half_le (j : ℕ) : ((1 : ℝ) / 2) ^ j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem maxK_gap {k H : ℝ} (hH : 4 ≤ H) (j : ℕ) :
    maxK k H j + maxE H j + H * (1 / 2) ^ j / 4 ≤ maxK k H (j + 1) := by
  have h := maxE_le hH j
  unfold maxK
  rw [pow_succ]
  linarith

private theorem maxK_le {k H : ℝ} (hH : 4 ≤ H) (j : ℕ) : maxK k H j + maxE H j ≤ k + H := by
  have h := maxE_le hH j
  have h1 := mul_pos (by linarith : 0 < H) (max_half_pos j)
  unfold maxK
  linarith

private theorem maxR_diff (r : ℝ) (j : ℕ) : maxR r j - maxR r (j + 1) = r * (1 / 2) ^ j / 4 := by
  unfold maxR
  rw [pow_succ]
  ring

private theorem maxT_diff (t₁ r : ℝ) (j : ℕ) :
    maxT t₁ r (j + 1) - maxT t₁ r j = r ^ 2 * (1 / 2) ^ j / 4 := by
  unfold maxT
  rw [pow_succ]
  ring

/-- One step of the iteration, with all the numbers inserted. -/
private theorem max_iterate (hΩ : IsSmoothBoundedDomain Ω) {τ κ A F₀ K : ℝ} (hκ : 0 < κ)
    (hκA : κ ≤ A) {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ}
    {F : ℝ → E n → ℝ} (hS : Sol Ω τ κ A F₀ K u Du J F) {g : ℝ → ℝ} {h : ℝ} (h0 : 0 < h)
    (hg : IsLog h g) {CN ρN : ℝ} (hCN : 0 < CN)
    (hN : ∀ ρ, 0 < ρ → ρ ≤ ρN → ∀ (v : E n → ℝ) (Dv : Fin n → E n → ℝ), IsH1 Ω v Dv →
      ∫ x in Ω, v x ^ 2 ≤ CN * ρ ^ 2 * (∫ x in Ω, ∑ i, Dv i x ^ 2) +
        CN / ρ ^ n * (∫ x in Ω, |v x|) ^ 2) {Cc : ℝ} (hCc : 0 < Cc)
    (hcut : ∀ (x₀ : E n) (r R : ℝ), 0 < r → r < R →
      ∃ η : E n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ ball x₀ r, η x = 1) ∧
        (∀ x, x ∉ ball x₀ R → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) ∧
        ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ Cc / (R - r) ^ 2)
    {l α q : ℝ} (hl : 0 < l) (hl1 : l ≤ 1)
    (hl2 : 6 * CN * (6 + 64 * A ^ 2 * Cc / κ) * l ^ 2 ≤ q * κ)
    (hα : 32 * CN * (6 + 64 * A ^ 2 * Cc / κ) * α = q * l ^ n)
    {x₀ : E n} {r t₁ k H : ℝ} (hr : 0 < r) (hrN : r ≤ ρN) (ht₁ : 0 ≤ t₁) (hτ : t₁ + r ^ 2 ≤ τ)
    (hFr : F₀ * r ^ 2 ≤ h) (hH : 4 ≤ H)
    (hu : ∀ t ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ r →
      u t x ∈ Icc (0 : ℝ) 1) (j : ℕ)
    (ha : maxA Ω u x₀ (maxP g (maxK k H j) (maxE H j)) (maxT t₁ r j) (t₁ + r ^ 2) (maxR r j) ≤
      α * ((1 / 2) ^ j) ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) :
    (∀ t ∈ Icc (t₁ + r ^ 2 / 2) (t₁ + r ^ 2),
      (∫ x in Ω, (ball x₀ (r / 2)).indicator (fun _ => (1 : ℝ)) x *
        maxP g (maxK k H (j + 1)) (maxE H (j + 1)) (u t x) ^ 2) ≤
      (6 + 64 * A ^ 2 * Cc / κ) * (α * ((1 / 2) ^ j) ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) /
        (((1 / 2) ^ j) ^ 2 * r ^ 2)) ∧
    maxA Ω u x₀ (maxP g (maxK k H (j + 1)) (maxE H (j + 1))) (maxT t₁ r (j + 1)) (t₁ + r ^ 2)
        (maxR r (j + 1)) ≤
      q * maxA Ω u x₀ (maxP g (maxK k H j) (maxE H j)) (maxT t₁ r j) (t₁ + r ^ 2) (maxR r j) := by
  have hH0 : 0 < H := by linarith
  have hx := max_half_pos j
  have hx1 := max_half_le j
  have hx' := max_half_pos (j + 1)
  have hd := maxR_diff r j
  have hTd := maxT_diff t₁ r j
  have hrj : 0 < maxR r (j + 1) := by
    unfold maxR
    positivity
  have hrx := mul_pos hr hx
  have hrlt : maxR r (j + 1) < maxR r j := by linarith
  have hrle : maxR r j ≤ r := by
    unfold maxR
    nlinarith
  have hr2 : r / 2 ≤ maxR r (j + 1) := by
    unfold maxR
    linarith [mul_pos hr hx']
  have hr2x : 0 < r ^ 2 * (1 / 2) ^ j := by positivity
  have hT1 : t₁ ≤ maxT t₁ r j := by
    unfold maxT
    nlinarith [sq_nonneg r]
  have hT2 : maxT t₁ r (j + 1) ≤ t₁ + r ^ 2 / 2 := by
    unfold maxT
    nlinarith [mul_pos (pow_pos hr 2) hx']
  have hTlt : maxT t₁ r j < maxT t₁ r (j + 1) := by linarith
  have hTT : maxT t₁ r (j + 1) ≤ t₁ + r ^ 2 := by linarith [sq_nonneg r]
  obtain ⟨η, h1, h2, h3, h4, h5, h6⟩ := hcut x₀ _ _ hrj hrlt
  have hδ : 0 < H * (1 / 2) ^ j / 4 := by positivity
  have H1 : MaxStep Ω u x₀ (maxT t₁ r j) (t₁ + r ^ 2) (maxR r j) (r * (1 / 2) ^ j / 4) Cc
      (H * (1 / 2) ^ j / 4) η (maxP g (maxK k H j) (maxE H j))
      (maxP g (maxK k H (j + 1)) (maxE H (j + 1))) :=
    { hu := fun t ht => (hu t ⟨hT1.trans ht.1, ht.2⟩).mono fun x hx hxb =>
        hx (ball_subset_ball hrle hxb)
      hη := h1
      hηc := h2
      hη1 := h3
      hηU := h5
      hηD := fun x => by
        rw [← hd]
        exact h6 x
      hV := maxP_contDiff hg.1 _ _
      hP := maxP_contDiff hg.1 _ _
      hVP := fun y => ⟨maxP_nonneg _ _ (maxE_pos hH _) _,
        maxP_compare g (maxE_pos hH _) (maxE_pos hH _) hδ (maxK_gap hH j) y⟩
      hδ := hδ }
  let a := maxA Ω u x₀ (maxP g (maxK k H j) (maxE H j)) (maxT t₁ r j) (t₁ + r ^ 2) (maxR r j)
  have ha0 : 0 ≤ a := integral_nonneg fun z =>
    mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  have hCE : 0 < 6 + 64 * A ^ 2 * Cc / κ := by positivity
  have hen := max_num_energy (A := A) hκ hCc hr hH hx hx1
  have hE (t : ℝ) (ht : t ∈ Icc (maxT t₁ r (j + 1)) (t₁ + r ^ 2)) :=
    (max_step_energy hΩ hκ hκA hS H1 h0 hr hFr (maxP_energy h0 hg _ (maxE_pos hH _))
      (ht₁.trans hT1) hTlt hTT hτ t ht).trans (b := a * _)
      ((mul_le_mul_of_nonneg_left (by rw [hTd]; exact hen) ha0).trans
        (le_of_eq (show a * ((6 + 64 * A ^ 2 * Cc / κ) / (((1 / 2) ^ j) ^ 2 * r ^ 2)) =
          (6 + 64 * A ^ 2 * Cc / κ) * a / (((1 / 2) ^ j) ^ 2 * r ^ 2) by ring)))
  constructor
  · intro t ht
    have ht' : t ∈ Icc (maxT t₁ r (j + 1)) (t₁ + r ^ 2) := ⟨hT2.trans ht.1, ht.2⟩
    have hE' := hE t ht'
    have hD0 : 0 ≤ κ * (∫ z in Ioo (maxT t₁ r (j + 1)) t ×ˢ Ω, η z.2 ^ 2 *
        ∑ i, (deriv (maxP g (maxK k H (j + 1)) (maxE H (j + 1))) (u z.1 z.2) *
          Du i z.1 z.2) ^ 2) :=
      mul_nonneg hκ.le (integral_nonneg fun z => mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _))
    have hQ := (le_add_of_nonneg_right hD0).trans hE'
    refine (?_ : _ ≤ ∫ x in Ω, η x ^ 2 *
      maxP g (maxK k H (j + 1)) (maxE H (j + 1)) (u t x) ^ 2).trans (hQ.trans ?_)
    · have hfin : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
      have htI : t ∈ Icc 0 τ :=
        ⟨(ht₁.trans (by linarith [sq_nonneg r])).trans ht.1, ht.2.trans hτ⟩
      have hum := (hS.evol.cont.1 t htI).aestronglyMeasurable
      have hPc : Continuous fun y => maxP g (maxK k H (j + 1)) (maxE H (j + 1)) y ^ 2 :=
        (maxP_contDiff hg.1 _ _).continuous.pow 2
      refine integral_mono (max_int hum (hS.bdd t htI)
        (max_chi_meas x₀ (r / 2)).aestronglyMeasurable (max_chi_le x₀ (r / 2)) hPc)
        (max_int hum (hS.bdd t htI) (h1.continuous.pow 2).aestronglyMeasurable (B := 1)
          (fun x => ?_) hPc) fun x => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (h3 x).1 (h3 x).2
      · by_cases hxb : x ∈ ball x₀ (r / 2)
        · rw [indicator_of_mem hxb, h4 _ (ball_subset_ball hr2 hxb), one_pow]
        · rw [indicator_of_notMem hxb]
          exact sq_nonneg _
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hCE.le) (by positivity)
  · have hlx : 0 < l * (1 / 2) ^ j * r := by positivity
    have hlN : l * (1 / 2) ^ j * r ≤ ρN := by
      have : l * (1 / 2) ^ j ≤ 1 :=
        (mul_le_mul hl1 hx1 hx.le zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_of_le_one_left hr.le this).trans hrN
    have hst := max_step_nash (T₂ := maxT t₁ r (j + 1)) (r₂ := maxR r (j + 1)) hΩ hκ hκA hS hCN hlx
      (hN _ hlx hlN) H1 h4 (ht₁.trans hT1) hTlt hTT hτ (by
        refine le_trans ?_ (le_of_eq (show a * ((6 + 64 * A ^ 2 * Cc / κ) /
          (((1 / 2) ^ j) ^ 2 * r ^ 2)) =
          (6 + 64 * A ^ 2 * Cc / κ) * a / (((1 / 2) ^ j) ^ 2 * r ^ 2) by ring))
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hen) ha0
        have p1 : 0 ≤ 1 / (r ^ 2 * (1 / 2) ^ j / 4) := by positivity
        have p2 : 0 ≤ 2 / (H * (1 / 2) ^ j / 4 * r ^ 2) := by positivity
        linarith) hE
    exact hst.trans (max_num_step hCN hCE hκ hl hr hH0 hx hl2 hα ha0 ha)

private theorem local_max (hΩ : IsSmoothBoundedDomain Ω) {κ A : ℝ} (hκ : 0 < κ) (hκA : κ ≤ A) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ (τ F₀ K h : ℝ) (u : ℝ → E n → ℝ)
      (Du J : Fin n → ℝ → E n → ℝ) (F : ℝ → E n → ℝ) (g : ℝ → ℝ), 0 < h → h ≤ 1 / 2 → 0 ≤ F₀ →
      Sol Ω τ κ A F₀ K u Du J F → IsLog h g → ∀ x₀ ∈ Ω, ∀ r, 0 < r → r ≤ ρ₀ → ∀ t₁, 0 ≤ t₁ →
      t₁ + r ^ 2 ≤ τ → F₀ * r ^ 2 ≤ h →
      (∀ t ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ r →
        u t x ∈ Icc (0 : ℝ) 1) →
      ∀ k, 0 ≤ k → ∀ I, 0 ≤ I →
      ∫ z in Ioo t₁ (t₁ + r ^ 2) ×ˢ (Ω ∩ ball x₀ r), ramp (g (u z.1 z.2) - k) ^ 2 ≤
        I ^ 2 * r ^ (n + 2) →
      ∀ t ∈ Icc (t₁ + r ^ 2 / 2) (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (r / 2) →
        g (u t x) ≤ k + C * (1 + I) := by
  obtain ⟨CN, ρN, hCN, hρN, hN⟩ := nash hΩ
  obtain ⟨Cc, hCc, hcut⟩ := exists_cutoff n
  let q : ℝ := (1 / 2) ^ (n + 4)
  have hq : 0 < q := by positivity
  let CE : ℝ := 6 + 64 * A ^ 2 * Cc / κ
  have hCE : 0 < CE := by positivity
  let l : ℝ := min 1 √(q * κ / (6 * CN * CE))
  have hl : 0 < l := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hl2 : 6 * CN * CE * l ^ 2 ≤ q * κ := by
    have h1 : l ^ 2 ≤ q * κ / (6 * CN * CE) := by
      have h2 := pow_le_pow_left₀ hl.le (min_le_right 1 √(q * κ / (6 * CN * CE))) 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  let α : ℝ := q * l ^ n / (32 * CN * CE)
  have hα0 : 0 < α := by positivity
  have hα : 32 * CN * CE * α = q * l ^ n := mul_div_cancel₀ _ (by positivity)
  let C : ℝ := 4 + 1 / √α
  have hsα : 0 < √α := Real.sqrt_pos.mpr hα0
  have hC : 0 < C := by positivity
  refine ⟨C, ρN, hC, hρN, ?_⟩
  intro τ F₀ K h u Du J F g h0 _ _ hS hg x₀ _ r hr hrN t₁ ht₁ hτ hFr hu k _ I hI hA0 t ht
  let H : ℝ := C * (1 + I)
  have hC4 : 4 ≤ C := le_add_of_nonneg_right (by positivity)
  have hH : 4 ≤ H := by
    change 4 ≤ C * (1 + I)
    nlinarith
  have hH0 : 0 < H := by linarith
  have hIH : I ^ 2 ≤ α * H ^ 2 := by
    have h1 : I ≤ √α * H := by
      have h2 : 1 ≤ √α * C := by
        change 1 ≤ √α * (4 + 1 / √α)
        rw [mul_add, mul_one_div_cancel hsα.ne']
        nlinarith
      calc I ≤ 1 + I := by linarith
        _ = 1 * (1 + I) := (one_mul _).symm
        _ ≤ √α * C * (1 + I) := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = √α * H := mul_assoc _ _ _
    have h2 := pow_le_pow_left₀ hI h1 2
    rwa [mul_pow, Real.sq_sqrt hα0.le] at h2
  let a : ℕ → ℝ := fun j =>
    maxA Ω u x₀ (maxP g (maxK k H j) (maxE H j)) (maxT t₁ r j) (t₁ + r ^ 2) (maxR r j)
  have hstep (j : ℕ) (ha : a j ≤ α * ((1 / 2) ^ j) ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) :=
    max_iterate (l := l) (α := α) (q := q) hΩ hκ hκA hS h0 hg hCN hN hCc hcut hl (min_le_left _ _)
      hl2 hα hr hrN ht₁ hτ hFr hH hu j ha
  have hall (j : ℕ) : a j ≤ α * ((1 / 2) ^ j) ^ (n + 4) * (H ^ 2 * r ^ (n + 2)) := by
    induction j with
    | zero =>
      have h1 : a 0 = ∫ z in Ioo t₁ (t₁ + r ^ 2) ×ˢ (Ω ∩ ball x₀ r),
          ramp (g (u z.1 z.2) - k) ^ 2 := by
        rw [max_setint]
        change maxA _ _ _ _ _ _ _ = _
        have h2 : maxT t₁ r 0 = t₁ := by
          unfold maxT
          rw [pow_zero]
          ring
        have h3 : maxR r 0 = r := by
          unfold maxR
          rw [pow_zero]
          ring
        rw [maxA, h2, h3]
        simp [maxP, maxK, maxE]
      rw [h1]
      refine hA0.trans ?_
      rw [pow_zero, one_pow, mul_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hIH (by positivity)
    | succ j ih =>
      refine (hstep j ih).2.trans ((mul_le_mul_of_nonneg_left ih hq.le).trans (le_of_eq ?_))
      change (1 / 2 : ℝ) ^ (n + 4) * (α * ((1 / 2) ^ j) ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) = _
      rw [pow_succ (1 / 2 : ℝ) j, mul_pow]
      ring
  -- the limit
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have htI : t ∈ Icc 0 τ := ⟨(ht₁.trans (by linarith [sq_nonneg r])).trans ht.1, ht.2.trans hτ⟩
  have hum := (hS.evol.cont.1 t htI).aestronglyMeasurable
  let W : ℝ → ℝ := fun y => max (g y - (k + H)) 0 ^ 2
  have hW : Continuous W :=
    ((hg.1.continuous.sub continuous_const).max continuous_const).pow 2
  let χ : E n → ℝ := (ball x₀ (r / 2)).indicator fun _ => (1 : ℝ)
  have hχ0 (x : E n) : 0 ≤ χ x := indicator_nonneg (fun _ _ => zero_le_one) x
  have iW : Integrable (fun x => χ x * W (u t x)) (volume.restrict Ω) :=
    max_int hum (hS.bdd t htI) (max_chi_meas x₀ (r / 2)).aestronglyMeasurable
      (max_chi_le x₀ (r / 2)) hW
  have hle (j : ℕ) : (∫ x in Ω, χ x * W (u t x)) ≤ CE * α * (H ^ 2 * r ^ n) * (1 / 2) ^ j := by
    have hx := max_half_pos j
    refine (integral_mono iW (max_int hum (hS.bdd t htI)
      (max_chi_meas x₀ (r / 2)).aestronglyMeasurable (max_chi_le x₀ (r / 2))
      ((maxP_contDiff hg.1 (maxK k H (j + 1)) (maxE H (j + 1))).continuous.pow 2)) fun x =>
        mul_le_mul_of_nonneg_left ?_ (hχ0 x)).trans (((hstep j (hall j)).1 t ht).trans ?_)
    · refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2
      · have h1 := maxP_ge g (maxK k H (j + 1)) (maxE_pos hH (j + 1)) (u t x)
        have h2 := maxK_le (k := k) hH (j + 1)
        linarith
      · exact maxP_nonneg _ _ (maxE_pos hH _) _
    · have h1 : CE * (α * ((1 / 2) ^ j) ^ (n + 4) * (H ^ 2 * r ^ (n + 2))) /
          (((1 / 2) ^ j) ^ 2 * r ^ 2) =
          CE * α * (H ^ 2 * r ^ n) * (1 / 2) ^ j * ((1 / 2) ^ j) ^ (n + 1) := by
        rw [div_eq_iff (by positivity)]
        ring
      refine (le_of_eq h1).trans (mul_le_of_le_one_right (by positivity) ?_)
      exact pow_le_one₀ hx.le (max_half_le j)
  have hlim : Tendsto (fun j : ℕ => CE * α * (H ^ 2 * r ^ n) * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (CE * α * (H ^ 2 * r ^ n))
  have hz : (∫ x in Ω, χ x * W (u t x)) = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) (integral_nonneg fun x =>
      mul_nonneg (hχ0 x) (sq_nonneg _))
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hχ0 x) (sq_nonneg _)) iW).mp hz
  filter_upwards [hae] with x hx hxb
  have h1 : χ x * W (u t x) = 0 := hx
  have h2 : χ x = 1 := indicator_of_mem hxb _
  rw [h2, one_mul] at h1
  have h3 : max (g (u t x) - (k + H)) 0 = 0 := by simpa [W] using h1
  have h4 := le_max_left (g (u t x) - (k + H)) 0
  rw [h3] at h4
  change _ ≤ k + H
  linarith

private theorem growth_exists_log {h : ℝ} (h0 : 0 < h) : ∃ g, IsLog h g ∧ HasCompactSupport g := by
  obtain ⟨g, hg, hg1⟩ := exists_isLog h0
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun y => χ y * g y, ⟨χ.contDiff.mul hg, fun y hy => ?_⟩, χ.hasCompactSupport.mul_right⟩
  have heq : (fun y => χ y * g y) =ᶠ[𝓝 y] g := by
    have hmem : y ∈ ball (1 / 2 : ℝ) 1 := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    filter_upwards [isOpen_ball.mem_nhds hmem] with z hz
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  rw [heq.deriv_eq, heq.deriv.deriv_eq]
  exact ⟨heq.eq_of_nhds.trans (hg1 y hy).1, (hg1 y hy).2⟩

private theorem growth_log_bounds {h : ℝ} {g : ℝ → ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2) (hg : IsLog h g)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ g y ∧ g y ≤ Real.log (1 / h) + 1 ∧ (1 / 2 ≤ y → g y ≤ 1) := by
  have hyh : 0 < y + h := by linarith [hy.1]
  rw [(hg.2 y hy).1]
  refine ⟨Real.log_nonneg ((one_le_div hyh).2 (by linarith [hy.2])), ?_, fun h2 => ?_⟩
  · have h3 : (1 + h) / (y + h) ≤ 1 / h * (1 + h) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_left (by linarith) h0 (by linarith [hy.1])
    refine (Real.log_le_log (div_pos (by linarith) hyh) h3).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + h by linarith)]
  · refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hyh)).trans ?_
    have : (1 + h) / (y + h) ≤ 2 := by
      rw [div_le_iff₀ hyh]
      linarith
    linarith

private theorem growth_vol_ball (x : E n) {R : ℝ} (hR : 0 < R) :
    volume.real (ball x R) = R ^ n * volume.real (ball (0 : E n) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def]

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (isFiniteMeasure_domain) in
private theorem growth_int_le (hΩ : IsSmoothBoundedDomain Ω) {f : E n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {x₀ : E n}
    {R : ℝ} (h0 : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x)
    (h1 : ∀ᵐ x ∂volume.restrict Ω, f x ≤ (ball x₀ R).indicator (fun _ => c) x) :
    ∫ x in Ω, f x ≤ c * volume.real (ball x₀ R) := by
  have := isFiniteMeasure_domain hΩ
  refine (integral_mono_of_nonneg h0 ((integrable_const c).indicator measurableSet_ball)
    h1).trans ?_
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_apply_le _ _)

private theorem growth_cyl_le (hΩ : IsSmoothBoundedDomain Ω) {f : E n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {x₀ : E n} {R s t : ℝ} (hst : s ≤ t) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ (ball x₀ R).indicator (fun _ => c) x) :
    ∫ z in Ioo s t ×ˢ Ω, f z.2 ≤ (t - s) * (c * volume.real (ball x₀ R)) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_fun_snd (μ := volume.restrict (Ioo s t)) (ν := volume.restrict Ω) f, smul_eq_mul]
  have h2 : (volume.restrict (Ioo s t)).real univ = t - s := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
  rw [h2]
  exact mul_le_mul_of_nonneg_left (growth_int_le hΩ hc (ae_of_all _ h0) (ae_of_all _ h1))
    (by linarith)

/-- The logarithmic energy inequality with a cutoff between `ball x₀ r` and `ball x₀ R`. -/
private theorem growth_energy {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hκ : 0 < κ)
    (hκA : κ ≤ A)
    {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} (hF₀ : 0 ≤ F₀)
    (hS : Sol Ω τ κ A F₀ K u Du J F) {g : ℝ → ℝ} {h : ℝ} (h0 : 0 < h) (hg : IsLog h g)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {x₀ : E n} {R Q ρ : ℝ} (hQ : 0 ≤ Q)
    (hηU : ∀ x, x ∉ ball x₀ R → η x = 0 ∧ ∀ i, partialDeriv i η x = 0)
    (hηQ : ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ Q / ρ ^ 2) (hρ : 0 < ρ) (hFρ : F₀ * ρ ^ 2 ≤ h)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) (hsρ : t ≤ s + ρ ^ 2)
    (hu : ∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ R → u r x ∈ Icc (0 : ℝ) 1) :
    (∫ x in Ω, η x ^ 2 * g (u t x)) +
        κ / 2 * (∫ z in Ioo s t ×ˢ Ω,
          η z.2 ^ 2 * ∑ i, (deriv g (u z.1 z.2) * Du i z.1 z.2) ^ 2) ≤
      (∫ x in Ω, η x ^ 2 * g (u s x)) +
        (2 * A ^ 2 / κ * Q + 1) * volume.real (ball x₀ R) := by
  have h1 := energy_log hΩ hκ hκA hS h0 hg hη hηc hη1 hηU hs hst ht hu
  have hV : 0 ≤ volume.real (ball x₀ R) := measureReal_nonneg
  have h2 := growth_cyl_le hΩ (f := fun x => ∑ i, partialDeriv i η x ^ 2) (c := Q / ρ ^ 2)
    (x₀ := x₀) (R := R) (by positivity) hst (fun x => by positivity) fun x => by
      by_cases hx : x ∈ ball x₀ R
      · rw [indicator_of_mem hx]
        exact hηQ x
      · rw [indicator_of_notMem hx, Finset.sum_eq_zero]
        intro i _
        rw [(hηU x hx).2 i]
        simp
  have h3 := growth_cyl_le hΩ (f := fun x => η x ^ 2) (c := 1)
    (x₀ := x₀) (R := R) zero_le_one hst (fun x => by positivity) fun x => by
      by_cases hx : x ∈ ball x₀ R
      · rw [indicator_of_mem hx]
        exact pow_le_one₀ (hη1 x).1 (hη1 x).2
      · rw [indicator_of_notMem hx, (hηU x hx).1]
        simp
  have h4 : (t - s) * (Q / ρ ^ 2 * volume.real (ball x₀ R)) ≤ Q * volume.real (ball x₀ R) := by
    calc (t - s) * (Q / ρ ^ 2 * volume.real (ball x₀ R))
        ≤ ρ ^ 2 * (Q / ρ ^ 2 * volume.real (ball x₀ R)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Q * volume.real (ball x₀ R) := by field_simp
  have h5 : 1 / h * F₀ * ((t - s) * (1 * volume.real (ball x₀ R))) ≤ volume.real (ball x₀ R) := by
    have h6 : F₀ * (t - s) ≤ h :=
      (mul_le_mul_of_nonneg_left (by linarith) hF₀).trans hFρ
    calc 1 / h * F₀ * ((t - s) * (1 * volume.real (ball x₀ R)))
        = F₀ * (t - s) / h * volume.real (ball x₀ R) := by ring
      _ ≤ 1 * volume.real (ball x₀ R) :=
          mul_le_mul_of_nonneg_right ((div_le_one h0).2 h6) hV
      _ = volume.real (ball x₀ R) := one_mul _
  have h7 := mul_le_mul_of_nonneg_left (h2.trans h4) (show 0 ≤ 2 * A ^ 2 / κ by positivity)
  have h8 := (mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / h * F₀ by positivity)).trans h5
  linarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (isFiniteMeasure_domain) in
private theorem growth_init (hΩ : IsSmoothBoundedDomain Ω) {v q : E n → ℝ} {L r R : ℝ} {x₀ : E n}
    (hL : 1 ≤ L) (hrR : r ≤ R) (hv : AEStronglyMeasurable v (volume.restrict Ω))
    (h0 : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ q x) (hq0 : ∀ x, x ∉ ball x₀ R → q x = 0)
    (hqL : ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ R → q x ≤ L)
    (hq1 : ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ R → 1 / 2 ≤ v x → q x ≤ 1)
    (hhalf : volume.real (Ω ∩ ball x₀ r) / 2 ≤
      (volume.restrict (Ω ∩ ball x₀ r)).real {x | 1 / 2 ≤ v x}) :
    ∫ x in Ω, q x ≤ L * (volume.real (ball x₀ R) - volume.real (ball x₀ r)) +
      (L / 2 + 1) * volume.real (Ω ∩ ball x₀ r) := by
  have := isFiniteMeasure_domain hΩ
  have hvm := hv.stronglyMeasurable_mk.measurable
  have hae := hv.ae_eq_mk
  let E' : Set (E n) := {x | 1 / 2 ≤ hv.mk v x}
  have hE' : MeasurableSet E' := measurableSet_le measurable_const hvm
  have hm : volume.real (Ω ∩ ball x₀ r) = (volume.restrict Ω).real (ball x₀ r) := by
    rw [measureReal_restrict_apply measurableSet_ball, inter_comm]
  have hhalf' : volume.real (Ω ∩ ball x₀ r) / 2 ≤ (volume.restrict Ω).real (ball x₀ r ∩ E') := by
    refine hhalf.trans (le_of_eq ?_)
    have h1 : (volume.restrict (Ω ∩ ball x₀ r)).real {x | 1 / 2 ≤ v x} =
        (volume.restrict (Ω ∩ ball x₀ r)).real E' := by
      refine measureReal_congr ?_
      have h2 := ae_mono (Measure.restrict_mono_set volume
        (inter_subset_left : Ω ∩ ball x₀ r ⊆ Ω)) hae
      filter_upwards [h2] with x hx
      change 1 / 2 ≤ v x ↔ 1 / 2 ≤ hv.mk v x
      rw [hx]
    rw [h1, measureReal_restrict_apply hE',
      measureReal_restrict_apply (measurableSet_ball.inter hE')]
    congr 1
    ext x
    simp only [mem_inter_iff]
    tauto
  have hsplit := measureReal_inter_add_sdiff (μ := volume.restrict Ω) (s := ball x₀ r) hE'
  have hdiff : (volume.restrict Ω).real (ball x₀ R \ ball x₀ r) ≤
      volume.real (ball x₀ R) - volume.real (ball x₀ r) := by
    rw [← measureReal_sdiff (ball_subset_ball hrR) measurableSet_ball measure_ball_lt_top.ne]
    exact ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
      (Measure.restrict_apply_le _ _)
  let b : E n → ℝ := fun x => (ball x₀ R \ ball x₀ r).indicator (fun _ => L) x +
    ((ball x₀ r \ E').indicator (fun _ => L) x + (ball x₀ r).indicator (fun _ => (1 : ℝ)) x)
  have hi1 : Integrable ((ball x₀ R \ ball x₀ r).indicator (fun _ => L)) (volume.restrict Ω) :=
    (integrable_const L).indicator (measurableSet_ball.diff measurableSet_ball)
  have hi2 : Integrable ((ball x₀ r \ E').indicator (fun _ => L)) (volume.restrict Ω) :=
    (integrable_const L).indicator (measurableSet_ball.diff hE')
  have hi3 : Integrable ((ball x₀ r).indicator (fun _ => (1 : ℝ))) (volume.restrict Ω) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_ball
  have hle : ∫ x in Ω, q x ≤ ∫ x in Ω, b x := by
    refine integral_mono_of_nonneg h0 (hi1.add (hi2.add hi3)) ?_
    filter_upwards [hqL, hq1, hae] with x hx1 hx2 hx3
    have hL0 : 0 ≤ L := by linarith
    by_cases hR : x ∈ ball x₀ R
    · by_cases hr : x ∈ ball x₀ r
      · by_cases hE : x ∈ E'
        · have h4 : q x ≤ 1 := hx2 hR (by rw [hx3]; exact hE)
          simpa [b, hR, hr, hE] using h4
        · have h4 := hx1 hR
          have h5 : b x = L + 1 := by simp [b, hR, hr, hE]
          linarith
      · simpa [b, hR, hr] using hx1 hR
    · have hr : x ∉ ball x₀ r := fun h => hR (ball_subset_ball hrR h)
      rw [hq0 x hR]
      simp [b, hR, hr]
  refine hle.trans ?_
  have hb : ∫ x in Ω, b x = (volume.restrict Ω).real (ball x₀ R \ ball x₀ r) * L +
      ((volume.restrict Ω).real (ball x₀ r \ E') * L + (volume.restrict Ω).real (ball x₀ r)) := by
    rw [integral_add (f := (ball x₀ R \ ball x₀ r).indicator (fun _ => L))
      (g := fun x => (ball x₀ r \ E').indicator (fun _ => L) x +
        (ball x₀ r).indicator (fun _ => (1 : ℝ)) x) hi1 (hi2.add hi3), integral_add hi2 hi3,
      integral_indicator_const _ (measurableSet_ball.diff measurableSet_ball),
      integral_indicator_const _ (measurableSet_ball.diff hE'),
      integral_indicator_const _ measurableSet_ball]
    simp
  rw [hb, hm]
  rw [hm] at hhalf'
  have h5 : (volume.restrict Ω).real (ball x₀ r \ E') ≤
      (volume.restrict Ω).real (ball x₀ r) / 2 := by linarith
  have h6 := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ L by linarith)
  have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ L by linarith)
  linarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (isFiniteMeasure_domain) in
private theorem growth_late (hΩ : IsSmoothBoundedDomain Ω) {v η : E n → ℝ} {g : ℝ → ℝ} {k B r R : ℝ}
    {x₀ : E n} (hk : 0 < k) (hv : AEStronglyMeasurable v (volume.restrict Ω))
    (hg : Continuous g) (hgc : HasCompactSupport g) (hη : Continuous η)
    (hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηr : ∀ x ∈ ball x₀ r, η x = 1)
    (hη0 : ∀ x, x ∉ ball x₀ R → η x = 0)
    (h0 : ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ R → 0 ≤ g (v x))
    (hB : ∫ x in Ω, η x ^ 2 * g (v x) ≤ B) :
    volume.real (Ω ∩ ball x₀ r) - B / k ≤
      (volume.restrict (Ω ∩ ball x₀ r)).real {x | g (v x) ≤ k} := by
  have := isFiniteMeasure_domain hΩ
  have hvm := hv.stronglyMeasurable_mk.measurable
  have hae := hv.ae_eq_mk
  let E' : Set (E n) := {x | g (hv.mk v x) ≤ k}
  have hE' : MeasurableSet E' := measurableSet_le (hg.measurable.comp hvm) measurable_const
  let q : E n → ℝ := fun x => η x ^ 2 * g (hv.mk v x)
  have hqm : Measurable q := (hη.measurable.pow_const 2).mul (hg.measurable.comp hvm)
  have hqB : ∫ x in Ω, q x ≤ B := by
    refine le_of_eq_of_le (integral_congr_ae ?_) hB
    filter_upwards [hae] with x hx
    simp only [q, hx]
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  have hqi : Integrable q (volume.restrict Ω) := by
    refine Integrable.of_bound hqm.aestronglyMeasurable M (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    calc η x ^ 2 * ‖g (hv.mk v x)‖ ≤ 1 * M :=
          mul_le_mul (pow_le_one₀ (hη1 x).1 (hη1 x).2) (hM _) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hq0 : 0 ≤ᵐ[volume.restrict Ω] q := by
    filter_upwards [h0, hae] with x hx1 hx2
    change 0 ≤ η x ^ 2 * g (hv.mk v x)
    by_cases hx : x ∈ ball x₀ R
    · rw [← hx2]
      exact mul_nonneg (by positivity) (hx1 hx)
    · rw [hη0 x hx]
      simp
  have hch := (mul_meas_ge_le_integral_of_nonneg hq0 hqi k).trans hqB
  have h1 : (volume.restrict (Ω ∩ ball x₀ r)).real {x | g (v x) ≤ k} =
      (volume.restrict Ω).real (ball x₀ r ∩ E') := by
    have h2 : (volume.restrict (Ω ∩ ball x₀ r)).real {x | g (v x) ≤ k} =
        (volume.restrict (Ω ∩ ball x₀ r)).real E' := by
      refine measureReal_congr ?_
      have h2 := ae_mono (Measure.restrict_mono_set volume
        (inter_subset_left : Ω ∩ ball x₀ r ⊆ Ω)) hae
      filter_upwards [h2] with x hx
      change g (v x) ≤ k ↔ g (hv.mk v x) ≤ k
      rw [hx]
    rw [h2, measureReal_restrict_apply hE',
      measureReal_restrict_apply (measurableSet_ball.inter hE')]
    congr 1
    ext x
    simp only [mem_inter_iff]
    tauto
  have hm : volume.real (Ω ∩ ball x₀ r) = (volume.restrict Ω).real (ball x₀ r) := by
    rw [measureReal_restrict_apply measurableSet_ball, inter_comm]
  have hsplit := measureReal_inter_add_sdiff (μ := volume.restrict Ω) (s := ball x₀ r) hE'
  have hsub : (volume.restrict Ω).real (ball x₀ r \ E') ≤
      (volume.restrict Ω).real {x | k ≤ q x} := by
    refine measureReal_mono fun x hx => ?_
    change k ≤ η x ^ 2 * g (hv.mk v x)
    rw [hηr x hx.1, one_pow, one_mul]
    exact (not_le.1 hx.2).le
  have h3 : (volume.restrict Ω).real (ball x₀ r \ E') ≤ B / k := by
    rw [le_div_iff₀ hk, mul_comm]
    exact (mul_le_mul_of_nonneg_left hsub hk.le).trans hch
  rw [h1, hm]
  linarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted (abs_integral_mul_le) in
private theorem growth_pair {f : ℕ → E n → ℝ} {a b : E n → ℝ}
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict Ω)) (ha : MemLp a 2 (volume.restrict Ω))
    (hb : MemLp b 2 (volume.restrict Ω))
    (h : Tendsto (fun k => eLpNorm (f k - a) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in Ω, f k x * b x) atTop (𝓝 (∫ x in Ω, a x * b x)) := by
  have h0 : Tendsto (fun k => (eLpNorm (f k - a) 2 (volume.restrict Ω)).toReal *
      (eLpNorm b 2 (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).mul_const
      (eLpNorm b 2 (volume.restrict Ω)).toReal
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h0)
  rw [Real.dist_eq, ← integral_sub (f := fun x => f k x * b x) (g := fun x => a x * b x)
    ((hf k).integrable_mul hb) (ha.integrable_mul hb)]
  simp only [← sub_mul]
  exact abs_integral_mul_le ((hf k).sub ha) hb

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (exists_smooth_comp test_admissible isFiniteMeasure_domain) in
private theorem growth_h1 (hΩ : IsSmoothBoundedDomain Ω) {v : E n → ℝ} {Dv : Fin n → E n → ℝ}
    (hv : IsH1 Ω v Dv) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ≥0}
    (hC : ∀ s, ‖deriv f s‖₊ ≤ C) :
    IsH1 Ω (fun x => f (v x)) fun i x => deriv f (v x) * Dv i x := by
  have := isFiniteMeasure_domain hΩ
  have hC' : ∀ s, ‖deriv (fun y => f y - f 0) s‖₊ ≤ C := fun s => by
    rw [deriv_sub_const]
    exact hC s
  obtain ⟨ψ, hψ, h0, h1⟩ := exists_smooth_comp hΩ hv (g := fun y => f y - f 0)
    (hf.sub contDiff_const) (sub_self _) hC'
  have hL : LipschitzWith C fun y => f y - f 0 :=
    lipschitzWith_of_nnNorm_deriv_le ((hf.sub contDiff_const).differentiable (by simp)) hC'
  have hm0 : MemLp (fun x => f (v x) - f 0) 2 (volume.restrict Ω) :=
    hL.comp_memLp (sub_self _) hv.1
  have hm1 (i : Fin n) : MemLp (fun x => deriv f (v x) * Dv i x) 2 (volume.restrict Ω) := by
    refine (hv.2 i).1.of_le_mul (c := C)
      (((hf.continuous_deriv (by simp)).comp_aestronglyMeasurable
        hv.1.aestronglyMeasurable).mul (hv.2 i).1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (v x)) (norm_nonneg _)
  refine ⟨?_, fun i => ⟨hm1 i, fun φ hφ => ?_⟩⟩
  · refine (hm0.add (memLp_const (f 0))).ae_eq (ae_of_all _ fun x => ?_)
    simp
  obtain ⟨hφ1, hφ2⟩ := test_admissible hΩ hφ.1 hφ.2.1
  have hd : MemLp (partialDeriv i φ) 2 (volume.restrict Ω) := (hφ1.2 i).1
  have hψ1 (k : ℕ) := (test_admissible hΩ (hψ k).1 (hψ k).2).1
  have hl1 := growth_pair (fun k => (hψ1 k).1) hm0 hd h0
  have hl2 := growth_pair (fun k => ((hψ1 k).2 i).1) (hm1 i) hφ1.1 (by
    simpa only [deriv_sub_const] using h1 i)
  have heq : ∫ x in Ω, (f (v x) - f 0) * partialDeriv i φ x =
      -∫ x in Ω, deriv f (v x) * Dv i x * φ x := by
    refine tendsto_nhds_unique hl1 (hl2.neg.congr fun k => ?_)
    exact (((hψ1 k).2 i).2 φ hφ).symm
  have hz : ∫ x in Ω, partialDeriv i φ x = 0 :=
    Domains.Biology.CancerGenomics.CahnHilliardDarcySolute.integral_partialDeriv_eq_zero hφ i
  have h7 : ∫ x in Ω, f (v x) * partialDeriv i φ x =
      (∫ x in Ω, (f (v x) - f 0) * partialDeriv i φ x) +
        ∫ x in Ω, f 0 * partialDeriv i φ x := by
    rw [← integral_add (f := fun x => (f (v x) - f 0) * partialDeriv i φ x)
      (g := fun x => f 0 * partialDeriv i φ x) (hm0.integrable_mul hd)
      ((hd.integrable (by norm_num)).const_mul _)]
    congr 1
    ext x
    ring
  rw [h7, integral_const_mul, hz, mul_zero, add_zero, heq]

/-- Step (a): the information at `t₁` propagates. -/
private theorem growth_measure {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hκ : 0 < κ)
    (hκA : κ ≤ A) {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hF₀ : 0 ≤ F₀) (hS : Sol Ω τ κ A F₀ K u Du J F) {g : ℝ → ℝ} {h : ℝ} (h0 : 0 < h)
    (hh : h ≤ 1 / 2) (hg : IsLog h g) (hgc : HasCompactSupport g) {Cc : ℝ} (hCc : 0 < Cc)
    (hcut : ∀ (x₀ : E n) (r R : ℝ), 0 < r → r < R →
      ∃ η : E n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ ball x₀ r, η x = 1) ∧
        (∀ x, x ∉ ball x₀ R → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) ∧
        ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ Cc / (R - r) ^ 2)
    {cV ε : ℝ} (hcV : 0 < cV) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεV : ((1 + ε) ^ n - 1) * volume.real (ball (0 : E n) 1) ≤ cV / 32)
    (hℓ : 49 + 32 * ((2 * A ^ 2 / κ * (Cc / ε ^ 2) + 1) *
      (2 ^ n * volume.real (ball (0 : E n) 1)) / cV) ≤ Real.log (1 / h))
    {x₀ : E n} {r t₁ : ℝ} (hr : 0 < r) (hV : cV * r ^ n ≤ volume.real (Ω ∩ ball x₀ r))
    (ht₁ : 0 ≤ t₁) (ht₂ : t₁ + r ^ 2 ≤ τ) (hFr : F₀ * r ^ 2 ≤ h)
    (hu : ∀ t ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (2 * r) →
      u t x ∈ Icc (0 : ℝ) 1)
    (hhalf : volume.real (Ω ∩ ball x₀ r) / 2 ≤
        (volume.restrict (Ω ∩ ball x₀ r)).real {x | 1 / 2 ≤ u t₁ x})
    {t : ℝ} (ht : t ∈ Icc t₁ (t₁ + r ^ 2)) :
    cV / 4 * r ^ n ≤ (volume.restrict (Ω ∩ ball x₀ r)).real
      {x | g (u t x) ≤ 3 / 4 * Real.log (1 / h)} := by
  let ℓ := Real.log (1 / h)
  let R := (1 + ε) * r
  let ϖ := volume.real (ball (0 : E n) 1)
  let m := volume.real (Ω ∩ ball x₀ r)
  let Q := Cc / ε ^ 2
  let D := (2 * A ^ 2 / κ * Q + 1) * (2 ^ n * ϖ)
  have hϖ : 0 ≤ ϖ := measureReal_nonneg
  have hD : 0 ≤ D := by positivity
  have hℓ' : 49 + 32 * (D / cV) ≤ ℓ := hℓ
  have hDc : 0 ≤ D / cV := by positivity
  have hrR : r < R := by simp only [R]; nlinarith
  have hR : 0 < R := hr.trans hrR
  have hR2 : R ≤ 2 * r := by simp only [R]; nlinarith
  have hrn : 0 < r ^ n := by positivity
  obtain ⟨η, hη, hηc, hη1, hηr, hηR, hηQ⟩ := hcut x₀ r R hr hrR
  have hηQ' : ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ Q / r ^ 2 := fun x => (hηQ x).trans_eq (by
    have h1 : R - r = ε * r := by
      simp only [R]
      ring
    rw [h1, mul_pow, ← div_div])
  have hum : ∀ t ∈ Icc t₁ (t₁ + r ^ 2), AEStronglyMeasurable (u t) (volume.restrict Ω) :=
    fun t ht => (hS.evol.cont.1 t ⟨ht₁.trans ht.1, ht.2.trans ht₂⟩).aestronglyMeasurable
  have hu' : ∀ t ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ R →
      u t x ∈ Icc (0 : ℝ) 1 := fun t ht => (hu t ht).mono fun x hx h =>
    hx (ball_subset_ball hR2 h)
  have hE := growth_energy hΩ hκ hκA hF₀ hS h0 hg hη hηc hη1 (Q := Q) (by positivity) hηR hηQ' hr
    hFr ht₁ ht.1 (ht.2.trans ht₂) ht.2 fun s hs => hu' s ⟨hs.1, hs.2.trans ht.2⟩
  have hpos : 0 ≤ κ / 2 * (∫ z in Ioo t₁ t ×ˢ Ω,
      η z.2 ^ 2 * ∑ i, (deriv g (u z.1 z.2) * Du i z.1 z.2) ^ 2) :=
    mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)
  have hr2 : 0 ≤ r ^ 2 := by positivity
  have hmem1 : t₁ ∈ Icc t₁ (t₁ + r ^ 2) := ⟨le_rfl, by linarith⟩
  have hsq (x : E n) : η x ^ 2 ≤ 1 := pow_le_one₀ (hη1 x).1 (hη1 x).2
  have hI := growth_init hΩ (q := fun x => η x ^ 2 * g (u t₁ x)) (L := ℓ + 1) (r := r) (R := R)
    (x₀ := x₀) (by linarith) hrR.le (hum t₁ hmem1) (by
      filter_upwards [hu' t₁ hmem1] with x hx
      by_cases hxR : x ∈ ball x₀ R
      · exact mul_nonneg (by positivity) (growth_log_bounds h0 hh hg (hx hxR)).1
      · rw [(hηR x hxR).1]
        simp) (fun x hx => by rw [(hηR x hx).1]; simp) (by
      filter_upwards [hu' t₁ hmem1] with x hx hxR
      have h3 := growth_log_bounds h0 hh hg (hx hxR)
      exact (mul_le_of_le_one_left h3.1 (hsq x)).trans h3.2.1) (by
      filter_upwards [hu' t₁ hmem1] with x hx hxR hx2
      have h3 := growth_log_bounds h0 hh hg (hx hxR)
      exact (mul_le_of_le_one_left h3.1 (hsq x)).trans (h3.2.2 hx2)) hhalf
  have hk : 0 < 3 / 4 * ℓ := by linarith
  have hL := growth_late hΩ hk (hum t ht) hg.1.continuous hgc hη.continuous hη1 hηr
    (fun x hx => (hηR x hx).1) (by
      filter_upwards [hu' t ht] with x hx hxR
      exact (growth_log_bounds h0 hh hg (hx hxR)).1) (B := (ℓ + 1) * (volume.real (ball x₀ R) -
        volume.real (ball x₀ r)) + ((ℓ + 1) / 2 + 1) * m + (2 * A ^ 2 / κ * Q + 1) *
          volume.real (ball x₀ R)) (by linarith)
  refine le_trans ?_ hL
  have hVR : volume.real (ball x₀ R) = (1 + ε) ^ n * r ^ n * ϖ := by
    rw [growth_vol_ball x₀ hR, mul_pow]
  have hVr : volume.real (ball x₀ r) = r ^ n * ϖ := growth_vol_ball x₀ hr
  have h4 : volume.real (ball x₀ R) - volume.real (ball x₀ r) ≤ m / 32 := by
    calc volume.real (ball x₀ R) - volume.real (ball x₀ r)
        = ((1 + ε) ^ n - 1) * ϖ * r ^ n := by rw [hVR, hVr]; ring
      _ ≤ cV / 32 * r ^ n := mul_le_mul_of_nonneg_right hεV hrn.le
      _ ≤ m / 32 := by linarith
  have h5 : (2 * A ^ 2 / κ * Q + 1) * volume.real (ball x₀ R) ≤ D / cV * m := by
    calc (2 * A ^ 2 / κ * Q + 1) * volume.real (ball x₀ R)
        ≤ (2 * A ^ 2 / κ * Q + 1) * (2 ^ n * r ^ n * ϖ) := by
          rw [hVR]
          gcongr
          linarith
      _ = D / cV * (cV * r ^ n) := by
          simp only [D]
          field_simp
      _ ≤ D / cV * m := mul_le_mul_of_nonneg_left hV hDc
  have hm0 : 0 ≤ m := measureReal_nonneg
  have h6 : ((ℓ + 1) * (volume.real (ball x₀ R) - volume.real (ball x₀ r)) +
      ((ℓ + 1) / 2 + 1) * m + (2 * A ^ 2 / κ * Q + 1) * volume.real (ball x₀ R)) /
        (3 / 4 * ℓ) ≤ 3 / 4 * m := by
    rw [div_le_iff₀ hk]
    have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ ℓ + 1 by linarith)
    have h8 := mul_le_mul_of_nonneg_right hℓ' hm0
    linarith
  have h9 : cV * r ^ n ≤ m := hV
  change cV / 4 * r ^ n ≤ m - _
  linarith

open WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
  (smoothDomain_isOpen memLp_slice cylMeasure_eq) in
/-- Steps (b), (c): the space-time integral of the truncated logarithm. -/
private theorem growth_space {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {u : ℝ → E n → ℝ}
    {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} (hS : Sol Ω τ κ A F₀ K u Du J F)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {k c Cp r ρ t₁ t₂ : ℝ}
    {x₀ : E n} (ht₁ : 0 ≤ t₁) (ht₂ : t₂ ≤ τ) (hCp : 0 ≤ Cp) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηr : ∀ x ∈ ball x₀ ρ, η x = 1)
    (hP : ∀ (v : E n → ℝ) (Dv : Fin n → E n → ℝ), IsH1 Ω v Dv →
      c ≤ (volume.restrict (Ω ∩ ball x₀ r)).real {x | v x = 0} →
      ∫ x in Ω ∩ ball x₀ r, v x ^ 2 ≤ Cp * ∫ x in Ω ∩ ball x₀ ρ, ∑ i, Dv i x ^ 2)
    (hm : ∀ t ∈ Icc t₁ t₂, c ≤ (volume.restrict (Ω ∩ ball x₀ r)).real {x | g (u t x) ≤ k}) :
    ∫ z in Ioo t₁ t₂ ×ˢ (Ω ∩ ball x₀ r), ramp (g (u z.1 z.2) - k) ^ 2 ≤
      Cp * ∫ z in Ioo t₁ t₂ ×ˢ Ω,
        η z.2 ^ 2 * ∑ i, (deriv g (u z.1 z.2) * Du i z.1 z.2) ^ 2 := by
  have ho : MeasurableSet Ω := (smoothDomain_isOpen hΩ).measurableSet
  have hfin : IsFiniteMeasure (volume.restrict (Ω ∩ ball x₀ r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
  obtain ⟨hr1, hr2, hr3, -, -, hr6, hr7, -⟩ := ramp_props
  have hg' : Continuous (deriv g) := hg.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hg'.bounded_above_of_compact_support hgc.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let f : ℝ → ℝ := fun y => ramp (g y - k)
  have hf : ContDiff ℝ ∞ f := hr1.comp (hg.sub contDiff_const)
  have hfd (y : ℝ) : deriv f y = deriv ramp (g y - k) * deriv g y := by
    have h1 : HasDerivAt (fun y => g y - k) (deriv g y) y :=
      ((hg.differentiable (by simp)) y).hasDerivAt.sub_const k
    have h2 : HasDerivAt ramp (deriv ramp (g y - k)) ((fun y => g y - k) y) :=
      ((hr1.differentiable (by simp)) (g y - k)).hasDerivAt
    exact (h2.comp y h1).deriv
  have hfg (y : ℝ) : |deriv f y| ≤ |deriv g y| := by
    rw [hfd, abs_mul, abs_of_nonneg (hr6 _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hr7 _)
  have hfC (y : ℝ) : ‖deriv f y‖₊ ≤ M.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0, Real.norm_eq_abs]
    exact (hfg y).trans (hM y)
  have hsub : Ioo t₁ t₂ ⊆ Ioo 0 τ := Ioo_subset_Ioo ht₁ ht₂
  let H : ℝ × E n → ℝ := fun z =>
    η z.2 ^ 2 * ∑ i, (deriv g (u z.1 z.2) * Du i z.1 z.2) ^ 2
  let G : ℝ × E n → ℝ := fun z => ramp (g (u z.1 z.2) - k) ^ 2
  have hH0 (z : ℝ × E n) : 0 ≤ H z := by positivity
  have hG0 (z : ℝ × E n) : 0 ≤ G z := by positivity
  obtain ⟨hL1, hL2, hL3⟩ := hS.evol.l2h1
  have hHi : IntegrableOn H (Ioo t₁ t₂ ×ˢ Ω) := by
    have h1 (i : Fin n) : MemLp (fun z : ℝ × E n => deriv g (u z.1 z.2) * Du i z.1 z.2) 2
        (cylMeasure τ Ω) := by
      refine (hL2 i).of_le_mul (c := M) ((hg'.comp_aestronglyMeasurable
        hL1.aestronglyMeasurable).mul (hL2 i).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    have h2 : Integrable (fun z : ℝ × E n => ∑ i, (deriv g (u z.1 z.2) * Du i z.1 z.2) ^ 2)
        (cylMeasure τ Ω) := integrable_finsetSum _ fun i _ => (h1 i).integrable_sq
    have h3 : Integrable H (cylMeasure τ Ω) := by
      refine h2.mono ((((hη.continuous.comp continuous_snd).pow 2).aestronglyMeasurable).mul
        h2.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ η z.2 ^ 2 by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hη1 _).1 (hη1 _).2)
    exact h3.mono_measure (Measure.restrict_mono_set volume (prod_mono hsub Subset.rfl))
  change ∫ z in Ioo t₁ t₂ ×ˢ (Ω ∩ ball x₀ r), G z ≤ Cp * ∫ z in Ioo t₁ t₂ ×ˢ Ω, H z
  by_cases hGi : IntegrableOn G (Ioo t₁ t₂ ×ˢ (Ω ∩ ball x₀ r))
  swap
  · rw [integral_undef hGi]
    exact mul_nonneg hCp (integral_nonneg hH0)
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), IsH1 Ω (u t) fun i => Du i t := by
    have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), IsH1 Ω (u t) fun i => Du i t := by
      have h2 : ∀ᵐ t ∂volume.restrict (Ioo 0 τ), ∀ i,
          MemLp (Du i t) 2 (volume.restrict Ω) := by
        rw [ae_all_iff]
        intro i
        have h3 := hL2 i
        rw [cylMeasure_eq] at h3
        exact memLp_slice h3
      filter_upwards [h2, hL3, ae_restrict_mem measurableSet_Ioo] with t h4 h5 h6
      exact ⟨hS.evol.cont.1 t (Ioo_subset_Icc_self h6), fun i => ⟨h4 i, h5 i⟩⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub h1
  rw [Measure.volume_eq_prod] at hGi hHi ⊢
  rw [setIntegral_prod _ hGi, setIntegral_prod _ hHi, ← integral_const_mul]
  rw [IntegrableOn, ← Measure.prod_restrict] at hGi hHi
  refine integral_mono_ae hGi.integral_prod_left (hHi.integral_prod_left.const_mul Cp) ?_
  filter_upwards [hslice, hHi.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
  have h4 := hP _ _ (growth_h1 hΩ h1 hf hfC) ((hm t (Ioo_subset_Icc_self h3)).trans
    (measureReal_mono fun x hx => hr3 _ (sub_nonpos.2 hx)))
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hCp)
  have h5 : IntegrableOn (fun x => H (t, x)) (Ω ∩ ball x₀ ρ) :=
    IntegrableOn.mono_set h2 inter_subset_left
  have h6 : ∫ x in Ω ∩ ball x₀ ρ, H (t, x) ≤ ∫ x in Ω, H (t, x) :=
    setIntegral_mono_set h2 (ae_of_all _ fun x => hH0 _) (Eventually.of_forall inter_subset_left)
  refine (integral_mono_of_nonneg (ae_of_all _ ?_) h5 ?_).trans h6
  · exact fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  · refine (ae_restrict_mem (ho.inter measurableSet_ball)).mono fun x hx => ?_
    simp only [H, hηr x hx.2, one_pow, one_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (hfg _)) (sq_nonneg _)

private theorem growth_exists_eps (n : ℕ) (V : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ((1 + ε) ^ n - 1) * V ≤ c := by
  have h1 : ContinuousAt (fun ε : ℝ => ((1 + ε) ^ n - 1) * V) 0 := by fun_prop
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, ((1 + ε) ^ n - 1) * V < c :=
    h1.eventually_lt_const (by simpa using hc)
  have h3 : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 := eventually_lt_nhds one_pos
  have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((1 + ε) ^ n - 1) * V < c ∧ ε < 1 :=
    (h2.and h3).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h5, h6⟩ := (h4.and eventually_mem_nhdsWithin).exists
  exact ⟨ε, h6, h5.2.le, h5.1.le⟩

/-- The space-time integral of the truncated logarithm is at most `C₃ (ℓ + 1) r ^ (n + 2)`. -/
private theorem growth_integral {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hκ : 0 < κ)
    (hκA : κ ≤ A) {u : ℝ → E n → ℝ} {Du J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ}
    (hF₀ : 0 ≤ F₀) (hS : Sol Ω τ κ A F₀ K u Du J F) {g : ℝ → ℝ} {h ℓ : ℝ} (h0 : 0 < h)
    (hh : h ≤ 1 / 2) (hg : IsLog h g) (hgc : HasCompactSupport g)
    (hlog : Real.log (1 / h) = ℓ) (hℓ : 0 < ℓ) {Cc CP ΛP c₀ : ℝ} (hCc : 0 < Cc) (hCP : 0 < CP)
    (hΛP : 1 ≤ ΛP) (hc₀ : 0 < c₀)
    (hcut : ∀ (x₀ : E n) (r R : ℝ), 0 < r → r < R →
      ∃ η : E n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ ball x₀ r, η x = 1) ∧
        (∀ x, x ∉ ball x₀ R → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) ∧
        ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ Cc / (R - r) ^ 2)
    {x₀ : E n} {r t₁ : ℝ} (hr : 0 < r)
    (hP : ∀ (v : E n → ℝ) (Dv : Fin n → E n → ℝ), IsH1 Ω v Dv →
      c₀ * r ^ n ≤ (volume.restrict (Ω ∩ ball x₀ r)).real {x | v x = 0} →
      ∫ x in Ω ∩ ball x₀ r, v x ^ 2 ≤
        CP / c₀ * r ^ 2 * ∫ x in Ω ∩ ball x₀ (ΛP * r), ∑ i, Dv i x ^ 2)
    (ht₁ : 0 ≤ t₁) (ht₂ : t₁ + r ^ 2 ≤ τ) (hFr : F₀ * r ^ 2 ≤ h)
    (hu : ∀ t ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (2 * ΛP * r) →
      u t x ∈ Icc (0 : ℝ) 1)
    (hmeas : ∀ t ∈ Icc t₁ (t₁ + r ^ 2), c₀ * r ^ n ≤
      (volume.restrict (Ω ∩ ball x₀ r)).real {x | g (u t x) ≤ 3 / 4 * ℓ}) :
    ∫ z in Ioo t₁ (t₁ + r ^ 2) ×ˢ (Ω ∩ ball x₀ r), ramp (g (u z.1 z.2) - 3 / 4 * ℓ) ^ 2 ≤
      CP / c₀ * (2 / κ) * ((2 * A ^ 2 / κ * Cc + 2) *
        ((2 * ΛP) ^ n * volume.real (ball (0 : E n) 1))) * (ℓ + 1) * r ^ (n + 2) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hrn : 0 < r ^ n := by positivity
  obtain ⟨η, hη, hηc, hη1, hηr, hηR, hηQ⟩ := hcut x₀ (ΛP * r) (2 * ΛP * r) (by positivity)
    (by nlinarith)
  have hηQ' : ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ Cc / r ^ 2 := fun x => (hηQ x).trans (by
    refine div_le_div_of_nonneg_left hCc.le hr2 ?_
    have h1 : 2 * ΛP * r - ΛP * r = ΛP * r := by ring
    rw [h1, mul_pow]
    exact le_mul_of_one_le_left hr2.le (one_le_pow₀ hΛP))
  have hE := growth_energy hΩ hκ hκA hF₀ hS h0 hg hη hηc hη1 hCc.le hηR hηQ' hr hFr ht₁
    (by linarith) ht₂ le_rfl hu
  have hsp := growth_space hΩ hS hg.1 hgc (k := 3 / 4 * ℓ) ht₁ ht₂
    (Cp := CP / c₀ * r ^ 2) (by positivity) hη hη1 hηr
    hP hmeas
  have hΛ0 : 0 < ΛP := by linarith
  let W := (2 * ΛP) ^ n * volume.real (ball (0 : E n) 1)
  let V := volume.real (ball x₀ (2 * ΛP * r))
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hVW : V = W * r ^ n := by
    simp only [V, W]
    rw [growth_vol_ball x₀ (by positivity), mul_pow (2 * ΛP) r n]
    ring
  let X := ∫ z in Ioo t₁ (t₁ + r ^ 2) ×ˢ Ω,
    η z.2 ^ 2 * ∑ i, (deriv g (u z.1 z.2) * Du i z.1 z.2) ^ 2
  have hsq (x : E n) : η x ^ 2 ≤ 1 := pow_le_one₀ (hη1 x).1 (hη1 x).2
  have hnn : ∀ s ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, 0 ≤ η x ^ 2 * g (u s x) :=
    fun s hs => (hu s hs).mono fun x hx => by
      by_cases hxR : x ∈ ball x₀ (2 * ΛP * r)
      · exact mul_nonneg (by positivity) (growth_log_bounds h0 hh hg (hx hxR)).1
      · rw [(hηR x hxR).1]
        simp
  have hmem1 : t₁ ∈ Icc t₁ (t₁ + r ^ 2) := ⟨le_rfl, by linarith⟩
  have hin := growth_int_le hΩ (c := ℓ + 1) (x₀ := x₀) (R := 2 * ΛP * r) (by linarith)
    (hnn t₁ hmem1) ((hu t₁ hmem1).mono fun x hx => by
      by_cases hxR : x ∈ ball x₀ (2 * ΛP * r)
      · have h3 := growth_log_bounds h0 hh hg (hx hxR)
        rw [indicator_of_mem hxR, ← hlog]
        exact (mul_le_of_le_one_left h3.1 (hsq x)).trans h3.2.1
      · rw [indicator_of_notMem hxR, (hηR x hxR).1]
        simp)
  have hend := integral_nonneg_of_ae (hnn (t₁ + r ^ 2) ⟨by linarith, le_rfl⟩)
  have hX : κ / 2 * X ≤ (ℓ + 1) * ((2 * A ^ 2 / κ * Cc + 2) * V) := by
    have h1 : κ / 2 * X ≤ (ℓ + 1) * V + (2 * A ^ 2 / κ * Cc + 1) * V := by
      simp only [X, V]
      linarith
    have h2 : 0 ≤ ℓ * ((2 * A ^ 2 / κ * Cc + 1) * V) := by positivity
    linarith
  have hX' : X ≤ 2 / κ * ((ℓ + 1) * ((2 * A ^ 2 / κ * Cc + 2) * V)) := by
    calc X = 2 / κ * (κ / 2 * X) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
  refine hsp.trans ((mul_le_mul_of_nonneg_left hX' (by positivity)).trans_eq ?_)
  rw [hVW]
  simp only [W]
  ring

private theorem growth_choose {a CM C₃ : ℝ} (ha : 0 ≤ a) (hC₃ : 0 < C₃) :
    ∃ h ℓ : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ Real.log (1 / h) = ℓ ∧ 0 < ℓ ∧ 49 + 32 * a ≤ ℓ ∧
      3 / 4 * ℓ + CM * (1 + √(C₃ * (ℓ + 1))) ≤ ℓ - 1 := by
  obtain ⟨ℓ, hℓ1, hℓ2⟩ : ∃ ℓ, 49 + 32 * a ≤ ℓ ∧ 8 * (2 + CM + 2 * CM ^ 2 * C₃) ≤ ℓ :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hℓ : 0 < ℓ := by linarith
  refine ⟨Real.exp (-ℓ), ℓ, Real.exp_pos _, ?_, ?_, hℓ, hℓ1, ?_⟩
  · rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp ℓ])
  · rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  · have hI2 : √(C₃ * (ℓ + 1)) ^ 2 = C₃ * (ℓ + 1) := Real.sq_sqrt (by positivity)
    generalize √(C₃ * (ℓ + 1)) = I at hI2 ⊢
    have h1 := sq_nonneg (I - 4 * C₃ * CM)
    have h2 : 0 ≤ C₃ * ((ℓ + 1) - 8 * (CM * I) + 16 * CM ^ 2 * C₃) := by
      calc 0 ≤ (I - 4 * C₃ * CM) ^ 2 := h1
        _ = I ^ 2 - 8 * C₃ * (CM * I) + 16 * CM ^ 2 * C₃ ^ 2 := by ring
        _ = C₃ * ((ℓ + 1) - 8 * (CM * I) + 16 * CM ^ 2 * C₃) := by rw [hI2]; ring
    have h3 := nonneg_of_mul_nonneg_right h2 hC₃
    linarith

private theorem growth_log_lower {h y : ℝ} {g : ℝ → ℝ} (h0 : 0 < h) (hg : IsLog h g)
    (hy : y ∈ Icc (0 : ℝ) 1) (h1 : g y ≤ Real.log (1 / h) - 1) : h ≤ y := by
  by_contra hlt
  rw [not_le] at hlt
  rw [(hg.2 _ hy).1] at h1
  have h3 : 0 < y + h := by linarith [hy.1]
  have h4 : 1 / h / 2 < (1 + h) / (y + h) := by
    rw [div_div, div_lt_div_iff₀ (by positivity) h3]
    nlinarith
  have h5 := Real.log_lt_log (by positivity) h4
  rw [Real.log_div (by positivity) two_ne_zero] at h5
  linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]

private theorem growth (hΩ : IsSmoothBoundedDomain Ω) {κ A : ℝ} (hκ : 0 < κ) (hκA : κ ≤ A) :
    ∃ h Λ ρ₀ : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ 1 ≤ Λ ∧ 0 < ρ₀ ∧ ∀ (τ F₀ K : ℝ) (u : ℝ → E n → ℝ)
      (Du J : Fin n → ℝ → E n → ℝ) (F : ℝ → E n → ℝ), 0 ≤ F₀ →
      Sol Ω τ κ A F₀ K u Du J F → ∀ x₀ ∈ Ω, ∀ r, 0 < r → r ≤ ρ₀ → ∀ t₁, 0 ≤ t₁ →
      t₁ + r ^ 2 ≤ τ → F₀ * r ^ 2 ≤ h →
      (∀ t ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (Λ * r) →
        u t x ∈ Icc (0 : ℝ) 1) →
      volume.real (Ω ∩ ball x₀ r) / 2 ≤
        (volume.restrict (Ω ∩ ball x₀ r)).real {x | 1 / 2 ≤ u t₁ x} →
      ∀ t ∈ Icc (t₁ + r ^ 2 / 2) (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (r / 2) →
        h ≤ u t x := by
  obtain ⟨CP, ΛP, ρP, hCP, hΛP, hρP, hP⟩ := poincare_vanish hΩ
  obtain ⟨CM, ρM, hCM, hρM, hM⟩ := local_max hΩ hκ hκA
  obtain ⟨cV, ρV, hcV, hρV, hV⟩ := volume_lower hΩ
  obtain ⟨Cc, hCc, hcut⟩ := exists_cutoff n
  obtain ⟨ε, hε, hε1, hεV⟩ := growth_exists_eps n (volume.real (ball (0 : E n) 1))
    (show 0 < cV / 32 by positivity)
  have hϖ : 0 < volume.real (ball (0 : E n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨a, ha'⟩ : ∃ a, a = (2 * A ^ 2 / κ * (Cc / ε ^ 2) + 1) *
      (2 ^ n * volume.real (ball (0 : E n) 1)) / cV := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃'⟩ : ∃ C₃, C₃ = CP / (cV / 4) * (2 / κ) * ((2 * A ^ 2 / κ * Cc + 2) *
      ((2 * ΛP) ^ n * volume.real (ball (0 : E n) 1))) := ⟨_, rfl⟩
  have ha : 0 ≤ a := by
    rw [ha']
    positivity
  have hΛ0 : 0 < ΛP := by linarith
  have hC₃ : 0 < C₃ := by
    rw [hC₃']
    positivity
  obtain ⟨h, ℓ, h0, hh, hlog, hℓ, hℓ1, hℓ2⟩ := growth_choose (CM := CM) ha hC₃
  rw [ha'] at hℓ1
  refine ⟨h, 2 * ΛP, min ρP (min ρM ρV), h0, hh, by linarith, by positivity, ?_⟩
  intro τ F₀ K u Du J F hF₀ hS x₀ hx₀ r hr hrρ t₁ ht₁ ht₂ hFr hu hhalf t ht
  have hrP : r ≤ ρP := hrρ.trans (min_le_left _ _)
  have hrM : r ≤ ρM := hrρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrV : r ≤ ρV := hrρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2 : 0 < r ^ 2 := by positivity
  have hrn : 0 < r ^ n := by positivity
  obtain ⟨g, hg, hgc⟩ := growth_exists_log h0
  have hu2 : ∀ t ∈ Icc t₁ (t₁ + r ^ 2), ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (2 * r) →
      u t x ∈ Icc (0 : ℝ) 1 := fun t ht => (hu t ht).mono fun x hx h =>
    hx (ball_subset_ball (by nlinarith) h)
  have hmeas := fun t ht => growth_measure (t := t) hΩ hκ hκA hF₀ hS h0 hh hg hgc hCc hcut hcV hε
    hε1 hεV (hℓ1.trans_eq hlog.symm) hr (hV x₀ hx₀ r hr hrV) ht₁ ht₂ hFr hu2 hhalf ht
  rw [hlog] at hmeas
  have hint := growth_integral hΩ hκ hκA hF₀ hS h0 hh hg hgc hlog hℓ hCc hCP hΛP
    (show 0 < cV / 4 by positivity) hcut hr
    (fun v Dv hv hc => hP x₀ hx₀ r hr hrP v Dv hv (cV / 4) (by positivity) hc) ht₁ ht₂ hFr hu hmeas
  rw [← hC₃', ← Real.sq_sqrt (show 0 ≤ C₃ * (ℓ + 1) by positivity)] at hint
  have hmax := hM τ F₀ K h u Du J F g h0 hh hF₀ hS hg x₀ hx₀ r hr hrM t₁ ht₁ ht₂ hFr
    (fun s hs => (hu s hs).mono fun x hx h => hx (ball_subset_ball (by nlinarith) h))
    (3 / 4 * ℓ) (by positivity) _ (Real.sqrt_nonneg _) hint t ht
  have hut := hu t ⟨by linarith [ht.1], ht.2⟩
  filter_upwards [hmax, hut] with x hx1 hx2 hx
  exact growth_log_lower h0 hg (hx2 (ball_subset_ball (by nlinarith) hx))
    ((hx1 hx).trans (hℓ2.trans_eq (by rw [hlog])))

private theorem reg_affine (hΩ : IsSmoothBoundedDomain Ω) {τ κ A F₀ K : ℝ} {Z : ℝ → E n → ℝ}
    {DZ J : Fin n → ℝ → E n → ℝ} {F : ℝ → E n → ℝ} (hS : Sol Ω τ κ A F₀ K Z DZ J F)
    (α β : ℝ) :
    Sol Ω τ κ A (|α| * F₀) (|α| * K + |β|) (fun t x => α * Z t x + β)
      (fun i t x => α * DZ i t x) (fun i t x => α * J i t x) (fun t x => α * F t x) := by
  refine ⟨hS.evol.affine hΩ α β, ?_, ?_, fun t ht => ?_⟩
  · filter_upwards [hS.flux] with z hz
    obtain ⟨a, h1, h2, h3⟩ := hz
    exact ⟨a, h1, h2, fun i => by rw [h3 i]; ring⟩
  · filter_upwards [hS.src] with z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · filter_upwards [hS.bdd t ht] with x hx
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private theorem reg_step (hΩ : IsSmoothBoundedDomain Ω) {κ A : ℝ} (hκ : 0 < κ) (hκA : κ ≤ A) :
    ∃ h Λ ρ₀ : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ 1 ≤ Λ ∧ 0 < ρ₀ ∧ ∀ (τ F₀ K : ℝ) (Z : ℝ → E n → ℝ)
      (DZ J : Fin n → ℝ → E n → ℝ) (F : ℝ → E n → ℝ), 0 ≤ F₀ →
      Sol Ω τ κ A F₀ K Z DZ J F → ∀ x₀ ∈ Ω, ∀ r, 0 < r → r ≤ ρ₀ → ∀ t₂, r ^ 2 ≤ t₂ →
      t₂ ≤ τ → ∀ m d : ℝ, 0 < d → F₀ * r ^ 2 ≤ h * d →
      (∀ t ∈ Icc (t₂ - r ^ 2) t₂, ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (Λ * r) →
        Z t x ∈ Icc m (m + d)) →
      ∃ m' : ℝ, ∀ t ∈ Icc (t₂ - r ^ 2 / 2) t₂, ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (r / 2) →
        Z t x ∈ Icc m' (m' + (1 - h) * d) := by
  obtain ⟨h, Λ, ρ₀, h0, h1, hΛ, hρ₀, hG⟩ := growth hΩ hκ hκA
  refine ⟨h, Λ, ρ₀, h0, h1, hΛ, hρ₀, ?_⟩
  intro τ F₀ K Z DZ J F hF₀ hS x₀ hx₀ r hr hrρ t₂ hrt ht₂ m d hd hF hZ
  have hr2 : 0 < r ^ 2 := by positivity
  have hsub : ball x₀ (r / 2) ⊆ ball x₀ (Λ * r) := ball_subset_ball (by nlinarith)
  have hsrc : d⁻¹ * F₀ * r ^ 2 ≤ h := by
    have : d⁻¹ * (F₀ * r ^ 2) ≤ d⁻¹ * (h * d) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    calc d⁻¹ * F₀ * r ^ 2 = d⁻¹ * (F₀ * r ^ 2) := by ring
      _ ≤ d⁻¹ * (h * d) := this
      _ = h := by field_simp
  have hsrc0 : 0 ≤ d⁻¹ * F₀ := by positivity
  have ht : t₂ - r ^ 2 + r ^ 2 = t₂ := by ring
  have ht' : t₂ - r ^ 2 + r ^ 2 / 2 = t₂ - r ^ 2 / 2 := by ring
  have hdi : |d⁻¹| = d⁻¹ := abs_of_pos (by positivity)
  have hdi' : |-d⁻¹| = d⁻¹ := by rw [abs_neg, hdi]
  -- the two normalizations of `Z`
  have hu {y : ℝ} : d⁻¹ * y + -(d⁻¹ * m) = (y - m) / d := by ring
  have hv {y : ℝ} : -d⁻¹ * y + d⁻¹ * (m + d) = (m + d - y) / d := by ring
  have hS1 := reg_affine hΩ hS d⁻¹ (-(d⁻¹ * m))
  have hS2 := reg_affine hΩ hS (-d⁻¹) (d⁻¹ * (m + d))
  rw [hdi] at hS1
  rw [hdi'] at hS2
  have hG1 := hG _ _ _ _ _ _ _ hsrc0 hS1 x₀ hx₀ r hr hrρ (t₂ - r ^ 2) (by linarith)
    (by linarith) hsrc
  have hG2 := hG _ _ _ _ _ _ _ hsrc0 hS2 x₀ hx₀ r hr hrρ (t₂ - r ^ 2) (by linarith)
    (by linarith) hsrc
  simp only [ht, ht', hu, hv] at hG1 hG2
  have hr1 : ∀ t ∈ Icc (t₂ - r ^ 2) t₂, ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (Λ * r) →
      (Z t x - m) / d ∈ Icc (0 : ℝ) 1 := fun t ht => by
    filter_upwards [hZ t ht] with x hx hxb
    have := hx hxb
    exact ⟨div_nonneg (by linarith [this.1]) hd.le,
      (div_le_one hd).mpr (by linarith [this.2])⟩
  have hr2' : ∀ t ∈ Icc (t₂ - r ^ 2) t₂, ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (Λ * r) →
      (m + d - Z t x) / d ∈ Icc (0 : ℝ) 1 := fun t ht => by
    filter_upwards [hZ t ht] with x hx hxb
    have := hx hxb
    exact ⟨div_nonneg (by linarith [this.2]) hd.le,
      (div_le_one hd).mpr (by linarith [this.1])⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ω ∩ ball x₀ r)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
  have hcov : volume.real (Ω ∩ ball x₀ r) ≤
      (volume.restrict (Ω ∩ ball x₀ r)).real {x | 1 / 2 ≤ (Z (t₂ - r ^ 2) x - m) / d} +
      (volume.restrict (Ω ∩ ball x₀ r)).real {x | 1 / 2 ≤ (m + d - Z (t₂ - r ^ 2) x) / d} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    have hun : {x | 1 / 2 ≤ (Z (t₂ - r ^ 2) x - m) / d} ∪
        {x | 1 / 2 ≤ (m + d - Z (t₂ - r ^ 2) x) / d} = univ := by
      refine eq_univ_of_forall fun x => ?_
      have hs : (Z (t₂ - r ^ 2) x - m) / d + (m + d - Z (t₂ - r ^ 2) x) / d = 1 := by
        field_simp
        ring
      rcases le_total (1 / 2) ((Z (t₂ - r ^ 2) x - m) / d) with hc | hc
      · exact Or.inl hc
      · exact Or.inr (by change 1 / 2 ≤ (m + d - Z (t₂ - r ^ 2) x) / d; linarith)
    rw [hun, measureReal_restrict_apply_univ]
  have hIcc : Icc (t₂ - r ^ 2 / 2) t₂ ⊆ Icc (t₂ - r ^ 2) t₂ :=
    Icc_subset_Icc_left (by linarith)
  rcases le_total (volume.real (Ω ∩ ball x₀ r) / 2) ((volume.restrict (Ω ∩ ball x₀ r)).real
    {x | 1 / 2 ≤ (Z (t₂ - r ^ 2) x - m) / d}) with hc | hc
  · refine ⟨m + h * d, fun t ht => ?_⟩
    filter_upwards [hG1 hr1 hc t ht, hZ t (hIcc ht)] with x hx hx' hxb
    have h2 := (le_div_iff₀ hd).mp (hx hxb)
    have h3 := hx' (hsub hxb)
    exact ⟨by linarith, by linarith [h3.2]⟩
  · refine ⟨m, fun t ht => ?_⟩
    filter_upwards [hG2 hr2' (by linarith) t ht, hZ t (hIcc ht)] with x hx hx' hxb
    have h2 := (le_div_iff₀ hd).mp (hx hxb)
    have h3 := hx' (hsub hxb)
    exact ⟨h3.1, by linarith⟩

private theorem regularity (hΩ : IsSmoothBoundedDomain Ω) {τ κ A F₀ K : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hκA : κ ≤ A) (hF₀ : 0 ≤ F₀) (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (Z : ℝ → E n → ℝ) (DZ J : Fin n → ℝ → E n → ℝ)
      (F : ℝ → E n → ℝ), Sol Ω τ κ A F₀ K Z DZ J F → ∀ s, 0 < s → s ≤ τ → ∀ x₀ ∈ Ω,
      ∃ z₀ : ℝ, ∀ t ∈ Icc s (min τ (s + θ ^ 2 * s)), ∀ᵐ x ∂volume.restrict Ω,
        x ∈ ball x₀ (2 * (θ * √s)) → |Z t x - z₀| ≤ ε := by
  obtain ⟨h, Λ, ρ₀, h0, h1, hΛ, hρ₀, hG⟩ := reg_step hΩ hκ hκA
  have hΛ0 : 0 < Λ := by linarith
  -- the initial scale `c * √s`
  obtain ⟨c, hc0, hc1, hcρ, hcF⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * √τ ≤ ρ₀ ∧
      F₀ * (c ^ 2 * τ) ≤ h * ε := by
    have hq : 0 < h * ε / (τ * (F₀ + 1)) := by positivity
    refine ⟨min (1 : ℝ) (min (ρ₀ / √τ) √(h * ε / (τ * (F₀ + 1)))), by positivity, min_le_left _ _,
      ?_, ?_⟩
    · exact (le_div_iff₀ (Real.sqrt_pos.mpr hτ)).mp ((min_le_right _ _).trans (min_le_left _ _))
    · have h2 : (min 1 (min (ρ₀ / √τ) √(h * ε / (τ * (F₀ + 1))))) ^ 2 ≤
          h * ε / (τ * (F₀ + 1)) := by
        refine le_trans (pow_le_pow_left₀ ?_ ((min_le_right _ _).trans (min_le_right _ _)) 2)
          (Real.sq_sqrt hq.le).le
        positivity
      calc F₀ * ((min 1 (min (ρ₀ / √τ) √(h * ε / (τ * (F₀ + 1))))) ^ 2 * τ)
          ≤ F₀ * (h * ε / (τ * (F₀ + 1)) * τ) := by gcongr
        _ = F₀ / (F₀ + 1) * (h * ε) := by field_simp
        _ ≤ 1 * (h * ε) := by
          gcongr
          exact (div_le_one (by positivity)).mpr (by linarith)
        _ = h * ε := one_mul _
  -- the ratio of consecutive scales
  obtain ⟨q, hq0, hq1, hqΛ⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ Λ * q ≤ 1 / 2 := by
    refine ⟨1 / (2 * Λ), by positivity, ?_, le_of_eq (by field_simp)⟩
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith)
  have hd0 : 0 < 2 * K + ε := by positivity
  -- the number of steps
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 - h) ^ N * (2 * K + ε) ≤ ε := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hd0) (show 1 - h < 1 by linarith)
    exact ⟨N, ((lt_div_iff₀ hd0).mp hN).le⟩
  have hqN : q ^ N ≤ 1 := pow_le_one₀ hq0.le (by linarith)
  refine ⟨q ^ N * c / 2, by positivity, by nlinarith [pow_pos hq0 N], ?_⟩
  intro Z DZ J F hS s hs hsτ x₀ hx₀
  let θ := q ^ N * c / 2
  let t₂ := min τ (s + θ ^ 2 * s)
  have hθ0 : 0 < θ := by positivity
  have hst₂ : s ≤ t₂ := le_min hsτ (by nlinarith [mul_nonneg (sq_nonneg θ) hs.le])
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hss : 0 < √s := Real.sqrt_pos.mpr hs
  have key (k : ℕ) : ∃ m : ℝ, ∀ t ∈ Icc (t₂ - (q ^ k * (c * √s)) ^ 2) t₂,
      ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (Λ * (q ^ k * (c * √s))) →
        Z t x ∈ Icc m (m + (1 - h) ^ k * (2 * K + ε)) := by
    have hrs (k : ℕ) : (q ^ k * (c * √s)) ^ 2 ≤ s := by
      have h2 : q ^ k * c ≤ 1 := by
        have h3 : q ^ k ≤ 1 := pow_le_one₀ hq0.le (by linarith)
        nlinarith [pow_pos hq0 k]
      calc (q ^ k * (c * √s)) ^ 2 = (q ^ k * c) ^ 2 * s := by
            linear_combination (q ^ k * c) ^ 2 * hsq
        _ ≤ 1 * s := by
          gcongr
          exact pow_le_one₀ (by positivity) h2
        _ = s := one_mul s
    induction k with
    | zero =>
      refine ⟨-K, fun t ht => ?_⟩
      have h3 := hrs 0
      filter_upwards [hS.bdd t ⟨by linarith [ht.1], ht.2.trans (min_le_left _ _)⟩] with x hx _
      have h4 := abs_le.mp hx
      rw [pow_zero, one_mul]
      exact ⟨h4.1, by linarith [h4.2]⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      have hr : 0 < q ^ k * (c * √s) := by positivity
      obtain ⟨m', hm'⟩ := hG τ F₀ K Z DZ J F hF₀ hS x₀ hx₀ (q ^ k * (c * √s)) hr (by
          calc q ^ k * (c * √s) ≤ 1 * (c * √τ) := by
                gcongr
                exact pow_le_one₀ hq0.le (by linarith)
            _ ≤ ρ₀ := by rwa [one_mul]) t₂ ((hrs k).trans hst₂) (min_le_left _ _) m
        ((1 - h) ^ k * (2 * K + ε)) (mul_pos (pow_pos (by linarith) k) hd0) (by
          have h5 : (q ^ k) ^ 2 ≤ (1 - h) ^ k := by
            rw [← pow_mul, mul_comm, pow_mul]
            exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
          have h6 : 0 ≤ (1 - h) ^ k := pow_nonneg (by linarith) k
          calc F₀ * (q ^ k * (c * √s)) ^ 2 = (q ^ k) ^ 2 * (F₀ * (c ^ 2 * s)) := by
                linear_combination F₀ * (q ^ k) ^ 2 * c ^ 2 * hsq
            _ ≤ (1 - h) ^ k * (F₀ * (c ^ 2 * τ)) := by gcongr
            _ ≤ (1 - h) ^ k * (h * (2 * K + ε)) := by
              refine mul_le_mul_of_nonneg_left (hcF.trans ?_) h6
              exact mul_le_mul_of_nonneg_left (by linarith) h0.le
            _ = h * ((1 - h) ^ k * (2 * K + ε)) := by ring) hm
      refine ⟨m', fun t ht => ?_⟩
      have h7 : (q ^ (k + 1) * (c * √s)) ^ 2 ≤ (q ^ k * (c * √s)) ^ 2 / 2 := by
        have h8 : (q ^ (k + 1) * (c * √s)) ^ 2 = q ^ 2 * (q ^ k * (c * √s)) ^ 2 := by ring
        rw [h8]
        nlinarith [sq_nonneg (q ^ k * (c * √s)), show q ^ 2 ≤ 1 / 2 by nlinarith]
      filter_upwards [hm' t ⟨by linarith [ht.1], ht.2⟩] with x hx hxb
      have h9 : Λ * (q ^ (k + 1) * (c * √s)) ≤ q ^ k * (c * √s) / 2 := by
        calc Λ * (q ^ (k + 1) * (c * √s)) = (Λ * q) * (q ^ k * (c * √s)) := by ring
          _ ≤ 1 / 2 * (q ^ k * (c * √s)) := by gcongr
          _ = q ^ k * (c * √s) / 2 := by ring
      have h10 := hx (ball_subset_ball h9 hxb)
      rwa [pow_succ', mul_assoc]
  obtain ⟨m, hm⟩ := key N
  refine ⟨m, fun t ht => ?_⟩
  have h2 : θ ^ 2 * s ≤ (q ^ N * (c * √s)) ^ 2 := by
    have h3 : (q ^ N * (c * √s)) ^ 2 = 4 * (θ ^ 2 * s) := by
      change (q ^ N * (c * √s)) ^ 2 = 4 * ((q ^ N * c / 2) ^ 2 * s)
      linear_combination (q ^ N * c) ^ 2 * hsq
    rw [h3]
    nlinarith [mul_nonneg (sq_nonneg θ) hs.le]
  have h4 : t₂ ≤ s + θ ^ 2 * s := min_le_right _ _
  filter_upwards [hm t ⟨by linarith [ht.1], ht.2⟩] with x hx hxb
  have h5 : 2 * (θ * √s) ≤ Λ * (q ^ N * (c * √s)) := by
    calc 2 * (θ * √s) = 1 * (q ^ N * (c * √s)) := by ring
      _ ≤ Λ * (q ^ N * (c * √s)) := by gcongr
  have h6 := hx (ball_subset_ball h5 hxb)
  rw [abs_le]
  exact ⟨by linarith [h6.1], by linarith [h6.2]⟩

private theorem cell_young {α B x y : ℝ} (hα : 0 < α) (h : y ^ 2 ≤ 4 * α * B) :
    -(x * y) ≤ α * x ^ 2 + B := by
  have h1 : 0 ≤ (2 * α * x + y) ^ 2 := sq_nonneg _
  have h2 : 4 * α * (-(x * y)) ≤ 4 * α * (α * x ^ 2 + B) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

private theorem cell_sq_le {a b c d : ℝ} (h1 : |a| ≤ c) (h2 : b ^ 2 ≤ d) :
    (a * b) ^ 2 ≤ c ^ 2 * d := by
  rw [mul_pow]
  have h3 : a ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul h3 h2 (sq_nonneg _) (sq_nonneg _)

/-- The first cross term of the pointwise dissipation inequality. -/
private theorem cell_cross1 {κ L Λ σ w G G'' E η p r c φ : ℝ} (hκ : 0 < κ)
    (hΛL : 32 * L ^ 2 ≤ κ ^ 2 * Λ) (hσ : 0 < σ) (hG : 0 < G) (hE : 0 ≤ E) (hG'' : 0 < G'')
    (hG4 : w ^ 2 * G'' ≤ 2 * σ * G + 2 * E) (hφ : 1 ≤ φ) (hφ2 : φ ≤ 2) (hη2 : 0 ≤ η ^ 2)
    (hη3 : η ^ 2 ≤ 1) (hc2 : c ^ 2 ≤ L ^ 2 * w ^ 2) :
    -(c * φ * G'' * p * r * η ^ 2) ≤ κ / 4 * G'' * p ^ 2 * η ^ 2 +
      κ / 4 * Λ * σ * G * r ^ 2 * η ^ 2 + 8 * L ^ 2 / κ * (E * r ^ 2) := by
  have t2 : -(p * (c * φ * r)) ≤ κ / 4 * p ^ 2 + 4 * L ^ 2 / κ * (w ^ 2 * r ^ 2) := by
    refine cell_young (by positivity) ?_
    have h : c ^ 2 * φ ^ 2 ≤ L ^ 2 * w ^ 2 * 4 :=
      mul_le_mul hc2 (by nlinarith) (by positivity) (by positivity)
    calc (c * φ * r) ^ 2 = c ^ 2 * φ ^ 2 * r ^ 2 := by ring
      _ ≤ L ^ 2 * w ^ 2 * 4 * r ^ 2 := by gcongr
      _ = 4 * (κ / 4) * (4 * L ^ 2 / κ * (w ^ 2 * r ^ 2)) := by field_simp
  have h3 := mul_le_mul_of_nonneg_right t2 (mul_nonneg hG''.le hη2)
  have h4 : 4 * L ^ 2 / κ * (w ^ 2 * r ^ 2) * (G'' * η ^ 2) ≤
      4 * L ^ 2 / κ * r ^ 2 * η ^ 2 * (2 * σ * G + 2 * E) := by
    calc 4 * L ^ 2 / κ * (w ^ 2 * r ^ 2) * (G'' * η ^ 2) =
        4 * L ^ 2 / κ * r ^ 2 * η ^ 2 * (w ^ 2 * G'') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG4 (by positivity)
  have h5 : 8 * L ^ 2 / κ ≤ κ / 4 * Λ := by
    rw [div_le_iff₀ hκ]
    nlinarith
  have h6 : 8 * L ^ 2 / κ * (σ * G * r ^ 2 * η ^ 2) ≤ κ / 4 * Λ * (σ * G * r ^ 2 * η ^ 2) :=
    mul_le_mul_of_nonneg_right h5 (by positivity)
  have h7 : 8 * L ^ 2 / κ * (E * r ^ 2) * η ^ 2 ≤ 8 * L ^ 2 / κ * (E * r ^ 2) * 1 :=
    mul_le_mul_of_nonneg_left hη3 (by positivity)
  have h8 : 4 * L ^ 2 / κ * r ^ 2 * η ^ 2 * (2 * σ * G + 2 * E) =
      8 * L ^ 2 / κ * (σ * G * r ^ 2 * η ^ 2) + 8 * L ^ 2 / κ * (E * r ^ 2) * η ^ 2 := by ring
  linarith

/-- The second cross term of the pointwise dissipation inequality. -/
private theorem cell_cross2 {κ A Λ ε₀ σ m G G' p r a₁ a₂ φ' : ℝ} (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) (h1 : 256 * A ^ 2 * (Λ * ε₀ ^ 2) ≤ κ ^ 2) (hσ : 0 < σ)
    (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ A) (ha₂ : 0 ≤ a₂) (ha₂' : a₂ ≤ A)
    (hm : 0 < m) (hG : 0 < G) (hG1 : G' ^ 2 ≤ 4 * (m * G))
    (hφ'2 : φ' ^ 2 ≤ (2 * Λ * σ * ε₀) ^ 2) :
    -(p * ((a₁ + a₂) * φ' * G' * r)) ≤ κ * σ * m / 4 * p ^ 2 +
      κ / 4 * Λ * σ * G * r ^ 2 := by
  refine cell_young (by positivity) ?_
  have h3 : (a₁ + a₂) ^ 2 ≤ (2 * A) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc ((a₁ + a₂) * φ' * G' * r) ^ 2 = (a₁ + a₂) ^ 2 * φ' ^ 2 * G' ^ 2 * r ^ 2 := by ring
    _ ≤ (2 * A) ^ 2 * (2 * Λ * σ * ε₀) ^ 2 * (4 * (m * G)) * r ^ 2 := by gcongr
    _ = 256 * A ^ 2 * (Λ * ε₀ ^ 2) * (Λ * σ ^ 2 * m * G * r ^ 2 / 4) := by ring
    _ ≤ κ ^ 2 * (Λ * σ ^ 2 * m * G * r ^ 2 / 4) := by gcongr
    _ = _ := by ring

/-- The cutoff terms of the pointwise dissipation inequality. -/
private theorem cell_cut {κ A L Λ ε₀ σ m G G' η e p r a₁ a₂ c φ φ' : ℝ} (hκ : 0 < κ) (hA : 0 < A)
    (hΛ : 1 ≤ Λ) (h1 : 256 * A ^ 2 * (Λ * ε₀ ^ 2) ≤ κ ^ 2) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ A) (ha₂ : 0 ≤ a₂) (ha₂' : a₂ ≤ A)
    (hm : 0 < m) (hG : 0 < G) (hG1 : G' ^ 2 ≤ 4 * (m * G)) (hcG : |c * G'| ≤ 2 * L * G)
    (hφ : 0 ≤ φ) (hφ2 : φ ≤ 2) (hφ'2 : φ' ^ 2 ≤ (2 * Λ * σ * ε₀) ^ 2) :
    -(η * p * (2 * a₁ * e * G' * φ)) ≤ κ * σ * m / 4 * (η * p) ^ 2 +
        64 * A ^ 2 / κ * (e ^ 2 * G / σ) ∧
      -(η * r * (2 * e * (c * G') * φ)) ≤ κ / 4 * Λ * σ * G * (η * r) ^ 2 +
        64 * L ^ 2 / κ * (e ^ 2 * G / σ) ∧
      -(η * r * (2 * a₂ * e * G * φ')) ≤ κ / 4 * Λ * σ * G * (η * r) ^ 2 +
        κ ^ 2 / κ * (e ^ 2 * G / σ) := by
  have t5 : -(η * p * (2 * a₁ * e * G' * φ)) ≤ κ * σ * m / 4 * (η * p) ^ 2 +
      64 * A ^ 2 / κ * (e ^ 2 * G / σ) := by
    refine cell_young (by positivity) ?_
    calc (2 * a₁ * e * G' * φ) ^ 2 = 4 * a₁ ^ 2 * φ ^ 2 * e ^ 2 * G' ^ 2 := by ring
      _ ≤ 4 * A ^ 2 * 2 ^ 2 * e ^ 2 * (4 * (m * G)) := by
        gcongr
      _ = _ := by field_simp; ring
  have t6 : -(η * r * (2 * e * (c * G') * φ)) ≤ κ / 4 * Λ * σ * G * (η * r) ^ 2 +
      64 * L ^ 2 / κ * (e ^ 2 * G / σ) := by
    refine cell_young (by positivity) ?_
    have h3 : (c * G') ^ 2 ≤ (2 * L * G) ^ 2 := by
      rw [← sq_abs (c * G')]
      exact pow_le_pow_left₀ (abs_nonneg _) hcG 2
    calc (2 * e * (c * G') * φ) ^ 2 = 4 * e ^ 2 * (c * G') ^ 2 * φ ^ 2 := by ring
      _ ≤ 4 * e ^ 2 * (2 * L * G) ^ 2 * 2 ^ 2 := by gcongr
      _ = 64 * L ^ 2 * e ^ 2 * G ^ 2 * 1 := by ring
      _ ≤ 64 * L ^ 2 * e ^ 2 * G ^ 2 * Λ := by gcongr
      _ = _ := by field_simp
  have t7 : -(η * r * (2 * a₂ * e * G * φ')) ≤ κ / 4 * Λ * σ * G * (η * r) ^ 2 +
      κ ^ 2 / κ * (e ^ 2 * G / σ) := by
    refine cell_young (by positivity) ?_
    have hs2 : σ ^ 2 ≤ 1 := by nlinarith
    calc (2 * a₂ * e * G * φ') ^ 2 = 4 * a₂ ^ 2 * e ^ 2 * G ^ 2 * φ' ^ 2 := by ring
      _ ≤ 4 * A ^ 2 * e ^ 2 * G ^ 2 * (2 * Λ * σ * ε₀) ^ 2 := by gcongr
      _ = 256 * A ^ 2 * (Λ * ε₀ ^ 2) * (Λ * e ^ 2 * G ^ 2 / 16) * σ ^ 2 := by ring
      _ ≤ κ ^ 2 * (Λ * e ^ 2 * G ^ 2 / 16) * 1 := by gcongr
      _ ≤ κ ^ 2 * (Λ * e ^ 2 * G ^ 2) := by
        have : 0 ≤ κ ^ 2 * (Λ * e ^ 2 * G ^ 2) := by positivity
        linarith
      _ = _ := by field_simp
  exact ⟨t5, t6, t7⟩

/-- One coordinate of the pointwise dissipation inequality. -/
private theorem cell_pointwise {κ A L Λ ε₀ σ m w G G' G'' E η e p r a₁ a₂ c φ φ' : ℝ} (hκ : 0 < κ)
    (hL : 0 ≤ L) (hΛ : 1 ≤ Λ) (hΛL : 32 * L ^ 2 ≤ κ ^ 2 * Λ)
    (h1 : 256 * A ^ 2 * (Λ * ε₀ ^ 2) ≤ κ ^ 2) (h2 : 16 * L * ε₀ ≤ κ) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (ha₁ : κ ≤ a₁) (ha₁' : a₁ ≤ A) (ha₂ : κ ≤ a₂) (ha₂' : a₂ ≤ A) (hc : |c| ≤ L * |w|)
    (hm : 0 < m) (hG : 0 < G) (hE : 0 ≤ E) (hG1 : G' ^ 2 ≤ 4 * (m * G))
    (hG2 : |w * G'| ≤ 2 * G) (hG3 : σ * m ≤ G'') (hG4 : w ^ 2 * G'' ≤ 2 * σ * G + 2 * E)
    (hφ : 1 ≤ φ) (hφ2 : φ ≤ 2) (hφ' : |φ'| ≤ 2 * Λ * σ * ε₀) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    -((a₁ * p + c * r) * (2 * η * e * (G' * φ) + η ^ 2 * (G'' * p * φ + G' * (φ' * r))) +
        a₂ * r * (2 * η * e * (G * φ') + η ^ 2 * (G' * p * φ' + G * (2 * Λ * σ * r)))) ≤
      -(κ / 4 * (σ * (η ^ 2 * (m * p ^ 2)))) +
        (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * (e ^ 2 * G / σ) + 8 * L ^ 2 / κ * (E * r ^ 2) := by
  have hA : 0 < A := hκ.trans_le (ha₁.trans ha₁')
  have hG'' : 0 < G'' := (mul_pos hσ hm).trans_le hG3
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg _
  have hη3 : η ^ 2 ≤ 1 := by nlinarith
  have hcG : |c * G'| ≤ 2 * L * G := by
    rw [abs_mul]
    calc |c| * |G'| ≤ L * |w| * |G'| := by gcongr
      _ = L * |w * G'| := by rw [abs_mul]; ring
      _ ≤ L * (2 * G) := by gcongr
      _ = 2 * L * G := by ring
  have hc2 : c ^ 2 ≤ L ^ 2 * w ^ 2 := by
    rw [← sq_abs c, ← sq_abs w, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hφ'2 : φ' ^ 2 ≤ (2 * Λ * σ * ε₀) ^ 2 := by
    rw [← sq_abs φ']
    exact pow_le_pow_left₀ (abs_nonneg _) hφ' 2
  -- the good terms
  have t1 : -(a₁ * φ * G'' * p ^ 2 * η ^ 2) ≤ -(κ * G'' * p ^ 2 * η ^ 2) := by
    have h : κ * 1 ≤ a₁ * φ := mul_le_mul ha₁ hφ zero_le_one (hκ.le.trans ha₁)
    have h' : κ * (G'' * p ^ 2 * η ^ 2) ≤ a₁ * φ * (G'' * p ^ 2 * η ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have t8 : -(a₂ * G * (2 * Λ * σ) * r ^ 2 * η ^ 2) ≤ -(2 * κ * Λ * σ * G * r ^ 2 * η ^ 2) := by
    have h' : κ * (G * (2 * Λ * σ) * r ^ 2 * η ^ 2) ≤ a₂ * (G * (2 * Λ * σ) * r ^ 2 * η ^ 2) :=
      mul_le_mul_of_nonneg_right ha₂ (by positivity)
    linarith
  have t2' : -(c * φ * G'' * p * r * η ^ 2) ≤ κ / 4 * G'' * p ^ 2 * η ^ 2 +
      κ / 4 * Λ * σ * G * r ^ 2 * η ^ 2 + 8 * L ^ 2 / κ * (E * r ^ 2) :=
    cell_cross1 hκ hΛL hσ hG hE hG'' hG4 hφ hφ2 hη2 hη3 hc2
  have t3 : -(p * ((a₁ + a₂) * φ' * G' * r)) ≤ κ * σ * m / 4 * p ^ 2 +
      κ / 4 * Λ * σ * G * r ^ 2 :=
    cell_cross2 hκ hΛ h1 hσ (hκ.le.trans ha₁) ha₁' (hκ.le.trans ha₂) ha₂' hm hG hG1 hφ'2
  have t3' := mul_le_mul_of_nonneg_right t3 hη2
  have t4 : -(c * G' * φ' * r ^ 2 * η ^ 2) ≤ κ / 4 * Λ * σ * G * r ^ 2 * η ^ 2 := by
    have h3 : |c * G' * φ'| ≤ 2 * L * G * (2 * Λ * σ * ε₀) := by
      rw [abs_mul]
      exact mul_le_mul hcG hφ' (abs_nonneg _) (by positivity)
    have h4 : 2 * L * G * (2 * Λ * σ * ε₀) ≤ κ / 4 * Λ * σ * G := by
      calc 2 * L * G * (2 * Λ * σ * ε₀) = 16 * L * ε₀ * (Λ * σ * G / 4) := by ring
        _ ≤ κ * (Λ * σ * G / 4) := by gcongr
        _ = _ := by ring
    have h5 := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (h3.trans h4))
      (mul_nonneg (sq_nonneg r) hη2)
    linarith
  obtain ⟨t5, t6, t7⟩ := cell_cut (η := η) (e := e) (p := p) (r := r) hκ hA hΛ h1 hσ hσ1
    (hκ.le.trans ha₁) ha₁' (hκ.le.trans ha₂) ha₂' hm hG hG1 hcG (zero_le_one.trans hφ) hφ2 hφ'2
  have t9 : κ / 2 * (σ * m) * (p ^ 2 * η ^ 2) ≤ κ / 2 * G'' * (p ^ 2 * η ^ 2) := by gcongr
  have t10 : κ / 4 * (σ * m) * (p ^ 2 * η ^ 2) ≤ κ / 4 * G'' * (p ^ 2 * η ^ 2) := by gcongr
  have t11 : 0 ≤ κ * Λ * σ * G * r ^ 2 * η ^ 2 := by positivity
  have t12 : (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * (e ^ 2 * G / σ) =
      64 * A ^ 2 / κ * (e ^ 2 * G / σ) + 64 * L ^ 2 / κ * (e ^ 2 * G / σ) +
        κ ^ 2 / κ * (e ^ 2 * G / σ) := by ring
  rw [t12]
  linarith [t1, t8, t2', t3', t4, t5, t6, t7, t9, t10, t11]

private theorem cell_deriv {σ ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    deriv (fun y : ℝ => (y ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) y =
      (1 + σ) * y * (y ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) := by
  have hq : 0 < y ^ 2 + ε ^ 2 := by positivity
  have h := (((hasDerivAt_pow 2 y).add_const (ε ^ 2)).rpow_const (p := (1 + σ) / 2)
    (Or.inl hq.ne')).deriv
  rw [h, show (1 + σ) / 2 - 1 = (σ - 1) / 2 by ring]
  push_cast
  ring

private theorem cell_deriv2 {σ ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    deriv (deriv (fun y : ℝ => (y ^ 2 + ε ^ 2) ^ ((1 + σ) / 2))) y =
      (1 + σ) * ((y ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ((ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2))) := by
  have hq : 0 < y ^ 2 + ε ^ 2 := by positivity
  have h0 : deriv (fun y : ℝ => (y ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) =
      fun y => (1 + σ) * y * (y ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) := funext fun y => cell_deriv hε y
  have h1 := ((hasDerivAt_pow 2 y).add_const (ε ^ 2)).rpow_const (p := (σ - 1) / 2)
    (Or.inl hq.ne')
  have h2 := (((hasDerivAt_id y).const_mul (1 + σ)).mul h1).deriv
  rw [h0]
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rw [Real.rpow_sub hq, Real.rpow_one]
    simp only [id]
    push_cast
    field_simp
    ring

/-- Bounds on the regularised power and its derivatives. -/
private theorem cell_power {σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hε : 0 < ε) (y : ℝ) :
    let G := fun y : ℝ => (y ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)
    let m := (y ^ 2 + ε ^ 2) ^ ((σ - 1) / 2)
    0 < m ∧ 0 < G y ∧ deriv G y ^ 2 ≤ 4 * (m * G y) ∧ |y * deriv G y| ≤ 2 * G y ∧
      σ * m ≤ deriv (deriv G) y ∧
      y ^ 2 * deriv (deriv G) y ≤ 2 * σ * G y + 2 * ε ^ (1 + σ) ∧
      |deriv G y| ≤ 2 * (y ^ 2 + ε ^ 2) ^ (σ / 2) := by
  intro G m
  have hq : 0 < y ^ 2 + ε ^ 2 := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos hq _
  have hG : 0 < G y := Real.rpow_pos_of_pos hq _
  have hGm : G y = m * (y ^ 2 + ε ^ 2) := by
    change (y ^ 2 + ε ^ 2) ^ ((1 + σ) / 2) = (y ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * _
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    ring
  have h1 : deriv G y = (1 + σ) * y * m := cell_deriv hε y
  have h2 : deriv (deriv G) y = (1 + σ) * (m * ((ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2))) :=
    cell_deriv2 hε y
  have hd : 0 ≤ (ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2) := by positivity
  have hd1 : σ ≤ (ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2) := by
    rw [le_div_iff₀ hq]
    nlinarith [sq_nonneg ε]
  have hd2 : y ^ 2 * ((ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2)) ≤ ε ^ 2 + σ * y ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hq]
    have : 0 ≤ (ε ^ 2 + σ * y ^ 2) * ε ^ 2 := by positivity
    nlinarith
  have hmε : m * ε ^ 2 ≤ ε ^ (1 + σ) := by
    have h3 : m ≤ (ε ^ 2) ^ ((σ - 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg y]) (by linarith)
    calc m * ε ^ 2 ≤ (ε ^ 2) ^ ((σ - 1) / 2) * ε ^ 2 := by gcongr
      _ = (ε ^ 2) ^ ((1 + σ) / 2) := by
        rw [← Real.rpow_add_one (by positivity)]
        congr 1
        ring
      _ = ε ^ (1 + σ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        congr 1
        push_cast
        ring
  have hs2 : (1 + σ) ^ 2 ≤ 4 := by nlinarith
  refine ⟨hm, hG, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hGm]
    calc ((1 + σ) * y * m) ^ 2 = (1 + σ) ^ 2 * (y ^ 2 * m ^ 2) := by ring
      _ ≤ 4 * ((y ^ 2 + ε ^ 2) * m ^ 2) := by
        gcongr
        nlinarith [sq_nonneg ε]
      _ = _ := by ring
  · rw [h1, hGm, abs_of_nonneg (by have := sq_nonneg y; nlinarith [mul_nonneg this hm.le])]
    calc y * ((1 + σ) * y * m) = (1 + σ) * (y ^ 2 * m) := by ring
      _ ≤ 2 * ((y ^ 2 + ε ^ 2) * m) := by
        gcongr
        · linarith
        · nlinarith [sq_nonneg ε]
      _ = _ := by ring
  · rw [h2]
    calc σ * m = 1 * (m * σ) := by ring
      _ ≤ (1 + σ) * (m * ((ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2))) := by
        gcongr
        linarith
  · rw [h2]
    calc y ^ 2 * ((1 + σ) * (m * ((ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2)))) =
        (1 + σ) * (m * (y ^ 2 * ((ε ^ 2 + σ * y ^ 2) / (y ^ 2 + ε ^ 2)))) := by ring
      _ ≤ 2 * (m * (ε ^ 2 + σ * y ^ 2)) := by
        gcongr
        linarith
      _ = 2 * σ * (m * y ^ 2) + 2 * (m * ε ^ 2) := by ring
      _ ≤ 2 * σ * G y + 2 * ε ^ (1 + σ) := by
        rw [hGm]
        gcongr
        nlinarith [sq_nonneg ε]
  · have hy : |y| ≤ (y ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])
    rw [h1, abs_mul, abs_mul, abs_of_pos hm, abs_of_pos (by linarith : 0 < 1 + σ)]
    calc (1 + σ) * |y| * m ≤ 2 * (y ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) * m := by
          gcongr
          linarith
      _ = 2 * ((y ^ 2 + ε ^ 2) ^ ((1 : ℝ) / 2) * (y ^ 2 + ε ^ 2) ^ ((σ - 1) / 2)) := by
        rw [mul_assoc]
      _ = _ := by
        rw [← Real.rpow_add hq]
        congr 2
        ring

/-- The pointwise dissipation inequality, summed over the coordinates. -/
private theorem cell_sum {κ A L Λ ε₀ σ m w G G' G'' E Q η a₁ a₂ c φ φ' f f' F₀ : ℝ}
    {e p r : Fin n → ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hΛ : 1 ≤ Λ) (hΛL : 32 * L ^ 2 ≤ κ ^ 2 * Λ)
    (h1 : 256 * A ^ 2 * (Λ * ε₀ ^ 2) ≤ κ ^ 2) (h2 : 16 * L * ε₀ ≤ κ) (h3 : 2 * Λ * ε₀ ≤ 1)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (ha₁ : κ ≤ a₁) (ha₁' : a₁ ≤ A) (ha₂ : κ ≤ a₂) (ha₂' : a₂ ≤ A) (hc : |c| ≤ L * |w|)
    (hm : 0 < m) (hG : 0 < G) (hE : 0 ≤ E) (hG1 : G' ^ 2 ≤ 4 * (m * G))
    (hG2 : |w * G'| ≤ 2 * G) (hG3 : σ * m ≤ G'') (hG4 : w ^ 2 * G'' ≤ 2 * σ * G + 2 * E)
    (hG5 : |G'| ≤ 2 * Q) (hφ : 1 ≤ φ) (hφ2 : φ ≤ 2) (hφ' : |φ'| ≤ 2 * Λ * σ * ε₀) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hf' : |f'| ≤ F₀) :
    η ^ 2 * (f * (G' * φ) + f' * (G * φ')) -
        ∑ i, ((a₁ * p i + c * r i) * (2 * η * e i * (G' * φ) +
            η ^ 2 * (G'' * p i * φ + G' * (φ' * r i))) +
          a₂ * r i * (2 * η * e i * (G * φ') + η ^ 2 * (G' * p i * φ' +
            G * (2 * Λ * σ * r i)))) ≤
      -(κ / 4 * σ * (η ^ 2 * m * ∑ i, p i ^ 2)) +
        ((64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * ((∑ i, e i ^ 2) * G / σ) +
          8 * L ^ 2 / κ * (E * ∑ i, r i ^ 2) + 4 * (Q * |f|) + F₀ * G) := by
  have hη2 : 0 ≤ η ^ 2 := sq_nonneg _
  have hη3 : η ^ 2 ≤ 1 := by nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    cell_pointwise (e := e i) (p := p i) (r := r i) hκ hL hΛ hΛL h1 h2 hσ hσ1 ha₁ ha₁' ha₂
      ha₂' hc hm hG hE hG1 hG2 hG3 hG4 hφ hφ2 hφ' hη hη1
  have hr : ∑ i, (-(κ / 4 * (σ * (η ^ 2 * (m * p i ^ 2)))) +
      (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * (e i ^ 2 * G / σ) + 8 * L ^ 2 / κ * (E * r i ^ 2)) =
      -(κ / 4 * σ * (η ^ 2 * m * ∑ i, p i ^ 2)) +
        (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * ((∑ i, e i ^ 2) * G / σ) +
          8 * L ^ 2 / κ * (E * ∑ i, r i ^ 2) := by
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_neg_distrib, hr] at hsum
  have hQ : 0 ≤ Q := by linarith [abs_nonneg G']
  have hF₀ : 0 ≤ F₀ := (abs_nonneg _).trans hf'
  have s1 : η ^ 2 * (f * (G' * φ)) ≤ 4 * (Q * |f|) := by
    have h4 : |f * (G' * φ)| ≤ |f| * (2 * Q * 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hφ)]
      gcongr
    calc η ^ 2 * (f * (G' * φ)) ≤ η ^ 2 * |f * (G' * φ)| := by gcongr; exact le_abs_self _
      _ ≤ 1 * |f * (G' * φ)| := by gcongr
      _ ≤ |f| * (2 * Q * 2) := by rwa [one_mul]
      _ = _ := by ring
  have s2 : η ^ 2 * (f' * (G * φ')) ≤ F₀ * G := by
    have h5 : |φ'| ≤ 1 := by
      calc |φ'| ≤ 2 * Λ * σ * ε₀ := hφ'
        _ = 2 * Λ * ε₀ * σ := by ring
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have h4 : |f' * (G * φ')| ≤ F₀ * (G * 1) := by
      rw [abs_mul, abs_mul, abs_of_pos hG]
      gcongr
    calc η ^ 2 * (f' * (G * φ')) ≤ η ^ 2 * |f' * (G * φ')| := by gcongr; exact le_abs_self _
      _ ≤ 1 * |f' * (G * φ')| := by gcongr
      _ ≤ F₀ * (G * 1) := by rwa [one_mul]
      _ = _ := by ring
  rw [mul_add]
  linarith

/-- Measurable and essentially bounded. -/
private def CellBd (μ : Measure (ℝ × E n)) (f : ℝ × E n → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ C, ∀ᵐ z ∂μ, |f z| ≤ C

private theorem cell_bd_mul {μ : Measure (ℝ × E n)} {f g : ℝ × E n → ℝ} (hf : CellBd μ f)
    (hg : CellBd μ g) : CellBd μ fun z => f z * g z := by
  obtain ⟨hf1, C, hC⟩ := hf
  obtain ⟨hg1, D, hD⟩ := hg
  refine ⟨hf1.mul hg1, C * D, ?_⟩
  filter_upwards [hC, hD] with z h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

private theorem cell_bd_comp {μ : Measure (ℝ × E n)} {f : ℝ × E n → ℝ} (hf : CellBd μ f) {H : ℝ → ℝ}
    (hH : Continuous H) : CellBd μ fun z => H (f z) := by
  obtain ⟨hf1, C, hC⟩ := hf
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
    hH.continuousOn
  refine ⟨hH.comp_aestronglyMeasurable hf1, D, ?_⟩
  filter_upwards [hC] with z hz
  exact hD _ (abs_le.mp hz)

private theorem cell_bd_integrable {μ : Measure (ℝ × E n)} {f g : ℝ × E n → ℝ} (hf : CellBd μ f)
    (hg : Integrable g μ) : Integrable (fun z => f z * g z) μ := by
  obtain ⟨hf1, C, hC⟩ := hf
  exact hg.bdd_mul hf1 hC

private theorem cell_partialDeriv_sq {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (i : Fin n) (x : E n) :
    partialDeriv i (fun x => η x ^ 2) x = 2 * η x * partialDeriv i η x := by
  have h := ((hη.differentiable (by simp)) x).hasFDerivAt.pow 2
  simp only [partialDeriv]
  rw [h.fderiv]
  simp

private theorem cell_ae_slices {τ s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) {p : ℝ × E n → Prop}
    (hp : NullMeasurableSet {z | p z} (cylMeasure τ Ω))
    (h : ∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, p (r, x)) :
    ∀ᵐ z ∂volume.restrict (Ioo s t ×ˢ Ω), p z := by
  have hle : volume.restrict (Ioo s t ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo hs ht) Subset.rfl) le_rfl
  have h1 : ∀ᵐ z ∂cylMeasure τ Ω, z.1 ∈ Ioo s t → p z := by
    refine WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.ae_cylMeasure_of_slices
      ?_ fun r _ => ?_
    · have he : {z : ℝ × E n | z.1 ∈ Ioo s t → p z} = (Prod.fst ⁻¹' Ioo s t)ᶜ ∪ {z | p z} := by
        ext z
        simp [imp_iff_not_or]
      rw [he]
      exact (measurable_fst measurableSet_Ioo).compl.nullMeasurableSet.union hp
    · by_cases hr : r ∈ Ioo s t
      · exact (h r (Ioo_subset_Icc_self hr)).mono fun x hx _ => hx
      · exact ae_of_all _ fun x hx => absurd hx hr
  have h2 : ∀ᵐ z ∂volume.restrict (Ioo s t ×ˢ Ω), z.1 ∈ Ioo s t := by
    have h3 : ∀ᵐ z ∂(volume : Measure (ℝ × E n)).restrict (Prod.fst ⁻¹' Ioo s t),
        z.1 ∈ Ioo s t := ae_restrict_mem (measurable_fst measurableSet_Ioo)
    exact ae_restrict_of_ae_restrict_of_subset (fun z hz => hz.1) h3
  filter_upwards [ae_mono hle h1, h2] with z hz hz' using hz hz'

private theorem cell_bd_uncurry {τ s t K : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) {w : ℝ → E n → ℝ}
    (hw : AEStronglyMeasurable (uncurry w) (cylMeasure τ Ω))
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K) :
    CellBd (volume.restrict (Ioo s t ×ˢ Ω)) fun z => w z.1 z.2 := by
  have hle : volume.restrict (Ioo s t ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo hs ht) Subset.rfl) le_rfl
  refine ⟨hw.mono_measure hle, K, cell_ae_slices hs ht ?_ fun r hr =>
    bw r ⟨hs.trans hr.1, hr.2.trans ht⟩⟩
  exact nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable
    hw.aemeasurable) aemeasurable_const

/-- The integrand of the chain rule is integrable. -/
private theorem cell_integrable {τ : ℝ} (hΩ : IsSmoothBoundedDomain Ω) {w Z : ℝ → E n → ℝ}
    {Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ} {Fw FZ : ℝ → E n → ℝ} (hw : Evol Ω τ w Dw Jw Fw)
    (hZ : Evol Ω τ Z DZ JZ FZ) {K : ℝ}
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (bZ : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |Z t x| ≤ K) {G Φ : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hΦ : ContDiff ℝ ∞ Φ) {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) :
    Integrable (fun z : ℝ × E n =>
        (η z.2 * (Fw z.1 z.2 * (deriv G (w z.1 z.2) * Φ (Z z.1 z.2)) +
            FZ z.1 z.2 * (G (w z.1 z.2) * deriv Φ (Z z.1 z.2))) -
          ∑ i, (Jw i z.1 z.2 * (partialDeriv i η z.2 * (deriv G (w z.1 z.2) * Φ (Z z.1 z.2)) +
              η z.2 * (deriv (deriv G) (w z.1 z.2) * Dw i z.1 z.2 * Φ (Z z.1 z.2) +
                deriv G (w z.1 z.2) * (deriv Φ (Z z.1 z.2) * DZ i z.1 z.2))) +
            JZ i z.1 z.2 * (partialDeriv i η z.2 * (G (w z.1 z.2) * deriv Φ (Z z.1 z.2)) +
              η z.2 * (deriv G (w z.1 z.2) * Dw i z.1 z.2 * deriv Φ (Z z.1 z.2) +
                G (w z.1 z.2) * (deriv (deriv Φ) (Z z.1 z.2) * DZ i z.1 z.2))))))
      (volume.restrict (Ioo s t ×ˢ Ω)) := by
  have hle : volume.restrict (Ioo s t ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo hs ht) Subset.rfl) le_rfl
  have : IsFiniteMeasure (cylMeasure τ Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_cylMeasure hΩ τ
  have : IsFiniteMeasure (volume.restrict (Ioo s t ×ˢ Ω)) :=
    isFiniteMeasure_of_le _ hle
  have hw0 := cell_bd_uncurry hs ht hw.l2h1.1.aestronglyMeasurable bw
  have hZ0 := cell_bd_uncurry hs ht hZ.l2h1.1.aestronglyMeasurable bZ
  have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have hΦ' : ContDiff ℝ ∞ (deriv Φ) := (contDiff_infty_iff_deriv.mp hΦ).2
  have hG'' : Continuous (deriv (deriv G)) := (contDiff_infty_iff_deriv.mp hG').2.continuous
  have hΦ'' : Continuous (deriv (deriv Φ)) := (contDiff_infty_iff_deriv.mp hΦ').2.continuous
  have g0 := cell_bd_comp hw0 hG.continuous
  have g1 := cell_bd_comp hw0 hG'.continuous
  have g2 := cell_bd_comp hw0 hG''
  have f0 := cell_bd_comp hZ0 hΦ.continuous
  have f1 := cell_bd_comp hZ0 hΦ'.continuous
  have f2 := cell_bd_comp hZ0 hΦ''
  have e0 : CellBd (volume.restrict (Ioo s t ×ˢ Ω)) fun z => η z.2 := by
    obtain ⟨C, hC⟩ := hη.continuous.bounded_above_of_compact_support hηc
    exact ⟨(hη.continuous.comp continuous_snd).aestronglyMeasurable, C, ae_of_all _ fun z => hC _⟩
  have e1 (i : Fin n) : CellBd (volume.restrict (Ioo s t ×ˢ Ω)) fun z => partialDeriv i η z.2 := by
    have h1 := WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.partialDeriv_continuous
      hη i
    have h2 := WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.partialDeriv_compact
      hηc i
    obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support h2
    exact ⟨(h1.comp continuous_snd).aestronglyMeasurable, C, ae_of_all _ fun z => hC _⟩
  have l1 {f : ℝ → E n → ℝ} (hf : MemLp (uncurry f) 2 (cylMeasure τ Ω)) :
      MemLp (fun z : ℝ × E n => f z.1 z.2) 2 (volume.restrict (Ioo s t ×ˢ Ω)) :=
    hf.mono_measure hle
  have l2 {f : ℝ → E n → ℝ} (hf : MemLp (uncurry f) 2 (cylMeasure τ Ω)) :
      Integrable (fun z : ℝ × E n => f z.1 z.2) (volume.restrict (Ioo s t ×ˢ Ω)) :=
    (l1 hf).integrable (by norm_num)
  have l3 {f g : ℝ → E n → ℝ} (hf : MemLp (uncurry f) 2 (cylMeasure τ Ω))
      (hg : MemLp (uncurry g) 2 (cylMeasure τ Ω)) :
      Integrable (fun z : ℝ × E n => f z.1 z.2 * g z.1 z.2) (volume.restrict (Ioo s t ×ˢ Ω)) :=
    (l1 hf).integrable_mul (l1 hg)
  refine Integrable.sub ?_ (integrable_finsetSum _ fun i _ => ?_)
  · exact ((cell_bd_integrable (cell_bd_mul e0 (cell_bd_mul g1 f0)) (l2 hw.memF)).add
      (cell_bd_integrable (cell_bd_mul e0 (cell_bd_mul g0 f1)) (l2 hZ.memF))).congr
      (ae_of_all _ fun z => by simp only [Pi.add_apply]; ring)
  · exact (((cell_bd_integrable (cell_bd_mul (e1 i) (cell_bd_mul g1 f0)) (l2 (hw.memJ i))).add
      ((cell_bd_integrable (cell_bd_mul e0 (cell_bd_mul g2 f0))
        (l3 (hw.memJ i) (hw.l2h1.2.1 i))).add
      (cell_bd_integrable (cell_bd_mul e0 (cell_bd_mul g1 f1))
        (l3 (hw.memJ i) (hZ.l2h1.2.1 i))))).add
      ((cell_bd_integrable (cell_bd_mul (e1 i) (cell_bd_mul g0 f1)) (l2 (hZ.memJ i))).add
      ((cell_bd_integrable (cell_bd_mul e0 (cell_bd_mul g1 f1))
        (l3 (hZ.memJ i) (hw.l2h1.2.1 i))).add
      (cell_bd_integrable (cell_bd_mul e0 (cell_bd_mul g0 f2))
        (l3 (hZ.memJ i) (hZ.l2h1.2.1 i)))))).congr
      (ae_of_all _ fun z => by simp only [Pi.add_apply]; ring)

/-- The regularised power `(y² + ε²)^((1 + σ) / 2)`. -/
private noncomputable def cellG (σ ε y : ℝ) : ℝ := (y ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)

/-- The convex weight `1 + Λ σ (z - z₀)²`. -/
private def cellW (Λ σ z₀ z : ℝ) : ℝ := 1 + Λ * σ * (z - z₀) ^ 2

private theorem cell_contDiff_rpow {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    ContDiff ℝ ∞ fun y : ℝ => (y ^ 2 + ε ^ 2) ^ q :=
  ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne fun y => by
    have : 0 < y ^ 2 + ε ^ 2 := by positivity
    exact this.ne'

private theorem cell_deriv_W (Λ σ z₀ : ℝ) : deriv (cellW Λ σ z₀) = fun z => 2 * Λ * σ *
    (z - z₀) := by
  funext z
  have h := ((((hasDerivAt_id z).sub_const z₀).pow 2).const_mul (Λ * σ)).const_add 1
  refine Eq.trans ?_ (h.deriv.trans ?_)
  · rfl
  · simp only [id]
    push_cast
    ring

private theorem cell_deriv_W2 (Λ σ z₀ z : ℝ) : deriv (deriv (cellW Λ σ z₀)) z = 2 * Λ * σ := by
  rw [cell_deriv_W]
  simp

/-- The dissipation inequality on a cell, before the choice of constants. -/
private theorem cell_dissipation (hΩ : IsSmoothBoundedDomain Ω) {κ A L Λ ε₀ τ F₀ K : ℝ}
    {w Z : ℝ → E n → ℝ} {Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ} {Fw FZ : ℝ → E n → ℝ}
    (hκ : 0 < κ) (hL : 0 ≤ L) (hΛ : 1 ≤ Λ) (hΛL : 32 * L ^ 2 ≤ κ ^ 2 * Λ)
    (h1 : 256 * A ^ 2 * (Λ * ε₀ ^ 2) ≤ κ ^ 2) (h2 : 16 * L * ε₀ ≤ κ) (h3 : 2 * Λ * ε₀ ≤ 1)
    (h4 : Λ * ε₀ ^ 2 ≤ 1) (hw : Evol Ω τ w Dw Jw Fw)
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (hZ : Sol Ω τ κ A F₀ K Z DZ JZ FZ) (hJ : DiffFlux Ω τ κ A L w Dw DZ Jw) {σ ε : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hε : 0 < ε) {B : Set (E n)} (hB : MeasurableSet B)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hηB : ∀ x, x ∉ B → η x = 0 ∧ ∀ i, partialDeriv i η x = 0) {b : ℝ}
    (hηb : ∀ x, ∑ i, partialDeriv i η x ^ 2 ≤ b) {s t z₀ : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ τ)
    (hosc : ∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, x ∈ B → |Z r x - z₀| ≤ ε₀) :
    κ / 4 * σ * (∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 * (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) *
        ∑ i, Dw i z.1 z.2 ^ 2) ≤
      2 * (∫ x in Ω ∩ B, cellG σ ε (w s x)) +
        ((64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * b / σ *
            (∫ z in Ioo s t ×ˢ (Ω ∩ B), cellG σ ε (w z.1 z.2)) +
          8 * L ^ 2 / κ * ε ^ (1 + σ) *
            (∫ z in Ioo s t ×ˢ (Ω ∩ B), ∑ i, DZ i z.1 z.2 ^ 2) +
          4 * (∫ z in Ioo s t ×ˢ (Ω ∩ B),
            (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|) +
          F₀ * ∫ z in Ioo s t ×ˢ (Ω ∩ B), cellG σ ε (w z.1 z.2)) := by
  have ho : MeasurableSet Ω :=
    (WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.smoothDomain_isOpen
      hΩ).measurableSet
  have hle : volume.restrict (Ioo s t ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo hs ht) Subset.rfl) le_rfl
  have hfin : IsFiniteMeasure (cylMeasure τ Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_cylMeasure hΩ τ
  have hfin' : IsFiniteMeasure (volume.restrict (Ioo s t ×ˢ Ω)) := isFiniteMeasure_of_le _ hle
  have hfinΩ : IsFiniteMeasure (volume.restrict Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_domain hΩ
  have hGc : ContDiff ℝ ∞ (cellG σ ε) := cell_contDiff_rpow hε _
  have hWc : ContDiff ℝ ∞ (cellW Λ σ z₀) := by
    unfold cellW
    fun_prop
  have hGpos (y : ℝ) : 0 < cellG σ ε y := (cell_power hσ hσ1 hε y).2.1
  have hW1 (z : ℝ) : 1 ≤ cellW Λ σ z₀ z := by
    have : 0 ≤ Λ * σ * (z - z₀) ^ 2 := by positivity
    unfold cellW
    linarith
  have hW2 {z : ℝ} (hz : |z - z₀| ≤ ε₀) : cellW Λ σ z₀ z ≤ 2 := by
    have h5 : (z - z₀) ^ 2 ≤ ε₀ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have h6 : Λ * σ * (z - z₀) ^ 2 ≤ 1 := by
      calc Λ * σ * (z - z₀) ^ 2 ≤ Λ * 1 * ε₀ ^ 2 := by
            gcongr
            linarith
        _ ≤ 1 := by rwa [mul_one]
    unfold cellW
    linarith
  have hb : 0 ≤ b := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans (hηb 0)
  have hchain := chain_rule hΩ hw hZ.evol bw hZ.bdd hGc hWc (hη.pow 2)
    (hηc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)) hs hst ht
  have hint := cell_integrable hΩ hw hZ.evol bw hZ.bdd hGc hWc (hη.pow 2)
    (hηc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)) hs ht
  -- bounded and integrable ingredients
  have hw0 := cell_bd_uncurry hs ht hw.l2h1.1.aestronglyMeasurable bw
  have e0 : CellBd (volume.restrict (Ioo s t ×ˢ Ω)) fun z => η z.2 ^ 2 := by
    have hc2 : Continuous fun x => η x ^ 2 := hη.continuous.pow 2
    exact ⟨(hc2.comp continuous_snd).aestronglyMeasurable, 1, ae_of_all _ fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hη1 _).1 (hη1 _).2⟩
  have l1 {f : ℝ → E n → ℝ} (hf : MemLp (uncurry f) 2 (cylMeasure τ Ω)) :
      MemLp (fun z : ℝ × E n => f z.1 z.2) 2 (volume.restrict (Ioo s t ×ˢ Ω)) :=
    hf.mono_measure hle
  have hP : Integrable (fun z : ℝ × E n => ∑ i, Dw i z.1 z.2 ^ 2)
      (volume.restrict (Ioo s t ×ˢ Ω)) :=
    integrable_finsetSum _ fun i _ => (l1 (hw.l2h1.2.1 i)).integrable_sq
  have hR : Integrable (fun z : ℝ × E n => ∑ i, DZ i z.1 z.2 ^ 2)
      (volume.restrict (Ioo s t ×ˢ Ω)) :=
    integrable_finsetSum _ fun i _ => (l1 (hZ.evol.l2h1.2.1 i)).integrable_sq
  have hX : Integrable (fun z : ℝ × E n => η z.2 ^ 2 *
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2)
      (volume.restrict (Ioo s t ×ˢ Ω)) :=
    cell_bd_integrable (cell_bd_mul e0
      (cell_bd_comp hw0 (cell_contDiff_rpow hε ((σ - 1) / 2)).continuous)) hP
  have g0 := cell_bd_comp hw0 hGc.continuous
  have hGi : Integrable (fun z : ℝ × E n => cellG σ ε (w z.1 z.2))
      (volume.restrict (Ioo s t ×ˢ Ω)) :=
    (cell_bd_integrable g0 (integrable_const 1)).congr (ae_of_all _ fun z => mul_one _)
  have hQi : Integrable (fun z : ℝ × E n =>
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|) (volume.restrict (Ioo s t ×ˢ Ω)) :=
    cell_bd_integrable (cell_bd_comp hw0 (cell_contDiff_rpow hε (σ / 2)).continuous)
      ((l1 hw.memF).integrable (by norm_num)).abs
  let R : ℝ × E n → ℝ := fun z =>
    (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * b / σ * cellG σ ε (w z.1 z.2) +
      8 * L ^ 2 / κ * ε ^ (1 + σ) * ∑ i, DZ i z.1 z.2 ^ 2 +
      4 * ((w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|) + F₀ * cellG σ ε (w z.1 z.2)
  have hRi : Integrable R (volume.restrict (Ioo s t ×ˢ Ω)) :=
    (((hGi.const_mul _).add (hR.const_mul _)).add (hQi.const_mul _)).add (hGi.const_mul _)
  have hBm : MeasurableSet (Prod.snd ⁻¹' B : Set (ℝ × E n)) := measurable_snd hB
  have hae : ∀ᵐ z ∂volume.restrict (Ioo s t ×ˢ Ω), z.2 ∈ B → |Z z.1 z.2 - z₀| ≤ ε₀ := by
    refine cell_ae_slices hs ht ?_ hosc
    have he : {z : ℝ × E n | z.2 ∈ B → |Z z.1 z.2 - z₀| ≤ ε₀} =
        (Prod.snd ⁻¹' B)ᶜ ∪ {z | |Z z.1 z.2 - z₀| ≤ ε₀} := by
      ext z
      simp [imp_iff_not_or]
    rw [he]
    refine hBm.compl.nullMeasurableSet.union (nullMeasurableSet_le ?_ aemeasurable_const)
    exact continuous_abs.measurable.comp_aemeasurable
      (hZ.evol.l2h1.1.aestronglyMeasurable.aemeasurable.sub_const z₀)
  have hmain : (∫ x in Ω, η x ^ 2 * (cellG σ ε (w t x) * cellW Λ σ z₀ (Z t x))) -
      (∫ x in Ω, η x ^ 2 * (cellG σ ε (w s x) * cellW Λ σ z₀ (Z s x))) ≤
      ∫ z in Ioo s t ×ˢ Ω, (-(κ / 4 * σ * (η z.2 ^ 2 *
        (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2)) +
        (Prod.snd ⁻¹' B).indicator R z) := by
    rw [hchain]
    refine integral_mono_ae hint ((hX.const_mul _).neg.add (hRi.indicator hBm)) ?_
    filter_upwards [hae, ae_mono hle hJ, ae_mono hle hZ.flux, ae_mono hle hZ.src]
      with z hz ⟨a₁, c, ha₁, ha₁', hc, hJw⟩ ⟨a₂, ha₂, ha₂', hJZ⟩ hf
    by_cases hzB : z.2 ∈ B
    · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := cell_power hσ hσ1 hε (w z.1 z.2)
      have hφ' : |deriv (cellW Λ σ z₀) (Z z.1 z.2)| ≤ 2 * Λ * σ * ε₀ := by
        rw [cell_deriv_W, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hz hzB) (by positivity)
      have hpt := cell_sum (n := n) (e := fun i => partialDeriv i η z.2)
        (p := fun i => Dw i z.1 z.2) (r := fun i => DZ i z.1 z.2) (f := Fw z.1 z.2) hκ hL hΛ hΛL
        h1 h2 h3 hσ (hσ1.trans (by norm_num)) ha₁ ha₁' ha₂ ha₂' hc p1 p2
        (Real.rpow_nonneg hε.le (1 + σ)) p3 p4 p5 p6 p7 (hW1 _) (hW2 (hz hzB)) hφ' (hη1 z.2).1
        (hη1 z.2).2 hf
      rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' B from hzB)]
      simp only [cell_partialDeriv_sq hη, cell_deriv_W2, hJw, hJZ]
      refine hpt.trans (add_le_add le_rfl ?_)
      have h7 : (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ *
          ((∑ i, partialDeriv i η z.2 ^ 2) * cellG σ ε (w z.1 z.2) / σ) ≤
          (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * b / σ * cellG σ ε (w z.1 z.2) := by
        calc _ ≤ (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * (b * cellG σ ε (w z.1 z.2) / σ) := by
              have := (hGpos (w z.1 z.2)).le
              gcongr
              exact hηb z.2
          _ = _ := by ring
      have h8 : 8 * L ^ 2 / κ * (ε ^ (1 + σ) * ∑ i, DZ i z.1 z.2 ^ 2) =
          8 * L ^ 2 / κ * ε ^ (1 + σ) * ∑ i, DZ i z.1 z.2 ^ 2 := by ring
      exact add_le_add (add_le_add (add_le_add h7 h8.le) le_rfl) le_rfl
    · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' B from hzB)]
      simp [cell_partialDeriv_sq hη, (hηB _ hzB).1]
  have hneg : Integrable (fun z : ℝ × E n => -(κ / 4 * σ * (η z.2 ^ 2 *
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2)))
      (volume.restrict (Ioo s t ×ˢ Ω)) := (hX.const_mul _).neg
  rw [integral_add hneg (hRi.indicator hBm), integral_neg, integral_const_mul,
    setIntegral_indicator hBm] at hmain
  have hset : (Ioo s t ×ˢ Ω) ∩ Prod.snd ⁻¹' B = Ioo s t ×ˢ (Ω ∩ B) := by
    ext z
    simp [and_assoc]
  have hsub : Ioo s t ×ˢ (Ω ∩ B) ⊆ Ioo s t ×ˢ Ω := prod_mono Subset.rfl inter_subset_left
  have r1 := hGi.mono_measure (Measure.restrict_mono hsub le_rfl)
  have r2 := hR.mono_measure (Measure.restrict_mono hsub le_rfl)
  have r3 := hQi.mono_measure (Measure.restrict_mono hsub le_rfl)
  have q1 := r1.const_mul ((64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * b / σ)
  have q2 := r2.const_mul (8 * L ^ 2 / κ * ε ^ (1 + σ))
  have q3 := r3.const_mul 4
  have q4 := r1.const_mul F₀
  have q12 : Integrable (fun z : ℝ × E n =>
      (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * b / σ * cellG σ ε (w z.1 z.2) +
        8 * L ^ 2 / κ * ε ^ (1 + σ) * ∑ i, DZ i z.1 z.2 ^ 2)
      (volume.restrict (Ioo s t ×ˢ (Ω ∩ B))) := q1.add q2
  have q123 : Integrable (fun z : ℝ × E n =>
      (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ * b / σ * cellG σ ε (w z.1 z.2) +
        8 * L ^ 2 / κ * ε ^ (1 + σ) * ∑ i, DZ i z.1 z.2 ^ 2 +
        4 * ((w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|))
      (volume.restrict (Ioo s t ×ˢ (Ω ∩ B))) := q12.add q3
  rw [hset, integral_add q123 q4, integral_add q12 q3, integral_add q1 q2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul] at hmain
  have hend : 0 ≤ ∫ x in Ω, η x ^ 2 * (cellG σ ε (w t x) * cellW Λ σ z₀ (Z t x)) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (mul_nonneg (hGpos _).le (zero_le_one.trans (hW1 _)))
  have hsτ : s ∈ Icc 0 τ := ⟨hs, hst.trans ht⟩
  have hGs : Integrable (fun x => cellG σ ε (w s x)) (volume.restrict Ω) := by
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := -K) (b := K)).exists_bound_of_continuousOn
      hGc.continuous.continuousOn
    refine Integrable.of_bound (hGc.continuous.comp_aestronglyMeasurable
      (hw.cont.1 s hsτ).aestronglyMeasurable) D ?_
    filter_upwards [bw s hsτ] with x hx using hD _ (abs_le.mp hx)
  have hstart : (∫ x in Ω, η x ^ 2 * (cellG σ ε (w s x) * cellW Λ σ z₀ (Z s x))) ≤
      2 * ∫ x in Ω ∩ B, cellG σ ε (w s x) := by
    rw [← setIntegral_indicator hB, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _)
      (mul_nonneg (hGpos _).le (zero_le_one.trans (hW1 _)))) ((hGs.indicator hB).const_mul 2) ?_
    filter_upwards [hosc s ⟨le_rfl, hst⟩] with x hx
    by_cases hxB : x ∈ B
    · change _ ≤ 2 * B.indicator (fun x => cellG σ ε (w s x)) x
      rw [indicator_of_mem hxB]
      calc η x ^ 2 * (cellG σ ε (w s x) * cellW Λ σ z₀ (Z s x)) ≤
          1 * (cellG σ ε (w s x) * 2) := by
            have := (hGpos (w s x)).le
            have := zero_le_one.trans (hW1 (Z s x))
            gcongr
            · exact pow_le_one₀ (hη1 _).1 (hη1 _).2
            · exact hW2 (hx hxB)
        _ = _ := by ring
    · change _ ≤ 2 * B.indicator (fun x => cellG σ ε (w s x)) x
      rw [indicator_of_notMem hxB, (hηB _ hxB).1]
      simp
  linarith

private theorem cell_estimate (hΩ : IsSmoothBoundedDomain Ω) {κ A L : ℝ} (hκ : 0 < κ) (hκA : κ ≤ A)
    (hL : 0 ≤ L) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (τ F₀ K : ℝ) (w Z : ℝ → E n → ℝ)
      (Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ) (Fw FZ : ℝ → E n → ℝ), 0 ≤ F₀ →
      Evol Ω τ w Dw Jw Fw → (∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K) →
      Sol Ω τ κ A F₀ K Z DZ JZ FZ → DiffFlux Ω τ κ A L w Dw DZ Jw →
      ∀ σ ε : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < ε → ∀ (x₀ : E n) (ρ s t z₀ : ℝ), 0 < ρ → 0 ≤ s →
      s ≤ t → t ≤ τ →
      (∀ r ∈ Icc s t, ∀ᵐ x ∂volume.restrict Ω, x ∈ ball x₀ (2 * ρ) → |Z r x - z₀| ≤ ε₀) →
      σ * (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ ρ),
          (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2) ≤
        C * ((∫ x in Ω ∩ ball x₀ (2 * ρ), (w s x ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) +
          1 / (σ * ρ ^ 2) * (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)),
            (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) +
          (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)),
            (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|) +
          F₀ * (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)),
            (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) +
          ε ^ (1 + σ) * ∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)), ∑ i, DZ i z.1 z.2 ^ 2) := by
  have hA : 0 < A := hκ.trans_le hκA
  obtain ⟨Cη, hCη, hcut⟩ := exists_cutoff n
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = 32 * L ^ 2 / κ ^ 2 + 1 := ⟨_, rfl⟩
  have hΛ : 1 ≤ Λ := by
    rw [hΛdef]
    have : 0 ≤ 32 * L ^ 2 / κ ^ 2 := by positivity
    linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛL : 32 * L ^ 2 ≤ κ ^ 2 * Λ := by
    have : κ ^ 2 * Λ = 32 * L ^ 2 + κ ^ 2 := by
      rw [hΛdef]
      field_simp
    have := sq_nonneg κ
    linarith
  have hAL : 0 < A + L := by linarith
  obtain ⟨ε₀, hε₀def⟩ : ∃ ε₀, ε₀ = κ / (16 * (A + L) * Λ) := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by
    rw [hε₀def]
    positivity
  have hrel : 16 * (A + L) * (Λ * ε₀) = κ := by
    rw [hε₀def]
    field_simp
  have hΛε : ε₀ ≤ Λ * ε₀ := by nlinarith
  have h2 : 16 * L * ε₀ ≤ κ := by
    calc 16 * L * ε₀ ≤ 16 * (A + L) * (Λ * ε₀) := by
          gcongr
          linarith
      _ = κ := hrel
  have h2' : 16 * A * (Λ * ε₀) ≤ κ := by
    calc 16 * A * (Λ * ε₀) ≤ 16 * (A + L) * (Λ * ε₀) := by
          gcongr
          linarith
      _ = κ := hrel
  have h3' : 16 * (Λ * ε₀) ≤ 1 := by
    have h : 16 * (Λ * ε₀) * A ≤ 1 * A := by linarith
    exact le_of_mul_le_mul_right h hA
  have h1 : 256 * A ^ 2 * (Λ * ε₀ ^ 2) ≤ κ ^ 2 := by
    calc 256 * A ^ 2 * (Λ * ε₀ ^ 2) = (16 * A) ^ 2 * ((Λ * ε₀) * ε₀) := by ring
      _ ≤ (16 * A) ^ 2 * ((Λ * ε₀) * (Λ * ε₀)) := by gcongr
      _ = (16 * A * (Λ * ε₀)) ^ 2 := by ring
      _ ≤ κ ^ 2 := by gcongr
  have h4 : Λ * ε₀ ^ 2 ≤ 1 := by
    calc Λ * ε₀ ^ 2 = (Λ * ε₀) * ε₀ := by ring
      _ ≤ 1 * 1 := by
        gcongr
        · linarith
        · linarith
      _ = 1 := one_mul 1
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (64 * A ^ 2 + 64 * L ^ 2 + κ ^ 2) / κ := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 6 + C₁ * Cη + 8 * L ^ 2 / κ := ⟨_, rfl⟩
  have hc1 : 0 ≤ C₁ * Cη := by positivity
  have hc2 : 0 ≤ 8 * L ^ 2 / κ := by positivity
  have hM0 : 0 < M := by linarith
  refine ⟨ε₀, 4 / κ * M, hε₀, by positivity, ?_⟩
  intro τ F₀ K w Z Dw Jw DZ JZ Fw FZ hF₀ hw bw hZ hJ σ ε hσ hσ1 hε x₀ ρ s t z₀ hρ hs hst ht hosc
  obtain ⟨η, hη, hηc, hη1, hηr, hηR, hηb⟩ := hcut x₀ ρ (2 * ρ) hρ (by linarith)
  have hmain := cell_dissipation hΩ hκ hL hΛ hΛL h1 h2 (by linarith) h4 hw bw hZ hJ hσ
    hσ1 hε measurableSet_ball hη hηc hη1 hηR hηb hs hst ht hosc
  have ho : MeasurableSet Ω :=
    (WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.smoothDomain_isOpen
      hΩ).measurableSet
  have hle : volume.restrict (Ioo s t ×ˢ Ω) ≤ cylMeasure τ Ω :=
    Measure.restrict_mono (prod_mono (Ioo_subset_Ioo hs ht) Subset.rfl) le_rfl
  have hX : Integrable (fun z : ℝ × E n => η z.2 ^ 2 *
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2)
      (volume.restrict (Ioo s t ×ˢ Ω)) := by
    have hw0 := cell_bd_uncurry hs ht hw.l2h1.1.aestronglyMeasurable bw
    have hc3 : Continuous fun x => η x ^ 2 := hη.continuous.pow 2
    have e0 : CellBd (volume.restrict (Ioo s t ×ˢ Ω)) fun z => η z.2 ^ 2 :=
      ⟨(hc3.comp continuous_snd).aestronglyMeasurable, 1, ae_of_all _ fun z => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hη1 _).1 (hη1 _).2⟩
    exact cell_bd_integrable (cell_bd_mul e0
      (cell_bd_comp hw0 (cell_contDiff_rpow hε ((σ - 1) / 2)).continuous))
      (integrable_finsetSum _ fun i _ =>
        ((hw.l2h1.2.1 i).mono_measure hle).integrable_sq)
  have hleft : (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ ρ),
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2) ≤
      ∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 * (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) *
        ∑ i, Dw i z.1 z.2 ^ 2 := by
    have hsub : Ioo s t ×ˢ (Ω ∩ ball x₀ ρ) ⊆ Ioo s t ×ˢ Ω :=
      prod_mono Subset.rfl inter_subset_left
    rw [setIntegral_congr_fun (g := fun z : ℝ × E n => η z.2 ^ 2 *
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2)
      (measurableSet_Ioo.prod (ho.inter measurableSet_ball)) fun z hz => by
        simp only [hηr z.2 hz.2.2, one_pow, one_mul]]
    refine setIntegral_mono_set hX (ae_of_all _ fun z => ?_)
      (Eventually.of_forall fun x hx => hsub hx)
    have : 0 ≤ (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) := by positivity
    have : 0 ≤ ∑ i, Dw i z.1 z.2 ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [Pi.zero_apply]
    positivity
  have hG0 (y : ℝ) : 0 ≤ cellG σ ε y := (cell_power hσ hσ1 hε y).2.1.le
  have i1 : 0 ≤ ∫ x in Ω ∩ ball x₀ (2 * ρ), cellG σ ε (w s x) := integral_nonneg fun x => hG0 _
  have i2 : 0 ≤ ∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)), cellG σ ε (w z.1 z.2) :=
    integral_nonneg fun x => hG0 _
  have i3 : 0 ≤ ∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)),
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2| := integral_nonneg fun x => by positivity
  have i4 : 0 ≤ ∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)), ∑ i, DZ i z.1 z.2 ^ 2 :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE : 0 ≤ ε ^ (1 + σ) := by positivity
  change σ * _ ≤ 4 / κ * M * ((∫ x in Ω ∩ ball x₀ (2 * ρ), cellG σ ε (w s x)) +
    1 / (σ * ρ ^ 2) * (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)), cellG σ ε (w z.1 z.2)) + _ +
    F₀ * (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)), cellG σ ε (w z.1 z.2)) + _)
  rw [← hC₁] at hmain
  generalize (∫ x in Ω ∩ ball x₀ (2 * ρ), cellG σ ε (w s x)) = I₁ at *
  generalize (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)), cellG σ ε (w z.1 z.2)) = I₂ at *
  generalize (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)),
    (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|) = I₃ at *
  generalize (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ (2 * ρ)), ∑ i, DZ i z.1 z.2 ^ 2) = I₄ at *
  generalize (∫ z in Ioo s t ×ˢ Ω, η z.2 ^ 2 * (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) *
        ∑ i, Dw i z.1 z.2 ^ 2) = X at *
  generalize (∫ z in Ioo s t ×ˢ (Ω ∩ ball x₀ ρ),
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2) = X' at *
  have hR : 2 * ρ - ρ = ρ := by ring
  rw [hR] at hmain
  have k1 : 2 * I₁ ≤ M * I₁ := mul_le_mul_of_nonneg_right (by linarith) i1
  have k2 : C₁ * (Cη / ρ ^ 2) / σ * I₂ ≤ M * (1 / (σ * ρ ^ 2) * I₂) := by
    have h5 : C₁ * (Cη / ρ ^ 2) / σ * I₂ = C₁ * Cη * (1 / (σ * ρ ^ 2) * I₂) := by
      field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k3 : 4 * I₃ ≤ M * I₃ := mul_le_mul_of_nonneg_right (by linarith) i3
  have k4 : F₀ * I₂ ≤ M * (F₀ * I₂) := by
    have h5 : 1 * (F₀ * I₂) ≤ M * (F₀ * I₂) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have k5 : 8 * L ^ 2 / κ * ε ^ (1 + σ) * I₄ ≤ M * (ε ^ (1 + σ) * I₄) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k6 : κ / 4 * σ * X' ≤ κ / 4 * σ * X := mul_le_mul_of_nonneg_left hleft (by positivity)
  have k7 : κ / 4 * (σ * X') ≤ M * (I₁ + 1 / (σ * ρ ^ 2) * I₂ + I₃ + F₀ * I₂ +
      ε ^ (1 + σ) * I₄) := by linarith
  calc σ * X' = 4 / κ * (κ / 4 * (σ * X')) := by field_simp
    _ ≤ 4 / κ * (M * (I₁ + 1 / (σ * ρ ^ 2) * I₂ + I₃ + F₀ * I₂ + ε ^ (1 + σ) * I₄)) :=
      mul_le_mul_of_nonneg_left k7 (by positivity)
    _ = _ := by ring

private theorem grad_rpow_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p := by
  have h := NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp hp1
  exact_mod_cast h

private theorem grad_sq_rpow {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : (a ^ 2) ^ (p / 2) = a ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring

private theorem grad_pt1 {w K σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : |w| ≤ K) : (w ^ 2 + ε ^ 2) ^ ((1 + σ) / 2) ≤ max 1 K * |w| + ε := by
  have h1 := grad_rpow_add (sq_nonneg w) (sq_nonneg ε) (p := (1 + σ) / 2) (by linarith)
    (by linarith)
  rw [← sq_abs w, grad_sq_rpow (abs_nonneg w), grad_sq_rpow hε.le] at h1
  have h2 : ε ^ (1 + σ) ≤ ε := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith : (1 : ℝ) ≤ 1 + σ)
  have h3 : |w| ^ (1 + σ) ≤ max 1 K * |w| := by
    rw [Real.rpow_add_of_nonneg (abs_nonneg w) zero_le_one hσ.le, Real.rpow_one, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg w)
    calc |w| ^ σ ≤ (max 1 K) ^ σ :=
          Real.rpow_le_rpow (abs_nonneg w) (hw.trans (le_max_right _ _)) hσ.le
      _ ≤ (max 1 K) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith)
      _ = max 1 K := Real.rpow_one _
  rw [← sq_abs w]
  linarith

private theorem grad_pt2 {w K σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : |w| ≤ K) : (w ^ 2 + ε ^ 2) ^ (σ / 2) ≤ K + 1 := by
  have hK : 0 ≤ K := (abs_nonneg w).trans hw
  have h0 : w ^ 2 + ε ^ 2 ≤ (K + 1) ^ 2 := by
    rw [← sq_abs w]
    nlinarith [abs_nonneg w]
  calc (w ^ 2 + ε ^ 2) ^ (σ / 2) ≤ ((K + 1) ^ 2) ^ (σ / 2) :=
        Real.rpow_le_rpow (by positivity) h0 (by linarith)
    _ = (K + 1) ^ σ := grad_sq_rpow (by linarith) σ
    _ ≤ (K + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = K + 1 := Real.rpow_one _

private theorem grad_pt3 {w σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (w ^ 2 + ε ^ 2) ^ ((1 - σ) / 2) ≤ |w| ^ (1 - σ) + √ε := by
  have h1 := grad_rpow_add (sq_nonneg w) (sq_nonneg ε) (p := (1 - σ) / 2) (by linarith)
    (by linarith)
  rw [← sq_abs w, grad_sq_rpow (abs_nonneg w), grad_sq_rpow hε.le] at h1
  have h2 : ε ^ (1 - σ) ≤ √ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  rw [← sq_abs w]
  linarith

/-- The sum of the integrals over the pieces of a cover. -/
private theorem grad_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (P : Finset ι)
    {A : Set α}
    {B : ι → Set α} (hB : ∀ p, MeasurableSet (B p)) {f : α → ℝ} (hf : IntegrableOn f A μ) :
    ∑ p ∈ P, ∫ x in A ∩ B p, f x ∂μ =
      ∫ x in A, (∑ p ∈ P, (B p).indicator (fun _ => (1 : ℝ)) x) * f x ∂μ := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← setIntegral_indicator (hB p)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B p <;> simp [hx]
  · intro p _
    refine (hf.indicator (hB p)).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ B p <;> simp [hx]

private theorem grad_ind_integrable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (P : Finset ι)
    {A : Set α} {B : ι → Set α} (hB : ∀ p, MeasurableSet (B p)) {f : α → ℝ}
    (hf : IntegrableOn f A μ) :
    IntegrableOn (fun x => (∑ p ∈ P, (B p).indicator (fun _ => (1 : ℝ)) x) * f x) A μ := by
  simp_rw [Finset.sum_mul]
  refine integrable_finsetSum _ fun p _ => (hf.indicator (hB p)).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ B p <;> simp [hx]

private theorem grad_sum_lower {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (P : Finset ι)
    {A : Set α}
    (hA : MeasurableSet A) {B : ι → Set α} (hB : ∀ p, MeasurableSet (B p))
    (hc : A ⊆ ⋃ p ∈ P, B p) {f : α → ℝ} (hf : IntegrableOn f A μ) (h0 : ∀ x, 0 ≤ f x) :
    ∫ x in A, f x ∂μ ≤ ∑ p ∈ P, ∫ x in A ∩ B p, f x ∂μ := by
  rw [grad_sum_eq P hB hf]
  refine setIntegral_mono_on hf (grad_ind_integrable P hB hf) hA fun x hx => ?_
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hc hx)
  refine le_mul_of_one_le_left (h0 x) ?_
  calc (1 : ℝ) = (B p).indicator (fun _ => (1 : ℝ)) x := by simp [hxp]
    _ ≤ _ := Finset.single_le_sum (f := fun p => (B p).indicator (fun _ => (1 : ℝ)) x)
      (fun q _ => indicator_nonneg (fun _ _ => zero_le_one) x) hp

private theorem grad_sum_upper {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (P : Finset ι)
    {A : Set α}
    (hA : MeasurableSet A) {B : ι → Set α} (hB : ∀ p, MeasurableSet (B p)) {N : ℝ}
    (hc : ∀ x, ∑ p ∈ P, (B p).indicator (fun _ => (1 : ℝ)) x ≤ N) {f : α → ℝ}
    (hf : IntegrableOn f A μ) (h0 : ∀ x, 0 ≤ f x) :
    ∑ p ∈ P, ∫ x in A ∩ B p, f x ∂μ ≤ N * ∫ x in A, f x ∂μ := by
  rw [grad_sum_eq P hB hf, ← integral_const_mul]
  exact setIntegral_mono_on (grad_ind_integrable P hB hf) (hf.const_mul N) hA fun x _ =>
    mul_le_mul_of_nonneg_right (hc x) (h0 x)

/-- Hölder's inequality for the exponent `1 - σ`. -/
private theorem grad_holder {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {W : α → ℝ}
    (hW : Integrable W ν) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) :
    ∫ x, |W x| ^ (1 - σ) ∂ν ≤ ν.real univ ^ σ * (∫ x, |W x| ∂ν) ^ (1 - σ) := by
  have hpq : (1 / (1 - σ)).HolderConjugate (1 / σ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, by simp⟩
  have h1 : (1 : ℝ) - σ ≠ 0 := by linarith
  have hm : MemLp (fun x => |W x| ^ (1 - σ)) (ENNReal.ofReal (1 / (1 - σ))) ν := by
    have h2 := (memLp_one_iff_integrable.mpr hW).norm_rpow_div (ENNReal.ofReal (1 - σ))
    rw [ENNReal.toReal_ofReal (by linarith)] at h2
    rwa [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq (f := fun x => |W x| ^ (1 - σ))
    (g := fun _ => (1 : ℝ)) (ae_of_all _ fun x => by positivity)
    (ae_of_all _ fun x => zero_le_one) hm (memLp_const 1)
  simp only [mul_one, one_div, inv_inv, Real.one_rpow, integral_const, smul_eq_mul] at h
  rw [mul_comm]
  refine h.trans_eq ?_
  congr 2
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (|W x| ^ (1 - σ)) ^ (1 - σ)⁻¹ = |W x|
  rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ h1, Real.rpow_one]

/-- The Cauchy–Schwarz inequality for square integrable functions. -/
private theorem grad_cauchy {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * ∫ x, g x ^ 2 ∂ν := by
  have h1 := hf.integrable_sq
  have h2 := hg.integrable_sq
  have h3 : Integrable (fun x => f x * g x) ν := hf.integrable_mul hg
  have h (l : ℝ) : 0 ≤ (∫ x, f x ^ 2 ∂ν) * (l * l) + (-2 * ∫ x, f x * g x ∂ν) * l +
      ∫ x, g x ^ 2 ∂ν := by
    have h4 : 0 ≤ ∫ x, (l * f x - g x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
    have h5 : ∫ x, (l * f x - g x) ^ 2 ∂ν = ∫ x, ((l * l) * f x ^ 2 + (-2 * l) * (f x * g x) +
        g x ^ 2) ∂ν := by
      congr 1
      ext x
      ring
    rw [h5, integral_add (f := fun x => (l * l) * f x ^ 2 + (-2 * l) * (f x * g x))
      ((h1.const_mul _).add (h3.const_mul _)) h2,
      integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul] at h4
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- The weighted energy bound gives an `L¹` bound of the gradient. -/
private theorem grad_l1 {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {W : α → ℝ}
    (hW : AEStronglyMeasurable W ν) {K : ℝ} (hK : ∀ᵐ x ∂ν, |W x| ≤ K) {D : Fin n → α → ℝ}
    (hD : ∀ i, MemLp (D i) 2 ν) {σ m Y C₁ E V : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hm : 0 ≤ m)
    (hY : 0 ≤ Y) (hC₁ : 0 ≤ C₁) (hV : 1 ≤ V) (hν : ν.real univ ≤ m * V)
    (hWY : ∫ x, |W x| ∂ν ≤ m * Y)
    (hen : ∀ ε, 0 < ε → ε ≤ 1 →
      σ * ∫ x, (W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, D i x ^ 2 ∂ν ≤ C₁ * Y + E * ε) :
    ∫ x, ∑ i, |D i x| ∂ν ≤ √(n * C₁ * V) * √(m / σ) * Y ^ (1 - σ / 2) := by
  have hWi : Integrable W ν := by
    refine Integrable.of_bound hW K (hK.mono fun x hx => ?_)
    rwa [Real.norm_eq_abs]
  let q (x : α) := ∑ i, |D i x|
  have hq0 (x : α) : 0 ≤ q x := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hq2 : MemLp q 2 ν := memLp_finsetSum _ fun i _ => (hD i).abs
  have hqq (x : α) : q x ^ 2 ≤ n * ∑ i, D i x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |D i x|)
    simpa using this
  have hSi : Integrable (fun x => ∑ i, D i x ^ 2) ν :=
    integrable_finsetSum _ fun i _ => (hD i).integrable_sq
  have hB : ∫ x, |W x| ^ (1 - σ) ∂ν ≤ m * V * Y ^ (1 - σ) := by
    refine (grad_holder hWi hσ hσ1).trans ?_
    have h0 : 0 ≤ ∫ x, |W x| ∂ν := integral_nonneg fun x => abs_nonneg _
    calc _ ≤ (m * V) ^ σ * (m * Y) ^ (1 - σ) := by
          refine mul_le_mul (Real.rpow_le_rpow measureReal_nonneg hν hσ.le)
            (Real.rpow_le_rpow h0 hWY (by linarith)) (Real.rpow_nonneg h0 _) (by positivity)
      _ = (m ^ σ * m ^ (1 - σ)) * V ^ σ * Y ^ (1 - σ) := by
          rw [Real.mul_rpow hm (by linarith), Real.mul_rpow hm hY]
          ring
      _ = m * V ^ σ * Y ^ (1 - σ) := by
          rw [← Real.rpow_add_of_nonneg hm hσ.le (by linarith)]
          simp
      _ ≤ m * V * Y ^ (1 - σ) := by
          have : V ^ σ ≤ V := by
            simpa using Real.rpow_le_rpow_of_exponent_le hV (by linarith : σ ≤ 1)
          gcongr
  have key (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : (∫ x, q x ∂ν) ^ 2 ≤
      n * ((C₁ * Y + E * ε) / σ) * (m * V * Y ^ (1 - σ) + √ε * ν.real univ) := by
    have hpos (x : α) : 0 < W x ^ 2 + ε ^ 2 := by positivity
    have hbm (p : ℝ) : AEStronglyMeasurable (fun x => (W x ^ 2 + ε ^ 2) ^ p) ν :=
      (((hW.aemeasurable.pow_const 2).add_const _).pow_const p).aestronglyMeasurable
    -- the two factors
    have hf : MemLp (fun x => (W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 4) * q x) 2 ν := by
      refine hq2.of_le_mul (c := (ε ^ 2) ^ ((σ - 1) / 4)) ((hbm _).mul hq2.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (W x)])
        (by linarith)
    have hKb : ∀ᵐ x ∂ν, (W x ^ 2 + ε ^ 2) ≤ K ^ 2 + 1 := hK.mono fun x hx => by
      have : W x ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (W x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      nlinarith
    have hg : MemLp (fun x => (W x ^ 2 + ε ^ 2) ^ ((1 - σ) / 4)) 2 ν := by
      refine MemLp.of_bound (hbm _) ((K ^ 2 + 1) ^ ((1 - σ) / 4)) (hKb.mono fun x hx => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
      exact Real.rpow_le_rpow (hpos x).le hx (by linarith)
    have hcs := grad_cauchy hf hg
    have e1 : ∫ x, (W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 4) * q x * (W x ^ 2 + ε ^ 2) ^ ((1 - σ) / 4) ∂ν =
        ∫ x, q x ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 4) * q x * (W x ^ 2 + ε ^ 2) ^ ((1 - σ) / 4) = q x
      rw [mul_right_comm, ← Real.rpow_add (hpos x)]
      rw [show (σ - 1) / 4 + (1 - σ) / 4 = 0 by ring, Real.rpow_zero, one_mul]
    have e2 (p : ℝ) (x : α) : ((W x ^ 2 + ε ^ 2) ^ (p / 4)) ^ 2 = (W x ^ 2 + ε ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos x).le]
      congr 1
      push_cast
      ring
    rw [e1] at hcs
    refine hcs.trans (mul_le_mul ?_ ?_ (integral_nonneg fun x => sq_nonneg _) ?_)
    · have h1 := hen ε hε hε1
      have h2 : ∫ x, (W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, D i x ^ 2 ∂ν ≤
          (C₁ * Y + E * ε) / σ := by
        rw [le_div_iff₀ hσ]
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ?_
        (ae_of_all _ fun x => ?_)
      · refine (hSi.bdd_mul (c := (ε ^ 2) ^ ((σ - 1) / 2)) (hbm _)
          (ae_of_all _ fun x => ?_)).const_mul _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos x).le _)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (W x)])
          (by linarith)
      · change ((W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 4) * q x) ^ 2 ≤
          n * ((W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, D i x ^ 2)
        rw [mul_pow, e2, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hqq x) (Real.rpow_nonneg (hpos x).le _)
    · refine le_trans (b := ∫ x, (|W x| ^ (1 - σ) + √ε) ∂ν) ?_ ?_
      · have hint : Integrable (fun x => |W x| ^ (1 - σ)) ν := by
          refine Integrable.of_bound ((continuous_abs.comp_aestronglyMeasurable
            hW).aemeasurable.pow_const _).aestronglyMeasurable (K ^ (1 - σ))
            (hK.mono fun x hx => ?_)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)
        refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          (hint.add (integrable_const _)) (ae_of_all _ fun x => ?_)
        change ((W x ^ 2 + ε ^ 2) ^ ((1 - σ) / 4)) ^ 2 ≤ |W x| ^ (1 - σ) + √ε
        rw [e2]
        exact grad_pt3 hσ hσ1 hε hε1
      · have hint : Integrable (fun x => |W x| ^ (1 - σ)) ν := by
          refine Integrable.of_bound ((continuous_abs.comp_aestronglyMeasurable
            hW).aemeasurable.pow_const _).aestronglyMeasurable (K ^ (1 - σ))
            (hK.mono fun x hx => ?_)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)
        rw [integral_add hint (integrable_const _), integral_const, smul_eq_mul, mul_comm √ε]
        linarith
    · have h1 := hen ε hε hε1
      have h2 : 0 ≤ ∫ x, (W x ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, D i x ^ 2 ∂ν :=
        integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (hpos x).le _)
          (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have : 0 ≤ C₁ * Y + E * ε := (mul_nonneg hσ.le h2).trans h1
      positivity
  -- let `ε → 0`
  have hlim : (∫ x, q x ∂ν) ^ 2 ≤ n * (C₁ * Y / σ) * (m * V * Y ^ (1 - σ)) := by
    have hc : ContinuousAt (fun ε : ℝ => n * ((C₁ * Y + E * ε) / σ) *
        (m * V * Y ^ (1 - σ) + √ε * ν.real univ)) 0 := by fun_prop
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [mul_zero, add_zero, Real.sqrt_zero, zero_mul] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε using key ε hε.1 hε.2
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hlim.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← Real.rpow_natCast (Y ^ (1 - σ / 2)), ← Real.rpow_mul hY]
  rw [show (1 - σ / 2) * ((2 : ℕ) : ℝ) = 1 + (1 - σ) by push_cast; ring,
    Real.rpow_add_of_nonneg hY zero_le_one (by linarith), Real.rpow_one]
  ring

/-- Integration over `(s, t) × Ω` of a function with bounded slice integrals. -/
private theorem grad_slab {s t Y : ℝ} (hst : s ≤ t) {f : ℝ × E n → ℝ}
    (hf : IntegrableOn f (Ioo s t ×ˢ Ω)) (h : ∀ r ∈ Icc s t, ∫ x in Ω, f (r, x) ≤ Y) :
    ∫ z in Ioo s t ×ˢ Ω, f z ≤ (t - s) * Y := by
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [setIntegral_prod f hf]
  have hi : IntegrableOn (fun r => ∫ x in Ω, f (r, x)) (Ioo s t) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hf
    exact hf.integral_prod_left
  calc _ ≤ ∫ _ in Ioo s t, Y := setIntegral_mono_on hi (integrableOn_const (by simp))
        measurableSet_Ioo fun r hr => h r (Ioo_subset_Icc_self hr)
    _ = (t - s) * Y := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hst, smul_eq_mul]

private theorem grad_cyl_ae {τ K : ℝ} {w : ℝ → E n → ℝ}
    (hm : AEStronglyMeasurable (uncurry w) (cylMeasure τ Ω))
    (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K) :
    ∀ᵐ z ∂cylMeasure τ Ω, |w z.1 z.2| ≤ K := by
  refine WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.ae_cylMeasure_of_slices
    (p := fun z => |w z.1 z.2| ≤ K) ?_ fun t ht => bw t (Ioo_subset_Icc_self ht)
  exact nullMeasurableSet_le (continuous_abs.comp_aestronglyMeasurable hm).aemeasurable
    aemeasurable_const

/-- The energy bound on a slab, summed over the cells. -/
private theorem grad_energy {τ κ A F₀ K : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hF₀ : 0 ≤ F₀)
    (hK : 0 ≤ K)
    {w Z : ℝ → E n → ℝ} {Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ} {Fw FZ : ℝ → E n → ℝ}
    (hw : Evol Ω τ w Dw Jw Fw) (bw : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K)
    (hZ : Sol Ω τ κ A F₀ K Z DZ JZ FZ) {σ s t Y ρ C₀ N : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ) (hρ : 0 < ρ) (hts : t - s ≤ σ * ρ ^ 2)
    (hC₀ : 0 ≤ C₀) (hY : ∀ r ∈ Icc s t, ∫ x in Ω, |w r x| ≤ Y)
    (hY' : ∫ z in Ioo s t ×ˢ Ω, |Fw z.1 z.2| ≤ Y) {P : Finset (E n)}
    (hP : Ω ⊆ ⋃ p ∈ P, ball p ρ)
    (hN : ∀ x, ∑ p ∈ P, (ball p (2 * ρ)).indicator (fun _ => (1 : ℝ)) x ≤ N)
    (hcell : ∀ ε, 0 < ε → ∀ p ∈ P, σ * (∫ z in Ioo s t ×ˢ (Ω ∩ ball p ρ),
        (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2) ≤
      C₀ * ((∫ x in Ω ∩ ball p (2 * ρ), (w s x ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) +
        1 / (σ * ρ ^ 2) * (∫ z in Ioo s t ×ˢ (Ω ∩ ball p (2 * ρ)),
          (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) +
        (∫ z in Ioo s t ×ˢ (Ω ∩ ball p (2 * ρ)),
          (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|) +
        F₀ * (∫ z in Ioo s t ×ˢ (Ω ∩ ball p (2 * ρ)),
          (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) +
        ε ^ (1 + σ) * ∫ z in Ioo s t ×ˢ (Ω ∩ ball p (2 * ρ)), ∑ i, DZ i z.1 z.2 ^ 2)) :
    ∃ G : ℝ, ∀ ε, 0 < ε → ε ≤ 1 → σ * ∫ z in Ioo s t ×ˢ Ω,
        (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2 ≤
      C₀ * N * (2 * max 1 K + K + 1 + F₀ * max 1 K * τ) * Y + G * ε := by
  have ho : IsOpen Ω :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.smoothDomain_isOpen hΩ
  have hΩm : MeasurableSet Ω := ho.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_domain hΩ
  have hfinΩ : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hN0 : 0 ≤ N := le_trans (Finset.sum_nonneg fun p _ =>
    indicator_nonneg (fun _ _ => zero_le_one) (0 : E n)) (hN 0)
  have hY0 : 0 ≤ Y := (integral_nonneg fun x => abs_nonneg _).trans (hY s ⟨le_rfl, hst⟩)
  let Q : Set (ℝ × E n) := Ioo s t ×ˢ Ω
  have hQm : MeasurableSet Q := measurableSet_Ioo.prod hΩm
  have hQle : volume.restrict Q ≤ cylMeasure τ Ω := Measure.restrict_mono
    (prod_mono (Ioo_subset_Ioo hs ht) subset_rfl) le_rfl
  have hQfin : volume Q ≠ ⊤ :=
    ((Metric.isBounded_Ioo s t).prod hΩ.isBounded).measure_lt_top.ne
  have hQF : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQfin.lt_top⟩
  have hbQ : ∀ᵐ z ∂volume.restrict Q, |w z.1 z.2| ≤ K :=
    ae_mono hQle (grad_cyl_ae hw.l2h1.1.aestronglyMeasurable bw)
  have hwm : AEStronglyMeasurable (fun z : ℝ × E n => w z.1 z.2) (volume.restrict Q) :=
    hw.l2h1.1.aestronglyMeasurable.mono_measure hQle
  have hsm : AEStronglyMeasurable (w s) (volume.restrict Ω) :=
    (hw.cont.1 s ⟨hs, hst.trans ht⟩).aestronglyMeasurable
  have hbs := bw s ⟨hs, hst.trans ht⟩
  have hFi : Integrable (fun z : ℝ × E n => |Fw z.1 z.2|) (volume.restrict Q) :=
    ((hw.memF.mono_measure hQle).integrable one_le_two).abs
  have hwi : Integrable (fun z : ℝ × E n => |w z.1 z.2|) (volume.restrict Q) :=
    ((hw.l2h1.1.mono_measure hQle).integrable one_le_two).abs
  have hDi : Integrable (fun z : ℝ × E n => ∑ i, Dw i z.1 z.2 ^ 2) (volume.restrict Q) :=
    integrable_finsetSum _ fun i _ => ((hw.l2h1.2.1 i).mono_measure hQle).integrable_sq
  have hZi : Integrable (fun z : ℝ × E n => ∑ i, DZ i z.1 z.2 ^ 2) (volume.restrict Q) :=
    integrable_finsetSum _ fun i _ => ((hZ.evol.l2h1.2.1 i).mono_measure hQle).integrable_sq
  have hset (r : ℝ) (p : E n) : Ioo s t ×ˢ (Ω ∩ ball p r) = Q ∩ (univ ×ˢ ball p r) := by
    rw [prod_inter_prod, inter_univ]
  have hBm (r : ℝ) (p : E n) : MeasurableSet ((univ : Set ℝ) ×ˢ ball p r) :=
    MeasurableSet.univ.prod measurableSet_ball
  have hcov : Q ⊆ ⋃ p ∈ P, (univ : Set ℝ) ×ˢ ball p ρ := fun z hz => by
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hP hz.2)
    exact mem_iUnion₂.mpr ⟨p, hp, mem_univ _, hzp⟩
  have hN' (z : ℝ × E n) :
      ∑ p ∈ P, ((univ : Set ℝ) ×ˢ ball p (2 * ρ)).indicator (fun _ => (1 : ℝ)) z ≤ N := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (hN z.2)
    by_cases h : z.2 ∈ ball p (2 * ρ) <;> simp [indicator, h]
  let M := max 1 K
  have hM : 1 ≤ M := le_max_left _ _
  let V₀ := volume.real Ω
  have hV₀ : 0 ≤ V₀ := measureReal_nonneg
  let G₀ := ∫ z in Q, ∑ i, DZ i z.1 z.2 ^ 2
  have hG₀ : 0 ≤ G₀ := integral_nonneg fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨C₀ * N * (2 * V₀ + F₀ * τ * V₀ + G₀), fun ε hε hε1 => ?_⟩
  have hpos (a : ℝ) : 0 < a ^ 2 + ε ^ 2 := by positivity
  have hpm (p : ℝ) : AEStronglyMeasurable (fun z : ℝ × E n => (w z.1 z.2 ^ 2 + ε ^ 2) ^ p)
      (volume.restrict Q) :=
    (((hwm.aemeasurable.pow_const 2).add_const _).pow_const p).aestronglyMeasurable
  have hg1 : Integrable (fun z : ℝ × E n => (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((1 + σ) / 2))
      (volume.restrict Q) := by
    refine Integrable.of_bound (hpm _) (M * K + ε) (hbQ.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos _).le _)]
    exact (grad_pt1 hσ hσ1 hε hε1 hz).trans (by gcongr)
  have hg0 : Integrable (fun x => (w s x ^ 2 + ε ^ 2) ^ ((1 + σ) / 2)) (volume.restrict Ω) := by
    refine Integrable.of_bound (((hsm.aemeasurable.pow_const 2).add_const _).pow_const
      _).aestronglyMeasurable (M * K + ε) (hbs.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos _).le _)]
    exact (grad_pt1 hσ hσ1 hε hε1 hz).trans (by gcongr)
  have hk : Integrable (fun z : ℝ × E n => (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2|)
      (volume.restrict Q) := by
    refine hFi.bdd_mul (c := K + 1) (hpm _) (hbQ.mono fun z hz => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos _).le _)]
    exact grad_pt2 hσ hσ1 hε hε1 hz
  have hf : Integrable (fun z : ℝ × E n =>
      (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2) (volume.restrict Q) := by
    refine hDi.bdd_mul (c := (ε ^ 2) ^ ((σ - 1) / 2)) (hpm _) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos _).le _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (w z.1 z.2)])
      (by linarith)
  -- sum over the cells
  have h1 := grad_sum_lower P hQm (hBm ρ) hcov hf fun z => mul_nonneg
    (Real.rpow_nonneg (hpos _).le _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h2 := grad_sum_upper P hΩm (fun p => measurableSet_ball) hN hg0 fun x =>
    Real.rpow_nonneg (hpos _).le _
  have h3 := grad_sum_upper P hQm (hBm (2 * ρ)) hN' hg1 fun z => Real.rpow_nonneg (hpos _).le _
  have h4 := grad_sum_upper P hQm (hBm (2 * ρ)) hN' hk fun z =>
    mul_nonneg (Real.rpow_nonneg (hpos _).le _) (abs_nonneg _)
  have h5 := grad_sum_upper P hQm (hBm (2 * ρ)) hN' hZi fun z =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h6 := Finset.sum_le_sum (hcell ε hε)
  simp_rw [hset] at h6
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at h6
  -- bounds of the integrals over `Ω` and over the slab
  have b0 : ∫ x in Ω, (w s x ^ 2 + ε ^ 2) ^ ((1 + σ) / 2) ≤ M * Y + ε * V₀ := by
    have hi : Integrable (fun x => |w s x|) (volume.restrict Ω) :=
      ((hw.cont.1 s ⟨hs, hst.trans ht⟩).integrable one_le_two).abs
    calc _ ≤ ∫ x in Ω, (M * |w s x| + ε) := integral_mono_ae hg0
          ((hi.const_mul _).add (integrable_const _))
          (hbs.mono fun x hx => grad_pt1 hσ hσ1 hε hε1 hx)
      _ = M * (∫ x in Ω, |w s x|) + ε * V₀ := by
          rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul, mul_comm ε]
      _ ≤ M * Y + ε * V₀ := by
          have := hY s ⟨le_rfl, hst⟩
          gcongr
  have hvQ : volume.real Q ≤ (t - s) * V₀ := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le hst]
  have b1 : ∫ z in Q, (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((1 + σ) / 2) ≤
      (t - s) * (M * Y + ε * V₀) := by
    have hwY := grad_slab hst hwi hY
    calc _ ≤ ∫ z in Q, (M * |w z.1 z.2| + ε) := integral_mono_ae hg1
          ((hwi.const_mul _).add (integrable_const _))
          (hbQ.mono fun x hx => grad_pt1 hσ hσ1 hε hε1 hx)
      _ = M * (∫ z in Q, |w z.1 z.2|) + ε * volume.real Q := by
          rw [integral_add (hwi.const_mul _) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul, mul_comm ε]
      _ ≤ M * ((t - s) * Y) + ε * ((t - s) * V₀) := by gcongr
      _ = _ := by ring
  have b2 : ∫ z in Q, (w z.1 z.2 ^ 2 + ε ^ 2) ^ (σ / 2) * |Fw z.1 z.2| ≤ (K + 1) * Y := by
    calc _ ≤ ∫ z in Q, (K + 1) * |Fw z.1 z.2| := integral_mono_ae hk (hFi.const_mul _)
          (hbQ.mono fun z hz => mul_le_mul_of_nonneg_right (grad_pt2 hσ hσ1 hε hε1 hz)
            (abs_nonneg _))
      _ = (K + 1) * ∫ z in Q, |Fw z.1 z.2| := integral_const_mul _ _
      _ ≤ (K + 1) * Y := by gcongr
  have hεσ : ε ^ (1 + σ) ≤ ε := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith : (1 : ℝ) ≤ 1 + σ)
  have hσρ : 0 < σ * ρ ^ 2 := by positivity
  have hB : 0 ≤ M * Y + ε * V₀ := by positivity
  have c1 : 1 / (σ * ρ ^ 2) * ((t - s) * (M * Y + ε * V₀)) ≤ M * Y + ε * V₀ := by
    rw [← mul_assoc]
    refine mul_le_of_le_one_left hB ?_
    rw [one_div, inv_mul_le_one₀ hσρ]
    exact hts
  have c2 : (t - s) * (M * Y + ε * V₀) ≤ τ * (M * Y + ε * V₀) :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  calc _ ≤ σ * ∑ p ∈ P, ∫ z in Q ∩ univ ×ˢ ball p ρ,
          (w z.1 z.2 ^ 2 + ε ^ 2) ^ ((σ - 1) / 2) * ∑ i, Dw i z.1 z.2 ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hσ.le
    _ ≤ _ := h6
    _ ≤ C₀ * (N * (M * Y + ε * V₀) + 1 / (σ * ρ ^ 2) * (N * ((t - s) * (M * Y + ε * V₀))) +
          N * ((K + 1) * Y) + F₀ * (N * ((t - s) * (M * Y + ε * V₀))) + ε * (N * G₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        have h5' := mul_le_mul hεσ h5 (Finset.sum_nonneg fun p _ => integral_nonneg fun z =>
          Finset.sum_nonneg fun i _ => sq_nonneg _) hε.le
        gcongr
        · exact h2.trans (mul_le_mul_of_nonneg_left b0 hN0)
        · exact h3.trans (mul_le_mul_of_nonneg_left b1 hN0)
        · exact h4.trans (mul_le_mul_of_nonneg_left b2 hN0)
        · exact h3.trans (mul_le_mul_of_nonneg_left b1 hN0)
    _ ≤ C₀ * (N * (M * Y + ε * V₀) + N * (M * Y + ε * V₀) + N * ((K + 1) * Y) +
          F₀ * (N * (τ * (M * Y + ε * V₀))) + ε * (N * G₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        have h7 := mul_le_mul_of_nonneg_left c1 hN0
        have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c2 hN0) hF₀
        rw [mul_left_comm] at h7
        linarith
    _ = _ := by ring

private theorem gradient_bound (hΩ : IsSmoothBoundedDomain Ω) {τ κ A L F₀ K : ℝ} (hτ : 0 < τ)
    (hκ : 0 < κ) (hκA : κ ≤ A) (hL : 0 ≤ L) (hF₀ : 0 ≤ F₀) (hK : 0 ≤ K) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ (w Z : ℝ → E n → ℝ)
      (Dw Jw DZ JZ : Fin n → ℝ → E n → ℝ) (Fw FZ : ℝ → E n → ℝ),
      Evol Ω τ w Dw Jw Fw → (∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict Ω, |w t x| ≤ K) →
      Sol Ω τ κ A F₀ K Z DZ JZ FZ → DiffFlux Ω τ κ A L w Dw DZ Jw →
      ∀ σ s t Y : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < s → s ≤ t → t ≤ τ → t - s ≤ σ * θ ^ 2 * s → 0 ≤ Y →
      (∀ r ∈ Icc s t, ∫ x in Ω, |w r x| ≤ Y) → (∫ z in Ioo s t ×ˢ Ω, |Fw z.1 z.2| ≤ Y) →
      ∫ z in Ioo s t ×ˢ Ω, ∑ i, |Dw i z.1 z.2| ≤ C * √((t - s) / σ) * Y ^ (1 - σ / 2) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hcell⟩ := cell_estimate hΩ hκ hκA hL
  obtain ⟨θ, hθ, hθ1, hreg⟩ := regularity hΩ hτ hκ hκA hF₀ hK hε₀
  obtain ⟨N, hN⟩ := exists_cover n
  let C₁ := C₀ * N * (2 * max 1 K + K + 1 + F₀ * max 1 K * τ)
  have hC₁ : 0 ≤ C₁ := by positivity
  let V := max 1 (volume.real Ω)
  refine ⟨√(n * C₁ * V) + 1, θ, by positivity, hθ, hθ1, ?_⟩
  intro w Z Dw Jw DZ JZ Fw FZ hw bw hZ hJ σ s t Y hσ hσ1 hs hst ht hts hY hwY hFY
  have hρ : 0 < θ * √s := by positivity
  have hρ2 : (θ * √s) ^ 2 = θ ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hs.le]
  obtain ⟨P, hPΩ, hPc, hPN⟩ := hN Ω hΩ.isBounded (θ * √s) hρ
  have htm : t ≤ min τ (s + θ ^ 2 * s) := by
    refine le_min ht ?_
    have : σ * θ ^ 2 * s ≤ 1 * (θ ^ 2 * s) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  obtain ⟨G, hG⟩ := grad_energy hΩ hF₀ hK hw bw hZ hσ hσ1 hs.le hst ht hρ
    (by rw [hρ2, ← mul_assoc]; exact hts) hC₀.le hwY hFY hPc hPN fun ε hε p hp => by
      obtain ⟨z₀, hz₀⟩ := hreg Z DZ JZ FZ hZ s hs (hst.trans ht) p (hPΩ p hp)
      exact hcell τ F₀ K w Z Dw Jw DZ JZ Fw FZ hF₀ hw bw hZ hJ σ ε hσ hσ1 hε p (θ * √s) s t z₀ hρ
        hs.le hst ht fun r hr => hz₀ r ⟨hr.1, hr.2.trans htm⟩
  let Q : Set (ℝ × E n) := Ioo s t ×ˢ Ω
  have hQle : volume.restrict Q ≤ cylMeasure τ Ω := Measure.restrict_mono
    (prod_mono (Ioo_subset_Ioo hs.le ht) subset_rfl) le_rfl
  have hQfin : volume Q ≠ ⊤ :=
    ((Metric.isBounded_Ioo s t).prod hΩ.isBounded).measure_lt_top.ne
  have hQF : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQfin.lt_top⟩
  have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
  have hvQ : (volume.restrict Q).real univ ≤ (t - s) * V := by
    rw [measureReal_restrict_apply_univ, Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Ioo_of_le hst]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hts0
  have hwi : Integrable (fun z : ℝ × E n => |w z.1 z.2|) (volume.restrict Q) :=
    ((hw.l2h1.1.mono_measure hQle).integrable one_le_two).abs
  have h := grad_l1 (ν := volume.restrict Q) (W := fun z => w z.1 z.2)
    (D := fun i z => Dw i z.1 z.2) (hw.l2h1.1.aestronglyMeasurable.mono_measure hQle)
    (ae_mono hQle (grad_cyl_ae hw.l2h1.1.aestronglyMeasurable bw))
    (fun i => (hw.l2h1.2.1 i).mono_measure hQle) hσ hσ1 hts0 hY hC₁ (le_max_left _ _) hvQ
    (grad_slab hst hwi hwY) hG
  refine h.trans ?_
  have : 0 ≤ √((t - s) / σ) * Y ^ (1 - σ / 2) := by positivity
  linarith

-- the algebraic step: `x ≤ e^{-L} + a x^{1 - 1/(2L)} + e x` with `2 a + e ≤ b ≤ 1/2`
private theorem osgood_alg {x L a e b : ℝ} (hx : 0 ≤ x) (hL : 2 ≤ L) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hb : 2 * a + e ≤ b) (hb2 : b ≤ 1 / 2)
    (h : x ≤ Real.exp (-L) + a * x ^ (1 - 1 / L / 2) + e * x) :
    x ≤ Real.exp (-L + 2 * b) := by
  have hb0 : 0 ≤ b := by linarith
  rcases le_total x (Real.exp (-L)) with hxL | hxL
  · exact hxL.trans (Real.exp_le_exp.mpr (by linarith))
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hxL
  have hpow : x ^ (1 - 1 / L / 2) ≤ 2 * x := by
    have h1 : x ^ (1 - 1 / L / 2) = x * x ^ (-(1 / L / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
    have h2 : x ^ (-(1 / L / 2)) ≤ Real.exp (-L) ^ (-(1 / L / 2)) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hxL (by
        have : 0 < 1 / L / 2 := by positivity
        linarith)
    have h3 : Real.exp (-L) ^ (-(1 / L / 2)) = Real.exp (1 / 2) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    have h4 : Real.exp (1 / 2) ≤ 2 := by
      have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have h6 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [h1, mul_comm 2 x]
    exact mul_le_mul_of_nonneg_left (h2.trans (h3.trans_le h4)) hx
  have h1 : x * (1 - b) ≤ Real.exp (-L) := by
    have := mul_le_mul_of_nonneg_left hpow ha
    have := mul_le_mul_of_nonneg_right hb hx
    linarith
  have h2 : Real.exp (-(2 * b)) ≤ 1 - b := by
    have h3 : 1 + 2 * b ≤ Real.exp (2 * b) := by linarith [Real.add_one_le_exp (2 * b)]
    have h4 : 0 < 1 + 2 * b := by linarith
    rw [Real.exp_neg]
    refine (inv_anti₀ h4 h3).trans ?_
    rw [inv_le_iff_one_le_mul₀ h4]
    nlinarith
  have h5 : x * Real.exp (-(2 * b)) ≤ Real.exp (-L) :=
    (mul_le_mul_of_nonneg_left h2 hx).trans h1
  calc x = x * Real.exp (-(2 * b)) * Real.exp (2 * b) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (-L) * Real.exp (2 * b) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = Real.exp (-L + 2 * b) := (Real.exp_add _ _).symm

-- one time step of length at most `r² s / L`
private theorem osgood_step {y : ℝ → ℝ} {τ C θ r D : ℝ} (hC : 0 < C) (hr : 0 < r) (hr1 : r ≤ θ)
    (hθ1 : θ ≤ 1) (hD : D = C * (2 + √τ)) (hrD : D * r * √τ ≤ 1 / 2)
    (hy0 : ∀ t ∈ Icc 0 τ, 0 ≤ y t)
    (hinc : ∀ σ s t : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < s → s ≤ t → t ≤ τ → t - s ≤ σ * θ ^ 2 * s →
      y t ≤ y s + C * √((t - s) / σ) * y t ^ (1 - σ / 2) + C * (t - s) * y t)
    {s t L : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ τ) (hL : 2 ≤ L)
    (hd : t - s ≤ r ^ 2 * s / L) (hys : y s ≤ Real.exp (-L)) :
    y t ≤ Real.exp (-L + 2 * (D * r * √s)) := by
  have hL0 : 0 < L := by linarith
  have hr2 : r ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hr.le hr1 2
  have hsτ : √s ≤ √τ := Real.sqrt_le_sqrt (hst.trans ht)
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have hsq : √((t - s) / (1 / L)) ≤ r * √s := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hs.le, div_div_eq_mul_div, div_one]
    exact (le_div_iff₀ hL0).mp hd
  have hds : t - s ≤ r * √s * √τ := by
    have h1 : r ^ 2 * s / L ≤ r ^ 2 * s := div_le_self (by positivity) (by linarith)
    have h2 : r ^ 2 * s ≤ r * s := by
      refine mul_le_mul_of_nonneg_right ?_ hs.le
      nlinarith
    have h3 : r * s = r * √s * √s := by rw [mul_assoc, Real.mul_self_sqrt hs.le]
    have h4 : r * √s * √s ≤ r * √s * √τ := mul_le_mul_of_nonneg_left hsτ (by positivity)
    linarith
  refine osgood_alg (hy0 t ⟨hs.le.trans hst, ht⟩) hL (a := C * √((t - s) / (1 / L)))
    (e := C * (t - s)) (by positivity) (mul_nonneg hC.le (sub_nonneg.mpr hst)) ?_ ?_ ?_
  · have h1 := mul_le_mul_of_nonneg_left hsq hC.le
    have h2 := mul_le_mul_of_nonneg_left hds hC.le
    rw [hD]
    linarith
  · exact (mul_le_mul_of_nonneg_left hsτ (by positivity)).trans hrD
  · have h1 := hinc (1 / L) s t (by positivity)
      (one_div_le_one_div_of_le two_pos hL) hs hst ht (hd.trans (by
        rw [mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hr2 (by positivity)))
    linarith

-- a full step keeps the comparison `y ≤ exp (-L₀ e^{-M √s})`
private theorem osgood_decay {D r τ s s' L₀ M : ℝ} (hD : 0 < D) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrD : D * r * √τ ≤ 1 / 2) (hM : M = 12 * D / r) (hs : 0 < s) (hsτ : s ≤ τ)
    (hL : 2 ≤ L₀ * Real.exp (-(M * √s)))
    (hs' : s' = s + r ^ 2 * s / (L₀ * Real.exp (-(M * √s)))) :
    L₀ * Real.exp (-(M * √s')) + 2 * (D * r * √s) ≤ L₀ * Real.exp (-(M * √s)) := by
  set L := L₀ * Real.exp (-(M * √s)) with hLdef
  have hL0 : 0 < L := by linarith
  have hsq : 0 < √s := Real.sqrt_pos.mpr hs
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  have hsτ' : √s ≤ √τ := Real.sqrt_le_sqrt hsτ
  let x := M * (r ^ 2 * √s / (3 * L))
  have hx0 : 0 < x := by positivity
  have hx1 : x * L = 4 * (D * r * √s) := by
    simp only [x, hM]
    field_simp
    ring
  have hx2 : x ≤ 1 := by
    have h1 : D * r * √s ≤ D * r * √τ := mul_le_mul_of_nonneg_left hsτ' (by positivity)
    nlinarith
  have hroot : √s + r ^ 2 * √s / (3 * L) ≤ √s' := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : √s ^ 2 = s := Real.sq_sqrt hs.le
    have h2 : r ^ 2 / L ≤ 1 := by
      rw [div_le_one hL0]
      nlinarith
    have h3 : 0 < r ^ 2 / L := by positivity
    have h4 : (√s + r ^ 2 * √s / (3 * L)) ^ 2 = s * (1 + r ^ 2 / L / 3) ^ 2 := by
      rw [← h1, Real.sqrt_sq hsq.le]
      field_simp
    have h5 : s' = s * (1 + r ^ 2 / L) := by
      rw [hs']
      field_simp
    rw [h4, h5]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    nlinarith
  have hexp : Real.exp (-(M * √s')) ≤ Real.exp (-(M * √s)) * Real.exp (-x) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hroot hM0.le
    simp only [x]
    linarith
  have hx3 : Real.exp (-x) ≤ 1 - x / 2 := by
    have h1 : 0 < 1 + x := by linarith
    rw [Real.exp_neg]
    refine (inv_anti₀ h1 (by linarith [Real.add_one_le_exp x])).trans ?_
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  have hL₀ : 0 < L₀ := pos_of_mul_pos_left hL0 (Real.exp_pos _).le
  have h1 : L₀ * Real.exp (-(M * √s')) ≤ L * (1 - x / 2) := by
    calc L₀ * Real.exp (-(M * √s')) ≤ L₀ * (Real.exp (-(M * √s)) * Real.exp (-x)) :=
          mul_le_mul_of_nonneg_left hexp hL₀.le
      _ = L * Real.exp (-x) := by rw [hLdef, mul_assoc]
      _ ≤ L * (1 - x / 2) := mul_le_mul_of_nonneg_left hx3 hL0.le
  linarith

-- propagation of the comparison from `s₀` to `τ`
private theorem osgood_reach {y : ℝ → ℝ} {τ C θ r D M s₀ L₀ : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hr1 : r ≤ θ) (hθ1 : θ ≤ 1) (hD : D = C * (2 + √τ)) (hrD : D * r * √τ ≤ 1 / 2)
    (hM : M = 12 * D / r) (hy0 : ∀ t ∈ Icc 0 τ, 0 ≤ y t)
    (hinc : ∀ σ s t : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < s → s ≤ t → t ≤ τ → t - s ≤ σ * θ ^ 2 * s →
      y t ≤ y s + C * √((t - s) / σ) * y t ^ (1 - σ / 2) + C * (t - s) * y t)
    (hs₀ : 0 < s₀) (hs₀τ : s₀ ≤ τ) (hL : 2 ≤ L₀ * Real.exp (-(M * √τ)))
    (hy : y s₀ ≤ Real.exp (-L₀)) : y τ ≤ Real.exp (1 - L₀ * Real.exp (-(M * √τ))) := by
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  have hL₀ : 0 < L₀ := pos_of_mul_pos_left (by linarith) (Real.exp_pos (-(M * √τ))).le
  let Λ (s : ℝ) := L₀ * Real.exp (-(M * √s))
  have hΛτ {s : ℝ} (hs : s ≤ τ) : Λ τ ≤ Λ s :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hM0.le))) hL₀.le
  have hΛ₀ (s : ℝ) : Λ s ≤ L₀ :=
    mul_le_of_le_one_right hL₀.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ M * √s := by positivity
      linarith))
  let G : Set ℝ := {s | s₀ ≤ s ∧ s ≤ τ ∧ y s ≤ Real.exp (-Λ s)}
  have hG0 : s₀ ∈ G := ⟨le_rfl, hs₀τ, hy.trans (Real.exp_le_exp.mpr (neg_le_neg (hΛ₀ s₀)))⟩
  have hGb : BddAbove G := ⟨τ, fun s hs => hs.2.1⟩
  have hδ : 0 < r ^ 2 * s₀ / L₀ := by positivity
  obtain ⟨s, hs, hsS⟩ := exists_lt_of_lt_csSup ⟨s₀, hG0⟩ (sub_lt_self (sSup G) hδ)
  have hs0 : 0 < s := hs₀.trans_le hs.1
  have hLs : 2 ≤ Λ s := hL.trans (hΛτ hs.2.1)
  have hLs0 : 0 < Λ s := by linarith
  have hsτ' : √s ≤ √τ := Real.sqrt_le_sqrt hs.2.1
  have hstep {t : ℝ} (h1 : s ≤ t) (h2 : t ≤ τ) (h3 : t - s ≤ r ^ 2 * s / Λ s) :=
    osgood_step hC hr hr1 hθ1 hD hrD hy0 hinc hs0 h1 h2 hLs h3 hs.2.2
  have hinc0 : 0 ≤ r ^ 2 * s / Λ s := by positivity
  by_cases hlt : s + r ^ 2 * s / Λ s ≤ τ
  · exfalso
    have h1 := hstep (le_add_of_nonneg_right hinc0) hlt (by linarith)
    have h2 := osgood_decay hD0 hr (hr1.trans hθ1) hrD hM hs0 hs.2.1 hLs rfl
    have h3 : s + r ^ 2 * s / Λ s ∈ G :=
      ⟨hs.1.trans (le_add_of_nonneg_right hinc0), hlt, h1.trans (Real.exp_le_exp.mpr (by
        simp only [Λ] at h2 ⊢
        linarith))⟩
    have h4 := le_csSup hGb h3
    have h5 : r ^ 2 * s₀ / L₀ ≤ r ^ 2 * s / Λ s :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs.1 (by positivity)) hLs0 (hΛ₀ s)
    linarith
  · refine (hstep hs.2.1 le_rfl (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    have h1 : D * r * √s ≤ D * r * √τ := mul_le_mul_of_nonneg_left hsτ' (by positivity)
    have h2 := hΛτ hs.2.1
    simp only [Λ] at h2 ⊢
    linarith

private theorem osgood {y : ℝ → ℝ} {τ C θ : ℝ} (hτ : 0 < τ) (hC : 0 < C) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hy0 : ∀ t ∈ Icc 0 τ, 0 ≤ y t) (hmono : MonotoneOn y (Icc 0 τ))
    (hsmall : ∀ t ∈ Icc 0 τ, y t ≤ C * t)
    (hinc : ∀ σ s t : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < s → s ≤ t → t ≤ τ → t - s ≤ σ * θ ^ 2 * s →
      y t ≤ y s + C * √((t - s) / σ) * y t ^ (1 - σ / 2) + C * (t - s) * y t) :
    ∀ t ∈ Icc 0 τ, y t = 0 := by
  obtain ⟨D, hD⟩ : ∃ D, D = C * (2 + √τ) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have hτ' : 0 < √τ := Real.sqrt_pos.mpr hτ
  obtain ⟨r, hr⟩ : ∃ r, r = min θ (1 / (2 * D * √τ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min hθ (by positivity)
  have hr1 : r ≤ θ := hr ▸ min_le_left _ _
  have hrD : D * r * √τ ≤ 1 / 2 := by
    have h1 : r ≤ 1 / (2 * D * √τ) := hr ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let q := Real.exp (-(12 * D / r * √τ))
  have hq : 0 < q := Real.exp_pos _
  have key : y τ ≤ 0 := by
    have hlim : Tendsto (fun s : ℝ => Real.exp (1 - -Real.log (C * s) * q)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ => C * s) (𝓝 0) (𝓝 (C * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hC hs
      have h2 := tendsto_atBot_add_const_left _ 1
        ((Real.tendsto_log_nhdsGT_zero.comp h1).atBot_mul_const hq)
      refine (Real.tendsto_exp_atBot.comp h2).congr fun s => ?_
      simp only [comp_apply]
      congr 1
      ring
    refine ge_of_tendsto hlim ?_
    have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, 2 / q ≤ -Real.log (C * s) := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < Real.exp (-(2 / q)) / C by positivity)] with s hs
      have h2 : C * s ≤ Real.exp (-(2 / q)) := by
        have := (lt_div_iff₀ hC).mp hs.2
        linarith
      have h3 := Real.log_le_log (mul_pos hC hs.1) h2
      rw [Real.log_exp] at h3
      linarith
    filter_upwards [h1, Ioo_mem_nhdsGT hτ] with s hs hsτ
    refine osgood_reach hC hr0 hr1 hθ1 hD hrD rfl hy0 hinc hsτ.1 hsτ.2.le
      ((div_le_iff₀ hq).mp hs) ?_
    rw [neg_neg, Real.exp_log (mul_pos hC hsτ.1)]
    exact hsmall s ⟨hsτ.1.le, hsτ.2.le⟩
  exact fun t ht => le_antisymm ((hmono ht (right_mem_Icc.mpr hτ.le) ht.2).trans key) (hy0 t ht)

/-- Two families of values, bounded and close to each other in terms of a distance `D`. -/
private def reactBL {ι : Type*} (S : Set ι) (D f g : ι → ℝ) : Prop :=
  ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ i ∈ S, |f i| ≤ B ∧ |g i| ≤ B ∧ |f i - g i| ≤ L * D i

private theorem reactBL_const {ι : Type*} {S : Set ι} {D : ι → ℝ} (c : ℝ) :
    reactBL S D (fun _ => c) (fun _ => c) :=
  ⟨|c|, 0, abs_nonneg c, le_rfl, fun i _ => ⟨le_rfl, le_rfl, by simp⟩⟩

private theorem reactBL_add {ι : Type*} {S : Set ι} {D f g f' g' : ι → ℝ} (h : reactBL S D f g)
    (h' : reactBL S D f' g') : reactBL S D (fun i => f i + f' i) (fun i => g i + g' i) := by
  obtain ⟨B, L, hB, hL, hh⟩ := h
  obtain ⟨B', L', hB', hL', hh'⟩ := h'
  refine ⟨B + B', L + L', by positivity, by positivity, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hh i hi
  obtain ⟨h1', h2', h3'⟩ := hh' i hi
  refine ⟨(abs_add_le _ _).trans (add_le_add h1 h1'), (abs_add_le _ _).trans (add_le_add h2 h2'),
    ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h3 h3')

private theorem reactBL_neg {ι : Type*} {S : Set ι} {D f g : ι → ℝ} (h : reactBL S D f g) :
    reactBL S D (fun i => -f i) (fun i => -g i) := by
  obtain ⟨B, L, hB, hL, hh⟩ := h
  refine ⟨B, L, hB, hL, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hh i hi
  refine ⟨by rwa [abs_neg], by rwa [abs_neg], ?_⟩
  rwa [neg_sub_neg, abs_sub_comm]

private theorem reactBL_sub {ι : Type*} {S : Set ι} {D f g f' g' : ι → ℝ} (h : reactBL S D f g)
    (h' : reactBL S D f' g') : reactBL S D (fun i => f i - f' i) (fun i => g i - g' i) := by
  simpa only [sub_eq_add_neg] using reactBL_add h (reactBL_neg h')

private theorem reactBL_mul {ι : Type*} {S : Set ι} {D f g f' g' : ι → ℝ} (h : reactBL S D f g)
    (h' : reactBL S D f' g') : reactBL S D (fun i => f i * f' i) (fun i => g i * g' i) := by
  obtain ⟨B, L, hB, hL, hh⟩ := h
  obtain ⟨B', L', hB', hL', hh'⟩ := h'
  refine ⟨B * B', B * L' + L * B', by positivity, by positivity, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hh i hi
  obtain ⟨h1', h2', h3'⟩ := hh' i hi
  refine ⟨by rw [abs_mul]; gcongr, by rw [abs_mul]; gcongr, ?_⟩
  have e : f i * f' i - g i * g' i = f i * (f' i - g' i) + (f i - g i) * g' i := by ring
  rw [e]
  calc |f i * (f' i - g' i) + (f i - g i) * g' i|
      ≤ |f i| * |f' i - g' i| + |f i - g i| * |g' i| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ B * (L' * D i) + L * D i * B' := by
        have h0 : 0 ≤ L * D i := (abs_nonneg _).trans h3
        gcongr
    _ = (B * L' + L * B') * D i := by ring

/-- Times, positions and pairs of state points in the box `[0, K]⁴`. -/
private def reactS (M : Model n) (τ K : ℝ) : Set (ℝ × E n × (Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
  {i | i.1 ∈ Icc 0 τ ∧ i.2.1 ∈ M.Ω ∧ (∀ j, i.2.2.1 j ∈ Icc 0 K) ∧ ∀ j, i.2.2.2 j ∈ Icc 0 K}

/-- The `ℓ¹` distance of the two state points. -/
private def reactD (i : ℝ × E n × (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ := ∑ j, |i.2.2.1 j - i.2.2.2 j|

private theorem react_coord_le (p q : Fin 4 → ℝ) (j : Fin 4) : |p j - q j| ≤ ∑ i, |p i - q i| :=
  Finset.single_le_sum (f := fun i => |p i - q i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

private theorem react_norm_le (p q : Fin 4 → ℝ) : ‖p - q‖ ≤ ∑ i, |p i - q i| :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun j =>
    react_coord_le p q j

private theorem react_coord (M : Model n) (τ K : ℝ) (j : Fin 4) :
    reactBL (reactS M τ K) reactD (fun i => i.2.2.1 j) (fun i => i.2.2.2 j) := by
  refine ⟨|K|, 1, abs_nonneg K, zero_le_one, fun i hi => ?_⟩
  obtain ⟨-, -, hp, hq⟩ := hi
  refine ⟨?_, ?_, by rw [one_mul]; exact react_coord_le _ _ j⟩
  · rw [abs_of_nonneg (hp j).1]
    exact (hp j).2.trans (le_abs_self K)
  · rw [abs_of_nonneg (hq j).1]
    exact (hq j).2.trans (le_abs_self K)

private theorem react_exp (M : Model n) (τ K : ℝ) (j : Fin 4) :
    reactBL (reactS M τ K) reactD (fun i => Real.exp (-(i.2.2.1 j)))
      (fun i => Real.exp (-(i.2.2.2 j))) := by
  have key (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 := Real.add_one_le_exp (a - b)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), h3]
    nlinarith [Real.exp_pos (-a)]
  refine ⟨1, 1, zero_le_one, zero_le_one, fun i hi => ?_⟩
  obtain ⟨-, -, hp, hq⟩ := hi
  have hp0 := (hp j).1
  have hq0 := (hq j).1
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · rw [one_mul]
    refine le_trans ?_ (react_coord_le _ _ j)
    rcases le_total (i.2.2.1 j) (i.2.2.2 j) with h | h
    · exact key _ _ hp0 h
    · rw [abs_sub_comm, abs_sub_comm (i.2.2.1 j)]
      exact key _ _ hq0 h

private theorem react_recruit (M : Model n) (τ K : ℝ) {α : ℝ} (hα : 0 < α) (j : Fin 4) :
    reactBL (reactS M τ K) reactD (fun i => i.2.2.1 j / (α + i.2.2.1 j))
      (fun i => i.2.2.2 j / (α + i.2.2.2 j)) := by
  have hb (a : ℝ) (ha : 0 ≤ a) : |a / (α + a)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨1, 1 / α, zero_le_one, by positivity, fun i hi => ?_⟩
  obtain ⟨-, -, hp, hq⟩ := hi
  have hp0 := (hp j).1
  have hq0 := (hq j).1
  refine ⟨hb _ hp0, hb _ hq0, ?_⟩
  have h1 := react_coord_le i.2.2.1 i.2.2.2 j
  have e : i.2.2.1 j / (α + i.2.2.1 j) - i.2.2.2 j / (α + i.2.2.2 j) =
      α * (i.2.2.1 j - i.2.2.2 j) / ((α + i.2.2.1 j) * (α + i.2.2.2 j)) := by
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_pos hα, abs_of_pos (by positivity :
    0 < (α + i.2.2.1 j) * (α + i.2.2.2 j)), div_le_iff₀ (by positivity)]
  have h2 : α * α ≤ (α + i.2.2.1 j) * (α + i.2.2.2 j) := by
    nlinarith [mul_nonneg hp0 hq0, mul_nonneg hα.le hp0, mul_nonneg hα.le hq0]
  have h3 : 0 ≤ reactD i := (abs_nonneg _).trans h1
  calc α * |i.2.2.1 j - i.2.2.2 j| ≤ α * reactD i := mul_le_mul_of_nonneg_left h1 hα.le
    _ = 1 / α * reactD i * (α * α) := by field_simp
    _ ≤ 1 / α * reactD i * ((α + i.2.2.1 j) * (α + i.2.2.2 j)) := by gcongr

private theorem react_rate (M : Model n) (τ K : ℝ) {k : ℝ → E n → (Fin 4 → ℝ) → ℝ} {m C : ℝ}
    (hb : ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω, ∀ w : Fin 4 → ℝ, 0 ≤ w → m ≤ k t x w ∧ k t x w ≤ C)
    (hl : ∃ L : ℝ≥0, ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω,
      LipschitzOnWith L (k t x) (univ.pi fun _ => Icc 0 K)) :
    reactBL (reactS M τ K) reactD (fun i => k i.1 i.2.1 i.2.2.1)
      (fun i => k i.1 i.2.1 i.2.2.2) := by
  obtain ⟨L, hL⟩ := hl
  have hB {t : ℝ} (ht : t ∈ Icc 0 τ) {x : E n} (hx : x ∈ M.Ω) {w : Fin 4 → ℝ}
      (hw : ∀ j, w j ∈ Icc 0 K) : |k t x w| ≤ |m| + |C| := by
    obtain ⟨h1, h2⟩ := hb t ht x hx w fun j => (hw j).1
    rw [abs_le]
    constructor
    · linarith [neg_abs_le m, abs_nonneg C]
    · linarith [le_abs_self C, abs_nonneg m]
  refine ⟨|m| + |C|, L, by positivity, L.2, fun i hi => ?_⟩
  obtain ⟨ht, hx, hp, hq⟩ := hi
  refine ⟨hB ht hx hp, hB ht hx hq, ?_⟩
  have h := (hL _ ht _ hx).dist_le_mul _ (fun j _ => hp j) _ (fun j _ => hq j)
  rw [Real.dist_eq, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (react_norm_le _ _) L.2)

/-- The reaction vector with the immune source removed. -/
private theorem react_all (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {k : ℝ → E n → (Fin 4 → ℝ) → ℝ} (τ K : ℝ)
    (hk : reactBL (reactS M τ K) reactD (fun i => k i.1 i.2.1 i.2.2.1)
      (fun i => k i.1 i.2.1 i.2.2.2)) (j : Fin 4) :
    reactBL (reactS M τ K) reactD
      (fun i => ![normalRate M.rates (M.r 0 i.1 i.2.1 i.2.2.1) (i.2.2.1 0) (i.2.2.1 1) (i.2.2.1 3),
        tumourRate M.rates (M.r 1 i.1 i.2.1 i.2.2.1) (i.2.2.1 0) (i.2.2.1 1) (i.2.2.1 2)
          (i.2.2.1 3),
        immuneRate M.rates (M.r 2 i.1 i.2.1 i.2.2.1) 0 (i.2.2.1 1) (i.2.2.1 2) (i.2.2.1 3),
        drugRate (k i.1 i.2.1 i.2.2.1) (i.2.2.1 3)] j)
      (fun i => ![normalRate M.rates (M.r 0 i.1 i.2.1 i.2.2.2) (i.2.2.2 0) (i.2.2.2 1) (i.2.2.2 3),
        tumourRate M.rates (M.r 1 i.1 i.2.1 i.2.2.2) (i.2.2.2 0) (i.2.2.2 1) (i.2.2.2 2)
          (i.2.2.2 3),
        immuneRate M.rates (M.r 2 i.1 i.2.1 i.2.2.2) 0 (i.2.2.2 1) (i.2.2.2 2) (i.2.2.2 3),
        drugRate (k i.1 i.2.1 i.2.2.2) (i.2.2.2 3)] j) := by
  have c (c : ℝ) := reactBL_const (S := reactS M τ K) (D := reactD) c
  have w := react_coord M τ K
  have e := react_exp M τ K 3
  have r (i : Fin 3) := react_rate M τ K (k := M.r i)
    (fun t ht x hx w hw => hM.r_bounds.2 i t ht.1 x hx w hw) (hM.r_lipschitz i τ K)
  have q := react_recruit M τ K hM.rates_pos.α_pos 1
  fin_cases j
  · exact reactBL_sub (reactBL_sub (reactBL_mul (reactBL_mul (r 0) (w 0))
      (reactBL_sub (c 1) (reactBL_mul (c _) (w 0)))) (reactBL_mul (reactBL_mul (c _) (w 1)) (w 0)))
      (reactBL_mul (reactBL_mul (c _) (reactBL_sub (c 1) e)) (w 0))
  · exact reactBL_sub (reactBL_sub (reactBL_sub (reactBL_mul (reactBL_mul (r 1) (w 1))
      (reactBL_sub (c 1) (reactBL_mul (c _) (w 1)))) (reactBL_mul (reactBL_mul (c _) (w 2)) (w 1)))
      (reactBL_mul (reactBL_mul (c _) (w 1)) (w 0)))
      (reactBL_mul (reactBL_mul (c _) (reactBL_sub (c 1) e)) (w 1))
  · have h := reactBL_sub (reactBL_sub (reactBL_sub (reactBL_add (reactBL_add
      (reactBL_mul (reactBL_mul (r 2) (w 2)) (reactBL_sub (c 1) (reactBL_mul (c M.rates.b₃) (w 2))))
      (c 0)) (reactBL_mul (reactBL_mul (c M.rates.ρ) (w 2)) q))
      (reactBL_mul (reactBL_mul (c M.rates.c₁) (w 2)) (w 1))) (reactBL_mul (c M.rates.k₁) (w 2)))
      (reactBL_mul (reactBL_mul (c M.rates.a₁) (reactBL_sub (c 1) e)) (w 2))
    simp only [← mul_div_assoc] at h
    exact h
  · exact reactBL_neg (reactBL_mul hk (w 3))

private theorem react_immune_source (P : Rates) (r s T I U : ℝ) :
    immuneRate P r s T I U = immuneRate P r 0 T I U + s := by
  unfold immuneRate
  ring

private theorem reaction_lipschitz (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    (hk : M.ConsumptionLipschitz) (τ K : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω,
      ∀ p q : Fin 4 → ℝ, (∀ j, p j ∈ Icc 0 K) → (∀ j, q j ∈ Icc 0 K) →
        ∀ j, |M.reaction t x p j - M.reaction t x q j| ≤ C * ∑ i, |p i - q i| := by
  have h := react_all M hM τ K (react_rate M τ K (k := M.k₂) ((hM.k₂_bounds.2 τ).choose_spec)
    (hk τ K))
  choose B L hB hL hh using h
  refine ⟨∑ j, L j, Finset.sum_nonneg fun j _ => hL j, fun t ht x hx p q hp hq j => ?_⟩
  have h1 := (hh j (t, x, p, q) ⟨ht, hx, hp, hq⟩).2.2
  have h2 : L j ≤ ∑ j, L j :=
    Finset.single_le_sum (f := L) (fun j _ => hL j) (Finset.mem_univ j)
  have h3 : (0 : ℝ) ≤ ∑ i, |p i - q i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_right h2 h3))
  fin_cases j
  · rfl
  · rfl
  · change |immuneRate _ _ _ _ _ _ - immuneRate _ _ _ _ _ _| =
      |immuneRate _ _ _ _ _ _ - immuneRate _ _ _ _ _ _|
    rw [react_immune_source _ _ (M.s t x), react_immune_source _ (M.r 2 t x q) (M.s t x),
      add_sub_add_right_eq_sub]
  · rfl

private theorem reaction_bound (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    (τ K S : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω, |M.s t x| ≤ S →
      ∀ p : Fin 4 → ℝ, (∀ j, p j ∈ Icc 0 K) → ∀ j, |M.reaction t x p j| ≤ C := by
  obtain ⟨C₂, hC₂⟩ := hM.k₂_bounds.2 τ
  -- the bound of the drug term is direct, so the other terms use a zero consumption rate
  have h := react_all M hM (k := fun _ _ _ => 0) τ K (reactBL_const 0)
  choose B L hB hL hh using h
  have hs : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB j
  refine ⟨∑ j, B j + |S| + (|k₀| + |C₂|) * |K|, by positivity, fun t ht x hx hS p hp j => ?_⟩
  have h1 := (hh j (t, x, p, p) ⟨ht, hx, hp, hp⟩).1
  have h2 : B j ≤ ∑ j, B j :=
    Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ j)
  have h3 : 0 ≤ (|k₀| + |C₂|) * |K| := by positivity
  have h4 := abs_nonneg S
  have h5 := le_abs_self S
  fin_cases j
  · exact (h1.trans h2).trans (by linarith)
  · exact (h1.trans h2).trans (by linarith)
  · change |immuneRate _ _ _ _ _ _| ≤ _
    rw [react_immune_source]
    refine (abs_add_le _ _).trans ?_
    have h6 : |immuneRate M.rates (M.r 2 t x p) 0 (p 1) (p 2) (p 3)| ≤ ∑ j, B j := h1.trans h2
    linarith
  · change |-(M.k₂ t x p * p 3)| ≤ _
    obtain ⟨h7, h8⟩ := hC₂ t ht x hx p fun j => (hp j).1
    have h9 : |M.k₂ t x p| ≤ |k₀| + |C₂| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le k₀, abs_nonneg C₂]
      · linarith [le_abs_self C₂, abs_nonneg k₀]
    have h10 : |p 3| ≤ |K| := by
      rw [abs_of_nonneg (hp 3).1]
      exact (hp 3).2.trans (le_abs_self K)
    rw [abs_neg, abs_mul]
    have h11 := mul_le_mul h9 h10 (abs_nonneg _) (by positivity)
    linarith

private theorem diffusivity_lipschitz (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    (τ K : ℝ) : ∃ A L : ℝ, δ₀ ≤ A ∧ 0 ≤ L ∧ ∀ j, ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω, ∀ p ∈ Icc 0 K,
      δ₀ ≤ M.d j t x p ∧ M.d j t x p ≤ A ∧
        ∀ q ∈ Icc 0 K, |M.d j t x p - M.d j t x q| ≤ L * |p - q| := by
  choose C hC using fun j => hM.d_bounded j τ K
  have hs (j : Fin 4) : C j ≤ |δ₀| + ∑ j, |C j| := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have h0 : 0 ≤ ∑ j, |C j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|δ₀| + ∑ j, |C j|, |δ₀| + ∑ j, |C j|, by linarith [le_abs_self δ₀], by positivity,
    fun j t ht x hx p hp => ⟨hM.d_ge.2 j t ht.1 x hx p hp.1,
      (le_abs_self _).trans ((hC j t ht x hx p hp).1.trans (hs j)), fun q hq => ?_⟩⟩
  have hd := (hM.d_contDiffOn j t x).differentiableOn one_ne_zero
  have h := (convex_Icc (0 : ℝ) K).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := M.d j t x) (f' := derivWithin (M.d j t x) (Ici 0)) (C := |δ₀| + ∑ j, |C j|)
    (fun z (hz : z ∈ Icc (0 : ℝ) K) => ((hd z hz.1).hasDerivWithinAt).mono Icc_subset_Ici_self)
    (fun z hz => (hC j t ht x hx z hz).2.trans (hs j)) hq hp
  simpa only [Real.norm_eq_abs] using h

private theorem switch_lipschitz {δ : ℝ} {H : ℝ → ℝ} (h : IsHeavisideLike δ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q, |H p - H q| ≤ C * |p - q| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := δ)).exists_bound_of_continuousOn
    (h.contDiff.continuous_deriv le_rfl).continuousOn
  have hp (s : ℝ) : H s = H (projIcc 0 δ h.pos.le s) := by
    rcases le_total s 0 with hs | hs
    · rw [projIcc_of_le_left _ hs, h.eq_zero s hs, h.eq_zero 0 le_rfl]
    · rcases le_total δ s with hs' | hs'
      · rw [projIcc_of_right_le _ hs', h.eq_one s hs', h.eq_one δ le_rfl]
      · rw [projIcc_of_mem _ ⟨hs, hs'⟩]
  refine ⟨|C|, abs_nonneg C, fun p q => ?_⟩
  have h1 := (convex_Icc (0 : ℝ) δ).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (h.contDiff.differentiable one_ne_zero) z)
    (fun z hz => (hC z hz).trans (le_abs_self C)) (projIcc 0 δ h.pos.le q).2
    (projIcc 0 δ h.pos.le p).2
  rw [hp p, hp q]
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_projIcc_sub_projIcc h.pos.le) (abs_nonneg C))

/-- The gradient witnesses of the four densities. -/
private def finalGrad (X : State n) : Fin 4 → Fin n → ℝ → E n → ℝ := ![X.DN, X.DT, X.DI, X.DU]

/-- The boundary fluxes of the four densities. -/
private noncomputable def finalFlux (M : Model n) (v : ℝ → E n → ℝ) (X : State n) :
    Fin 4 → ℝ → E n → ℝ :=
  ![fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun t x => v t x * M.H (X.NΓ t x - M.a₀)]

private theorem final_weak {M : Model n} {v : ℝ → E n → ℝ} {τ : ℝ} {X : State n}
    (hX : M.IsWeakSolution v τ X) (j : Fin 4) :
    IsWeakEquation τ M.Ω (fun t x => M.d j t x (X.densities t x j)) (fun t x => X.densities t x j)
      (finalGrad X j) (M.init j) (fun t x => M.reaction t x (X.densities t x) j)
      (finalFlux M v X j) := by
  obtain ⟨-, -, -, h0, h1, h2, h3⟩ := hX
  fin_cases j
  exacts [h0, h1, h2, h3]

private theorem final_bound {M : Model n} {v : ℝ → E n → ℝ} {τ : ℝ} {X : State n}
    (hX : M.IsWeakSolution v τ X) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, X.densities t x j ∈ Icc 0 K := by
  obtain ⟨h0, ⟨C, hC⟩, -⟩ := hX
  refine ⟨max C 0, le_max_right _ _, fun K hK t ht => ?_⟩
  filter_upwards [h0 t ht, hC t ht] with x hx hx' j
  exact ⟨hx j, (hx' j).trans ((le_max_left _ _).trans hK)⟩

private theorem final_isOpen (hΩ : IsSmoothBoundedDomain Ω) : IsOpen Ω :=
  WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.smoothDomain_isOpen hΩ

private theorem final_finite (hΩ : IsSmoothBoundedDomain Ω) (τ : ℝ) : IsFiniteMeasure
    (cylMeasure τ Ω) :=
  WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_cylMeasure hΩ τ

private theorem final_surface (hΩ : IsSmoothBoundedDomain Ω) : IsFiniteMeasure (surfaceMeasure Ω) :=
  WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.finiteSurface hΩ

private theorem final_dens_aemeasurable {M : Model n} {v : ℝ → E n → ℝ} {τ : ℝ} {X : State n}
    (hX : M.IsWeakSolution v τ X) :
    AEMeasurable (fun z : ℝ × E n => X.densities z.1 z.2) (cylMeasure τ M.Ω) :=
  AEMeasurable.of_eval fun j => (final_weak hX j).1.1.aemeasurable

private theorem final_ae {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {v : ℝ → E n → ℝ} {τ A K : ℝ} (hv : M.InputBound v τ A) {X : State n}
    (hX : M.IsWeakSolution v τ X)
    (hK : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, X.densities t x j ∈ Icc 0 K) :
    ∀ᵐ z ∂cylMeasure τ M.Ω, z.1 ∈ Icc 0 τ ∧ z.2 ∈ M.Ω ∧ (∀ j, X.densities z.1 z.2 j ∈ Icc 0 K) ∧
      |M.s z.1 z.2| ≤ (ENNReal.ofReal A).toReal := by
  have hw := final_dens_aemeasurable hX
  have hj (j : Fin 4) := (measurable_pi_apply j).comp_aemeasurable hw
  have h0 : ∀ᵐ z ∂cylMeasure τ M.Ω, ∀ j, 0 ≤ X.densities z.1 z.2 j := eventually_all.mpr fun j =>
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.ae_cylMeasure_of_slices
      (nullMeasurableSet_le aemeasurable_const (hj j)) fun t ht =>
      (hK t (Ioo_subset_Icc_self ht)).mono fun x hx => (hx j).1
  have h1 : ∀ᵐ z ∂cylMeasure τ M.Ω, ∀ j, X.densities z.1 z.2 j ≤ K := eventually_all.mpr fun j =>
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.ae_cylMeasure_of_slices
      (nullMeasurableSet_le (hj j) aemeasurable_const) fun t ht =>
      (hK t (Ioo_subset_Icc_self ht)).mono fun x hx => (hx j).2
  have hs : ∀ᵐ z ∂cylMeasure τ M.Ω, ‖uncurry M.s z‖ ≤ (ENNReal.ofReal A).toReal := by
    have h2 : eLpNormEssSup (uncurry M.s) (cylMeasure τ M.Ω) ≤ ENNReal.ofReal A := by
      rw [← eLpNorm_exponent_top hv.2.1]
      exact le_add_self.trans hv.2.2.2.2
    filter_upwards [ae_le_eLpNormEssSup (f := uncurry M.s) (μ := cylMeasure τ M.Ω)] with z hz
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hz.trans h2)
  filter_upwards [h0, h1, hs, ae_restrict_mem
    (measurableSet_Ioo.prod (final_isOpen hM.domain).measurableSet)] with z hz hz' hz2 hm
  exact ⟨Ioo_subset_Icc_self hm.1, hm.2, fun j => ⟨hz j, hz' j⟩, hz2⟩

private theorem final_rate {M : Model n} {τ A : ℝ} {v : ℝ → E n → ℝ} (hv : M.InputBound v τ A) :
    ∀ᵐ z ∂lateralMeasure τ M.Ω, |v z.1 z.2| ≤ (ENNReal.ofReal A).toReal := by
  have h2 : eLpNormEssSup (uncurry v) (lateralMeasure τ M.Ω) ≤ ENNReal.ofReal A := by
    rw [← eLpNorm_exponent_top hv.1]
    exact le_self_add.trans hv.2.2.2.2
  filter_upwards [ae_le_eLpNormEssSup (f := uncurry v) (μ := lateralMeasure τ M.Ω)] with z hz
  change ‖uncurry v z‖ ≤ _
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hz.trans h2)

private theorem final_memLp_diff {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {v : ℝ → E n → ℝ} {τ A K : ℝ} (hv : M.InputBound v τ A) {X : State n}
    (hX : M.IsWeakSolution v τ X)
    (hK : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, X.densities t x j ∈ Icc 0 K)
    (j : Fin 4) (i : Fin n) :
    MemLp (fun p : ℝ × E n => M.d j p.1 p.2 (X.densities p.1 p.2 j) * finalGrad X j i p.1 p.2) 2
      (cylMeasure τ M.Ω) := by
  have hw := final_dens_aemeasurable hX
  have hD := (final_weak hX j).1.2.1 i
  obtain ⟨Λ, hΛ⟩ := hM.d_bounded j τ K
  refine hD.of_le_mul (c := Λ) (((hM.d_measurable j).comp_aemeasurable
    (measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk
      ((measurable_pi_apply j).comp_aemeasurable hw)))).aestronglyMeasurable.mul
        hD.aestronglyMeasurable) ?_
  filter_upwards [final_ae hM hv hX hK] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hΛ z.1 hz.1 z.2 hz.2.1 _ (hz.2.2.1 j)).1 (norm_nonneg _)

private theorem final_memLp_reaction {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {v : ℝ → E n → ℝ} {τ A K : ℝ} (hv : M.InputBound v τ A) {X : State n}
    (hX : M.IsWeakSolution v τ X)
    (hK : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, X.densities t x j ∈ Icc 0 K)
    (j : Fin 4) :
    MemLp (uncurry fun t x => M.reaction t x (X.densities t x) j) 2 (cylMeasure τ M.Ω) := by
  have hw := final_dens_aemeasurable hX
  have hj (i : Fin 4) : AEMeasurable (fun z : ℝ × E n => X.densities z.1 z.2 i)
    (cylMeasure τ M.Ω) := (measurable_pi_apply i).comp_aemeasurable hw
  have hr (i : Fin 3) : AEMeasurable (fun z : ℝ × E n => M.r i z.1 z.2 (X.densities z.1 z.2))
    (cylMeasure τ M.Ω) := (hM.r_measurable i).comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk hw))
  have hk : AEMeasurable (fun z : ℝ × E n => M.k₂ z.1 z.2 (X.densities z.1 z.2))
    (cylMeasure τ M.Ω) := hM.k₂_measurable.comp_aemeasurable
      (measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk hw))
  have hs : AEMeasurable (fun z : ℝ × E n => M.s z.1 z.2) (cylMeasure τ M.Ω) :=
    hv.2.1.aemeasurable
  have := final_finite hM.domain τ
  obtain ⟨C, -, hC⟩ := reaction_bound M hM τ K (ENNReal.ofReal A).toReal
  refine MemLp.of_bound (C := C) (AEMeasurable.aestronglyMeasurable ?_) ?_
  · have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    have h3 := hj 3
    have r0 := hr 0
    have r1 := hr 1
    have r2 := hr 2
    fin_cases j
    · change AEMeasurable (fun z : ℝ × E n => normalRate M.rates
        (M.r 0 z.1 z.2 (X.densities z.1 z.2)) (X.densities z.1 z.2 0) (X.densities z.1 z.2 1)
          (X.densities z.1 z.2 3)) _
      unfold normalRate
      fun_prop
    · change AEMeasurable (fun z : ℝ × E n => tumourRate M.rates
        (M.r 1 z.1 z.2 (X.densities z.1 z.2)) (X.densities z.1 z.2 0) (X.densities z.1 z.2 1)
          (X.densities z.1 z.2 2) (X.densities z.1 z.2 3)) _
      unfold tumourRate
      fun_prop
    · change AEMeasurable (fun z : ℝ × E n => immuneRate M.rates
        (M.r 2 z.1 z.2 (X.densities z.1 z.2)) (M.s z.1 z.2) (X.densities z.1 z.2 1)
          (X.densities z.1 z.2 2) (X.densities z.1 z.2 3)) _
      unfold immuneRate
      fun_prop
    · change AEMeasurable (fun z : ℝ × E n => drugRate
        (M.k₂ z.1 z.2 (X.densities z.1 z.2)) (X.densities z.1 z.2 3)) _
      unfold drugRate
      fun_prop
  · filter_upwards [final_ae hM hv hX hK] with z hz
    exact hC z.1 hz.1 z.2 hz.2.1 hz.2.2.2 _ hz.2.2.1 j

private theorem final_memLp_flux {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {v : ℝ → E n → ℝ} {τ A : ℝ} (hv : M.InputBound v τ A) {X : State n}
    (hX : M.IsWeakSolution v τ X) (j : Fin 4) :
    MemLp (uncurry (finalFlux M v X j)) 2 (lateralMeasure τ M.Ω) := by
  have := final_surface hM.domain
  have : IsFiniteMeasure (lateralMeasure τ M.Ω) := by
    unfold lateralMeasure
    infer_instance
  have hz : MemLp (uncurry fun (_ : ℝ) (_ : E n) => (0 : ℝ)) 2 (lateralMeasure τ M.Ω) :=
    MemLp.zero
  fin_cases j
  · exact hz
  · exact hz
  · exact hz
  · have hΓ := hX.2.2.1.2.1.aestronglyMeasurable
    change MemLp (fun z : ℝ × E n => v z.1 z.2 * M.H (X.NΓ z.1 z.2 - M.a₀)) 2 _
    refine MemLp.of_bound (C := (ENNReal.ofReal A).toReal) (hv.1.mul
      (hM.heaviside.contDiff.continuous.comp_aestronglyMeasurable
        (hΓ.sub aestronglyMeasurable_const))) ?_
    filter_upwards [final_rate hv] with z hz
    have h1 := hM.heaviside.mem_Icc (X.NΓ z.1 z.2 - M.a₀)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1.2).trans hz

/-- The evolution of the difference of two solutions. -/
private theorem final_evolB {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {v : ℝ → E n → ℝ} {τ A K : ℝ} (hτ : 0 < τ) (hv : M.InputBound v τ A) {X Y : State n}
    (hX : M.IsWeakSolution v τ X) (hY : M.IsWeakSolution v τ Y)
    (hK : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, X.densities t x j ∈ Icc 0 K)
    (hK' : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, Y.densities t x j ∈ Icc 0 K)
    (j : Fin 4) :
    EvolB M.Ω τ (fun t x => X.densities t x j - Y.densities t x j)
      (fun i t x => finalGrad X j i t x - finalGrad Y j i t x)
      (fun i t x => M.d j t x (X.densities t x j) * finalGrad X j i t x -
        M.d j t x (Y.densities t x j) * finalGrad Y j i t x)
      (fun t x => M.reaction t x (X.densities t x) j - M.reaction t x (Y.densities t x) j)
      (fun r => ∫ x, |finalFlux M v X j r x - finalFlux M v Y j r x| ∂surfaceMeasure M.Ω) :=
  evolB_of_weak hM.domain hτ (final_weak hX j) (final_weak hY j)
    (final_memLp_diff hM hv hX hK j) (final_memLp_diff hM hv hY hK' j)
    (final_memLp_reaction hM hv hX hK j) (final_memLp_reaction hM hv hY hK' j)
    (final_memLp_flux hM hv hX j) (final_memLp_flux hM hv hY j)

private theorem final_restrict {τ s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) :
    (volume.restrict (Ioo s t ×ˢ Ω) : Measure (ℝ × E n)) ≤ cylMeasure τ Ω :=
  Measure.restrict_mono (prod_mono (Ioo_subset_Ioo hs ht) Subset.rfl) le_rfl

private theorem final_prod (s t : ℝ) (Ω : Set (E n)) :
    (volume.restrict (Ioo s t ×ˢ Ω) : Measure (ℝ × E n)) =
    (volume.restrict (Ioo s t)).prod (volume.restrict Ω) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- A bound of the slices bounds the integral over a slab. -/
private theorem final_cyl_le {f : ℝ × E n → ℝ} {s t B : ℝ} (hst : s ≤ t)
    (hf : IntegrableOn f (Ioo s t ×ˢ Ω))
    (hB : ∀ r ∈ Ioo s t, ∫ x in Ω, f (r, x) ≤ B) :
    ∫ z in Ioo s t ×ˢ Ω, f z ≤ B * (t - s) := by
  have hf' : Integrable f ((volume.restrict (Ioo s t)).prod (volume.restrict Ω)) := by
    rw [← final_prod]
    exact hf
  rw [final_prod, integral_prod _ hf']
  calc ∫ r in Ioo s t, ∫ x in Ω, f (r, x) ≤ ∫ _ in Ioo s t, B :=
        integral_mono_ae hf'.integral_prod_left (integrable_const _)
          ((ae_restrict_mem measurableSet_Ioo).mono hB)
    _ = B * (t - s) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hst, smul_eq_mul, mul_comm]

/-- Integrals of a function of time bounded on slices by a space integral. -/
private theorem final_time_le {f : ℝ × E n → ℝ} {β : ℝ → ℝ} {s t : ℝ}
    (hf : IntegrableOn f (Ioo s t ×ˢ Ω)) (hβ : IntegrableOn β (Ioo s t))
    (hB : ∀ᵐ r ∂volume.restrict (Ioo s t), β r ≤ ∫ x in Ω, f (r, x)) :
    ∫ r in Ioo s t, β r ≤ ∫ z in Ioo s t ×ˢ Ω, f z := by
  have hf' : Integrable f ((volume.restrict (Ioo s t)).prod (volume.restrict Ω)) := by
    rw [← final_prod]
    exact hf
  rw [final_prod, integral_prod _ hf']
  exact integral_mono_ae hβ hf'.integral_prod_left hB

private theorem final_isTrace_sub {v w : E n → ℝ} {Dv Dw : Fin n → E n → ℝ} {γ δ : E n → ℝ}
    (h₁ : IsTrace Ω v Dv γ) (h₂ : IsTrace Ω w Dw δ) :
    IsTrace Ω (fun x => v x - w x) (fun i x => Dv i x - Dw i x) (fun x => γ x - δ x) := by
  obtain ⟨hγ, φ, hφ, hφ0, hφ1, hφ2⟩ := h₁
  obtain ⟨hδ, ψ, hψ, hψ0, hψ1, hψ2⟩ := h₂
  have key {μ : Measure (E n)} {f g : ℕ → E n → ℝ} {p q : E n → ℝ}
      (h1 : Tendsto (fun k => eLpNorm (f k - p) 2 μ) atTop (𝓝 0))
      (h2 : Tendsto (fun k => eLpNorm (g k - q) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun k => eLpNorm ((f k - g k) - fun x => p x - q x) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ => bot_le) fun k => ?_
    have he : ((f k - g k) - fun x => p x - q x) = (f k - p) - (g k - q) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [he]
    exact eLpNorm_sub_le one_le_two
  refine ⟨hγ.sub hδ, fun k => φ k - ψ k, fun k => ⟨(hφ k).1.sub (hψ k).1, (hφ k).2.sub (hψ k).2⟩,
    key hφ0 hψ0, fun i => ?_, key hφ2 hψ2⟩
  have he (k : ℕ) : partialDeriv i (φ k - ψ k) = partialDeriv i (φ k) - partialDeriv i (ψ k) := by
    funext x
    have h1 := (hφ k).1.differentiable (by simp) x
    have h2 := (hψ k).1.differentiable (by simp) x
    simp only [partialDeriv, Pi.sub_apply]
    rw [fderiv_sub h1 h2]
    rfl
  simp only [he]
  exact key (hφ1 i) (hψ1 i)

/-- The boundary term of the drug equation, bounded by the difference of the normal cells. -/
private theorem final_boundary {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {v : ℝ → E n → ℝ} {τ A : ℝ} (hv : M.InputBound v τ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : State n, M.IsWeakSolution v τ X → M.IsWeakSolution v τ Y →
      IsL2H1 τ M.Ω (fun t x => X.N t x - Y.N t x) (fun i t x => X.DN i t x - Y.DN i t x) →
      ∀ᵐ r ∂volume.restrict (Ioo 0 τ),
        ∫ x, |finalFlux M v X 3 r x - finalFlux M v Y 3 r x| ∂surfaceMeasure M.Ω ≤
          ∫ x in M.Ω, C * (|X.N r x - Y.N r x| + ∑ i, |X.DN i r x - Y.DN i r x|) := by
  obtain ⟨CT, hCT, hT⟩ := trace_l1 hM.domain
  obtain ⟨CH, hCH, hH⟩ := switch_lipschitz hM.heaviside
  have hfin := final_surface hM.domain
  have hfinΩ : IsFiniteMeasure (volume.restrict M.Ω) :=
    WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.isFiniteMeasure_domain hM.domain
  set A₀ := (ENNReal.ofReal A).toReal with hA₀
  have hA0 : 0 ≤ A₀ := ENNReal.toReal_nonneg
  refine ⟨A₀ * CH * CT, by positivity, fun X Y hX hY hw => ?_⟩
  have slice {f : ℝ × E n → ℝ} (hf : MemLp f 2 (cylMeasure τ M.Ω)) :
      ∀ᵐ r ∂volume.restrict (Ioo 0 τ), MemLp (fun x => f (r, x)) 2 (volume.restrict M.Ω) := by
    rw [WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.cylMeasure_eq] at hf
    exact WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted.memLp_slice hf
  have hXN := hX.2.2.1
  have hYN := hY.2.2.1
  have hsX : ∀ᵐ r ∂volume.restrict (Ioo 0 τ), ∀ i, MemLp (X.DN i r) 2 (volume.restrict M.Ω) :=
    eventually_all.mpr fun i => slice (hXN.1.2.1 i)
  have hsY : ∀ᵐ r ∂volume.restrict (Ioo 0 τ), ∀ i, MemLp (Y.DN i r) 2 (volume.restrict M.Ω) :=
    eventually_all.mpr fun i => slice (hYN.1.2.1 i)
  have hrate : ∀ᵐ r ∂volume.restrict (Ioo 0 τ), ∀ᵐ x ∂surfaceMeasure M.Ω, |v r x| ≤ A₀ :=
    Measure.ae_ae_of_ae_prod (final_rate hv)
  filter_upwards [slice hXN.1.1, slice hYN.1.1, hsX, hsY, hw.2.2, hXN.2.2, hYN.2.2, hrate]
    with r h1 h2 h3 h4 h5 h6 h7 h8
  have hΓ : IsTrace M.Ω (fun x => X.N r x - Y.N r x) (fun i x => X.DN i r x - Y.DN i r x)
      (fun x => X.NΓ r x - Y.NΓ r x) := final_isTrace_sub h6 h7
  have hH1 : IsH1 M.Ω (fun x => X.N r x - Y.N r x) (fun i x => X.DN i r x - Y.DN i r x) :=
    ⟨h1.sub h2, fun i => ⟨(h3 i).sub (h4 i), h5 i⟩⟩
  have hb := hT _ _ _ hH1 hΓ
  have hi0 : Integrable (fun x => |X.N r x - Y.N r x|) (volume.restrict M.Ω) :=
    ((h1.sub h2).integrable one_le_two).abs
  have hi1 (i : Fin n) : Integrable (fun x => |X.DN i r x - Y.DN i r x|) (volume.restrict M.Ω) :=
    (((h3 i).sub (h4 i)).integrable one_le_two).abs
  have hiΓ : Integrable (fun x => |X.NΓ r x - Y.NΓ r x|) (surfaceMeasure M.Ω) :=
    (hΓ.1.integrable one_le_two).abs
  rw [integral_const_mul, integral_add hi0 (integrable_finsetSum _ fun i _ => hi1 i),
    integral_finsetSum _ fun i _ => hi1 i]
  calc ∫ x, |finalFlux M v X 3 r x - finalFlux M v Y 3 r x| ∂surfaceMeasure M.Ω
      ≤ ∫ x, A₀ * CH * |X.NΓ r x - Y.NΓ r x| ∂surfaceMeasure M.Ω := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hiΓ.const_mul _) ?_
        filter_upwards [h8] with x hx
        change |v r x * M.H (X.NΓ r x - M.a₀) - v r x * M.H (Y.NΓ r x - M.a₀)| ≤ _
        rw [← mul_sub, abs_mul, mul_assoc]
        have := hH (X.NΓ r x - M.a₀) (Y.NΓ r x - M.a₀)
        rw [sub_sub_sub_cancel_right] at this
        exact mul_le_mul hx this (abs_nonneg _) hA0
    _ = A₀ * CH * ∫ x, |X.NΓ r x - Y.NΓ r x| ∂surfaceMeasure M.Ω := integral_const_mul _ _
    _ ≤ A₀ * CH * (CT * ((∫ x in M.Ω, |X.N r x - Y.N r x|) +
          ∑ i, ∫ x in M.Ω, |X.DN i r x - Y.DN i r x|)) := by gcongr
    _ = _ := by ring

/-- The boundary term of the drug equation is bounded. -/
private theorem final_boundary_const {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    {v : ℝ → E n → ℝ} {τ A : ℝ} (hv : M.InputBound v τ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : State n, ∀ᵐ r ∂volume.restrict (Ioo 0 τ),
      ∫ x, |finalFlux M v X 3 r x - finalFlux M v Y 3 r x| ∂surfaceMeasure M.Ω ≤ C := by
  have hfin := final_surface hM.domain
  set A₀ := (ENNReal.ofReal A).toReal with hA₀
  have hA0 : 0 ≤ A₀ := ENNReal.toReal_nonneg
  refine ⟨(surfaceMeasure M.Ω).real univ * A₀, by positivity, fun X Y => ?_⟩
  have hrate : ∀ᵐ r ∂volume.restrict (Ioo 0 τ), ∀ᵐ x ∂surfaceMeasure M.Ω, |v r x| ≤ A₀ :=
    Measure.ae_ae_of_ae_prod (final_rate hv)
  filter_upwards [hrate] with r hr
  calc ∫ x, |finalFlux M v X 3 r x - finalFlux M v Y 3 r x| ∂surfaceMeasure M.Ω
      ≤ ∫ _, A₀ ∂surfaceMeasure M.Ω := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
        filter_upwards [hr] with x hx
        change |v r x * M.H (X.NΓ r x - M.a₀) - v r x * M.H (Y.NΓ r x - M.a₀)| ≤ _
        have h1 := hM.heaviside.mem_Icc (X.NΓ r x - M.a₀)
        have h2 := hM.heaviside.mem_Icc (Y.NΓ r x - M.a₀)
        rw [← mul_sub, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)).trans hx
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- A nonnegative function that is `O(t)` and grows at most as in `osgood` vanishes. -/
private theorem final_sup {S : ℝ → ℝ} {τ C θ B : ℝ} (hτ : 0 < τ) (hC : 0 < C) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1)
    (hS0 : ∀ t, 0 ≤ S t) (hB : ∀ t ∈ Icc 0 τ, S t ≤ B)
    (h1 : ∀ t ∈ Icc 0 τ, S t ≤ C * t)
    (h2 : ∀ σ s t m : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < s → s ≤ t → t ≤ τ → t - s ≤ σ * θ ^ 2 * s →
      0 ≤ m → (∀ r ∈ Icc s t, S r ≤ m) →
      S t ≤ S s + C * √((t - s) / σ) * m ^ (1 - σ / 2) + C * (t - s) * m) :
    ∀ t ∈ Icc 0 τ, S t = 0 := by
  let y (t : ℝ) : ℝ := sSup (S '' Icc 0 t)
  have hle {r t : ℝ} (ht : t ≤ τ) (hr : r ∈ Icc 0 t) : S r ≤ y t :=
    le_csSup ⟨B, by
      rintro _ ⟨q, hq, rfl⟩
      exact hB q ⟨hq.1, hq.2.trans ht⟩⟩ (mem_image_of_mem S hr)
  have hsup {t a : ℝ} (ht : 0 ≤ t) (h : ∀ r ∈ Icc 0 t, S r ≤ a) : y t ≤ a :=
    csSup_le ((nonempty_Icc.mpr ht).image S) (by
      rintro _ ⟨q, hq, rfl⟩
      exact h q hq)
  have hy0 : ∀ t ∈ Icc 0 τ, 0 ≤ y t := fun t ht => (hS0 0).trans (hle ht.2 ⟨le_rfl, ht.1⟩)
  have hy := osgood (y := y) hτ hC hθ hθ1 hy0
    (fun s hs t ht hst => hsup hs.1 fun r hr => hle ht.2 ⟨hr.1, hr.2.trans hst⟩)
    (fun t ht => hsup ht.1 fun r hr => (h1 r ⟨hr.1, hr.2.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left hr.2 hC.le)) (by
    intro σ s t hσ hσ1 hs hst ht hts
    have ht0 : 0 ≤ y t := hy0 t ⟨hs.le.trans hst, ht⟩
    have hp : 0 ≤ y t ^ (1 - σ / 2) := Real.rpow_nonneg ht0 _
    refine hsup (hs.le.trans hst) fun r hr => ?_
    rcases le_total r s with hrs | hrs
    · have h3 : S r ≤ y s := hle (hst.trans ht) ⟨hr.1, hrs⟩
      have h4 : 0 ≤ C * √((t - s) / σ) * y t ^ (1 - σ / 2) := by positivity
      have h5 : 0 ≤ C * (t - s) * y t := mul_nonneg (mul_nonneg hC.le (by linarith)) ht0
      linarith
    · have h3 := h2 σ s r (y t) hσ hσ1 hs hrs (hr.2.trans ht) (by linarith [hr.2]) ht0
        fun q hq => hle ht ⟨hs.le.trans hq.1, hq.2.trans hr.2⟩
      have h4 : S s ≤ y s := hle (hst.trans ht) ⟨hs.le, le_rfl⟩
      have h5 : √((r - s) / σ) ≤ √((t - s) / σ) := Real.sqrt_le_sqrt (by gcongr; exact hr.2)
      have h6 : C * √((r - s) / σ) * y t ^ (1 - σ / 2) ≤
        C * √((t - s) / σ) * y t ^ (1 - σ / 2) := by gcongr
      have h7 : C * (r - s) * y t ≤ C * (t - s) * y t := by
        gcongr
        exact hr.2
      linarith)
  exact fun t ht => le_antisymm ((hle ht.2 ⟨ht.1, le_rfl⟩).trans (hy t ht).le) (hS0 t)

/-- The total `L¹(Ω)` distance of two states at time `t`. -/
private noncomputable def finalDist (Ω : Set (E n)) (X Y : State n) (t : ℝ) : ℝ :=
  ∑ j, ∫ x in Ω, |X.densities t x j - Y.densities t x j|

/-- The growth estimates of the distance of two weak solutions. -/
private theorem final_growth {M : Model n} {δ₀ r₀ R₀ k₀ : ℝ} (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    (hk : M.ConsumptionLipschitz) {v : ℝ → E n → ℝ} {τ A : ℝ} (hτ : 0 < τ)
    (hv : M.InputBound v τ A) {X Y : State n} (hX : M.IsWeakSolution v τ X)
    (hY : M.IsWeakSolution v τ Y) :
    ∃ C θ B : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 ∧ (∀ t ∈ Icc 0 τ, finalDist M.Ω X Y t ≤ B) ∧
      (∀ t ∈ Icc 0 τ, finalDist M.Ω X Y t ≤ C * t) ∧
      ∀ σ s t m : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < s → s ≤ t → t ≤ τ → t - s ≤ σ * θ ^ 2 * s →
      0 ≤ m → (∀ r ∈ Icc s t, finalDist M.Ω X Y r ≤ m) →
      finalDist M.Ω X Y t ≤ finalDist M.Ω X Y s + C * √((t - s) / σ) * m ^ (1 - σ / 2) +
        C * (t - s) * m := by
  have hΩ := hM.domain
  have hfinΩ : IsFiniteMeasure (volume.restrict M.Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hfin := final_finite hΩ τ
  obtain ⟨K₁, hK₁, hX1⟩ := final_bound hX
  obtain ⟨K₂, hK₂, hY1⟩ := final_bound hY
  set K := max K₁ K₂ with hKdef
  have hK0 : 0 ≤ K := hK₁.trans (le_max_left _ _)
  have hKX := hX1 K (le_max_left _ _)
  have hKY := hY1 K (le_max_right _ _)
  have haeX := final_ae hM hv hX hKX
  have haeY := final_ae hM hv hY hKY
  obtain ⟨CR, hCR, hR⟩ := reaction_lipschitz M hM hk τ K
  obtain ⟨CB, hCB, hB⟩ := reaction_bound M hM τ K (ENNReal.ofReal A).toReal
  obtain ⟨Ad, L, hAd, hL, hdL⟩ := diffusivity_lipschitz M hM τ K
  obtain ⟨Cβ, hCβ, hβ⟩ := final_boundary hM hv
  obtain ⟨Cb, hCb, hb⟩ := final_boundary_const hM hv
  have hδ := hM.d_ge.1
  obtain ⟨Cg, θ, hCg, hθ, hθ1, hgrad⟩ := gradient_bound hΩ hτ hδ hAd hL hCB hK0
  have EB := final_evolB hM hτ hv hX hY hKX hKY
  have bw (j : Fin 4) : ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω,
      |X.densities t x j - Y.densities t x j| ≤ K := fun t ht => by
    filter_upwards [hKX t ht, hKY t ht] with x h1 h2
    exact abs_le.mpr ⟨by linarith [(h1 j).1, (h2 j).2], by linarith [(h1 j).2, (h2 j).1]⟩
  have hflux (j : Fin 4) : DiffFlux M.Ω τ δ₀ Ad L
      (fun t x => X.densities t x j - Y.densities t x j)
      (fun i t x => finalGrad X j i t x - finalGrad Y j i t x) (finalGrad Y j)
      (fun i t x => M.d j t x (X.densities t x j) * finalGrad X j i t x -
        M.d j t x (Y.densities t x j) * finalGrad Y j i t x) := by
    filter_upwards [haeX, haeY] with z h1 h2
    have h3 := hdL j z.1 h1.1 z.2 h1.2.1 _ (h1.2.2.1 j)
    refine ⟨M.d j z.1 z.2 (X.densities z.1 z.2 j),
      M.d j z.1 z.2 (X.densities z.1 z.2 j) - M.d j z.1 z.2 (Y.densities z.1 z.2 j), h3.1, h3.2.1,
      h3.2.2 _ (h2.2.2.1 j), fun i => ?_⟩
    ring
  -- integrability
  have hwi (j : Fin 4) : Integrable (fun z : ℝ × E n =>
      |X.densities z.1 z.2 j - Y.densities z.1 z.2 j|) (cylMeasure τ M.Ω) :=
    ((EB j).l2h1.1.integrable one_le_two).abs
  have hFi (j : Fin 4) : Integrable (fun z : ℝ × E n =>
      |M.reaction z.1 z.2 (X.densities z.1 z.2) j -
        M.reaction z.1 z.2 (Y.densities z.1 z.2) j|) (cylMeasure τ M.Ω) :=
    ((EB j).memF.integrable one_le_two).abs
  have hDi (i : Fin n) : Integrable (fun z : ℝ × E n => |X.DN i z.1 z.2 - Y.DN i z.1 z.2|)
      (cylMeasure τ M.Ω) := (((EB 0).l2h1.2.1 i).integrable one_le_two).abs
  have hsl (j : Fin 4) : ∀ t ∈ Icc 0 τ, Integrable (fun x =>
      |X.densities t x j - Y.densities t x j|) (volume.restrict M.Ω) := fun t ht =>
    (((EB j).cont.1 t ht).integrable one_le_two).abs
  have hdist0 (t : ℝ) (j : Fin 4) :
      ∫ x in M.Ω, |X.densities t x j - Y.densities t x j| ≤ finalDist M.Ω X Y t :=
    Finset.single_le_sum (f := fun j => ∫ x in M.Ω, |X.densities t x j - Y.densities t x j|)
      (fun j _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)
  -- the reaction terms
  have hreact {s t m : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ)
      (hm : ∀ r ∈ Icc s t, finalDist M.Ω X Y r ≤ m) (j : Fin 4) :
      ∫ z in Ioo s t ×ˢ M.Ω, |M.reaction z.1 z.2 (X.densities z.1 z.2) j -
        M.reaction z.1 z.2 (Y.densities z.1 z.2) j| ≤ CR * m * (t - s) := by
    have hrs := final_restrict (Ω := M.Ω) hs ht
    have hsum : Integrable (fun z : ℝ × E n =>
        CR * ∑ i, |X.densities z.1 z.2 i - Y.densities z.1 z.2 i|) (cylMeasure τ M.Ω) :=
      (integrable_finsetSum _ fun i _ => hwi i).const_mul _
    refine (integral_mono_ae ((hFi j).mono_measure hrs) (hsum.mono_measure hrs) ?_).trans
      (final_cyl_le hst (hsum.mono_measure hrs) fun r hr => ?_)
    · refine ae_mono hrs ?_
      filter_upwards [haeX, haeY] with z h1 h2
      exact hR z.1 h1.1 z.2 h1.2.1 _ _ h1.2.2.1 h2.2.2.1 j
    · have hr' : r ∈ Icc 0 τ := ⟨hs.trans hr.1.le, hr.2.le.trans ht⟩
      change ∫ x in M.Ω, CR * ∑ i, |X.densities r x i - Y.densities r x i| ≤ _
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hsl i r hr']
      exact mul_le_mul_of_nonneg_left (hm r (Ioo_subset_Icc_self hr)) hCR
  -- the contraction of the four differences
  have hcontr {s t m : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ τ)
      (hm : ∀ r ∈ Icc s t, finalDist M.Ω X Y r ≤ m) :
      finalDist M.Ω X Y t ≤ finalDist M.Ω X Y s + 4 * CR * m * (t - s) + ∫ r in Ioo s t,
        ∫ x, |finalFlux M v X 3 r x - finalFlux M v Y 3 r x| ∂surfaceMeasure M.Ω := by
    have h (j : Fin 4) := (l1_contraction hΩ (EB j) (bw j) (final_weak hY j).1.2.1 hδ hL (hflux j)
      hs hst ht)
    have hr (j : Fin 4) := hreact hs hst ht hm j
    have hz (j : Fin 4) (hj : j ≠ 3) : ∫ r in Ioo s t,
        ∫ x, |finalFlux M v X j r x - finalFlux M v Y j r x| ∂surfaceMeasure M.Ω = 0 := by
      have he : ∀ r x, |finalFlux M v X j r x - finalFlux M v Y j r x| = 0 := fun r x => by
        fin_cases j
        · simp [finalFlux]
        · simp [finalFlux]
        · simp [finalFlux]
        · exact absurd rfl hj
      simp [he]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [hz 0 (by decide)] at h0
    rw [hz 1 (by decide)] at h1
    rw [hz 2 (by decide)] at h2
    simp only [finalDist, Fin.sum_univ_four]
    linarith [hr 0, hr 1, hr 2, hr 3]
  have hdistB : ∀ t ∈ Icc 0 τ, finalDist M.Ω X Y t ≤ 4 * (volume.real M.Ω * K) := fun t ht => by
    have h (j : Fin 4) : ∫ x in M.Ω, |X.densities t x j - Y.densities t x j| ≤
        volume.real M.Ω * K := by
      refine (integral_mono_ae (hsl j t ht) (integrable_const K) (bw j t ht)).trans ?_
      rw [setIntegral_const, smul_eq_mul]
    simp only [finalDist, Fin.sum_univ_four]
    linarith [h 0, h 1, h 2, h 3]
  have hdistz : finalDist M.Ω X Y 0 = 0 := Finset.sum_eq_zero fun j _ => by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(final_weak hX j).2.2.1, (final_weak hY j).2.2.1] with x h1 h2
    rw [h1, h2, sub_self, abs_zero, Pi.zero_apply]
  have hβint : IntegrableOn (fun r => ∫ x, |finalFlux M v X 3 r x - finalFlux M v Y 3 r x|
      ∂surfaceMeasure M.Ω) (Ioo 0 τ) := (EB 3).β_int
  have hvol : 0 ≤ volume.real M.Ω := measureReal_nonneg
  set C₁ := 1 + CR * τ with hC₁
  have hC₁1 : 1 ≤ C₁ := le_add_of_nonneg_right (by positivity)
  have hC₁0 : 0 < C₁ := zero_lt_one.trans_le hC₁1
  set CC := 4 * CR * (4 * (volume.real M.Ω * K)) + Cb + 4 * CR + Cβ + Cβ * Cg * C₁ + 1 with hCC
  have p1 : 0 ≤ 4 * CR * (4 * (volume.real M.Ω * K)) := by positivity
  have p2 : 0 ≤ Cβ * Cg * C₁ := by positivity
  refine ⟨CC, θ, _, by positivity, hθ, hθ1, hdistB, fun t ht => ?_, ?_⟩
  · have h := hcontr le_rfl ht.1 ht.2 fun r hr => hdistB r ⟨hr.1, hr.2.trans ht.2⟩
    have hsub : Ioo 0 t ⊆ Ioo 0 τ := Ioo_subset_Ioo_right ht.2
    have h2 : ∫ r in Ioo 0 t, ∫ x, |finalFlux M v X 3 r x - finalFlux M v Y 3 r x|
        ∂surfaceMeasure M.Ω ≤ ∫ _ in Ioo 0 t, Cb :=
      integral_mono_ae (hβint.mono_set hsub) (integrable_const _)
        (ae_mono (Measure.restrict_mono hsub le_rfl) (hb X Y))
    rw [setIntegral_const, Real.volume_real_Ioo_of_le ht.1, smul_eq_mul, sub_zero] at h2
    rw [hdistz, sub_zero, zero_add] at h
    have h3 : (4 * CR * (4 * (volume.real M.Ω * K)) + Cb) * t ≤ CC * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht.1
    linarith
  · intro σ s t m hσ hσ1 hs hst ht hts hm0 hm
    have h := hcontr hs.le hst ht hm
    have hrs := final_restrict (Ω := M.Ω) hs.le ht
    have hsub : Ioo s t ⊆ Ioo 0 τ := Ioo_subset_Ioo hs.le ht
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hDsum : Integrable (fun z : ℝ × E n => ∑ i, |X.DN i z.1 z.2 - Y.DN i z.1 z.2|)
        (cylMeasure τ M.Ω) := integrable_finsetSum _ fun i _ => hDi i
    have hw0 : Integrable (fun z : ℝ × E n => |X.N z.1 z.2 - Y.N z.1 z.2|) (cylMeasure τ M.Ω) :=
      hwi 0
    have h1 := final_time_le (f := fun z : ℝ × E n => Cβ * (|X.N z.1 z.2 - Y.N z.1 z.2| +
        ∑ i, |X.DN i z.1 z.2 - Y.DN i z.1 z.2|))
      (((hw0.add hDsum).const_mul Cβ).mono_measure hrs) (hβint.mono_set hsub)
      (ae_mono (Measure.restrict_mono hsub le_rfl) (hβ X Y hX hY (EB 0).l2h1))
    rw [integral_const_mul, integral_add (hw0.mono_measure hrs) (hDsum.mono_measure hrs)] at h1
    have h2 : ∫ z in Ioo s t ×ˢ M.Ω, |X.N z.1 z.2 - Y.N z.1 z.2| ≤ m * (t - s) :=
      final_cyl_le hst (hw0.mono_measure hrs) fun r hr =>
        (hdist0 r 0).trans (hm r (Ioo_subset_Icc_self hr))
    have evX := evol_of_weak hΩ hτ (final_weak hX 0) (final_memLp_diff hM hv hX hKX 0)
      (final_memLp_reaction hM hv hX hKX 0)
    have evY := evol_of_weak hΩ hτ (final_weak hY 0) (final_memLp_diff hM hv hY hKY 0)
      (final_memLp_reaction hM hv hY hKY 0)
    have solY : Sol M.Ω τ δ₀ Ad CB K (fun t x => Y.densities t x 0) (finalGrad Y 0)
        (fun i t x => M.d 0 t x (Y.densities t x 0) * finalGrad Y 0 i t x)
        (fun t x => M.reaction t x (Y.densities t x) 0) := by
      refine ⟨evY, ?_, ?_, fun t ht => ?_⟩
      · filter_upwards [haeY] with z h1
        have h3 := hdL 0 z.1 h1.1 z.2 h1.2.1 _ (h1.2.2.1 0)
        exact ⟨_, h3.1, h3.2.1, fun i => rfl⟩
      · filter_upwards [haeY] with z h1
        exact hB z.1 h1.1 z.2 h1.2.1 h1.2.2.2 _ h1.2.2.1 0
      · filter_upwards [hKY t ht] with x h1
        rw [abs_of_nonneg (h1 0).1]
        exact (h1 0).2
    have hmC : m ≤ C₁ * m := le_mul_of_one_le_left hm0 hC₁1
    have hF0 : ∫ z in Ioo s t ×ˢ M.Ω, |M.reaction z.1 z.2 (X.densities z.1 z.2) 0 -
        M.reaction z.1 z.2 (Y.densities z.1 z.2) 0| ≤ C₁ * m := by
      refine (hreact hs.le hst ht hm 0).trans ?_
      have h3 : CR * m * (t - s) ≤ CR * m * τ :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hC₁]
      linarith
    have h3 := hgrad _ _ _ _ _ _ _ _ (evX.sub hΩ evY) (bw 0) solY (hflux 0) σ s t (C₁ * m) hσ hσ1 hs
      hst ht hts (by positivity)
      (fun r hr => (hdist0 r 0).trans ((hm r hr).trans hmC)) hF0
    have h4 : (C₁ * m) ^ (1 - σ / 2) ≤ C₁ * m ^ (1 - σ / 2) := by
      rw [Real.mul_rpow hC₁0.le hm0]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm0 _)
      calc C₁ ^ (1 - σ / 2) ≤ C₁ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hC₁1 (by linarith)
        _ = C₁ := Real.rpow_one _
    have hp : 0 ≤ m ^ (1 - σ / 2) := Real.rpow_nonneg hm0 _
    have h5 : ∫ z in Ioo s t ×ˢ M.Ω, ∑ i, |X.DN i z.1 z.2 - Y.DN i z.1 z.2| ≤
        Cg * √((t - s) / σ) * (C₁ * m ^ (1 - σ / 2)) :=
      h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h6 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h5) hCβ)
    have hq : 0 ≤ √((t - s) / σ) * m ^ (1 - σ / 2) := by positivity
    have h7 : Cβ * Cg * C₁ * (√((t - s) / σ) * m ^ (1 - σ / 2)) ≤
        CC * (√((t - s) / σ) * m ^ (1 - σ / 2)) := mul_le_mul_of_nonneg_right (by linarith) hq
    have h8 : (4 * CR + Cβ) * ((t - s) * m) ≤ CC * ((t - s) * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hts0 hm0)
    linarith

private theorem final_unique {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (_hd : M.DiffusivityHolder) (hk : M.ConsumptionLipschitz)
    (v : ℝ → E n → ℝ) {τ A : ℝ} (hv : M.InputBound v τ A) (X Y : State n)
    (hX : M.IsWeakSolution v τ X) (hY : M.IsWeakSolution v τ Y) :
    ∀ᵐ z ∂cylMeasure τ M.Ω, X.densities z.1 z.2 = Y.densities z.1 z.2 := by
  rcases le_or_gt τ 0 with hτ | hτ
  · simp [cylMeasure, Ioo_eq_empty_of_le hτ]
  obtain ⟨C, θ, B, hC, hθ, hθ1, hB, h1, h2⟩ := final_growth hM hk hτ hv hX hY
  have hS0 (t : ℝ) : 0 ≤ finalDist M.Ω X Y t :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun _ => abs_nonneg _
  have h0 := final_sup hτ hC hθ hθ1 hS0 hB h1 h2
  have hX2 (j : Fin 4) := (final_weak hX j).1.1
  have hY2 (j : Fin 4) := (final_weak hY j).1.1
  have hfin := final_finite hM.domain τ
  have hj (j : Fin 4) : ∀ᵐ z ∂cylMeasure τ M.Ω,
      X.densities z.1 z.2 j = Y.densities z.1 z.2 j := by
    have hi : Integrable (fun z : ℝ × E n => |X.densities z.1 z.2 j - Y.densities z.1 z.2 j|)
        (cylMeasure τ M.Ω) := (((hX2 j).sub (hY2 j)).integrable one_le_two).abs
    have hle := final_cyl_le (B := 0) hτ.le hi fun r hr => by
      rw [← h0 r (Ioo_subset_Icc_self hr)]
      exact Finset.single_le_sum
        (f := fun j => ∫ x in M.Ω, |X.densities r x j - Y.densities r x j|)
        (fun j _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)
    rw [zero_mul] at hle
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp
      (le_antisymm hle (integral_nonneg fun _ => abs_nonneg _))
    filter_upwards [hz] with z hz
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  filter_upwards [eventually_all.mpr hj] with z hz
  exact funext hz

-- The proof does not use `hd`, which the wanted statement keeps.
/-- **Uniqueness of weak solutions for Hölder continuous diffusivities** (Morgan, Tang and Yin,
Theorem 2.3, uniqueness). Let the model `M` satisfy `Model.Hypotheses δ₀ r₀ R₀ k₀`, let the
diffusivities be Hölder continuous in `(t, x)` (`Model.DiffusivityHolder`), and let the
consumption rate `k₂` be locally Lipschitz in the densities, uniformly in `(t, x)`
(`Model.ConsumptionLipschitz`). Let the injection rate `v` satisfy the input bound (H2) on
`(0, τ)` with a constant `A` (`Model.InputBound v τ A`). Then any two weak solutions `X`, `Y` on
`(0, τ)` for `v` (`Model.IsWeakSolution`) have the same densities `N`, `T`, `I`, `U` almost
everywhere in `Q = (0, τ) × Ω`.

The Lipschitz condition on `k₂` is added to the hypotheses of the printed statement, which asks
for Hölder continuous diffusivities.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Theorem 2.3. -/
public theorem weakSolution_unique {n : ℕ} (M : Model n) {δ₀ r₀ R₀ k₀ : ℝ}
    (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hd : M.DiffusivityHolder) (hk : M.ConsumptionLipschitz)
    (v : ℝ → E n → ℝ) {τ A : ℝ} (hv : M.InputBound v τ A) (X Y : State n)
    (hX : M.IsWeakSolution v τ X) (hY : M.IsWeakSolution v τ Y) :
    ∀ᵐ z ∂cylMeasure τ M.Ω, X.densities z.1 z.2 = Y.densities z.1 z.2 :=
  final_unique M hM hd hk v hv X Y hX hY

end WantedExt.Biology.CancerGenomics.BoundaryDrugInjectionWanted
