/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Dissipative
public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.SmoothData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! # Symmetric compactly supported data in finitely many sectors -/

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

local notation "P" => lebesguePoisson

/-- A function vanishes above a finite sector cutoff. No support condition in the
coordinates of the remaining sectors is imposed. -/
@[expose] public def FiniteSectors (u : LabelledConfig → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ x, u ⟨n, x⟩ = 0

/-- A symmetric function with only finitely many nonzero sectors, each continuously
differentiable and compactly supported on its full coordinate space. -/
public structure CoreData (u : LabelledConfig → ℝ) : Prop where
  /-- Symmetric in every sector. -/
  symm : SymmetricLabels u
  /-- All sufficiently large sectors vanish identically. -/
  cutoff : FiniteSectors u
  /-- Continuous differentiability on the whole space, not just the orthant. -/
  smooth : ∀ n, ContDiff ℝ 1 (fun x => u ⟨n, x⟩)
  /-- Compact support within each sector. -/
  compact : ∀ n, HasCompactSupport (fun x => u ⟨n, x⟩)

variable {k : ℕ} {u v : LabelledConfig → ℝ}

/-- Integrability follows from integrability on each of finitely many nonzero sectors. -/
public theorem integrable_of_cutoff (h : FiniteSectors u)
    (hi : ∀ n, Integrable (fun x => u ⟨n, x⟩) (sector n)) : Integrable u P := by
  refine integrable_sectors.mpr ⟨hi, ?_⟩
  obtain ⟨N, hN⟩ := h
  refine summable_of_ne_finset_zero (s := Finset.range N) ?_
  intro n hn
  have he := hN n (le_of_not_gt (mt Finset.mem_range.mpr hn))
  simp [sectorIntegral, he]

/-- Every core function is integrable. -/
public theorem CoreData.integrable (h : CoreData u) : Integrable u P := by
  exact integrable_of_cutoff h.cutoff fun n =>
    (h.smooth n).continuous.integrable_of_hasCompactSupport (h.compact n)

/-- Core functions have finite first moment at any positive rate. -/
public theorem CoreData.moment (h : CoreData u) {m : ℝ} (hm : 0 < m) : HasFiniteMoment m u := by
  apply (finiteMoment_iff_size hm h.integrable).mpr
  obtain ⟨N, hN⟩ := h.cutoff
  refine integrable_of_cutoff ⟨N, fun n hn x => ?_⟩ ?_
  · simp [hN n hn]
  · exact fun n => ((integrable_sectors.mp h.integrable).1 n).const_mul (n : ℝ)

/-- The classical derivative along a line in a core function at a prescribed trait value. -/
public theorem CoreData.line_derivative (h : CoreData u) (i : Fin k) (x : Fin k → ℝ) (t : ℝ) :
    HasDerivAt (fun s => u ⟨k, update x i s⟩)
      (partialDeriv u k i (update x i t)) t := by
  have hd := ((h.smooth k).differentiable one_ne_zero (update x i t)).hasFDerivAt
  have he := hd.comp_hasDerivAt t (hasDerivAt_update x i t)
  simp only [partialDeriv, update_self, update_idem]
  exact he.differentiableAt.hasDerivAt

/-- The partial defined by updating a trait of a core function is the Fréchet derivative
applied to its standard basis vector, by `hasDerivAt_update` and the chain rule. -/
public theorem CoreData.partial_eq (h : CoreData u) (i : Fin k) (x : Fin k → ℝ) :
    partialDeriv u k i x = fderiv ℝ (fun y => u ⟨k, y⟩) x (Pi.single i 1) := by
  have hd := ((h.smooth k).differentiable one_ne_zero (update x i (x i))).hasFDerivAt
  have he := (hd.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).deriv
  simpa only [partialDeriv, Function.comp_def, update_eq_self] using he

/-- The sum of the coordinate partials of a core function is its derivative in the
direction of simultaneous unit displacement. -/
public theorem CoreData.drift_eq (h : CoreData u) (x : Fin k → ℝ) :
    drift u ⟨k, x⟩ = fderiv ℝ (fun y => u ⟨k, y⟩) x (fun _ => 1) := by
  have he : (∑ i : Fin k, (Pi.single i 1 : Fin k → ℝ)) = fun _ => 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [drift, h.partial_eq, ← map_sum, he]

/-- Each partial of a core function is continuous. -/
public theorem CoreData.continuous_partial (h : CoreData u) (i : Fin k) :
    Continuous (partialDeriv u k i) := by
  rw [show partialDeriv u k i = (fun x =>
    fderiv ℝ (fun y => u ⟨k, y⟩) x (Pi.single i 1)) from funext (h.partial_eq i)]
  exact ((h.smooth k).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Each partial of a core function is integrable on its orthant. -/
public theorem CoreData.integrable_partial (h : CoreData u) (i : Fin k) :
    Integrable (partialDeriv u k i) (sector k) := by
  apply (h.continuous_partial i).integrable_of_hasCompactSupport
  apply ((h.compact k).fderiv ℝ).mono
  intro x hx
  change fderiv ℝ (fun y => u ⟨k, y⟩) x ≠ 0
  intro he
  exact hx (by rw [h.partial_eq, he]; rfl)

/-- Every core function satisfies the primitive identity on every coordinate line,
from zero to any real endpoint. -/
public theorem CoreData.line (h : CoreData u) (i : Fin k) (x : Fin k → ℝ) (y : ℝ) :
    u ⟨k, update x i y⟩ = u ⟨k, update x i 0⟩ +
      ∫ s in (0 : ℝ)..y, partialDeriv u k i (update x i s) := by
  have hc : Continuous (fun s => update x i s) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_update x i t).continuousAt
  have hi := ((h.continuous_partial i).comp hc).intervalIntegrable 0 y (μ := volume)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.line_derivative i x t) hi]
  ring

/-- A core function is a regular representative of any function agreeing with it a.e. -/
public theorem CoreData.regular (h : CoreData u) (he : v =ᵐ[P] u) :
    IsRegularRepresentative u v := by
  refine ⟨he, h.symm, fun n => ae_of_all _ fun x y _ => h.line 0 x y,
    fun _ => h.integrable_partial 0, ?_⟩
  obtain ⟨N, hN⟩ := h.cutoff
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => ?_)]
  · apply ENNReal.sum_ne_top.mpr
    intro n _
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
      (h.integrable_partial (0 : Fin (n + 1))).hasFiniteIntegral.ne
  · have hz := hN (n + 1) (by simp only [Finset.mem_range] at hn; omega)
    simp [partialDeriv, hz]

/-- A core function and its generator give a pair in the prescribed graph whenever the two
states agree almost everywhere with these functions and the death rate is positive. -/
public theorem CoreData.graph (h : CoreData u) {G : DaughterDensity} {m : ℝ} (hm : 0 < m)
    {x y : StateSpace} (hx : (x : LabelledConfig → ℝ) =ᵐ[P] u)
    (hy : (y : LabelledConfig → ℝ) =ᵐ[P] generatorApply G m u) :
    (x, y) ∈ generatorGraph G m := by
  refine ⟨?_, u, h.regular hx, hy⟩
  have hi := (finiteMoment_iff_size hm h.integrable).mp (h.moment hm)
  apply (finiteMoment_iff_size hm (L1.integrable_coeFn x)).mpr
  exact hi.congr (hx.symm.mono fun γ hγ => congrArg ((γ.1 : ℝ) * ·) hγ)

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
