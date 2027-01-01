/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.FreeStep
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Weighted mass of the transport and gain terms on the smooth core -/

open MeasureTheory Set Filter Function
open Domains.Biology.CancerGenomics.DriftDivisionThreshold

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "P" => lebesguePoisson

variable {u : LabelledConfig → ℝ} {σ α : ℝ}

/-- Multiplying an integrable function supported in finitely many sectors by the
configuration size preserves integrability. -/
public theorem FiniteSectors.size (h : FiniteSectors u) (hi : Integrable u P) :
    Integrable (bySize u) P := by
  obtain ⟨N, hN⟩ := h
  refine integrable_of_cutoff ⟨N, fun n hn x => by simp [bySize, hN n hn]⟩ ?_
  exact fun n => ((integrable_sectors.mp hi).1 n).const_mul (n : ℝ)

/-- The sum of the exponential contributions times the density. -/
@[expose] public def exponentialPart (α : ℝ) (u : LabelledConfig → ℝ) (γ : LabelledConfig) :=
  (∑ i, Real.exp (-(α * γ.2 i))) * u γ

private theorem weight_invariant (σ α : ℝ) : SymmetricLabels (weight σ α) := by
  intro k e x
  simp only [weight, comp_apply]
  exact congrArg (_ + ·) (Equiv.sum_comp e (fun i => Real.exp (-(α * x i))))

/-- Multiplication by the weight preserves the smooth core. -/
public theorem CoreData.mul_weight (hu : CoreData u) (σ α : ℝ) : CoreData (weight σ α * u) := by
  obtain ⟨N, hN⟩ := hu.cutoff
  refine ⟨fun k e x => congrArg₂ (· * ·) (weight_invariant σ α k e x) (hu.symm k e x),
    ⟨N, fun n hn x => by simp [hN n hn]⟩, ?_, fun n => (hu.compact n).mul_left⟩
  intro k
  apply ContDiff.mul _ (hu.smooth k)
  simp only [weight]
  apply ContDiff.add contDiff_const
  exact ContDiff.sum (n := 1) (s := Finset.univ)
    (f := fun i (x : Fin k → ℝ) => Real.exp (-(α * x i))) (fun _ _ => by fun_prop)

/-- Integrability of the exponential contributions of a core function. -/
public theorem CoreData.exponential (hu : CoreData u) (α : ℝ) :
    Integrable (exponentialPart α u) P := by
  have he : exponentialPart α u = weight 0 α * u - u := by
    ext γ
    simp [exponentialPart, weight, add_mul]
  rw [he]
  exact (hu.mul_weight 0 α).integrable.sub hu.integrable

private theorem weighted_drift (hu : CoreData u) (σ α : ℝ) (γ : LabelledConfig) :
    drift (weight σ α * u) γ = weight σ α γ * drift u γ - α * exponentialPart α u γ := by
  obtain ⟨_ | k, x⟩ := γ
  · simp [drift, exponentialPart]
  have he (i : Fin (k + 1)) : partialDeriv (weight σ α * u) (k + 1) i x =
      weight σ α ⟨k + 1, x⟩ * partialDeriv u (k + 1) i x -
        α * (Real.exp (-(α * x i)) * u ⟨k + 1, x⟩) := by
    have hw : HasDerivAt (fun s => weight σ α ⟨k + 1, update x i s⟩)
        (Real.exp (-(α * x i)) * (-α)) (x i) := by
      simp only [weight_remove σ α i, Fin.removeNth_update, update_self]
      simpa only [Pi.neg_apply, mul_one] using
        (((hasDerivAt_id' (x i)).const_mul α).neg.exp.const_add
          (weight σ α ⟨k, i.removeNth x⟩ + σ))
    have hd := (hw.mul (hu.line_derivative i x (x i))).deriv
    simp only [update_eq_self] at hd
    refine hd.trans ?_
    ring
  simp only [drift, he, exponentialPart, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

private theorem trace_weight (σ α : ℝ) (u : LabelledConfig → ℝ) (γ : LabelledConfig) :
    traceDensity (weight σ α * u) γ = (weight σ α γ + σ + 1) * traceDensity u γ := by
  simp only [traceDensity, boundaryValue, Pi.mul_apply, weight_remove σ α 0]
  simp

private theorem core_transport (hu : CoreData u) :
    Integrable (drift u) P ∧ Integrable (traceDensity u) P ∧
      (∫ γ, drift u γ ∂P) = -(∫ γ, traceDensity u γ ∂P) := by
  have hr := hu.regular (Filter.EventuallyEq.refl (ae P) u)
  have hl : LineData u (firstPartial u) := hr.hasLinePrimitive
  have h := hl.balance hu.integrable hr.bySize_firstPartial
  rw [hu.symm.drift_eq]
  exact ⟨(coordinate_mass hr.bySize_firstPartial).1, h.1, h.2.1⟩

/-- The weighted drift integral on core data is the exponential interior contribution
minus the boundary integral evaluated with the extra zero trait. -/
public theorem CoreData.integral_weight_drift (hu : CoreData u) (σ α : ℝ) :
    Integrable (weight σ α * drift u) P ∧
    (∫ γ, weight σ α γ * drift u γ ∂P) = α * (∫ γ, exponentialPart α u γ ∂P) -
      ∫ γ, traceDensity (weight σ α * u) γ ∂P := by
  obtain ⟨hd, _, he⟩ := core_transport (hu.mul_weight σ α)
  have h (γ) : weight σ α γ * drift u γ = drift (weight σ α * u) γ + α * exponentialPart α u γ := by
    rw [weighted_drift hu, sub_add_cancel]
  have hi := (hu.exponential α).const_mul α
  constructor
  · change Integrable (fun γ => weight σ α γ * drift u γ) P
    simp only [h]
    exact hd.add hi
  · simp only [h]
    rw [integral_add hd hi, integral_const_mul, he]
    ring

/-- The weighted death gain removes one size contribution and one exponential per
possible removal from the weighted size integral. -/
public theorem CoreData.integral_weight_death (hu : CoreData u) (σ α : ℝ) :
    Integrable (weight σ α * deathInflow u) P ∧
    (∫ γ, weight σ α γ * deathInflow u γ ∂P) = (∫ γ, bySize (weight σ α * u) γ ∂P) -
      σ * (∫ γ, bySize u γ ∂P) - ∫ γ, exponentialPart α u γ ∂P := by
  let w : LabelledConfig → ℝ
    | ⟨0, _⟩ => 0
    | ⟨k + 1, x⟩ => weight σ α ⟨k, Fin.tail x⟩ * u ⟨k + 1, x⟩
  obtain ⟨N, hN⟩ := hu.cutoff
  have hcut : FiniteSectors w := by
    refine ⟨N, ?_⟩
    rintro (_ | k) hk x
    · rfl
    · simp [w, hN (k + 1) hk]
  have hw : Integrable w P := by
    apply integrable_of_cutoff hcut
    rintro (_ | k)
    · simp [w]
    have hc : Continuous (fun x : Fin k → ℝ => weight σ α ⟨k, x⟩) := by
      simp only [weight]
      exact continuous_const.add (continuous_finsetSum
        (f := fun i (x : Fin k → ℝ) => Real.exp (-(α * x i))) Finset.univ (fun _ _ => by fun_prop))
    have ht : Continuous (fun x : Fin (k + 1) → ℝ => Fin.tail x) :=
      continuous_pi fun i => continuous_apply i.succ
    exact ((hc.comp ht).mul (hu.smooth (k + 1)).continuous).integrable_of_hasCompactSupport
      (hu.compact (k + 1)).mul_left
  have hs := hcut.size hw
  have eq : weight σ α * deathInflow u = deathInflow w := by
    funext ⟨k, x⟩
    simp [w, deathInflow, integral_const_mul]
  have ec (γ : LabelledConfig) : coordinateSum w γ = bySize (weight σ α * u) γ -
      σ * bySize u γ - exponentialPart α u γ := by
    obtain ⟨_ | k, x⟩ := γ
    · simp [bySize, coordinateSum, exponentialPart]
    have hstep (i : Fin (k + 1)) : w ⟨k + 1, x ∘ Equiv.swap 0 i⟩ =
        (weight σ α ⟨k + 1, x⟩ - σ - Real.exp (-(α * x i))) * u ⟨k + 1, x⟩ := by
      have hr := weight_remove σ α 0 (x ∘ Equiv.swap 0 i)
      rw [weight_invariant, Fin.removeNth_zero, comp_apply, Equiv.swap_apply_left] at hr
      simp only [w, hr]
      rw [hu.symm (k + 1) (Equiv.swap 0 i) x]
      ring
    simp only [coordinateSum, hstep, bySize, exponentialPart, Pi.mul_apply,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hx := hu.mul_weight σ α
  have hi := FiniteSectors.size hx.cutoff hx.integrable
  have hj := FiniteSectors.size hu.cutoff hu.integrable
  have ha : Integrable (fun γ => bySize (weight σ α * u) γ - σ * bySize u γ) P :=
    hi.sub (hj.const_mul σ)
  refine ⟨eq.symm ▸ (death_mass hs).1, ?_⟩
  change (∫ γ, (weight σ α * deathInflow u) γ ∂P) = _
  rw [eq, (death_mass hs).2, ← (coordinate_mass hs).2]
  simp only [ec]
  rw [integral_sub ha (hu.exponential α), integral_sub hi (hj.const_mul σ), integral_const_mul]

/-- Both gains of core data vanish on all sufficiently large sectors. -/
public theorem CoreData.gain_cutoff (hu : CoreData u) (G : DaughterDensity) :
    FiniteSectors (deathInflow u) ∧ FiniteSectors (divisionInflow G.density u) := by
  obtain ⟨N, hN⟩ := hu.cutoff
  constructor
  · refine ⟨N, fun n hn x => ?_⟩
    simp [deathInflow, hN (n + 1) (by omega)]
  · refine ⟨N + 1, ?_⟩
    rintro (_ | _ | k) h x
    · rfl
    · rfl
    · simp [divisionInflow, hN (k + 1) (by omega)]

/-- For core data and `α ≥ 0`, the weighted division gain is integrable. Its integral is
the incoming weighted trace integral minus `1 - σ - meanOffspring G.cycleLaw α` times
the unweighted trace integral. -/
public theorem CoreData.integral_weight_division (hu : CoreData u) (G : DaughterDensity)
    (σ : ℝ) (hα : 0 ≤ α) :
    Integrable (weight σ α * divisionInflow G.density u) P ∧
    (∫ γ, weight σ α γ * divisionInflow G.density u γ ∂P) =
      (∫ γ, traceDensity (weight σ α * u) γ ∂P) -
      (1 - σ - meanOffspring G.cycleLaw α) * ∫ γ, traceDensity u γ ∂P := by
  have ht := (core_transport hu).2.1
  have hw := (core_transport (hu.mul_weight σ α)).2.1
  have hi := (hu.gain_cutoff G).2.weighted (division_integral G ht).1 σ hα
  let c := 1 - σ - meanOffspring G.cycleLaw α
  let b := weight σ α * divisionInflow G.density u
  let d (γ) := traceDensity (weight σ α * u) γ - c * traceDensity u γ
  have hd : Integrable d P := hw.sub (ht.const_mul c)
  refine ⟨hi, ?_⟩
  change (∫ γ, b γ ∂P) = _
  rw [← integral_const_mul, ← integral_sub hw (ht.const_mul c)]
  refine (hasSum_sectors hi).unique ?_
  apply (hasSum_nat_add_iff' 2).mp
  have hz : ∑ i ∈ Finset.range 2, sectorIntegral b i = 0 := by
    simp [Finset.sum_range_succ, b, sectorIntegral, divisionInflow]
  rw [show ∑ i ∈ Finset.range 2, sectorIntegral (weight σ α * divisionInflow G.density u) i = 0
    from hz, sub_zero]
  refine (hasSum_sectors hd).congr_fun fun k => ?_
  have hk : Integrable (boundaryValue u k) (sector k) := (integrable_sectors.mp ht).1 k
  refine Eq.trans ?_ ((division_weight G hk σ hα).trans ?_)
  · unfold sectorIntegral
    simp only [Pi.mul_apply, mul_comm]
  · unfold sectorIntegral
    apply congrArg ((k.factorial : ℝ)⁻¹ * ·)
    apply integral_congr_ae
    filter_upwards with x
    simp only [d, trace_weight, c]
    unfold traceDensity
    ring

/-- Weighted generator balance for core functions, with `α ≥ 0`, arbitrary real `m, σ`,
and a daughter density `G`. -/
public theorem CoreData.weighted_balance (hu : CoreData u) (G : DaughterDensity)
    (m σ : ℝ) (hα : 0 ≤ α) :
    (∫ γ, weight σ α γ * generatorApply G m u γ ∂P) =
      -(m * σ * ∫ γ, bySize u γ ∂P) - (m - α) * (∫ γ, exponentialPart α u γ ∂P) -
      (1 - σ - meanOffspring G.cycleLaw α) * ∫ γ, traceDensity u γ ∂P := by
  obtain ⟨hi, ei⟩ := hu.integral_weight_drift σ α
  obtain ⟨hd, ed⟩ := hu.integral_weight_death σ α
  obtain ⟨hb, eb⟩ := hu.integral_weight_division G σ hα
  have hw := hu.mul_weight σ α
  have hs := FiniteSectors.size hw.cutoff hw.integrable
  let A (γ) := weight σ α γ * drift u γ
  let D (γ) := weight σ α γ * deathInflow u γ
  let B (γ) := weight σ α γ * divisionInflow G.density u γ
  have eq (γ) : weight σ α γ * generatorApply G m u γ =
      A γ + m * D γ - m * bySize (weight σ α * u) γ + B γ := by
    simp only [A, D, B, generatorApply, bySize, Pi.mul_apply]
    ring
  have hadd : Integrable (fun γ => A γ + m * D γ) P := hi.add (hd.const_mul m)
  have hsub : Integrable (fun γ => A γ + m * D γ - m * bySize (weight σ α * u) γ) P :=
    hadd.sub (hs.const_mul m)
  simp only [eq]
  rw [integral_add hsub (show Integrable B P from hb), integral_sub hadd (hs.const_mul m),
    integral_add (show Integrable A P from hi) ((show Integrable D P from hd).const_mul m),
    integral_const_mul, integral_const_mul]
  unfold A B D
  rw [ei, ed, eb]
  ring

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
