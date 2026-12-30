/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Permutation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrated gains and transport

Use a common sequence of first-coordinate integrals for the death gain, the sum of the
coordinate derivatives and the boundary trace. The first sector in this sequence has one
coordinate and coefficient one.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

local notation "P" => lebesguePoisson
local notation "ρ" => (volume.restrict (Ici (0 : ℝ)))

variable {u v : LabelledConfig → ℝ}

/-- Multiply the value on each configuration by its number of traits. -/
@[expose] public def bySize (u : LabelledConfig → ℝ) (γ : LabelledConfig) := (γ.1 : ℝ) * u γ

/-- Boundary values, on configurations with one fewer trait. -/
@[expose] public def traceDensity (u : LabelledConfig → ℝ) (γ : LabelledConfig) :=
  boundaryValue u γ.1 γ.2

/-- Relabel a first-coordinate term at each of the traits and sum. The empty sum is zero. -/
@[expose] public def coordinateSum (v : LabelledConfig → ℝ) : LabelledConfig → ℝ
  | ⟨0, _⟩ => 0
  | ⟨k + 1, x⟩ => ∑ i : Fin (k + 1), v ⟨k + 1, x ∘ Equiv.swap 0 i⟩

/-- The actual first partial on nonempty sectors, extended by zero on the empty sector. -/
@[expose] public def firstPartial (u : LabelledConfig → ℝ) : LabelledConfig → ℝ
  | ⟨0, _⟩ => 0
  | ⟨k + 1, x⟩ => partialDeriv u (k + 1) 0 x

/-- A symmetric representative's drift is the sum of its relabelled first partials. -/
public theorem SymmetricLabels.drift_eq (h : SymmetricLabels u) :
    DriftDivisionFokkerPlanck.drift u = coordinateSum (firstPartial u) := by
  funext ⟨n, x⟩
  cases n with
  | zero => simp [DriftDivisionFokkerPlanck.drift, coordinateSum]
  | succ k =>
    simp only [DriftDivisionFokkerPlanck.drift, coordinateSum, firstPartial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.partial, Equiv.swap_apply_left]

private theorem size_succ (u : LabelledConfig → ℝ) (k : ℕ) :
    sectorIntegral (fun γ => |bySize u γ|) (k + 1) =
      (k.factorial : ℝ)⁻¹ * ∫ x, |u ⟨k + 1, x⟩| ∂sector (k + 1) := by
  simpa only [bySize, abs_mul, Nat.abs_cast] using
    sectorIntegral_size (fun γ => |u γ|) k

/-- The summability condition on a regular representative implies integrability of its
first partial multiplied by the sector size. -/
public theorem IsRegularRepresentative.bySize_firstPartial {f : LabelledConfig → ℝ}
    (h : IsRegularRepresentative u f) : Integrable (bySize (firstPartial u)) P := by
  rw [integrable_sectors]
  constructor
  · rintro (_ | k)
    · simp [bySize]
    · exact (h.integrable k).const_mul (↑(k + 1) : ℝ)
  apply (summable_nat_add_iff 1).mp
  refine (ENNReal.summable_toReal h.summable).congr fun k => ?_
  rw [size_succ, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← ofReal_integral_norm_eq_lintegral_eNorm (h.integrable k),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))]
  simp [firstPartial, Real.norm_eq_abs, sector]

private theorem int_succ (hs : Integrable (bySize u) P) (k : ℕ) :
    Integrable (fun x => u ⟨k + 1, x⟩) (sector (k + 1)) := by
  have he := ((integrable_sectors.mp hs).1 (k + 1)).const_mul ((↑(k + 1) : ℝ)⁻¹)
  have hn : (↑(k + 1) : ℝ) ≠ 0 := by positivity
  simpa only [bySize, inv_mul_cancel_left₀ hn] using he

private theorem sectorIntegral_nonneg (u : LabelledConfig → ℝ) (k : ℕ) :
    0 ≤ sectorIntegral (fun γ => |u γ|) k := by
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _)

private theorem size_sum (hs : Integrable (bySize u) P) :
    HasSum (fun k => (k.factorial : ℝ)⁻¹ * ∫ x, u ⟨k + 1, x⟩ ∂sector (k + 1))
      (∫ γ, bySize u γ ∂P) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_sectors hs)
  have hz : sectorIntegral (bySize u) 0 = 0 := by simp [sectorIntegral, bySize]
  simp only [Finset.sum_range_one, hz, sub_zero] at h
  exact h.congr_fun (fun k => (sectorIntegral_size u k).symm)

/-- Integrating out the first trait is integrable if the input multiplied by size is
integrable, and the two signed masses agree. -/
public theorem death_mass (hs : Integrable (bySize u) P) :
    Integrable (deathInflow u) P ∧ (∫ γ, deathInflow u γ ∂P) = ∫ γ, bySize u γ ∂P := by
  have hi (k : ℕ) : Integrable (fun x => deathInflow u ⟨k, x⟩) (sector k) :=
    ((sector_cons k).integrable_comp_of_integrable (int_succ hs k)).integral_prod_right
  have hi' : Integrable (deathInflow u) P := by
    refine integrable_sectors.mpr ⟨hi, ?_⟩
    refine Summable.of_nonneg_of_le (sectorIntegral_nonneg _) ?_
      ((summable_nat_add_iff 1).mpr (integrable_sectors.mp hs).2)
    intro k
    rw [size_succ, sector_integral (int_succ hs k).abs]
    refine mul_le_mul_of_nonneg_left (integral_mono (hi k).abs
      ((sector_cons k).integrable_comp_of_integrable (int_succ hs k).abs).integral_prod_right
      (fun r => ?_)) (by positivity)
    simpa only [Real.norm_eq_abs, deathInflow] using! norm_integral_le_integral_norm (μ := ρ)
      (fun t => u ⟨k + 1, Fin.cons t r⟩)
  refine ⟨hi', (hasSum_sectors hi').unique ((size_sum hs).congr_fun fun k => ?_)⟩
  rw [sector_integral (int_succ hs k)]
  rfl

/-- By `abs_integral_le_integral_abs`, the absolute death inflow is at most the death
inflow of the absolute value at every configuration. -/
public theorem death_abs_le (u : LabelledConfig → ℝ) (γ : LabelledConfig) :
    |deathInflow u γ| ≤ deathInflow (fun c => |u c|) γ := by
  exact abs_integral_le_integral_abs (μ := ρ) (f := fun t => u ⟨γ.1 + 1, Fin.cons t γ.2⟩)

/-- The coordinate sum is integrable whenever the size-weighted first term is integrable,
and the integrals agree. -/
public theorem coordinate_mass (hs : Integrable (bySize v) P) :
    Integrable (coordinateSum v) P ∧ (∫ γ, coordinateSum v γ ∂P) = ∫ γ, bySize v γ ∂P := by
  have step (w : LabelledConfig → ℝ) (hw : Integrable (bySize w) P) (n : ℕ) :
      Integrable (fun x => coordinateSum w ⟨n, x⟩) (sector n) ∧
      sectorIntegral (coordinateSum w) n = sectorIntegral (bySize w) n := by
    cases n with
    | zero => simp [sectorIntegral, coordinateSum, bySize]
    | succ k =>
      let f (x : Fin (k + 1) → ℝ) := w ⟨k + 1, x⟩
      have ht (i : Fin (k + 1)) : Integrable (fun x => f (x ∘ Equiv.swap 0 i)) (sector (k + 1)) :=
        (sector_permute _).integrable_comp_of_integrable (int_succ hw k)
      refine ⟨integrable_finsetSum _ (fun i _ => ht i), ?_⟩
      simp only [sectorIntegral, coordinateSum, bySize, integral_const_mul]
      rw [integral_finsetSum _ (fun i _ => ht i)]
      simp only [integral_permute _ f, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, f]
  have h : Integrable (coordinateSum v) P := by
    refine integrable_sectors.mpr ⟨fun k => (step v hs k).1, ?_⟩
    refine Summable.of_nonneg_of_le (sectorIntegral_nonneg _) ?_ (integrable_sectors.mp hs).2
    intro n
    have hab : (fun γ => |bySize v γ|) = bySize (fun γ => |v γ|) := by
      ext γ
      simp [bySize, abs_mul]
    rw [hab]
    have hv : Integrable (bySize (fun γ => |v γ|)) P := by rw [← hab]; exact hs.abs
    have ht := step (fun γ => |v γ|) hv n
    rw [← ht.2]
    refine mul_le_mul_of_nonneg_left (integral_mono (step v hs n).1.abs ht.1 ?_) (by positivity)
    intro x
    cases n with
    | zero => simp [coordinateSum]
    | succ k => exact Finset.abs_sum_le_sum_abs _ _
  exact ⟨h, (hasSum_sectors h).unique ((hasSum_sectors hs).congr_fun fun n =>
    (step v hs n).2)⟩

/-- Division takes an integrable boundary trace to an integrable gain with the same
signed integral. -/
public theorem division_integral (G : DaughterDensity) (ht : Integrable (traceDensity u) P) :
    Integrable (divisionInflow G.density u) P ∧
    (∫ γ, divisionInflow G.density u γ ∂P) = ∫ γ, traceDensity u γ ∂P := by
  have he (k : ℕ) : Integrable (boundaryValue u k) (sector k) :=
    (integrable_sectors.mp ht).1 k
  let d := divisionInflow G.density u
  have hi : Integrable d P := by
    rw [integrable_sectors]
    constructor
    · rintro (_ | _ | k)
      · simp [d, divisionInflow]
      · simp [d, divisionInflow]
      · exact (division_mass G (he k)).1
    · apply (summable_nat_add_iff 2).mp
      exact Summable.of_nonneg_of_le (fun k => sectorIntegral_nonneg d (k + 2))
        (fun k => division_abs_mass_le G (he k)) (integrable_sectors.mp ht).2
  refine ⟨hi, (hasSum_sectors hi).unique ?_⟩
  apply (hasSum_nat_add_iff' 2).mp
  have hz : ∑ i ∈ Finset.range 2, sectorIntegral d i = 0 := by
    simp [Finset.sum_range_succ, sectorIntegral, d, divisionInflow]
  rw [hz, sub_zero]
  exact (hasSum_sectors ht).congr_fun fun k => (division_mass G (he k)).2

/-- Primitive identity on almost every first-coordinate line in every nonempty sector. -/
@[expose] public def LineData (u v : LabelledConfig → ℝ) : Prop :=
  ∀ k, HasLinePrimitive (k := k) (fun x => u ⟨k + 1, x⟩) (fun x => v ⟨k + 1, x⟩)

private theorem LineData.integrable_trace (h : LineData u v) (hu : Integrable u P)
    (hv : Integrable (bySize v) P) : Integrable (traceDensity u) P := by
  have hb (k : ℕ) := (h k).trace_bound ((integrable_sectors.mp hu).1 (k + 1)) (int_succ hv k)
  refine integrable_sectors.mpr ⟨fun k => (hb k).1, ?_⟩
  refine Summable.of_nonneg_of_le (sectorIntegral_nonneg _) ?_
    ((summable_nat_add_iff 1).mpr (integrable_sectors.mp hv).2)
  intro k
  rw [size_succ]
  exact mul_le_mul_of_nonneg_left (hb k).2 (by positivity)

/-- For integrable `u` with line primitives given by `v` and integrable size times `v`,
the trace is integrable. The coordinate sum integrates to minus the trace integral, and
size times `sign u · v` integrates to minus the integral of the absolute trace. -/
public theorem LineData.balance (h : LineData u v) (hu : Integrable u P)
    (hv : Integrable (bySize v) P) :
    Integrable (traceDensity u) P ∧
    (∫ γ, coordinateSum v γ ∂P) = -(∫ γ, traceDensity u γ ∂P) ∧
    (∫ γ, bySize (fun c => Real.sign (u c) * v c) γ ∂P) = -(∫ γ, |traceDensity u γ| ∂P) := by
  have ht := h.integrable_trace hu hv
  have hs : Integrable (bySize (fun c => Real.sign (u c) * v c)) P := by
    unfold bySize
    simpa only [bySize, mul_left_comm] using integrable_sign_mul hu.aestronglyMeasurable hv
  have he (k : ℕ) := (h k).trace_integrals ((integrable_sectors.mp hu).1 (k + 1)) (int_succ hv k)
  rw [(coordinate_mass hv).2]
  refine ⟨ht, (size_sum hv).unique ?_, (size_sum hs).unique ?_⟩
  · refine (hasSum_sectors ht).neg.congr_fun fun k => ?_
    simp only [sectorIntegral, traceDensity, boundaryValue, (he k).1, mul_neg]
  · refine (hasSum_sectors ht.abs).neg.congr_fun fun k => ?_
    simp only [sectorIntegral, traceDensity, boundaryValue, (he k).2, mul_neg]

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
