/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Division gain on a fixed sector

Separate the two ordered coordinates from the residual vector. The number of ordered pairs
cancels the change of factorial in the Lebesgue–Poisson measure. The two new exponential
terms in the weight both integrate against the same marginal law.
-/

open MeasureTheory Set Filter
open scoped ENNReal
open Domains.Biology.CancerGenomics.DriftDivisionThreshold

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

variable {k : ℕ} {σ α : ℝ}

local notation "ρ" => (volume.restrict (Ici (0 : ℝ)))

/-- Lebesgue measure restricted to the nonnegative `k`-dimensional orthant. -/
public abbrev sector (k : ℕ) : Measure (Fin k → ℝ) :=
  volume.restrict (orthant k)

/-- The boundary value of the sector with `k + 1` traits, with first trait zero. -/
@[expose] public def boundaryValue (u : LabelledConfig → ℝ) (k : ℕ) (r : Fin k → ℝ) : ℝ :=
  u ⟨k + 1, Fin.cons 0 r⟩

/-- `measurePreserving_piFinSuccAbove` on the orthant: splitting off any one coordinate
preserves the product of the half-line measures. -/
public theorem sector_split (i : Fin (k + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
      (sector (k + 1)) ((ρ).prod (sector k)) := by
  have h (n : ℕ) : sector n = Measure.pi (fun _ : Fin n => ρ) :=
    Measure.restrict_pi_pi (fun _ => volume) (fun _ => Ici 0)
  rw [h, h]
  exact measurePreserving_piFinSuccAbove (fun _ => ρ) i

private def separate (i : Fin (k + 2)) (j : Fin (k + 1)) :
    (Fin (k + 2) → ℝ) ≃ᵐ (ℝ × ℝ) × (Fin k → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans
    (((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)).trans MeasurableEquiv.prodAssoc.symm)

private theorem separate_preserving (i : Fin (k + 2)) (j : Fin (k + 1)) :
    MeasurePreserving (separate i j) (sector (k + 2)) (((ρ).prod ρ).prod (sector k)) := by
  have h := (MeasurePreserving.id ρ).prod (sector_split j)
  exact (measurePreserving_prodAssoc ρ ρ (sector k)).symm.comp (h.comp (sector_split i))

private def pairs (d : ℝ × ℝ → ℝ) (a : (Fin k → ℝ) → ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  ∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
    d (x i, i.removeNth x j) * a (j.removeNth (i.removeNth x))

private theorem pairs_integral {d : ℝ × ℝ → ℝ} {a : (Fin k → ℝ) → ℝ}
    (hd : Integrable d ((ρ).prod ρ)) (ha : Integrable a (sector k)) :
    Integrable (pairs d a) (sector (k + 2)) ∧
    ((k + 2).factorial : ℝ)⁻¹ * (∫ x, pairs d a x ∂sector (k + 2)) =
      (k.factorial : ℝ)⁻¹ * ((∫ p, d p ∂(ρ).prod ρ) * ∫ r, a r ∂sector k) := by
  let F (p : (ℝ × ℝ) × (Fin k → ℝ)) := d p.1 * a p.2
  have hF : Integrable F ((ρ).prod ρ |>.prod (sector k)) := hd.mul_prod ha
  let term (i : Fin (k + 2)) (j : Fin (k + 1)) := F ∘ separate i j
  have ht (i) (j) : Integrable (term i j) (sector (k + 2)) :=
    ((separate_preserving i j).integrable_comp hF.aestronglyMeasurable).mpr hF
  have hi (i) : Integrable (fun x => ∑ j, term i j x) (sector (k + 2)) :=
    integrable_finsetSum _ (fun j _ => ht i j)
  have he (i) (j) : (∫ x, term i j x ∂sector (k + 2)) =
      (∫ p, d p ∂(ρ).prod ρ) * ∫ r, a r ∂sector k :=
    ((separate_preserving i j).integral_comp' F).trans (integral_prod_mul d a)
  have hp : pairs d a = fun x => ∑ i, ∑ j, term i j x := rfl
  rw [hp]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_finsetSum _ (fun j _ => ht _ j), he, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private def joint (G : DaughterDensity) (p : ℝ × ℝ) : ℝ := G.density p.1 p.2

private def tilted (G : DaughterDensity) (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  joint G p * Real.exp (-(α * p.1))

private theorem restrict_joint {f : ℝ × ℝ → ℝ} (G : DaughterDensity)
    (h : ∀ p, joint G p = 0 → f p = 0) :
    Integrable f (volume.prod volume) → Integrable f ((ρ).prod ρ) ∧
      (∫ p, f p ∂(ρ).prod ρ) = ∫ p, f p ∂volume.prod volume := by
  intro hf
  rw [Measure.prod_restrict]
  refine ⟨hf.restrict, setIntegral_eq_integral_of_forall_compl_eq_zero ?_⟩
  intro p hp
  apply h
  apply G.eq_zero_of_neg
  exact or_iff_not_imp_left.mpr fun h₁ => lt_of_not_ge fun h₂ => hp ⟨le_of_not_gt h₁, h₂⟩

private theorem tilted_mass (G : DaughterDensity) (hα : 0 ≤ α) :
    Integrable (tilted G α) ((ρ).prod ρ) ∧
      (∫ p, tilted G α p ∂(ρ).prod ρ) = cycleLaplace G.cycleLaw α := by
  have hi : Integrable (joint G) (volume.prod volume) := by
    refine ⟨G.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := joint G) (ae_of_all _ fun p => G.nonneg p.1 p.2)]
    exact G.lintegral_eq_one.trans_lt ENNReal.one_lt_top
  have ht : Integrable (tilted G α) (volume.prod volume) := by
    refine hi.mono' (hi.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun p => ?_)
    change ‖joint G p * Real.exp (-(α * p.1))‖ ≤ joint G p
    by_cases hy : 0 ≤ p.1
    · have hpos : 0 ≤ joint G p := G.nonneg _ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hpos
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα hy)))
    · simp [joint, G.eq_zero_of_neg _ _ (Or.inl (lt_of_not_ge hy))]
  obtain ⟨ht', he⟩ := restrict_joint G (f := tilted G α) (fun p hp => by simp [tilted, hp]) ht
  refine ⟨ht', he.trans ?_⟩
  have hm : Integrable G.marginal volume := hi.integral_prod_left
  rw [integral_prod _ ht, cycleLaplace, DaughterDensity.cycleLaw,
    integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hpos : 0 ≤ G.marginal y := integral_nonneg (G.nonneg y)
  dsimp only
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]
  change (∫ z, G.density y z * Real.exp (-(α * y))) = _
  rw [integral_mul_const]
  rfl

private theorem joint_mass (G : DaughterDensity) :
    Integrable (joint G) ((ρ).prod ρ) ∧ (∫ p, joint G p ∂(ρ).prod ρ) = 1 := by
  have := G.isProbabilityMeasure_cycleLaw
  have he : tilted G 0 = joint G := by funext p; simp [tilted]
  simpa only [he, cycleLaplace_zero] using tilted_mass G (le_refl 0)

private def extra (G : DaughterDensity) (σ α : ℝ) (p : ℝ × ℝ) : ℝ :=
  joint G p * (2 * σ) + (tilted G α p + tilted G α p.swap)

private theorem extra_mass (G : DaughterDensity) (σ : ℝ) (hα : 0 ≤ α) :
    Integrable (extra G σ α) ((ρ).prod ρ) ∧
      (∫ p, extra G σ α p ∂(ρ).prod ρ) = 2 * σ + meanOffspring G.cycleLaw α := by
  obtain ⟨hg, eg⟩ := joint_mass G
  obtain ⟨ht, et⟩ := tilted_mass G hα
  refine ⟨(hg.mul_const (2 * σ)).add (ht.add ht.swap), ?_⟩
  have hs : Integrable (fun p : ℝ × ℝ => tilted G α p.swap) ((ρ).prod ρ) := ht.swap
  have hb : Integrable (fun p : ℝ × ℝ => tilted G α p + tilted G α p.swap) ((ρ).prod ρ) :=
    ht.add hs
  unfold extra
  rw [integral_add (hg.mul_const _) hb, integral_mul_const,
    integral_add ht hs, integral_prod_swap (tilted G α), eg, et, meanOffspring]
  ring

/-- For `α ≥ 0`, the absolute weight is bounded almost everywhere on the sector with `k`
traits by `1 + |1 + σ k| + k`, a strictly positive bound even for negative `σ`. -/
public theorem weight_bound (σ : ℝ) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    ∀ᵐ x ∂sector k, |weight σ α ⟨k, x⟩| ≤ 1 + |1 + σ * k| + k := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := orthant k)
    (MeasurableSet.univ_pi fun _ => measurableSet_Ici)] with x hx
  have he (i : Fin k) : Real.exp (-(α * x i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα (hx i (mem_univ _))))
  refine (abs_add_le _ _).trans (add_le_add (le_add_of_nonneg_left zero_le_one) ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => he i

/-- Multiplication by the weight preserves integrability on a fixed sector for `α ≥ 0`. -/
public theorem integrable_mul_weight {a : (Fin k → ℝ) → ℝ} (ha : Integrable a (sector k))
    (σ : ℝ) (hα : 0 ≤ α) : Integrable (fun r => a r * weight σ α ⟨k, r⟩) (sector k) := by
  apply ha.mul_bdd (c := 1 + |1 + σ * k| + k)
  · simp only [weight]
    apply Continuous.aestronglyMeasurable
    apply continuous_const.add
    exact continuous_finsetSum (f := fun i (x : Fin k → ℝ) => Real.exp (-(α * x i)))
      Finset.univ (fun i _ => by fun_prop)
  simpa only [Real.norm_eq_abs] using weight_bound σ hα k

/-- Removing a trait subtracts its size contribution and its exponential from the weight. -/
public theorem weight_remove (σ α : ℝ) (i : Fin (k + 1)) (x : Fin (k + 1) → ℝ) :
    weight σ α ⟨k + 1, x⟩ = weight σ α ⟨k, i.removeNth x⟩ + σ + Real.exp (-(α * x i)) := by
  simp only [weight, Fin.removeNth_apply, Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_succAbove (fun j => Real.exp (-(α * x j))) i]
  ring

variable (G : DaughterDensity) {u : LabelledConfig → ℝ}

private theorem division_weight_split (u : LabelledConfig → ℝ) (σ α : ℝ)
    (x : Fin (k + 2) → ℝ) :
    divisionInflow G.density u ⟨k + 2, x⟩ * weight σ α ⟨k + 2, x⟩ =
      pairs (joint G) (fun r => boundaryValue u k r * weight σ α ⟨k, r⟩) x +
      pairs (extra G σ α) (boundaryValue u k) x := by
  simp only [divisionInflow, pairs, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [weight_remove σ α i x, weight_remove σ α j (i.removeNth x)]
  simp only [extra, tilted, joint, Prod.swap, boundaryValue]
  rw [G.symm (i.removeNth x j) (x i)]
  ring

/-- For an integrable boundary trace, the ordered division gain is integrable. Its integral
divided by `(k + 2)!` equals the trace integral divided by `k!`. -/
public theorem division_mass (ha : Integrable (boundaryValue u k) (sector k)) :
    Integrable (fun x => divisionInflow G.density u ⟨k + 2, x⟩) (sector (k + 2)) ∧
    ((k + 2).factorial : ℝ)⁻¹ * (∫ x, divisionInflow G.density u ⟨k + 2, x⟩ ∂sector (k + 2)) =
      (k.factorial : ℝ)⁻¹ * ∫ r, boundaryValue u k r ∂sector k := by
  obtain ⟨hg, eg⟩ := joint_mass G
  obtain ⟨hi, he⟩ := pairs_integral hg ha
  rw [eg, one_mul] at he
  exact ⟨hi, he⟩

/-- For an integrable trace and `α ≥ 0`, the weighted division integral counts two new traits
and their two marginal exponential moments. The trace may have either sign. -/
public theorem division_weight (ha : Integrable (boundaryValue u k) (sector k))
    (σ : ℝ) (hα : 0 ≤ α) :
    ((k + 2).factorial : ℝ)⁻¹ * (∫ x, divisionInflow G.density u ⟨k + 2, x⟩ *
      weight σ α ⟨k + 2, x⟩ ∂sector (k + 2)) =
      (k.factorial : ℝ)⁻¹ * ∫ r, boundaryValue u k r *
        (weight σ α ⟨k, r⟩ + 2 * σ + meanOffspring G.cycleLaw α) ∂sector k := by
  obtain ⟨hg, eg⟩ := joint_mass G
  obtain ⟨hd, ed⟩ := extra_mass G σ hα
  have hw := integrable_mul_weight ha σ hα
  obtain ⟨hi, ei⟩ := pairs_integral hg hw
  obtain ⟨hj, ej⟩ := pairs_integral hd ha
  let c := 2 * σ + meanOffspring G.cycleLaw α
  have hsplit (r : Fin k → ℝ) :
      boundaryValue u k r * (weight σ α ⟨k, r⟩ + 2 * σ + meanOffspring G.cycleLaw α) =
      boundaryValue u k r * weight σ α ⟨k, r⟩ + boundaryValue u k r * c := by
    rw [add_assoc, mul_add]
  simp only [division_weight_split, hsplit]
  rw [integral_add hi hj, mul_add, ei, ej, eg, ed, integral_add hw (ha.mul_const c),
    integral_mul_const]
  unfold c
  ring

/-- The gain of the absolute values dominates the absolute gain, pointwise. -/
public theorem abs_division_le (u : LabelledConfig → ℝ) (γ : LabelledConfig) :
    |divisionInflow G.density u γ| ≤ divisionInflow G.density (fun c => |u c|) γ := by
  obtain ⟨_ | _ | k, x⟩ := γ
  · simp [divisionInflow]
  · simp [divisionInflow]
  simp only [divisionInflow]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (G.nonneg _ _)]

/-- For an integrable signed trace, the integral of the absolute division gain divided by
`(k + 2)!` is at most the integral of the absolute trace divided by `k!`. -/
public theorem division_abs_mass_le (ha : Integrable (boundaryValue u k) (sector k)) :
    ((k + 2).factorial : ℝ)⁻¹ * (∫ x, |divisionInflow G.density u ⟨k + 2, x⟩| ∂sector (k + 2)) ≤
      (k.factorial : ℝ)⁻¹ * ∫ r, |boundaryValue u k r| ∂sector k := by
  let v : LabelledConfig → ℝ := fun c => |u c|
  have hv : Integrable (boundaryValue v k) (sector k) := ha.abs
  refine le_trans ?_ (division_mass G hv).2.le
  exact mul_le_mul_of_nonneg_left (integral_mono (division_mass G ha).1.abs
    (division_mass G hv).1 (fun _ => abs_division_le G u _)) (by positivity)

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
