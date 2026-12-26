/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Gain
public import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary integrals along the first trait

Keep the line primitive and its integrand separate. This lets the same identities apply to
linear combinations without equating pointwise derivatives on exceptional lines.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section

local notation "ρ" => (volume.restrict (Ici (0 : ℝ)))

/-- Pairing an integrable function with the sign of an a.e. measurable real function
preserves integrability. -/
public theorem integrable_sign_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v : X → ℝ} (hu : AEStronglyMeasurable u μ) (hv : Integrable v μ) :
    Integrable (fun x => Real.sign (u x) * v x) μ := by
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  apply hv.bdd_mul (c := 1) (hs.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  filter_upwards with x
  rcases Real.sign_apply_eq (u x) with h | h | h <;> simp [h]

private theorem deriv_abs {f : ℝ → ℝ} {x v : ℝ} (h : HasDerivAt f v x)
    (ha : DifferentiableAt ℝ (fun t => |f t|) x) :
    deriv (fun t => |f t|) x = Real.sign (f x) * v := by
  rcases lt_trichotomy 0 (f x) with hp | hz | hn
  · have he : (fun t => |f t|) =ᶠ[𝓝 x] f := by
      filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with y hy
      exact abs_of_pos hy
    rw [he.deriv_eq, h.deriv, Real.sign_of_pos hp, one_mul]
  · have hm : IsLocalMin (fun t => |f t|) x := by
      filter_upwards with y
      simp [← hz]
    rw [hm.hasDerivAt_eq_zero ha.hasDerivAt, ← hz, Real.sign_zero, zero_mul]
  · have he : (fun t => |f t|) =ᶠ[𝓝 x] fun t => -f t := by
      filter_upwards [h.continuousAt.eventually (gt_mem_nhds hn)] with y hy
      exact abs_of_neg hy
    rw [he.deriv_eq]
    change deriv (-f) x = _
    rw [h.neg.deriv, Real.sign_of_neg hn, neg_one_mul]

private theorem integral_signed {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt f (g x) x) :
    (∫ x in a..b, Real.sign (f x) * g x) = |f b| - |f a| := by
  have hl : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have ha : AbsolutelyContinuousOnInterval (fun y => |f y|) a b :=
    hl.comp_absolutelyContinuousOnInterval hf
  rw [← ha.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd, ha.ae_differentiableAt] with x hx hx' hmem
  exact (deriv_abs (hx (uIoc_subset_uIcc hmem)) (hx' (uIoc_subset_uIcc hmem))).symm

private theorem line_abs {f g : ℝ → ℝ} (hg : Integrable g ρ)
    (h : ∀ y : ℝ, 0 ≤ y → f y = f 0 + ∫ x in (0 : ℝ)..y, g x)
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ x in (0 : ℝ)..y, Real.sign (f x) * g x) = |f y| - |f 0| := by
  have hi : IntervalIntegrable g volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (IntegrableOn.mono_set hg (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
  let F (x : ℝ) := f 0 + ∫ t in (0 : ℝ)..x, g t
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => f 0) 0 y :=
    (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have ha : AbsolutelyContinuousOnInterval F 0 y :=
    hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hd : ∀ᵐ x, x ∈ uIcc 0 y → HasDerivAt F (g x) x := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hi] with x hx hxy
    exact (hx hxy 0 left_mem_uIcc).const_add (f 0)
  have eq (x) (hx : 0 ≤ x) : F x = f x := (h x hx).symm
  rw [← eq y hy, ← eq 0 le_rfl, ← integral_signed ha hd]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hy] at hx
  rw [eq x hx.1]

private theorem trace_line {f g : ℝ → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    (h : ∀ y : ℝ, 0 ≤ y → f y = f 0 + ∫ x in (0 : ℝ)..y, g x) :
    (∫ x, g x ∂ρ) = -f 0 ∧ (∫ x, Real.sign (f x) * g x ∂ρ) = -|f 0| := by
  have limit (v : ℝ → ℝ) (hv : Integrable v ρ) :
      Tendsto (fun y => ∫ x in (0 : ℝ)..y, v x) atTop (𝓝 (∫ x, v x ∂ρ)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (IntegrableOn.mono_set hv Ioi_subset_Ici_self) tendsto_id
  have ht : Tendsto f atTop (𝓝 (f 0 + ∫ x, g x ∂ρ)) := by
    apply (tendsto_const_nhds.add (limit g hg)).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy using (h y hy).symm
  have hi : IntegrableAtFilter f atTop volume := ⟨Ici 0, Ici_mem_atTop _, hf⟩
  have hz := hi.eq_zero_of_tendsto (by
    intro s hs
    obtain ⟨a, ha⟩ := mem_atTop_sets.mp hs
    have hsub : Ici a ⊆ s := fun _ h => ha _ h
    exact top_unique (Real.volume_Ici.ge.trans (measure_mono hsub))) ht
  refine ⟨by linarith, ?_⟩
  rw [hz] at ht
  have hs := limit _ (integrable_sign_mul hf.aestronglyMeasurable hg)
  apply tendsto_nhds_unique hs
  have hl : Tendsto (fun y => |f y| - |f 0|) atTop (𝓝 (-|f 0|)) := by
    simpa using ht.abs.sub_const |f 0|
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy using (line_abs hg h hy).symm

variable {k : ℕ}

/-- Inserting the first coordinate takes the product of the half-line and the orthant
measures to the next orthant measure. -/
public theorem sector_cons (k : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin k → ℝ) => Fin.cons p.1 p.2 : _ → Fin (k + 1) → ℝ)
      ((ρ).prod (sector k)) (sector (k + 1)) := by
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero'] using (sector_split (0 : Fin (k + 1))).symm

/-- Integration in the first trait followed by the residual traits equals integration on
the full orthant for an integrable function. -/
public theorem sector_integral {v : (Fin (k + 1) → ℝ) → ℝ} (hv : Integrable v (sector (k + 1))) :
    (∫ x, v x ∂sector (k + 1)) = ∫ r, ∫ t, v (Fin.cons t r) ∂ρ ∂sector k := by
  rw [← (sector_split (0 : Fin (k + 1))).symm.integral_comp' v]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero']
  exact integral_prod_symm _ ((sector_cons k).integrable_comp_of_integrable hv)

/-- The half-line primitive identity holds for almost every choice of the remaining traits. -/
@[expose] public def HasLinePrimitive (u v : (Fin (k + 1) → ℝ) → ℝ) : Prop :=
  ∀ᵐ r ∂sector k, ∀ y : ℝ, 0 ≤ y →
    u (Fin.cons y r) = u (Fin.cons 0 r) + ∫ t in (0 : ℝ)..y, v (Fin.cons t r)

/-- The first partial of a regular representative gives the primitive identity on almost
every first-coordinate half-line in every nonempty sector. -/
public theorem IsRegularRepresentative.hasLinePrimitive {u f : LabelledConfig → ℝ}
    (hu : IsRegularRepresentative u f) (k : ℕ) :
    HasLinePrimitive (fun x => u ⟨k + 1, x⟩) (partialDeriv u (k + 1) 0) := by
  have h := (sector_cons k).quasiMeasurePreserving.ae (hu.line k)
  have hs := Measure.ae_ae_of_ae_prod h
  have hn : ρ ≠ 0 := by
    intro hz
    have hzero := congrArg (fun μ : Measure ℝ => μ univ) hz
    simp [Measure.restrict_apply, Real.volume_Ici] at hzero
  have := ae_neBot.mpr hn
  obtain ⟨x, hx⟩ := hs.exists
  filter_upwards [hx] with r hr y hy
  simpa only [Fin.update_cons_zero] using hr y hy

variable {u v : (Fin (k + 1) → ℝ) → ℝ}

private theorem trace_ae (h : HasLinePrimitive u v) (hu : Integrable u (sector (k + 1)))
    (hv : Integrable v (sector (k + 1))) :
    ∀ᵐ r ∂sector k, (∫ t, v (Fin.cons t r) ∂ρ) = -u (Fin.cons 0 r) ∧
      (∫ t, Real.sign (u (Fin.cons t r)) * v (Fin.cons t r) ∂ρ) = -|u (Fin.cons 0 r)| := by
  have hi := (sector_cons k).integrable_comp_of_integrable hu
  have hj := (sector_cons k).integrable_comp_of_integrable hv
  filter_upwards [h, hi.prod_left_ae, hj.prod_left_ae] with r hr hi' hj'
  exact trace_line (f := fun t => u (Fin.cons t r)) (g := fun t => v (Fin.cons t r)) hi' hj' hr

/-- The boundary trace of an integrable line primitive with integrable first partial is
integrable, and its absolute integral is at most that of the partial. -/
public theorem HasLinePrimitive.trace_bound (h : HasLinePrimitive u v)
    (hu : Integrable u (sector (k + 1))) (hv : Integrable v (sector (k + 1))) :
    Integrable (fun r => u (Fin.cons 0 r)) (sector k) ∧
      (∫ r, |u (Fin.cons 0 r)| ∂sector k) ≤ ∫ x, |v x| ∂sector (k + 1) := by
  have hq := (sector_cons k).integrable_comp_of_integrable hv
  have ha := trace_ae h hu hv
  have ht : Integrable (fun r => u (Fin.cons 0 r)) (sector k) := by
    apply hq.integral_prod_right.neg.congr
    filter_upwards [ha] with r hr
    exact neg_eq_iff_eq_neg.mpr hr.1
  refine ⟨ht, ?_⟩
  rw [sector_integral hv.abs]
  refine integral_mono_ae ht.abs hq.abs.integral_prod_right ?_
  filter_upwards [ha] with r hr
  have hle := norm_integral_le_integral_norm (μ := ρ) (fun t => v (Fin.cons t r))
  simpa only [Real.norm_eq_abs, hr.1, abs_neg] using hle

/-- For an integrable line primitive and integrable first partial, integrating that partial
alone and against the sign gives the negative trace and negative absolute trace integrals. -/
public theorem HasLinePrimitive.trace_integrals (h : HasLinePrimitive u v)
    (hu : Integrable u (sector (k + 1))) (hv : Integrable v (sector (k + 1))) :
    (∫ x, v x ∂sector (k + 1)) = -(∫ r, u (Fin.cons 0 r) ∂sector k) ∧
    (∫ x, Real.sign (u x) * v x ∂sector (k + 1)) = -(∫ r, |u (Fin.cons 0 r)| ∂sector k) := by
  have ha := trace_ae h hu hv
  rw [sector_integral hv, sector_integral (integrable_sign_mul hu.aestronglyMeasurable hv),
    ← integral_neg, ← integral_neg]
  exact ⟨integral_congr_ae (ha.mono fun _ hx => hx.1),
    integral_congr_ae (ha.mono fun _ hx => hx.2)⟩

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
