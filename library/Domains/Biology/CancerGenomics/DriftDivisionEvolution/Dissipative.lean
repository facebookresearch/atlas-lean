/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Flux
import MathlibExt.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Dissipation on differences of generator pairs

Subtract the two line identities rather than differentiating the difference on exceptional
sets. Pair the transport part with the sign, but dominate the gains by the gains of the
absolute value. Their total mass then cancels the outflow and boundary terms.
-/

open MeasureTheory Filter Set

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "P" => lebesguePoisson

variable {u v w z : LabelledConfig → ℝ} {m r : ℝ} {G : DaughterDensity}

private def flux (G : DaughterDensity) (m : ℝ) (u v : LabelledConfig → ℝ) (c : LabelledConfig) :=
  coordinateSum v c + m * deathInflow u c - m * bySize u c + divisionInflow G.density u c

private theorem flux_eq (G : DaughterDensity) (m : ℝ) (hu : SymmetricLabels u) :
    generatorApply G m u = flux G m u (firstPartial u) := by
  funext γ
  rw [generatorApply, hu.drift_eq, flux, bySize, mul_assoc]

private theorem flux_mass (G : DaughterDensity) (m : ℝ) (hs : Integrable (bySize u) P)
    (hv : Integrable (bySize v) P) (ht : Integrable (traceDensity u) P)
    (hb : (∫ γ, bySize v γ ∂P) = -(∫ γ, traceDensity u γ ∂P)) :
    Integrable (flux G m u v) P ∧ (∫ γ, flux G m u v γ ∂P) = 0 := by
  obtain ⟨hc, ec⟩ := coordinate_mass hv
  obtain ⟨hd, ed⟩ := death_mass hs
  obtain ⟨hi, ei⟩ := division_integral G ht
  have h₁ : Integrable (fun γ => coordinateSum v γ + m * deathInflow u γ) P :=
    hc.add (hd.const_mul m)
  have h₂ := h₁.sub (hs.const_mul m)
  refine ⟨h₂.add hi, ?_⟩
  unfold flux
  rw [integral_add (f := fun γ => coordinateSum v γ + m * deathInflow u γ - m * bySize u γ)
    h₂ hi, integral_sub h₁ (hs.const_mul m), integral_add hc (hd.const_mul m),
    integral_const_mul, integral_const_mul, ec, ed, ei, hb]
  ring

private theorem signed_coordinate (hu : SymmetricLabels u) (v : LabelledConfig → ℝ)
    (γ : LabelledConfig) :
    coordinateSum (fun c => Real.sign (u c) * v c) γ = Real.sign (u γ) * coordinateSum v γ := by
  obtain ⟨_ | k, x⟩ := γ <;> simp [coordinateSum, Finset.mul_sum, hu _ _ _]

private theorem sign_mul_le (x y : ℝ) : Real.sign x * y ≤ |y| := by
  rcases Real.sign_apply_eq x with h | h | h
  · rw [h, neg_one_mul]; exact neg_le_abs y
  · rw [h, zero_mul]; exact abs_nonneg y
  · rw [h, one_mul]; exact le_abs_self y

private theorem pointwise_bound (G : DaughterDensity) (hm : 0 ≤ m) (r : ℝ)
    (hu : SymmetricLabels u) (v : LabelledConfig → ℝ) (γ : LabelledConfig) :
    r * |u γ| ≤ |r * u γ - flux G m u v γ| +
      flux G m (fun c => |u c|) (fun c => Real.sign (u c) * v c) γ := by
  have hd := mul_le_mul_of_nonneg_left
    ((sign_mul_le (u γ) _).trans (death_abs_le u γ)) hm
  have hi := (sign_mul_le (u γ) _).trans (abs_division_le G u γ)
  have hr := sign_mul_le (u γ) (r * u γ - flux G m u v γ)
  unfold flux at hr ⊢
  rw [signed_coordinate hu]
  unfold bySize at hr ⊢
  dsimp only
  rw [← Real.sign_mul_self_eq_abs (u γ)]
  linarith only [hd, hi, hr]

private theorem dissipative (G : DaughterDensity) (hm : 0 ≤ m) (r : ℝ)
    (hu : Integrable u P) (hs : Integrable (bySize u) P) (hv : Integrable (bySize v) P)
    (hsym : SymmetricLabels u) (hl : LineData u v) :
    r * (∫ γ, |u γ| ∂P) ≤ ∫ γ, |r * u γ - flux G m u v γ| ∂P := by
  obtain ⟨ht, h₁, h₂⟩ := hl.balance hu hv
  rw [(coordinate_mass hv).2] at h₁
  have hf := (flux_mass G m hs hv ht h₁).1
  have hs' : Integrable (bySize (fun c => |u c|)) P := by
    unfold bySize
    simpa only [bySize, abs_mul, Nat.abs_cast] using hs.abs
  have hv' : Integrable (bySize (fun c => Real.sign (u c) * v c)) P := by
    unfold bySize
    simpa only [bySize, mul_left_comm] using integrable_sign_mul hu.aestronglyMeasurable hv
  obtain ⟨hi, he⟩ := flux_mass G m hs' hv' ht.abs h₂
  let a (γ : LabelledConfig) := |r * u γ - flux G m u v γ|
  have ha : Integrable a P := ((hu.const_mul r).sub hf).abs
  rw [← integral_const_mul, ← add_zero (∫ γ, a γ ∂P), ← he, ← integral_add ha hi]
  exact integral_mono (hu.abs.const_mul r) (ha.add hi) (pointwise_bound G hm r hsym v)

private theorem lines_sub {f g : LabelledConfig → ℝ}
    (h : IsRegularRepresentative u f) (h' : IsRegularRepresentative w g) :
    LineData (u - w) (firstPartial u - firstPartial w) := by
  intro k
  have hi := (sector_cons k).integrable_comp_of_integrable (h.integrable k)
  have hj := (sector_cons k).integrable_comp_of_integrable (h'.integrable k)
  filter_upwards [h.hasLinePrimitive k, h'.hasLinePrimitive k, hi.prod_left_ae, hj.prod_left_ae]
    with x hx hx' hu hw y hy
  have hint (v : ℝ → ℝ) (hv : IntegrableOn v (Ici 0)) : IntervalIntegrable v volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (hv.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
  simp only [Pi.sub_apply, firstPartial]
  rw [hx y hy, hx' y hy, intervalIntegral.integral_sub
    (hint (fun t => partialDeriv u (k + 1) 0 (Fin.cons t x)) hu)
    (hint (fun t => partialDeriv w (k + 1) 0 (Fin.cons t x)) hw)]
  ring

private theorem death_sub (hu : Integrable u P) (hw : Integrable w P) :
    deathInflow (u - w) =ᵐ[P] deathInflow u - deathInflow w := by
  apply ae_sectors.mpr
  intro k
  have hi := (sector_cons k).integrable_comp_of_integrable ((integrable_sectors.mp hu).1 (k + 1))
  have hj := (sector_cons k).integrable_comp_of_integrable ((integrable_sectors.mp hw).1 (k + 1))
  filter_upwards [hi.prod_left_ae, hj.prod_left_ae] with x hx hx'
  exact integral_sub hx hx'

private theorem flux_sub (G : DaughterDensity) (m : ℝ)
    (hu : Integrable u P) (hw : Integrable w P) (v z : LabelledConfig → ℝ) :
    flux G m (u - w) (v - z) =ᵐ[P] flux G m u v - flux G m w z := by
  have hcoord (γ : LabelledConfig) :
      coordinateSum (v - z) γ = coordinateSum v γ - coordinateSum z γ := by
    obtain ⟨_ | k, x⟩ := γ <;> simp [coordinateSum, Finset.sum_sub_distrib]
  have hdiv (γ : LabelledConfig) : divisionInflow G.density (u - w) γ =
      divisionInflow G.density u γ - divisionInflow G.density w γ := by
    obtain ⟨_ | _ | k, x⟩ := γ <;> simp [divisionInflow, mul_sub, Finset.sum_sub_distrib]
  filter_upwards [death_sub hu hw] with γ he
  simp only [Pi.sub_apply, flux, hcoord, hdiv, he, bySize]
  ring

private theorem regular_data {f : StateSpace} (hm : 0 < m) (hf : HasFiniteMoment m f)
    (hu : IsRegularRepresentative u f) : Integrable u P ∧ Integrable (bySize u) P := by
  have hi := L1.integrable_coeFn f
  refine ⟨hi.congr hu.ae_eq, ((finiteMoment_iff_size hm hi).mp hf).congr ?_⟩
  filter_upwards [hu.ae_eq] with γ hγ
  simp only [bySize, hγ]

/-- For a positive death rate a regular representative of a state with finite first moment
has integrable generator with zero signed mass. -/
public theorem IsRegularRepresentative.generator_mass {f : StateSpace}
    (hu : IsRegularRepresentative u f) (G : DaughterDensity) (hm : 0 < m)
    (hf : HasFiniteMoment m f) :
    Integrable (generatorApply G m u) P ∧ (∫ γ, generatorApply G m u γ ∂P) = 0 := by
  obtain ⟨hi, hs⟩ := regular_data hm hf hu
  have hl : LineData u (firstPartial u) := hu.hasLinePrimitive
  obtain ⟨ht, h₁, -⟩ := hl.balance hi hu.bySize_firstPartial
  rw [(coordinate_mass hu.bySize_firstPartial).2] at h₁
  rw [flux_eq G m hu.symm]
  exact flux_mass G m hs hu.bySize_firstPartial ht h₁

/-- Every state in the prescribed domain has a generator value when the death rate is positive. -/
public theorem InDomain.exists_graph {f : StateSpace} (hf : InDomain m f)
    (G : DaughterDensity) (hm : 0 < m) : ∃ h, (f, h) ∈ generatorGraph G m := by
  obtain ⟨⟨u, hu⟩, h⟩ := hf
  have hi := memLp_one_iff_integrable.mpr (hu.generator_mass G hm h).1
  exact ⟨hi.toLp _, h, u, hu, hi.coeFn_toLp⟩

private theorem graph_estimate (hm : 0 < m) (r : ℝ) {x y : StateSpace × StateSpace}
    (hx : x ∈ generatorGraph G m) (hy : y ∈ generatorGraph G m) :
    r * ‖x.1 - y.1‖ ≤ ‖r • (x.1 - y.1) - (x.2 - y.2)‖ := by
  obtain ⟨hx, u, hu, hu'⟩ := hx
  obtain ⟨hy, w, hw, hw'⟩ := hy
  obtain ⟨hi, hs⟩ := regular_data hm hx hu
  obtain ⟨hj, ht⟩ := regular_data hm hy hw
  have hsize (a b : LabelledConfig → ℝ) : bySize (a - b) = bySize a - bySize b := by
    funext γ
    simp only [bySize, Pi.sub_apply, mul_sub]
  have hmom : Integrable (bySize (u - w)) P := by rw [hsize]; exact hs.sub ht
  have hd : Integrable (bySize (firstPartial u - firstPartial w)) P := by
    rw [hsize]
    exact hu.bySize_firstPartial.sub hw.bySize_firstPartial
  have sym : SymmetricLabels (u - w) := by
    intro k e a
    simp only [Pi.sub_apply, hu.symm, hw.symm]
  have hn (f : StateSpace) (a : LabelledConfig → ℝ) (ha : (f : LabelledConfig → ℝ) =ᵐ[P] a) :
      ‖f‖ = ∫ γ, |a γ| ∂P := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [ha] with γ hγ
    simp only [hγ, Real.norm_eq_abs]
  have he : (⇑(x.1 - y.1) : LabelledConfig → ℝ) =ᵐ[P] u - w :=
    (Lp.coeFn_sub _ _).trans (hu.ae_eq.sub hw.ae_eq)
  rw [hn _ _ he]
  refine (dissipative G hm.le r (hi.sub hj) hmom hd sym (lines_sub hu hw)).trans_eq ?_
  symm
  apply hn
  rw [flux_eq G m hu.symm] at hu'
  rw [flux_eq G m hw.symm] at hw'
  have hb := (Lp.coeFn_sub x.2 y.2).trans (hu'.sub hw')
  have hc := hb.trans (flux_sub G m hi hj (firstPartial u) (firstPartial w)).symm
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [Lp.coeFn_smul r (x.1 - y.1), he, hc] with γ hr he' hc'
  simp only [Pi.sub_apply, hr, Pi.smul_apply, smul_eq_mul, he', hc']

private theorem extend_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (E × E)} (r : ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, r * ‖x.1 - y.1‖ ≤ ‖r • (x.1 - y.1) - (x.2 - y.2)‖)
    {x y : E × E} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    r * ‖x.1 - y.1‖ ≤ ‖r • (x.1 - y.1) - (x.2 - y.2)‖ := by
  let C := {p : (E × E) × (E × E) |
    r * ‖p.1.1 - p.2.1‖ ≤ ‖r • (p.1.1 - p.2.1) - (p.1.2 - p.2.2)‖}
  have hc : IsClosed C := isClosed_le (by fun_prop) (by fun_prop)
  have hs : S ×ˢ S ⊆ C := fun _ hp => h _ hp.1 _ hp.2
  have hp : (x, y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
  exact closure_minimal hs hc hp

/-- For a positive death rate, the difference estimate for the generator persists on its
closed graph. It holds for every real resolvent parameter. -/
public theorem closure_estimate (hm : 0 < m) (r : ℝ) {x y : StateSpace × StateSpace}
    (hx : x ∈ closure (generatorGraph G m)) (hy : y ∈ closure (generatorGraph G m)) :
    r * ‖x.1 - y.1‖ ≤ ‖r • (x.1 - y.1) - (x.2 - y.2)‖ :=
  extend_estimate (S := generatorGraph G m) r (fun _ h _ g => graph_estimate hm r h g) hx hy

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
