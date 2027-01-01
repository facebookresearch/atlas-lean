/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryDrugInjection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Coefficients of the linearized injection equations

The fixed reaction formulas are smooth in the densities and the rate values together,
away from the pole in the immune equation. Bound their Lipschitz constants on one compact
box. Positive coordinate differences stay in that box even at a zero density, giving both
essential bounds and measurability of the derivative without differentiating in space or time.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (cylMeasure lateralMeasure)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {n : ℕ} {M : Model n} {δ₀ r₀ R₀ k₀ T A : ℝ} {u v : ℝ → E n → ℝ} {X : State n}

private abbrev Vec := Fin 4 → ℝ

private def core (P : Rates) (z : Vec × Vec) : Vec :=
  ![normalRate P (z.2 0) (z.1 0) (z.1 1) (z.1 3),
    tumourRate P (z.2 1) (z.1 0) (z.1 1) (z.1 2) (z.1 3),
    immuneRate P (z.2 2) 0 (z.1 1) (z.1 2) (z.1 3), drugRate (z.2 3) (z.1 3)]

private def values (M : Model n) (t : ℝ) (x : E n) (w : Vec) : Vec :=
  ![M.r 0 t x w, M.r 1 t x w, M.r 2 t x w, M.k₂ t x w]

private theorem reaction_lipschitz (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hkL : M.ConsumptionLipschitz)
    (T K : ℝ) : ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, ∀ x ∈ M.Ω,
      LipschitzOnWith L (M.reaction t x) (Icc 0 (fun _ => K)) := by
  let B : Set Vec := Icc 0 (fun _ => K)
  have hB : B = univ.pi fun _ => Icc 0 K := by
    ext w
    simp only [B, mem_Icc, Set.mem_pi, mem_univ, forall_const, Pi.le_def, Pi.zero_apply,
      forall_and]
  obtain ⟨D, hD⟩ := hM.k₂_bounds.2 T
  let U : Set Vec := Icc 0 fun _ => max R₀ D
  have hc : ContDiffOn ℝ 1 (core M.rates) (B ×ˢ U) := by
    have hden (z) (hz : z ∈ B ×ˢ U) : M.rates.α + z.1 1 ≠ 0 :=
      (add_pos_of_pos_of_nonneg hM.rates_pos.α_pos (hz.1.1 1)).ne'
    rw [contDiffOn_pi]
    intro i
    fin_cases i <;>
      simp only [core, normalRate, tumourRate, immuneRate, drugRate, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      fun_prop (disch := exact hden _ ‹_›)
  obtain ⟨L, hL⟩ := hc.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  choose l hl using fun i => hM.r_lipschitz i T K
  obtain ⟨l', hl'⟩ := hkL T K
  obtain ⟨C, hC⟩ := (finite_range l).bddAbove
  refine ⟨L * max 1 (max C l'), fun t ht x hx => ?_⟩
  have hv : LipschitzOnWith (max C l') (values M t x) B := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro w hw z hz
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    have h (i) := ((hl i t ht x hx).weaken ((hC (mem_range_self i)).trans
      (le_max_left C l'))).dist_le_mul w (hB ▸ hw) z (hB ▸ hz)
    have h' := ((hl' t ht x hx).weaken (le_max_right C l')).dist_le_mul w (hB ▸ hw) z (hB ▸ hz)
    intro i
    rw [Pi.sub_apply, ← dist_eq_norm]
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h'
  have hm : MapsTo (fun w => (w, values M t x w)) B (B ×ˢ U) := by
    intro w hw
    have h (i) := hM.r_bounds.2 i t ht.1 x hx w hw.1
    have h' := hD t ht x hx w hw.1
    refine ⟨hw, ?_, ?_⟩ <;> intro i
    · fin_cases i
      · exact hM.r_bounds.1.le.trans (h 0).1
      · exact hM.r_bounds.1.le.trans (h 1).1
      · exact hM.r_bounds.1.le.trans (h 2).1
      · exact hM.k₂_bounds.1.le.trans h'.1
    · fin_cases i
      · exact (h 0).2.trans (le_max_left _ _)
      · exact (h 1).2.trans (le_max_left _ _)
      · exact (h 2).2.trans (le_max_left _ _)
      · exact h'.2.trans (le_max_right _ _)
  have hid : LipschitzOnWith 1 (fun w : Vec => w) B := by
    rw [lipschitzOnWith_iff_dist_le_mul]; simp
  have hcomp := hL.comp (hid.prodMk hv) hm
  have he : M.reaction t x = fun w => core M.rates (w, values M t x w) + ![0, 0, M.s t x, 0] := by
    funext w i
    fin_cases i <;> simp [Model.reaction, core, values, immuneRate]
    ring
  rw [he, lipschitzOnWith_iff_dist_le_mul]
  intro w hw z hz
  rw [dist_add_right]
  exact hcomp.dist_le_mul w hw z hz

private theorem state_box (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hX : M.IsWeakSolution u T X) :
    AEMeasurable (Function.uncurry X.densities) (cylMeasure T M.Ω) ∧
    ∃ K : ℝ, ∀ᵐ z ∂cylMeasure T M.Ω, z.1 ∈ Icc 0 T ∧ z.2 ∈ M.Ω ∧
      X.densities z.1 z.2 ∈ Icc 0 (fun _ => K) := by
  obtain ⟨h₀, ⟨K, hK⟩, hN, _, hT, hI, hU⟩ := hX
  let f := Function.uncurry X.densities
  have hf : AEMeasurable f (cylMeasure T M.Ω) := by
    rw [aemeasurable_pi_iff]
    intro i
    fin_cases i
    · exact hN.1.1.aestronglyMeasurable.aemeasurable
    · exact hT.1.1.aestronglyMeasurable.aemeasurable
    · exact hI.1.1.aestronglyMeasurable.aemeasurable
    · exact hU.1.1.aestronglyMeasurable.aemeasurable
  refine ⟨hf, K, ?_⟩
  have ho : IsOpen M.Ω := by
    obtain ⟨ρ, hρ, he, _⟩ := hM.domain.exists_definingFunction
    rw [he]; exact isOpen_lt hρ.continuous continuous_const
  let B : Set Vec := Icc 0 (fun _ => K)
  obtain ⟨g, hgm, he⟩ := hf
  have hg : ∀ᵐ z ∂cylMeasure T M.Ω, g z ∈ B := by
    have hprod : cylMeasure T M.Ω =
        (volume.restrict (Ioo 0 T)).prod (volume.restrict M.Ω) := by
      rw [cylMeasure, Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod] at he ⊢
    apply (Measure.ae_prod_iff_ae_ae (hgm (show MeasurableSet B from measurableSet_Icc))).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ae_of_ae_prod he] with t ht he'
    have ht' := Ioo_subset_Icc_self ht
    filter_upwards [h₀ t ht', hK t ht', he'] with x hx hx' he''
    rw [← he'']
    exact ⟨hx, hx'⟩
  filter_upwards [hg, he, ae_restrict_mem (measurableSet_Ioo.prod ho.measurableSet)]
    with z hz he hmem
  rw [← he] at hz
  exact ⟨Ioo_subset_Icc_self hmem.1, hmem.2, hz⟩

private theorem columns (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    (hr : ∀ i t x, ContDiff ℝ 1 (M.r i t x)) (hk : ∀ t x, ContDiff ℝ 1 (M.k₂ t x))
    (hkL : M.ConsumptionLipschitz) (hs : AEStronglyMeasurable (Function.uncurry M.s)
      (cylMeasure T M.Ω)) (hX : M.IsWeakSolution u T X) (i j : Fin 4) :
    MemLp (fun z => fderiv ℝ (M.reaction z.1 z.2) (X.densities z.1 z.2) (Pi.single j 1) i)
      ⊤ (cylMeasure T M.Ω) := by
  obtain ⟨hm, K, hb⟩ := state_box hM hX
  obtain ⟨L, hL⟩ := reaction_lipschitz hM hkL T (K + 1)
  let Q := cylMeasure T M.Ω
  let w := Function.uncurry X.densities
  let e : Vec := Pi.single j 1
  let F := fun z : ℝ × E n => M.reaction z.1 z.2
  let p := fun (s : ℝ) z => s⁻¹ • (F z (w z + s • e) - F z (w z))
  have hmeas (f : ℝ × E n → Vec) (hf : AEMeasurable f Q) :
      AEMeasurable (fun z => F z (f z)) Q := by
    have ht := measurable_fst.aemeasurable.prodMk (measurable_snd.aemeasurable.prodMk hf)
    have hg (k) : AEMeasurable (fun z => M.r k z.1 z.2 (f z)) Q :=
      (hM.r_measurable k).comp_aemeasurable ht
    have hd : AEMeasurable (fun z => M.k₂ z.1 z.2 (f z)) Q :=
      hM.k₂_measurable.comp_aemeasurable ht
    have hs' : AEMeasurable (fun z => M.s z.1 z.2) Q := hs.aemeasurable
    rw [aemeasurable_pi_iff]
    intro k
    fin_cases k <;>
        simp only [F, Model.reaction, normalRate, tumourRate, immuneRate, drugRate,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;>
      fun_prop
  have ht : ∀ᵐ z ∂Q, Tendsto (fun s => p s z) (𝓝[>] 0) (𝓝 (fderiv ℝ (F z) (w z) e)) := by
    filter_upwards [hb] with z hz
    have hd : DifferentiableAt ℝ (F z) (w z) := by
      have hden : M.rates.α + w z 1 ≠ 0 :=
        (add_pos_of_pos_of_nonneg hM.rates_pos.α_pos (hz.2.2.1 1)).ne'
      have hr' (k) := (hr k z.1 z.2).differentiable one_ne_zero
      have hk' := (hk z.1 z.2).differentiable one_ne_zero
      rw [differentiableAt_pi]
      intro k
      fin_cases k <;>
        simp only [F, Model.reaction, normalRate, tumourRate, immuneRate, drugRate,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;>
        fun_prop (disch := exact hden)
    exact (hd.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
  have hq : AEStronglyMeasurable (fun z => fderiv ℝ (F z) (w z) e) Q := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] 0) (f := p) ?_ ht
    intro s
    exact (((hmeas (fun z => w z + s • e) (hm.add aemeasurable_const)).sub
      (hmeas _ hm)).aestronglyMeasurable).const_smul s⁻¹
  apply memLp_top_of_bound (hq.aemeasurable.eval i).aestronglyMeasurable (L : ℝ)
  filter_upwards [hb, ht] with z hz ht'
  refine (norm_le_pi_norm (fderiv ℝ (F z) (w z) e) i).trans (le_of_tendsto ht'.norm ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with s hs hs'
  have hs₀ : 0 < s := hs
  have hs₁ : s < 1 := hs'
  have hw : w z ∈ Icc 0 (fun _ => K + 1) :=
    ⟨hz.2.2.1, fun k => (hz.2.2.2 k).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hw' : w z + s • e ∈ Icc 0 (fun _ => K + 1) := by
    refine ⟨add_nonneg hw.1 (smul_nonneg hs₀.le (Pi.single_nonneg.mpr zero_le_one)), ?_⟩
    intro k
    refine add_le_add (hz.2.2.2 k) ?_
    by_cases hk : k = j <;> simp [e, hk, hs₁.le]
  have h := (hL _ hz.1 _ hz.2.1).dist_le_mul _ hw' _ hw
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs₀.le,
    show ‖e‖ = 1 by simp [e, Pi.norm_single], mul_one] at h
  unfold p
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs₀.le, inv_mul_le_iff₀ hs₀, mul_comm s]
  exact h

private theorem flux (hM : M.Hypotheses δ₀ r₀ R₀ k₀) (hX : M.IsWeakSolution u T X)
    (hu : u ∈ admissibleRates M.Ω A T) (hv : v ∈ admissibleRates M.Ω A T) :
    MemLp (fun z => u z.1 z.2 * deriv M.H (X.NΓ z.1 z.2 - M.a₀)) ⊤ (lateralMeasure T M.Ω) ∧
    MemLp (fun z => v z.1 z.2 * M.H (X.NΓ z.1 z.2 - M.a₀)) ⊤ (lateralMeasure T M.Ω) := by
  have h := hM.heaviside
  have hc := h.contDiff.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := M.δ)).exists_bound_of_continuousOn hc.continuousOn
  have hd (x : ℝ) : ‖deriv M.H x‖ ≤ max B 0 := by
    by_cases hx : x ∈ Icc 0 M.δ
    · exact (hB x hx).trans (le_max_left _ _)
    have he : ∃ c : ℝ, M.H =ᶠ[𝓝 x] fun _ => c := by
      rcases lt_or_ge x 0 with h₀ | h₀
      · exact ⟨0, (gt_mem_nhds h₀ : Iio 0 ∈ 𝓝 x).mono fun _ hy => h.eq_zero _ (le_of_lt hy)⟩
      have hx' : M.δ < x := lt_of_not_ge fun hy => hx ⟨h₀, hy⟩
      exact ⟨1, (lt_mem_nhds hx' : Ioi M.δ ∈ 𝓝 x).mono fun _ hy => h.eq_one _ (le_of_lt hy)⟩
    obtain ⟨c, he⟩ := he
    rw [he.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _
  have hm : AEMeasurable (fun z => X.NΓ z.1 z.2 - M.a₀) (lateralMeasure T M.Ω) :=
    hX.2.2.1.2.1.aestronglyMeasurable.aemeasurable.sub aemeasurable_const
  constructor
  · refine memLp_top_of_bound (hu.1.mul
      (hc.measurable.comp_aemeasurable hm).aestronglyMeasurable) (A * max B 0) ?_
    filter_upwards [hu.2] with z hz
    rw [norm_mul, Real.norm_of_nonneg hz.1]
    exact mul_le_mul hz.2 (hd _) (norm_nonneg _) (hz.1.trans hz.2)
  · refine memLp_top_of_bound (hv.1.mul
      (h.contDiff.continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable) A ?_
    filter_upwards [hv.2] with z hz
    rw [norm_mul, Real.norm_of_nonneg hz.1, Real.norm_of_nonneg (h.mem_Icc _).1]
    exact (mul_le_of_le_one_right hz.1 (h.mem_Icc _).2).trans hz.2

/-- Under the model hypotheses, `C¹` growth and consumption in the densities, uniform local
Lipschitz control of consumption, and a measurable immune input up to null sets, evaluate the
linearization at a bounded nonnegative weak state for an admissible rate `u`. For any admissible
`v` with the same bound, the diffusion, reaction matrix entries and two boundary coefficients
are essentially bounded on their respective cylinders. Each diffusion is at least `δ₀` almost
everywhere. -/
public theorem coefficients (hM : M.Hypotheses δ₀ r₀ R₀ k₀)
    (hr : ∀ i t x, ContDiff ℝ 1 (M.r i t x)) (hk : ∀ t x, ContDiff ℝ 1 (M.k₂ t x))
    (hkL : M.ConsumptionLipschitz) (hs : AEStronglyMeasurable (Function.uncurry M.s)
      (cylMeasure T M.Ω)) (hX : M.IsWeakSolution u T X)
    (hu : u ∈ admissibleRates M.Ω A T) (hv : v ∈ admissibleRates M.Ω A T) :
    (∀ i, MemLp (fun z => M.d i z.1 z.2 (X.densities z.1 z.2 i)) ⊤ (cylMeasure T M.Ω) ∧
      ∀ᵐ z ∂cylMeasure T M.Ω, δ₀ ≤ M.d i z.1 z.2 (X.densities z.1 z.2 i)) ∧
    (∀ i j, MemLp (fun z => fderiv ℝ (M.reaction z.1 z.2) (X.densities z.1 z.2) (Pi.single j 1) i)
      ⊤ (cylMeasure T M.Ω)) ∧
    MemLp (fun z => u z.1 z.2 * deriv M.H (X.NΓ z.1 z.2 - M.a₀)) ⊤ (lateralMeasure T M.Ω) ∧
    MemLp (fun z => v z.1 z.2 * M.H (X.NΓ z.1 z.2 - M.a₀)) ⊤ (lateralMeasure T M.Ω) := by
  refine ⟨?_, columns hM hr hk hkL hs hX, flux hM hX hu hv⟩
  obtain ⟨hm, K, hb⟩ := state_box hM hX
  intro i
  obtain ⟨C, hC⟩ := hM.d_bounded i T K
  refine ⟨memLp_top_of_bound ?_ C ?_, ?_⟩
  · exact ((hM.d_measurable i).comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      (measurable_snd.aemeasurable.prodMk (hm.eval i)))).aestronglyMeasurable
  · filter_upwards [hb] with z hz
    exact (hC _ hz.1 _ hz.2.1 _ ⟨hz.2.2.1 i, hz.2.2.2 i⟩).1
  · filter_upwards [hb] with z hz
    exact hM.d_ge.2 i _ hz.1.1 _ hz.2.1 _ (hz.2.2.1 i)

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
