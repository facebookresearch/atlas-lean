/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EnsembleOptimalControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import MathlibExt.Analysis.ODE.GronwallIntegral
import MathlibExt.MeasureTheory.Integral.RieszMarkovKakutani.CompactReal

/-!
# Directional derivative of the ensemble cost

Proposition 2.5 of Scagliotti et al. differentiates the cost for an extension obtained by
truncating the vector fields outside a bounded state region. Corollary 2.6 transfers the formula
to the original cost along segments between admissible doses. Here `hasDerivAt_ensembleCost`
gives a two-sided derivative for the original field at an admissible dose `D`, even when the
square-integrable direction `δ` points outside the admissible set.

## References

* [A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, *Ensemble optimal control
  for managing drug resistance in cancer therapies* (arXiv v3, Proposition 2.5, Corollary 2.6
  and (2.23))][scagliotti2026ensemble-v3].
* [A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, *Ensemble Optimal Control
  for Managing Drug Resistance in Cancer Therapies* (Bulletin of Mathematical Biology,
  Proposition 2.5 and Corollary 2.6)][scagliotti2026ensemble].
-/

open MeasureTheory Set Filter Topology Metric
open Domains.Biology.CancerGenomics.EnsembleOptimalControl
open MathlibExt.MeasureTheory (continuousIntegralPositive continuousIntegralPositive_apply)

namespace WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

/-! ### Weighted integral equations -/

private noncomputable def weight (k : ℝ → ℝ) (t : ℝ) := Real.exp (2 * ∫ s in (0 : ℝ)..t, k s)

private lemma integral_weight {T : ℝ} {k : ℝ → ℝ} (hk : IntervalIntegrable k volume 0 T) :
    (∫ s in (0 : ℝ)..T, k s * weight k s) = (weight k T - 1) / 2 := by
  let h := fun t : ℝ => 2 * ∫ s in (0 : ℝ)..t, k s
  have hh : AbsolutelyContinuousOnInterval h 0 T :=
    (hk.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).const_mul 2
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hh.continuousOn
  have hmap : MapsTo h (uIcc 0 T) (Icc (-C) C) := fun t ht => abs_le.mp (hC t ht)
  have hd : ContDiffOn ℝ 1 Real.exp (Icc (-C) C) := Real.contDiff_exp.contDiffOn
  obtain ⟨L, hL⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hw : AbsolutelyContinuousOnInterval (weight k) 0 T :=
    hL.comp_absolutelyContinuousOnInterval hmap hh
  have heq : (∫ t in (0 : ℝ)..T, deriv (weight k) t) =
      ∫ t in (0 : ℝ)..T, 2 * (k t * weight k t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hk.ae_hasDerivAt_integral] with t ht htI
    have h' := (((ht (uIoc_subset_uIcc htI) 0 (by simp)).const_mul 2).exp).deriv
    change deriv (fun x => Real.exp (2 * ∫ s in (0 : ℝ)..x, k s)) t = _
    rw [h']
    unfold weight
    ring
  rw [hw.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at heq
  have h0 : weight k 0 = 1 := by simp [weight]
  rw [h0] at heq
  linarith

private lemma weight_cont {k : ℝ → ℝ} {T : ℝ} (hk : IntervalIntegrable k volume 0 T) :
    ContinuousOn (weight k) (uIcc 0 T) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (hk.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn)

private lemma weight_pos (k : ℝ → ℝ) (t : ℝ) : 0 < weight k t := Real.exp_pos _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- Estimate one Picard step in the exponentially weighted uniform norm.
omit [CompleteSpace E] in
private lemma weighted_step_dist {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 T) {u v : ℝ → E}
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), dist (u t) (v t) ≤ k t * weight k t * d)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (∫ s in (0 : ℝ)..t, u s) (∫ s in (0 : ℝ)..t, v s) ≤ weight k t * (d / 2) := by
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hsub' : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi := hu.mono_set hsub
  have hj := hv.mono_set hsub
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hi hj]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  calc (∫ s in (0 : ℝ)..t, ‖u s - v s‖) ≤ ∫ s in (0 : ℝ)..t, k s * weight k s * d := by
         apply intervalIntegral.integral_mono_ae_restrict ht.1 (hi.sub hj).norm
           (((hk.mul_continuousOn (weight_cont hk)).mul_const d).mono_set hsub)
         filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub' hb] with s hs
         simpa only [← dist_eq_norm] using hs
    _ = ((weight k t - 1) / 2) * d := by
      rw [intervalIntegral.integral_mul_const, integral_weight (hk.mono_set hsub)]
    _ ≤ weight k t * (d / 2) := by linarith

-- Conjugating the integral equation by the weight gives a contraction on continuous paths.
private lemma integral_solution {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 T) {F : ℝ → E → E} (x₀ : E)
    (hi : ∀ X : ℝ → E, ContinuousOn X (Icc 0 T) →
      IntervalIntegrable (fun s => F s (X s)) volume 0 T)
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ k s ∧
      ∀ x y, dist (F s x) (F s y) ≤ k s * dist x y) :
    ∃ X : ℝ → E, ContinuousOn X (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, X t = x₀ + ∫ s in (0 : ℝ)..t, F s (X s)) ∧
      ∀ Y : ℝ → E, ContinuousOn Y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, Y t = x₀ + ∫ s in (0 : ℝ)..t, F s (Y s)) → EqOn Y X (Icc 0 T) := by
  let I := Icc 0 T
  have hw : ContinuousOn (weight k) I := by simpa [I, uIcc_of_le hT] using weight_cont hk
  let w : C(I, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hw⟩
  let scale (z : C(I, E)) (s : ℝ) := weight k s • z (projIcc 0 T hT s)
  have hc (z : C(I, E)) : ContinuousOn (scale z) I :=
    hw.smul (z.continuous.comp continuous_projIcc).continuousOn
  let rhs (z : C(I, E)) (s : ℝ) := F s (scale z s)
  have hint (z : C(I, E)) : IntervalIntegrable (rhs z) volume 0 T := hi _ (hc z)
  let step (z : C(I, E)) : C(I, E) := ⟨fun t => (weight k t)⁻¹ •
    (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), rhs z s), by
    have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, rhs z s) I := by
      rw [show I = uIcc 0 T by exact (uIcc_of_le hT).symm]
      apply intervalIntegral.continuousOn_primitive_interval
      rw [uIcc_of_le hT]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp (hint z)
    exact (w.continuous.inv₀ (fun t => (weight_pos k t).ne')).smul
      (continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hprim))⟩
  have hcontr : ContractingWith (1 / 2) step := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z y => (ContinuousMap.dist_le
      (mul_nonneg (by positivity) dist_nonneg)).mpr fun t => ?_⟩
    have hb : ∀ᵐ s ∂volume.restrict I, dist (rhs z s) (rhs y s) ≤
        k s * weight k s * dist z y := by
      filter_upwards [hl] with s hs
      refine (hs.2 (scale z s) (scale y s)).trans ?_
      unfold scale
      rw [dist_smul₀, Real.norm_of_nonneg (weight_pos k s).le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (projIcc 0 T hT s)) (weight_pos k s).le) hs.1
    change dist ((weight k t)⁻¹ • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), rhs z s))
      ((weight k t)⁻¹ • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), rhs y s)) ≤ _
    rw [dist_smul₀, Real.norm_of_nonneg (inv_pos.mpr (weight_pos k t)).le, dist_add_left]
    have hb' := weighted_step_dist hT hk (hint z) (hint y) dist_nonneg hb t.2
    calc _ ≤ (weight k t)⁻¹ * (weight k t * (dist z y / 2)) :=
          mul_le_mul_of_nonneg_left hb' (inv_pos.mpr (weight_pos k t)).le
      _ = _ := by rw [inv_mul_cancel_left₀ (weight_pos k t).ne']; norm_num; ring
  let Z := hcontr.fixedPoint step
  have hZ : step Z = Z := hcontr.fixedPoint_isFixedPt
  refine ⟨scale Z, hc Z, ?_, ?_⟩
  · intro t ht
    have he := congrArg (fun z : C(I, E) => z ⟨t, ht⟩) hZ.symm
    change weight k t • Z (projIcc 0 T hT t) = _
    rw [projIcc_of_mem hT ht, he]
    exact smul_inv_smul₀ (weight_pos k t).ne' _
  · intro Y hY hYeq
    let z : C(I, E) := ⟨fun t => (weight k t)⁻¹ • Y t,
      (w.continuous.inv₀ (fun t => (weight_pos k t).ne')).smul
        (continuousOn_iff_continuous_domRestrict.mp hY)⟩
    have hz (t : ℝ) (ht : t ∈ I) : scale z t = Y t := by
      dsimp only [scale]
      rw [projIcc_of_mem hT ht]
      exact smul_inv_smul₀ (weight_pos k t).ne' _
    suffices z = Z by
      intro t ht
      rw [← this, hz t ht]
    apply hcontr.fixedPoint_unique
    ext t
    change (weight k t)⁻¹ • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), rhs z s) = (weight k t)⁻¹ • Y t
    rw [hYeq t t.2]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := uIcc_subset_Icc (show (0 : ℝ) ∈ I by exact ⟨le_rfl, hT⟩) t.2 hs
    exact congrArg (F s) (hz s hs')

variable {n : ℕ}

/-! ### Existence at an admissible dose -/

private lemma affine_smooth (Dmax : ℝ) (p : Params n) :
    ContDiff ℝ 1 (drift p) ∧ ContDiff ℝ 1 (controlField Dmax p) := by
  constructor <;> apply contDiff_pi.mpr <;> intro i
  · simp only [drift, total]
    fun_prop
  · simp only [controlField, total]
    fun_prop

private def truncate (R : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ := max (-R) (min R (x i))

private lemma truncate_dist (R : ℝ) : LipschitzWith 1 (truncate (n := n) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  refine le_trans ?_ (dist_le_pi_dist x y i)
  simp only [Real.dist_eq, truncate]
  rw [max_comm (-R), max_comm (-R)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x i - y i))] using
    abs_min_sub_min_le_max R (x i) R (y i)

private lemma norm_truncate {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) : ‖truncate R x‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => abs_le.mpr ⟨le_max_left _ _, ?_⟩
  exact max_le (by linarith) (min_le_left _ _)

private lemma truncate_eq {R : ℝ} {x : Fin n → ℝ} (h : ‖x‖ ≤ R) : truncate R x = x := by
  funext i
  have hi := abs_le.mp ((norm_le_pi_norm x i).trans h)
  simp [truncate, min_eq_right hi.2, max_eq_right hi.1]

private lemma field_path_integrable {T Dmax : ℝ} (p : Params n) {D : ℝ → ℝ}
    (hD : IntervalIntegrable D volume 0 T) {X : ℝ → Fin n → ℝ} (hc : ContinuousOn X (uIcc 0 T)) :
    IntervalIntegrable (fun s => field Dmax p (X s) (D s)) volume 0 T :=
  (((affine_smooth Dmax p).1.continuous.comp_continuousOn hc).intervalIntegrable).add
    (hD.smul_continuousOn ((affine_smooth Dmax p).2.continuous.comp_continuousOn hc))

private lemma clipped_solution {T Dmax R : ℝ} (p : Params n) (hR : 0 ≤ R) (hT : 0 ≤ T)
    {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 T) :
    ∃ X : ℝ → Fin n → ℝ, ContinuousOn X (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, X t = initialState p + ∫ s in (0 : ℝ)..t,
        field Dmax p (truncate R (X s)) (D s)) ∧
      ∀ Y : ℝ → Fin n → ℝ, ContinuousOn Y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, Y t = initialState p + ∫ s in (0 : ℝ)..t,
          field Dmax p (truncate R (Y s)) (D s)) → EqOn Y X (Icc 0 T) := by
  let B := closedBall (0 : Fin n → ℝ) R
  obtain ⟨K₀, h₀⟩ := (affine_smooth Dmax p).1.contDiffOn.exists_lipschitzOnWith
    (s := B) one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨K₁, h₁⟩ := (affine_smooth Dmax p).2.contDiffOn.exists_lipschitzOnWith
    (s := B) one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hb (x : Fin n → ℝ) : truncate R x ∈ B := mem_closedBall_zero_iff.mpr (norm_truncate hR x)
  have hl (x y : Fin n → ℝ) : dist (truncate R x) (truncate R y) ≤ dist x y := by
    simpa using (truncate_dist R).dist_le_mul x y
  apply integral_solution hT (k := fun s => (K₀ : ℝ) + |D s| * K₁)
    (F := fun s x => field Dmax p (truncate R x) (D s))
    (intervalIntegrable_const.add (hD.abs.mul_const (K₁ : ℝ))) (initialState p)
  · intro X hX
    apply field_path_integrable p hD
    rw [uIcc_of_le hT]
    exact (truncate_dist R).continuous.comp_continuousOn hX
  · apply Eventually.of_forall
    intro s
    refine ⟨by positivity, fun x y => ?_⟩
    simp only [field]
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_smul₀, Real.norm_eq_abs, add_mul, mul_assoc]
    exact add_le_add ((h₀.dist_le_mul _ (hb x) _ (hb y)).trans
      (mul_le_mul_of_nonneg_left (hl x y) K₀.2)) (mul_le_mul_of_nonneg_left
      ((h₁.dist_le_mul _ (hb x) _ (hb y)).trans (mul_le_mul_of_nonneg_left (hl x y) K₁.2))
      (abs_nonneg _))

private lemma unclip_solution_on {T τ Dmax R : ℝ} {p : Params n} {D : ℝ → ℝ}
    {X : ℝ → Fin n → ℝ} (ht : τ ∈ Icc 0 T) (hD : IntervalIntegrable D volume 0 T)
    (hc : ContinuousOn X (Icc 0 T)) (he : ∀ t ∈ Icc 0 T, X t = initialState p +
      ∫ s in (0 : ℝ)..t, field Dmax p (truncate R (X s)) (D s))
    (hb : ∀ t ∈ Ico 0 τ, ‖X t‖ ≤ R) : IsSolution Dmax p τ D (initialState p) X := by
  have hT := ht.1.trans ht.2
  let f s := field Dmax p (X s) (D s)
  have hf : IntegrableOn f (Icc 0 T) := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
    (field_path_integrable p hD (by simpa [uIcc_of_le hT] using hc))
  intro i
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨L.integrable_comp (hf.mono_set (Icc_subset_Icc_right ht.2)), fun t ht' => ?_⟩
  have htT := ht'.2.trans ht.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht'.1).mpr
    (hf.mono_set (Icc_subset_Icc_right htT))
  change X t i = initialState p i + ∫ s in (0 : ℝ)..t, L (f s)
  rw [L.intervalIntegral_comp_comm hi, he t ⟨ht'.1, htT⟩]
  suffices (∫ s in (0 : ℝ)..t, field Dmax p (truncate R (X s)) (D s)) = ∫ s in (0 : ℝ)..t, f s by
    rw [this]; rfl
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne τ] with s hs hst
  rw [uIoc_of_le ht'.1] at hst
  rw [truncate_eq (hb s ⟨hst.1.le, lt_of_le_of_ne (hst.2.trans ht'.2) hs⟩)]

private lemma state_norm {p : Params n} {x : Fin n → ℝ} (hK : 0 ≤ p.K) (hx : x ∈ stateSet p) :
    ‖x‖ ≤ p.K := by
  apply (pi_norm_le_iff_of_nonneg hK).mpr
  intro i
  rw [Real.norm_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

private lemma trajectory_solution {T Dmax Kmin Kmax : ℝ} {p : Params n} (hT : 0 ≤ T)
    (hK : 0 < Kmin) (hp : p.IsAdmissible Kmin Kmax) {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax) :
    IsSolution Dmax p T D (initialState p) (trajectory Dmax p T D) := by
  have hadm := hp
  obtain ⟨_, _, hdt, hA, hAI, _, _, hKB, _⟩ := hp
  have hK' := hK.trans_le hKB.1
  have hR : 0 ≤ p.K + 1 := by linarith
  have hd : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hD.1.integrable (by norm_num))
  obtain ⟨X, hc, he, _⟩ := clipped_solution (Dmax := Dmax) p hR hT hd
  apply Classical.epsilon_spec (p := IsSolution Dmax p T D (initialState p))
  refine ⟨X, unclip_solution_on ⟨hT, le_rfl⟩ hd hc he ?_⟩
  intro t ht
  by_contra! hgt
  let B := Icc 0 T ∩ (fun s => ‖X s‖) ⁻¹' Ici (p.K + 1)
  have hBc : IsClosed B := hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : B.Nonempty := ⟨t, ⟨⟨ht.1, ht.2.le⟩, hgt.le⟩⟩
  have hbd : BddBelow B := ⟨0, fun _ hs => hs.1.1⟩
  have hb := hBc.csInf_mem hne hbd
  have hs : IsSolution Dmax p (sInf B) D (initialState p) X := by
    apply unclip_solution_on hb.1 hd hc he
    intro s hsi
    by_contra! hlarge
    have hsb : s ∈ B := ⟨⟨hsi.1, hsi.2.le.trans hb.1.2⟩, hlarge.le⟩
    exact (not_le_of_gt hsi.2) (csInf_le hbd hsb)
  have hstate := hs.mapsTo_stateSet hK' hdt hA hAI
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hb.1.2) hD.2)
    (initialState_mem_stateSet hadm) _ ⟨hb.1.1, le_rfl⟩
  have hnorm := state_norm hK'.le hstate
  have hbad : p.K + 1 ≤ ‖X (sInf B)‖ := hb.2
  linarith

/-! ### Adjoint pairing and the exact quadratic field remainder -/

-- Changing a primitive outside the time interval does not affect the calculation.
private lemma primitive_reg {T a c : ℝ} {v y : ℝ → ℝ} (hT : 0 ≤ T) (ha : a ∈ Icc 0 T)
    (hi : IntervalIntegrable v volume 0 T)
    (hy : ∀ t ∈ Icc 0 T, y t = c + ∫ s in a..t, v s) :
    AbsolutelyContinuousOnInterval y 0 T ∧
      ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt y (v t) t := by
  have ha' : a ∈ uIcc 0 T := by simpa [uIcc_of_le hT] using ha
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨(hconst.add (hi.absolutelyContinuousOnInterval_intervalIntegral ha')).congr ?_, ?_⟩
  · intro t ht
    exact (hy t (by simpa [uIcc_of_le hT] using ht)).symm
  · filter_upwards [hi.ae_hasDerivAt_integral, volume.ae_ne 0, volume.ae_ne T] with t ht h₀ h₁ htI
    have ht' : t ∈ Icc 0 T := by simpa [uIcc_of_le hT] using htI
    apply ((ht htI a ha').const_add c).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht'.1 h₀.symm) (lt_of_le_of_ne ht'.2 h₁)] with s hs
    exact hy s (Ioo_subset_Icc_self hs)

private lemma adjoint_reg {T Dmax : ℝ} {p : Params n} {D ℓ : ℝ → ℝ} {X g : ℝ → Fin n → ℝ}
    (hT : 0 ≤ T) (hg : IsAdjoint Dmax p T ℓ D X g) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => g t i) 0 T ∧
      ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (fun s => g s i)
        (-(adjointRHS Dmax p ℓ (X t) (D t) (g t) i)) t := by
  apply primitive_reg hT (a := T) (c := 0) ⟨hT, le_rfl⟩
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hg i).1).neg
  intro t ht
  simp only [(hg i).2 t ht, zero_add, Pi.neg_apply, intervalIntegral.integral_neg]
  exact intervalIntegral.integral_symm T t

private lemma adjoint_pair (Dmax : ℝ) (p : Params n) (ℓ : ℝ → ℝ) (d : ℝ)
    (x g z : Fin n → ℝ) :
    ∑ j, adjointRHS Dmax p ℓ x d g j * z j = deriv ℓ (total x) * total z +
      ∑ i, g i * fderiv ℝ (fun y => field Dmax p y d) x z i := by
  let L := fderiv ℝ (fun y => field Dmax p y d) x
  have hrep : ∑ j, z j • (Pi.single j 1 : Fin n → ℝ) = z := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single z
  have hL (i : Fin n) : L z i = ∑ j, L (Pi.single j 1) i * z j := by
    conv_lhs => rw [← hrep, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  change (∑ j, (deriv ℓ (total x) + ∑ i, g i * L (Pi.single j 1) i) * z j) = _ + ∑ i, g i * L z i
  simp only [total, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, hL, mul_assoc]
  rw [Finset.sum_comm (f := fun j i => g i * (L (Pi.single j 1) i * z j))]

-- Test an arbitrary zero-initial-value increment against the terminal-value adjoint.
-- This identity also applies to finite differences: it does not presuppose a state derivative.
private lemma adjoint_increment {T Dmax : ℝ} {p : Params n} {D ℓ : ℝ → ℝ} {X g z v : ℝ → Fin n → ℝ}
    (hT : 0 ≤ T) (hg : IsAdjoint Dmax p T ℓ D X g)
    (hv : ∀ j, IntervalIntegrable (fun t => v t j) volume 0 T)
    (hz : ∀ j t, t ∈ Icc 0 T → z t j = ∫ s in (0 : ℝ)..t, v s j) :
    let w t := deriv ℓ (total (X t)) * total (z t) -
      ∑ i, g t i * (v t i - fderiv ℝ (fun y => field Dmax p y (D t)) (X t) (z t) i)
    IntervalIntegrable w volume 0 T ∧ (∫ t in (0 : ℝ)..T, w t) = 0 := by
  dsimp only
  let a t := adjointRHS Dmax p ℓ (X t) (D t) (g t)
  let m j t := a t j * z t j - g t j * v t j
  have reg j := primitive_reg hT (a := 0) (c := 0) ⟨le_rfl, hT⟩ (hv j)
    (y := fun t => z t j) (by simpa only [zero_add] using hz j)
  have hg' j := adjoint_reg hT hg j
  have hi j : IntervalIntegrable (m j) volume 0 T :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hg j).1).mul_continuousOn
      (reg j).1.continuousOn).sub ((hv j).continuousOn_mul (hg' j).1.continuousOn)
  have hm j : (∫ t in (0 : ℝ)..T, m j t) = 0 := by
    have hprod := (hg' j).1.integral_deriv_mul_eq_sub (reg j).1
    have hgT : g T j = 0 := by simpa using (hg j).2 T ⟨hT, le_rfl⟩
    have hz₀ : z 0 j = 0 := by simpa using hz j 0 ⟨le_rfl, hT⟩
    rw [hgT, hz₀, zero_mul, mul_zero, sub_zero] at hprod
    conv_rhs => rw [← neg_zero, ← hprod, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hg' j).2, (reg j).2] with t h₁ h₂ ht
    rw [(h₁ (uIoc_subset_uIcc ht)).deriv, (h₂ (uIoc_subset_uIcc ht)).deriv]
    dsimp [m, a]
    ring
  have heq (t : ℝ) : deriv ℓ (total (X t)) * total (z t) -
      ∑ i, g t i * (v t i - fderiv ℝ (fun y => field Dmax p y (D t)) (X t) (z t) i) =
        ∑ j, m j t := by
    simp only [m, a, mul_sub, Finset.sum_sub_distrib, adjoint_pair]
    ring
  simp_rw [heq]
  refine ⟨?_, ?_⟩
  · simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (fun j _ => hi j)
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  simp [hm]

private noncomputable abbrev qcoeff (Dmax : ℝ) (p : Params n) (d : ℝ) (i : Fin n) : ℝ :=
  -(p.r i / p.K * (1 - 2 * p.dI i / Dmax * d))

private lemma total_add_smul (x z : Fin n → ℝ) (u : ℝ) :
    total (x + u • z) = total x + u * total z := by
  simp only [total, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

private lemma quadratic_line (Dmax : ℝ) (p : Params n) (d : ℝ) (x z : Fin n → ℝ)
    (i : Fin n) (u : ℝ) :
    field Dmax p (x + u • z) d i = field Dmax p x d i +
      u * (field Dmax p (x + z) d i - field Dmax p x d i - qcoeff Dmax p d i * total z * z i) +
      u ^ 2 * (qcoeff Dmax p d i * total z * z i) := by
  have hadd : total (x + z) = total x + total z := by simpa using total_add_smul x z 1
  let M j := p.A i j + p.AI i j / Dmax * d
  have hsum (u : ℝ) : ∑ j, M j * (x j + u * z j) = (∑ j, M j * x j) + u * ∑ j, M j * z j := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum₁ : ∑ j, M j * (x j + z j) = (∑ j, M j * x j) + ∑ j, M j * z j := by simpa using hsum 1
  simp only [field_apply, total_add_smul, hadd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold M at hsum hsum₁
  rw [hsum, hsum₁]
  unfold qcoeff
  ring

private lemma field_remainder (Dmax : ℝ) (p : Params n) (d : ℝ) (x z : Fin n → ℝ) (i : Fin n) :
    field Dmax p (x + z) d i - field Dmax p x d i - fderiv ℝ (fun y => field Dmax p y d) x z i =
      qcoeff Dmax p d i * total z * z i := by
  let F := fun y => field Dmax p y d
  let q := qcoeff Dmax p d i * total z * z i
  let b := F (x + z) i - F x i - q
  obtain ⟨h₀, h₁⟩ := affine_smooth Dmax p
  have hF : DifferentiableAt ℝ F x :=
    ((h₀.add ((contDiff_const (c := d)).smul h₁)).differentiable one_ne_zero).differentiableAt
  have hid : HasDerivAt (fun u : ℝ => x + u • z) z 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x)
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hf : HasDerivAt (fun u : ℝ => F (x + u • z) i) (fderiv ℝ F x z i) 0 := by
    have h := (by simpa using hF : DifferentiableAt ℝ F (x + (0 : ℝ) • z))
    simpa [L, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt 0
      (h.hasFDerivAt.comp_hasDerivAt 0 hid)
  have hp : HasDerivAt (fun u : ℝ => F x i + u * b + u ^ 2 * q) b 0 := by
    simpa [sq, Pi.add_def] using ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (F x i)).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id 0)).mul_const q))
  have h := hf.unique (hp.congr_of_eventuallyEq
    (Eventually.of_forall (fun u => quadratic_line Dmax p d x z i u)))
  change F (x + z) i - F x i - fderiv ℝ F x z i = q
  rw [h]
  dsimp only [b]
  ring

/-! ### Uniform dependence over the parameter space -/

-- Put the dependence on the tissue parameters into the coefficients of two quadratic maps.
private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Q (n : ℕ) := V n × V n × (Fin n → V n)

private noncomputable def poly (c : Q n) (x : V n) : V n := fun i =>
  c.1 i * x i + c.2.1 i * total x * x i + ∑ j, c.2.2 i j * x j

private noncomputable def coeff₀ (p : Params n) : Q n :=
  (fun i => p.r i - p.dT i, fun i => -p.r i / p.K, fun i j => p.A i j)

private noncomputable def coeff₁ (Dmax : ℝ) (p : Params n) : Q n :=
  (fun i => -(p.r i * (2 * p.dI i / Dmax)), fun i => p.r i * (2 * p.dI i / Dmax) / p.K,
    fun i j => p.AI i j / Dmax)

private lemma drift_eq_poly (p : Params n) : drift p = poly (coeff₀ p) := by
  funext x i
  dsimp [drift, poly, coeff₀]; ring

private lemma control_eq_poly (Dmax : ℝ) (p : Params n) :
    controlField Dmax p = poly (coeff₁ Dmax p) := by
  funext x i
  dsimp [controlField, poly, coeff₁]; ring

private lemma poly_smooth : ContDiff ℝ 1 (fun z : Q n × V n => poly z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  unfold poly total
  fun_prop

variable {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]

omit [CompactSpace Θ] in
private lemma coeff_cont {P : Θ → Params n} (hP : IsContinuousFamily P)
    (hK : ∀ θ, (P θ).K ≠ 0) (M : ℝ) :
    Continuous (fun θ => coeff₀ (P θ)) ∧ Continuous (fun θ => coeff₁ M (P θ)) := by
  obtain ⟨hr, hKc, hi, ht, hA, hI, _, _⟩ := hP
  have hr' (j : Fin n) := (continuous_apply j).comp hr
  have ht' (j : Fin n) := (continuous_apply j).comp ht
  have hi' (j : Fin n) := (continuous_apply j).comp hi
  have hA' (i j : Fin n) := (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hI' (i j : Fin n) := (continuous_apply j).comp ((continuous_apply i).comp hI)
  constructor
  · exact (continuous_pi fun i => (hr' i).sub (ht' i)).prodMk
      ((continuous_pi fun i => (hr' i).neg.div hKc hK).prodMk
        (continuous_pi fun i => continuous_pi fun j => hA' i j))
  · have h (j : Fin n) := (hr' j).mul (((hi' j).const_mul 2).div_const M)
    exact (continuous_pi fun j => (h j).neg).prodMk
      ((continuous_pi fun j => (h j).div hKc hK).prodMk
        (continuous_pi fun i => continuous_pi fun j => (hI' i j).div_const M))

private noncomputable def familyPoly (a : C(Θ, Q n)) (R : ℝ) (X : C(Θ, V n)) : C(Θ, V n) :=
  ⟨fun θ => poly (a θ) (truncate R (X θ)), poly_smooth.continuous.comp
    (a.continuous.prodMk ((truncate_dist R).continuous.comp X.continuous))⟩

private lemma familyPoly_lip (a : C(Θ, Q n)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzWith K (familyPoly a R) := by
  obtain ⟨K, hK⟩ := (poly_smooth (n := n)).contDiffOn.exists_lipschitzOnWith
    (s := closedBall 0 (max ‖a‖ R)) one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hmem (θ) (X : C(Θ, V n)) : (a θ, truncate R (X θ)) ∈
      closedBall (0 : Q n × V n) (max ‖a‖ R) := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le_max (a.norm_coe_le_norm θ) (norm_truncate hR _)
  refine ⟨K, LipschitzWith.of_dist_le_mul fun X Y =>
    (ContinuousMap.dist_le (by positivity)).mpr fun θ => ?_⟩
  apply (hK.dist_le_mul _ (hmem θ X) _ (hmem θ Y)).trans
  apply mul_le_mul_of_nonneg_left _ K.2
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact (by simpa using (truncate_dist R).dist_le_mul (X θ) (Y θ) : _ ≤ dist (X θ) (Y θ)).trans
    (ContinuousMap.dist_apply_le_dist θ)

private lemma solution_clipped {T Dmax R : ℝ} {p : Params n} {D : ℝ → ℝ} {X : ℝ → V n}
    (hT : 0 ≤ T) (hD : IntervalIntegrable D volume 0 T)
    (hX : IsSolution Dmax p T D (initialState p) X)
    (hR : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ R) (t : ℝ) (ht : t ∈ Icc 0 T) :
    X t = initialState p + ∫ s in (0 : ℝ)..t, field Dmax p (truncate R (X s)) (D s) := by
  have hsub := uIcc_subset_Icc (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht
  have hI : IntervalIntegrable (fun s => field Dmax p (X s) (D s)) volume 0 t :=
    (field_path_integrable p hD (by simpa [uIcc_of_le hT] using hX.continuousOn hT)).mono_set
      (by rwa [uIcc_of_le hT])
  rw [intervalIntegral.integral_congr (g := fun s => field Dmax p (X s) (D s))
    (fun s hs => by rw [truncate_eq (hR s (hsub hs))])]
  funext i
  let L : V n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change X t i = initialState p i + L (∫ s in (0 : ℝ)..t, field Dmax p (X s) (D s))
  rw [← L.intervalIntegral_comp_comm hI]; exact (hX i).2 t ht

private lemma trajectory_eq {T Dmax : ℝ} {p : Params n} {D : ℝ → ℝ} {X : ℝ → V n}
    (hT : 0 ≤ T) (hD : IntervalIntegrable D volume 0 T)
    (hX : IsSolution Dmax p T D (initialState p) X) :
    EqOn (trajectory Dmax p T D) X (Icc 0 T) := by
  let Y := trajectory Dmax p T D
  have hY : IsSolution Dmax p T D (initialState p) Y := Classical.epsilon_spec ⟨X, hX⟩
  have hxc := hX.continuousOn hT
  have hyc := hY.continuousOn hT
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  have hR : 0 ≤ max A B := le_trans ((norm_nonneg _).trans (hA 0 ⟨le_rfl, hT⟩)) (le_max_left _ _)
  obtain ⟨_, _, _, hu⟩ := clipped_solution (Dmax := Dmax) p hR hT hD
  exact (hu Y hyc (solution_clipped hT hD hY
    (fun t ht => (hB t ht).trans (le_max_right _ _)))).trans
    (hu X hxc (solution_clipped hT hD hX (fun t ht => (hA t ht).trans (le_max_left _ _)))).symm

private abbrev EC (Θ : Type*) [TopologicalSpace Θ] (n : ℕ) := C(Θ, V n)

private lemma affine_solution {A B : E → E} {a b : NNReal}
    (ha : LipschitzWith a A) (hb : LipschitzWith b B)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : E) {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 T) :
    ∃ X : ℝ → E, ContinuousOn X (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, X t = x₀ +
      ∫ s in (0 : ℝ)..t, A (X s) + D s • B (X s) := by
  obtain ⟨X, hc, he, _⟩ := integral_solution hT (F := fun t x => A x + D t • B x)
    (k := fun t => (a : ℝ) + |D t| * b) (intervalIntegrable_const.add (hD.abs.mul_const (b : ℝ))) x₀
    (fun X hX => by
      rw [← uIcc_of_le hT] at hX
      exact (ha.continuous.comp_continuousOn hX).intervalIntegrable.add
        (hD.smul_continuousOn (hb.continuous.comp_continuousOn hX)))
    (Eventually.of_forall (fun s => ⟨by positivity, fun x y => by
      apply (dist_add_add_le _ _ _ _).trans
      rw [dist_smul₀, Real.norm_eq_abs, add_mul, mul_assoc]
      exact add_le_add (ha.dist_le_mul _ _)
        (mul_le_mul_of_nonneg_left (hb.dist_le_mul _ _) (abs_nonneg _))⟩))
  exact ⟨X, hc, he⟩

private lemma familyPoly_bound (a : C(Θ, Q n)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ X, ‖familyPoly a R X‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Q n × V n) (max ‖a‖ R)).exists_bound_of_continuousOn
    poly_smooth.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun X =>
    (ContinuousMap.norm_le _ (le_max_right _ _)).mpr fun θ => ?_⟩
  apply (hC (a θ, truncate R (X θ)) ?_).trans (le_max_left _ _)
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max (a.norm_coe_le_norm θ) (norm_truncate hR _)

-- The forcing from the perturbation is only integrated; it need not be bounded in time.
omit [CompleteSpace E] in
private lemma affine_stability {A B : E → E} {a b : NNReal}
    (ha : LipschitzWith a A) (hb : LipschitzWith b B)
    {M L T ε : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L) (hB : ∀ x, ‖B x‖ ≤ L)
    {D δ : ℝ → ℝ} (hd : IntervalIntegrable D volume 0 T) (hδ : IntervalIntegrable δ volume 0 T)
    (hdM : ∀ᵐ s ∂volume.restrict (Icc 0 T), |D s| ≤ M) {x₀ : E} {X Y : ℝ → E}
    (hc : ContinuousOn X (Icc 0 T)) (hc' : ContinuousOn Y (Icc 0 T))
    (hX : ∀ t ∈ Icc 0 T, X t = x₀ + ∫ s in (0 : ℝ)..t, A (X s) + D s • B (X s))
    (hY : ∀ t ∈ Icc 0 T, Y t = x₀ + ∫ s in (0 : ℝ)..t, A (Y s) + (D s + ε * δ s) • B (Y s)) :
    ∀ t ∈ Icc 0 T, dist (Y t) (X t) ≤ (|ε| * L * ∫ s in (0 : ℝ)..T, |δ s|) *
      Real.exp (((a : ℝ) + M * b) * t) := by
  let K := (a : ℝ) + M * b
  let u s := dist (Y s) (X s)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hu : ContinuousOn u (Icc 0 T) := continuous_dist.comp_continuousOn (hc'.prodMk hc)
  apply MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hK hu.integrableOn_Icc
    (fun _ _ => dist_nonneg)
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
  have hsub' : uIcc 0 t ⊆ uIcc 0 T := by simpa only [uIcc_of_le hT] using hsub
  let f s := A (X s) + D s • B (X s)
  let g s := A (Y s) + (D s + ε * δ s) • B (Y s)
  have hfi : IntervalIntegrable f volume 0 t :=
    ((ha.continuous.comp_continuousOn (hc.mono hsub)).intervalIntegrable).add
      ((hd.mono_set hsub').smul_continuousOn (hb.continuous.comp_continuousOn (hc.mono hsub)))
  have hgi : IntervalIntegrable g volume 0 t :=
    ((ha.continuous.comp_continuousOn (hc'.mono hsub)).intervalIntegrable).add
      (((hd.add (hδ.const_mul ε)).mono_set hsub').smul_continuousOn
        (hb.continuous.comp_continuousOn (hc'.mono hsub)))
  have hgr (s : ℝ) (hs : |D s| ≤ M) : ‖g s - f s‖ ≤ |ε| * L * |δ s| + K * u s := by
    have split : g s - f s = (ε * δ s) • B (Y s) +
        ((A (Y s) - A (X s)) + D s • (B (Y s) - B (X s))) := by
      simp only [g, f, add_smul, smul_sub]; abel
    rw [split]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_right_comm]
      gcongr; exact hB _
    · apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm,
        show K = _ from rfl, add_mul, mul_assoc]
      exact add_le_add (ha.dist_le_mul _ _)
        (mul_le_mul (show |D s| ≤ M from hs) (hb.dist_le_mul _ _) (dist_nonneg) hM)
  change dist (Y t) (X t) ≤ _
  rw [hY t ht, hX t ht, dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub hgi hfi]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
  have h₁ := (hδ.abs.mono_set hsub').const_mul (|ε| * L)
  have h₂ := (hu.mono hsub).intervalIntegrable (μ := volume) |>.const_mul K
  calc _ ≤ ∫ s in (0 : ℝ)..t, |ε| * L * |δ s| + K * u s := by
         apply intervalIntegral.integral_mono_ae_restrict ht.1 (hgi.sub hfi).norm (h₁.add h₂)
         filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hdM]
           with s hs
         exact hgr s hs
    _ = |ε| * L * (∫ s in (0 : ℝ)..t, |δ s|) + K * ∫ s in (0 : ℝ)..t, u s := by
      rw [intervalIntegral.integral_add h₁ h₂,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      gcongr
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => abs_nonneg _) hδ.abs

private lemma slice_equation {T Dmax R : ℝ} {P : Θ → Params n} {D : ℝ → ℝ}
    {a b : C(Θ, Q n)} (ha : ∀ θ, a θ = coeff₀ (P θ)) (hb : ∀ θ, b θ = coeff₁ Dmax (P θ))
    {x₀ : EC Θ n} (hx₀ : ∀ θ, x₀ θ = initialState (P θ)) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hD : IntervalIntegrable D volume 0 T) {X : ℝ → EC Θ n} (hc : ContinuousOn X (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, X t = x₀ + ∫ s in (0 : ℝ)..t,
      familyPoly a R (X s) + D s • familyPoly b R (X s))
    (θ : Θ) (t : ℝ) (ht : t ∈ Icc 0 T) : X t θ = initialState (P θ) + ∫ s in (0 : ℝ)..t,
        field Dmax (P θ) (truncate R (X s θ)) (D s) := by
  have hu := hc.mono (uIcc_subset_Icc (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht)
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le hT]; exact uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
  have hi := ((familyPoly_lip a hR).choose_spec.continuous.comp_continuousOn hu).intervalIntegrable
    (μ := volume) |>.add
    ((hD.mono_set hsub).smul_continuousOn
      ((familyPoly_lip b hR).choose_spec.continuous.comp_continuousOn hu))
  rw [he t ht, ContinuousMap.add_apply, hx₀]
  congr 1
  let L : EC Θ n →L[ℝ] V n := ContinuousMap.evalCLM ℝ θ
  change L (∫ s in (0 : ℝ)..t, _) = _
  simp only [Function.comp_apply] at hi
  rw [← L.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro s _
  change poly (a θ) _ + D s • poly (b θ) _ = _
  rw [ha, hb, ← drift_eq_poly, ← control_eq_poly]
  rfl

private lemma family_states {T Dmax Kmin Kmax : ℝ} {P : Θ → Params n} (hP : IsContinuousFamily P)
    (hT : 0 < T) (hM : 0 < Dmax) (hK : 0 < Kmin) (hp : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {D δ : ℝ → ℝ} (hd : D ∈ admissibleDoses T Dmax) (hδ : MemLp δ 2 (volume.restrict (Icc 0 T))) :
    ∃ C ≥ 0, ∃ X : ℝ → EC Θ n, ContinuousOn X (Icc 0 T) ∧
      (∀ θ, EqOn (trajectory Dmax (P θ) T D) (fun s => X s θ) (Icc 0 T)) ∧
      (∀ᶠ ε : ℝ in 𝓝 0, ∃ Y : ℝ → EC Θ n, ContinuousOn Y (Icc 0 T) ∧
        (∀ θ, IsSolution Dmax (P θ) T (D + ε • δ) (initialState (P θ)) (fun s => Y s θ)) ∧
        (∀ θ, EqOn (trajectory Dmax (P θ) T (D + ε • δ)) (fun s => Y s θ) (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T, dist (Y t) (X t) ≤ |ε| * C) := by
  let R := max Kmax 0 + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ha' θ : (P θ).K ∈ Icc Kmin Kmax := (hp θ).2.2.2.2.2.2.2.1
  have hk' θ := hK.trans_le (ha' θ).1
  obtain ⟨hc₀, hc₁⟩ := coeff_cont hP (fun θ => (hk' θ).ne') Dmax
  let a : C(Θ, Q n) := ⟨_, hc₀⟩
  let b : C(Θ, Q n) := ⟨_, hc₁⟩
  let ini : EC Θ n := ⟨fun θ => initialState (P θ), continuous_pi fun i =>
    ((continuous_apply i).comp hP.2.2.2.2.2.2.1).mul hP.2.2.2.2.2.2.2⟩
  obtain ⟨k₀, h₀⟩ := familyPoly_lip a hR
  obtain ⟨k₁, h₁⟩ := familyPoly_lip b hR
  obtain ⟨L, hL, hb⟩ := familyPoly_bound b hR
  have hdi : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hd.1.integrable (by norm_num))
  have hδi : IntervalIntegrable δ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hδ.integrable (by norm_num))
  obtain ⟨X, hc, he⟩ := affine_solution h₀ h₁ hT.le ini hdi
  have slice (θ : Θ) := slice_equation (a := a) (b := b) (P := P) (Dmax := Dmax) (fun _ => rfl)
    (fun _ => rfl) (x₀ := ini) (fun _ => rfl) hT.le hR hdi hc he θ
  have evalc (θ : Θ) : Continuous (fun f : EC Θ n => f θ) := (ContinuousMap.evalCLM ℝ θ).continuous
  let Z θ := trajectory Dmax (P θ) T D
  have hZ θ : IsSolution Dmax (P θ) T D (initialState (P θ)) (Z θ) :=
    trajectory_solution hT.le hK (hp θ) hd
  have hz θ t (ht : t ∈ Icc 0 T) : ‖Z θ t‖ ≤ Kmax := by
    have h := hp θ
    obtain ⟨_, _, ht', hA, hAI, _, _, _, _⟩ := h
    exact (state_norm (hk' θ).le ((hZ θ).mapsTo_stateSet (hk' θ) ht' hA hAI hd.2
      (initialState_mem_stateSet (hp θ)) t ht)).trans (ha' θ).2
  have hmatch θ : EqOn (Z θ) (fun t => X t θ) (Icc 0 T) := by
    obtain ⟨_, _, _, hu⟩ := clipped_solution (Dmax := Dmax) (P θ) hR hT.le hdi
    have hzx := hu _ ((hZ θ).continuousOn hT.le) (solution_clipped hT.le hdi (hZ θ)
      (fun t ht => (hz θ t ht).trans (by dsimp [R]; linarith [le_max_left Kmax 0])))
    exact hzx.trans (hu _ ((evalc θ).comp_continuousOn hc) (slice θ)).symm
  let K := (k₀ : ℝ) + Dmax * k₁
  let C := (L * ∫ s in (0 : ℝ)..T, |δ s|) * Real.exp (K * T)
  have hpos := intervalIntegral.integral_nonneg (μ := volume) hT.le (fun t _ => abs_nonneg (δ t))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, X, hc, hmatch, ?_⟩
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, |ε| * C < 1 := by
    have h : ContinuousAt (fun ε : ℝ => |ε| * C) 0 := by fun_prop
    exact h.eventually (gt_mem_nhds (by simp))
  filter_upwards [hev] with ε hε
  have hdi' : IntervalIntegrable (D + ε • δ) volume 0 T := hdi.add (hδi.const_mul ε)
  obtain ⟨Y, hc', he'⟩ := affine_solution h₀ h₁ hT.le ini hdi'
  have hdM : ∀ᵐ s ∂volume.restrict (Icc 0 T), |D s| ≤ Dmax := hd.2.mono fun s hs => by
    rw [abs_of_nonneg hs.1]; exact hs.2
  have hdist (t : ℝ) (ht : t ∈ Icc 0 T) : dist (Y t) (X t) ≤ |ε| * C := by
    apply (affine_stability h₀ h₁ hT.le hM.le hL hb hdi hδi hdM hc hc' he he' t ht).trans
    dsimp only [C, K]
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact ht.2
  have hsol θ : IsSolution Dmax (P θ) T (D + ε • δ) (initialState (P θ)) (fun t => Y t θ) := by
    apply unclip_solution_on ⟨hT.le, le_rfl⟩ hdi' ((evalc θ).comp_continuousOn hc')
      (slice_equation (a := a) (b := b) (P := P) (Dmax := Dmax) (fun _ => rfl) (fun _ => rfl)
        (x₀ := ini) (fun _ => rfl) hT.le hR hdi' hc' he' θ)
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hxy := (ContinuousMap.dist_apply_le_dist (f := Y t) (g := X t) θ).trans (hdist t ht')
    have hbound := hz θ t ht'
    rw [hmatch θ ht'] at hbound
    have hn := norm_le_norm_add_norm_sub (X t θ) (Y t θ)
    rw [← dist_eq_norm, dist_comm] at hn
    dsimp [R]; linarith [le_max_left Kmax 0]
  exact ⟨Y, hc', hsol, fun θ => trajectory_eq hT.le hdi' (hsol θ), hdist⟩

/-! ### Continuity of the backward adjoints -/

-- Reverse time to use the same contraction for terminal conditions.
private lemma backward_solution {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 T)
    {F : ℝ → E → E} (hi : ∀ X : ℝ → E, ContinuousOn X (Icc 0 T) →
      IntervalIntegrable (fun s => F s (X s)) volume 0 T)
    (hl : ∀ s ∈ Icc 0 T, 0 ≤ k s ∧ ∀ x y, dist (F s x) (F s y) ≤ k s * dist x y) :
    ∃ X : ℝ → E, ContinuousOn X (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, X t = ∫ s in t..T, F s (X s)) ∧
      ∀ Y : ℝ → E, ContinuousOn Y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, Y t = ∫ s in t..T, F s (Y s)) → EqOn Y X (Icc 0 T) := by
  have hm : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hr {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn hm
  have hkr : IntervalIntegrable (fun s => k (T - s)) volume 0 T := by
    simpa using (hk.comp_sub_left T).symm
  obtain ⟨Z, hc, he, hu⟩ := integral_solution hT hkr (F := fun s => F (T - s)) (0 : E)
    (fun Y hY => by simpa [Function.comp_def] using ((hi _ (hr hY)).comp_sub_left T).symm)
    ((ae_restrict_mem measurableSet_Icc).mono (fun s hs => hl _ (hm hs)))
  let X t := Z (T - t)
  refine ⟨X, hr hc, ?_, ?_⟩
  · intro t ht
    have hrw := intervalIntegral.integral_comp_sub_left (fun s => F s (X s)) (a := 0) (b := T - t) T
    have he' := he (T - t) (hm ht)
    simp only [X, sub_sub_cancel, sub_zero] at hrw
    simpa only [X, ← hrw, zero_add] using he'
  · intro Y hY hye t ht
    have r (s : ℝ) (hs : s ∈ Icc 0 T) := hye (T - s) (hm hs)
    have hy := hu _ (hr hY) (fun s hs => by
      simpa [Function.comp_def, intervalIntegral.integral_comp_sub_left (fun s => F s (Y s)) T]
        using r s hs)
    simpa [Function.comp, X] using hy (hm ht)

private noncomputable def mat (a : Q n) (x : V n) (j i : Fin n) : ℝ :=
  let e : V n := Pi.single j 1
  poly a (x + e) i - poly a x i - a.2.1 i * total e * e i

private lemma adj_split (M : ℝ) (p : Params n) (ℓ : ℝ → ℝ) (x g : V n) (d : ℝ) (j : Fin n) :
    adjointRHS M p ℓ x d g j = deriv ℓ (total x) + (∑ i, g i * mat (coeff₀ p) x j i) +
      d * ∑ i, g i * mat (coeff₁ M p) x j i := by
  let e : V n := Pi.single j 1
  have hj (i : Fin n) := field_remainder M p d x e i
  have h (i : Fin n) : fderiv ℝ (fun y => field M p y d) x e i =
    mat (coeff₀ p) x j i + d * mat (coeff₁ M p) x j i := by
    have H := hj i
    simp only [field, drift_eq_poly, control_eq_poly, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at H ⊢
    dsimp only [mat, qcoeff, coeff₀, coeff₁] at H ⊢
    change _ = (_ - _ - _ * total e * e i) + d * (_ - _ - _ * total e * e i)
    linear_combination -H
  unfold adjointRHS
  change _ + ∑ i, g i * fderiv ℝ (fun y => field M p y d) x e i = _
  simp only [h, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf
  congr 2
  funext i
  ring

private abbrev Mat (n : ℕ) (A : Type*) := Fin n → Fin n → A
private def act {A : Type*} [NonUnitalNonAssocSemiring A] (J : Mat n A)
    (y : Fin n → A) (j : Fin n) :=
  ∑ i, y i * J j i

private lemma act_lip {A : Type*} [NormedRing A] (J : Mat n A) (x y : Fin n → A) :
    dist (act J x) (act J y) ≤ (n * ‖J‖) * dist x y := by
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  simp only [dist_eq_norm, act, ← Finset.sum_sub_distrib, ← sub_mul]
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ _i : Fin n, (‖x - y‖ * ‖J‖) := by
         apply Finset.sum_le_sum
         intro i _
         exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm (x - y) i)
           ((norm_le_pi_norm (J j) i).trans (norm_le_pi_norm J j)) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp; ring

private lemma act_cont {A : Type*} [NormedRing A] {S : Set ℝ} {J : ℝ → Mat n A} {X : ℝ → Fin n → A}
    (hJ : ContinuousOn J S) (hX : ContinuousOn X S) : ContinuousOn (fun t => act (J t) (X t)) S :=
  continuousOn_pi.mpr fun j => continuousOn_finsetSum _ fun i _ => ((continuousOn_pi.mp hX) i).mul
    ((continuousOn_pi.mp ((continuousOn_pi.mp hJ) j)) i)

private lemma backward_linear {A : Type*} [NormedRing A] [NormedSpace ℝ A] [CompleteSpace A]
    {T : ℝ} (hT : 0 ≤ T) {D : ℝ → ℝ} (hD : IntervalIntegrable D volume 0 T)
    {c : ℝ → Fin n → A} {J H : ℝ → Mat n A} (hc : ContinuousOn c (Icc 0 T))
    (hJ : ContinuousOn J (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T)) :
    ∃ G : ℝ → Fin n → A, ContinuousOn G (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, G t = ∫ s in t..T, c s + act (J s) (G s) + D s • act (H s) (G s)) ∧
      ∀ Y : ℝ → Fin n → A, ContinuousOn Y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, Y t = ∫ s in t..T, c s + act (J s) (Y s) + D s • act (H s) (Y s)) →
          EqOn Y G (Icc 0 T) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  apply backward_solution hT (F := fun t y => c t + act (J t) y + D t • act (H t) y)
    (k := fun t => (n * B) + |D t| * (n * C)) (intervalIntegrable_const.add (hD.abs.mul_const _))
  · intro Y hY
    rw [← uIcc_of_le hT] at hc hJ hH hY
    exact ((hc.add (act_cont hJ hY)).intervalIntegrable).add (hD.smul_continuousOn (act_cont hH hY))
  · intro s hs
    have hnB := (norm_nonneg _).trans (hB s hs)
    have hnC := (norm_nonneg _).trans (hC s hs)
    refine ⟨by positivity, fun x y => ?_⟩
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, add_mul]
    have hj := act_lip (J s) x y
    have hh := act_lip (H s) x y
    calc _ ≤ (n * ‖J s‖) * dist x y + |D s| * ((n * ‖H s‖) * dist x y) := by gcongr
      _ ≤ (n * B) * dist x y + |D s| * ((n * C) * dist x y) := by
        gcongr <;> first | exact hB s hs | exact hC s hs
      _ = _ := by ring

variable [LocallyCompactSpace Θ]

private noncomputable def extendPath {A : Type*} [TopologicalSpace A] {T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → C(Θ, A)} (hc : ContinuousOn X (Icc 0 T)) : C(ℝ × Θ, A) :=
  let z : C(Icc 0 T, C(Θ, A)) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩
  z.uncurry.comp ⟨fun q => (projIcc 0 T hT q.1, q.2),
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd⟩

omit [CompactSpace Θ] in
private lemma extendPath_eq {A : Type*} [TopologicalSpace A] {T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → C(Θ, A)} (hc : ContinuousOn X (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (θ : Θ) :
    extendPath hT hc (t, θ) = X t θ := by
  change X (projIcc 0 T hT t : ℝ) θ = _
  rw [projIcc_of_mem hT ht]

private lemma cont_mat {S : Type*} [TopologicalSpace S] {a : S → Q n} {x : S → V n}
    (ha : Continuous a) (hx : Continuous x) (j i : Fin n) :
    Continuous (fun s => mat (a s) (x s) j i) := by
  let e : V n := Pi.single j 1
  have h (y : S → V n) (h : Continuous y) : Continuous (fun s => poly (a s) (y s) i) :=
    (continuous_apply i).comp (poly_smooth.continuous.comp (ha.prodMk h))
  have hq := (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp ha))
  exact ((h _ (hx.add continuous_const)).sub (h _ hx)).sub
    ((hq.mul_const (total e)).mul_const (e i))

private lemma lin_int {A : Type*} [NormedRing A] [NormedSpace ℝ A] {D : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hd : IntervalIntegrable D volume 0 T) {c Y : ℝ → Fin n → A} {J H : ℝ → Mat n A}
    (hc : ContinuousOn c (Icc 0 T)) (hJ : ContinuousOn J (Icc 0 T)) (hH : ContinuousOn H (Icc 0 T))
    (hy : ContinuousOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => c s + act (J s) (Y s) + D s • act (H s) (Y s)) volume t T := by
  have hs : uIcc t T ⊆ Icc 0 T := uIcc_subset_Icc ht ⟨hT, le_rfl⟩
  exact ((hc.add (act_cont hJ hy)).mono hs).intervalIntegrable.add
    ((hd.mono_set (by rwa [uIcc_of_le hT])).smul_continuousOn ((act_cont hH hy).mono hs))

private lemma family_adjoints {T M : ℝ} (hT : 0 ≤ T) {D ℓ : ℝ → ℝ}
    (hd : IntervalIntegrable D volume 0 T)
    (hl : Continuous (deriv ℓ)) {P : Θ → Params n} (hP : IsContinuousFamily P)
    (hK : ∀ θ, (P θ).K ≠ 0)
    {X : ℝ → EC Θ n} (hc : ContinuousOn X (Icc 0 T))
    (hx : ∀ θ, EqOn (trajectory M (P θ) T D) (fun s => X s θ) (Icc 0 T)) {g : Θ → ℝ → V n}
    (hg : ∀ θ, IsAdjoint M (P θ) T ℓ D (trajectory M (P θ) T D) (g θ)) :
    ∃ G : C(ℝ × Θ, V n), ∀ t ∈ Icc 0 T, ∀ θ, G (t, θ) = g θ t := by
  let x := extendPath hT hc
  have hx' θ t (ht : t ∈ Icc 0 T) : x (t, θ) = trajectory M (P θ) T D t :=
    (extendPath_eq hT hc ht θ).trans (hx θ ht).symm
  obtain ⟨h₀, h₁⟩ := coeff_cont hP hK M
  let coeff (f : Θ → Q n) (hf : Continuous f) (j i : Fin n) : C(ℝ, C(Θ, ℝ)) :=
    (⟨fun q => mat (f q.2) (x q) j i,
      cont_mat (hf.comp continuous_snd) x.continuous j i⟩ : C(ℝ × Θ, ℝ)).curry
  let J t j i := coeff (fun θ => coeff₀ (P θ)) h₀ j i t
  let H t j i := coeff (fun θ => coeff₁ M (P θ)) h₁ j i t
  let c' : C(ℝ × Θ, ℝ) := ⟨fun q => deriv ℓ (total (x q)),
    hl.comp (continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp x.continuous))⟩
  let c (t : ℝ) (_ : Fin n) := c'.curry t
  have hJ : Continuous J :=
    continuous_pi fun j => continuous_pi fun i => (coeff _ h₀ j i).continuous
  have hH : Continuous H :=
    continuous_pi fun j => continuous_pi fun i => (coeff _ h₁ j i).continuous
  have hcc : Continuous c := continuous_pi fun _ => c'.curry.continuous
  obtain ⟨G, hGc, hGe, _⟩ := backward_linear hT hd hcc.continuousOn hJ.continuousOn hH.continuousOn
  let Ga (j : Fin n) : C(ℝ × Θ, ℝ) := extendPath hT (continuousOn_pi.mp hGc j)
  refine ⟨⟨fun q j => Ga j q, continuous_pi (fun j => (Ga j).continuous)⟩, fun t ht θ => ?_⟩
  let cθ t (j : Fin n) := c t j θ
  let Jθ t j i := J t j i θ
  let Hθ t j i := H t j i θ
  let Gθ t (j : Fin n) := G t j θ
  have evalc : Continuous (fun f : C(Θ, ℝ) => f θ) := (ContinuousMap.evalCLM ℝ θ).continuous
  have hcθ : Continuous cθ := continuous_pi fun j => evalc.comp (continuous_pi_iff.mp hcc j)
  have hjθ : Continuous Jθ := continuous_pi fun j => continuous_pi fun i =>
    evalc.comp (continuous_pi_iff.mp (continuous_pi_iff.mp hJ j) i)
  have hhθ : Continuous Hθ := continuous_pi fun j => continuous_pi fun i =>
    evalc.comp (continuous_pi_iff.mp (continuous_pi_iff.mp hH j) i)
  have hGθ : ContinuousOn Gθ (Icc 0 T) :=
    continuousOn_pi.mpr fun j => evalc.comp_continuousOn (continuousOn_pi.mp hGc j)
  have hgθ : ContinuousOn (g θ) (Icc 0 T) := continuousOn_pi.mpr fun j => by
    simpa only [uIcc_of_le hT] using (adjoint_reg hT (hg θ) j).1.continuousOn
  obtain ⟨_, _, _, huniq⟩ := backward_linear hT hd
    hcθ.continuousOn hjθ.continuousOn hhθ.continuousOn
  have hGsol := huniq Gθ hGθ (by
    intro s hs
    funext j
    let L : (Fin n → C(Θ, ℝ)) →L[ℝ] ℝ :=
      (ContinuousMap.evalCLM ℝ θ).comp (ContinuousLinearMap.proj j)
    let l : V n →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change L (G s) = l (∫ u in s..T, _)
    rw [hGe s hs, ← L.intervalIntegral_comp_comm
      (lin_int hT hd hcc.continuousOn hJ.continuousOn hH.continuousOn hGc hs),
      ← l.intervalIntegral_comp_comm
        (lin_int hT hd hcθ.continuousOn hjθ.continuousOn hhθ.continuousOn hGθ hs)]
    apply intervalIntegral.integral_congr
    intro u _
    simp [L, l, cθ, Jθ, Hθ, Gθ, act])
  have hgsol := huniq (g θ) hgθ (by
    intro s hs
    funext j
    let l : V n →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change g θ s j = l (∫ u in s..T, _)
    rw [(hg θ j).2 s hs, ← l.intervalIntegral_comp_comm
      (lin_int hT hd hcθ.continuousOn hjθ.continuousOn hhθ.continuousOn hgθ hs)]
    apply intervalIntegral.integral_congr
    intro u hu
    change adjointRHS M (P θ) ℓ (trajectory M (P θ) T D u) (D u) (g θ u) j = _
    rw [adj_split, ← hx' θ u (uIcc_subset_Icc hs ⟨hT, le_rfl⟩ hu)]
    rfl)
  funext j
  exact (extendPath_eq hT (continuousOn_pi.mp hGc j) ht θ).trans
    (congrFun ((hGsol ht).trans (hgsol ht).symm) j)

/-! ### The remainder after integration -/

private lemma taylor_bound {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (R : ℝ) :
    ∃ L ≥ 0, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      |ℓ y - ℓ x - deriv ℓ x * (y - x)| ≤ L * |y - x| ^ 2 := by
  obtain ⟨h₀, _, h₁⟩ := (contDiff_succ_iff_deriv (n := 1)).mp hℓ
  obtain ⟨L, hL⟩ := h₁.contDiffOn.exists_lipschitzOnWith
    (s := Icc (-R) R) one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨L, L.2, fun x hx y hy => ?_⟩
  let f z := ℓ z - deriv ℓ x * (z - x)
  have hd (z : ℝ) : HasDerivAt f (deriv ℓ z - deriv ℓ x) z := by
    simpa [f, Pi.sub_def] using (h₀ z).hasDerivAt.sub
      (((hasDerivAt_id z).sub_const x).const_mul (deriv ℓ x))
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := uIcc x y) (C := (L : ℝ) * |y - x|) (fun z _ => (hd z).hasDerivWithinAt)
    (fun z hz => (hL.dist_le_mul z (uIcc_subset_Icc hx hy hz) x hx).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.dist_eq, abs_sub_comm x y] using
        Real.dist_le_of_mem_uIcc hz (left_mem_uIcc : x ∈ uIcc x y)) L.2))
    (convex_Icc _ _) left_mem_uIcc right_mem_uIcc
  rw [show ℓ y - ℓ x - deriv ℓ x * (y - x) = ℓ y - deriv ℓ x * (y - x) - ℓ x by ring]
  simpa [f, Real.norm_eq_abs, sq, mul_assoc] using hm

private lemma total_delta (y x : V n) : total (y - x) = total y - total x := by
  simp [total, Finset.sum_sub_distrib]

private lemma total_bound (x : V n) : |total x| ≤ n * ‖x‖ := by
  calc |total x| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
    _ = _ := by simp

private lemma difference_remainder (M d δ ε : ℝ) (p : Params n) (x y : V n) (i : Fin n) :
    field M p y (d + ε * δ) i - field M p x d i - fderiv ℝ (fun w => field M p w d) x (y - x) i =
      qcoeff M p d i * total (y - x) * (y - x) i + ε * δ * controlField M p y i := by
  have h := field_remainder M p d x (y - x) i
  rw [add_sub_cancel] at h
  have hf : field M p y (d + ε * δ) i = field M p y d i + ε * δ * controlField M p y i := by
    simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hf]; linarith

private abbrev pair (g b : V n) := ∑ i, g i * b i

private lemma cost_residual {M T ε : ℝ} {p : Params n} {X Y g : ℝ → V n} {ℓ D δ : ℝ → ℝ}
    (hT : 0 ≤ T) (hc : Continuous ℓ) (hδ : IntervalIntegrable δ volume 0 T)
    (hX : IsSolution M p T D (initialState p) X)
    (hY : IsSolution M p T (D + ε • δ) (initialState p) Y)
    (hg : IsAdjoint M p T ℓ D X g) :
    (∫ t in (0 : ℝ)..T, ℓ (total (Y t))) - (∫ t in (0 : ℝ)..T, ℓ (total (X t))) -
      ε * ∫ t in (0 : ℝ)..T, pair (g t) (controlField M p (X t)) * δ t =
    ∫ t in (0 : ℝ)..T, (ℓ (total (Y t)) - ℓ (total (X t)) -
      deriv ℓ (total (X t)) * total (Y t - X t)) +
      ∑ i, g t i * (qcoeff M p (D t) i * total (Y t - X t) * (Y t - X t) i +
        ε * δ t * (controlField M p (Y t) i - controlField M p (X t) i)) := by
  let z t := Y t - X t
  let v t := field M p (Y t) ((D + ε • δ) t) - field M p (X t) (D t)
  have hxi i := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hX i).1
  have hyi i := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hY i).1
  have hvi i : IntervalIntegrable (fun s => v s i) volume 0 T := (hyi i).sub (hxi i)
  have hz i t (ht : t ∈ Icc 0 T) : z t i = ∫ s in (0 : ℝ)..t, v s i := by
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le hT]; exact uIcc_subset_Icc ⟨le_rfl, hT⟩ ht
    simp only [z, v, Pi.sub_apply, (hX i).2 t ht, (hY i).2 t ht,
      intervalIntegral.integral_sub ((hyi i).mono_set hsub) ((hxi i).mono_set hsub)]
    abel
  obtain ⟨hwi, hw⟩ := adjoint_increment hT hg hvi hz
  have hxc : ContinuousOn X (uIcc 0 T) := by simpa [uIcc_of_le hT] using hX.continuousOn hT
  have hyc : ContinuousOn Y (uIcc 0 T) := by simpa [uIcc_of_le hT] using hY.continuousOn hT
  have hsc : Continuous (total (n := n)) := continuous_finsetSum _ fun i _ => continuous_apply i
  have hcc := (affine_smooth M p).2.continuous.comp_continuousOn hxc
  have hbi : ContinuousOn (fun t => pair (g t) (controlField M p (X t))) (uIcc 0 T) :=
    continuousOn_finsetSum _ fun i _ => (adjoint_reg hT hg i).1.continuousOn.mul
      (((continuous_apply i).comp_continuousOn hcc))
  have him := hδ.continuousOn_mul hbi
  have hiy := ((hc.comp hsc).comp_continuousOn hyc).intervalIntegrable (μ := volume)
  have hix := ((hc.comp hsc).comp_continuousOn hxc).intervalIntegrable (μ := volume)
  change IntervalIntegrable (fun t => ℓ (total (Y t))) volume 0 T at hiy
  change IntervalIntegrable (fun t => ℓ (total (X t))) volume 0 T at hix
  rw [← intervalIntegral.integral_sub hiy hix, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hiy.sub hix) (him.const_mul ε)]
  conv_lhs =>
    rw [← sub_zero (∫ _ in _.._, _)]
    rhs
    rw [← hw]
  rw [← intervalIntegral.integral_sub ((hiy.sub hix).sub (him.const_mul ε)) hwi]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Function.comp_apply, z, v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [difference_remainder, Pi.sub_apply, pair, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

-- Constants in the integrated Taylor remainder. The only time-dependent majorant is |δ|.
private noncomputable def err₀ (n : ℕ) (C L G Q : ℝ) := L * (n * C) ^ 2 + n * G * (Q * (n * C) * C)
private noncomputable def err₁ (n : ℕ) (G H : ℝ) := n * G * H

private lemma residual_point {p : Params n} {M d u ε C L G Q H : ℝ} {ℓ : ℝ → ℝ} {x y g : V n}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hz : ‖y - x‖ ≤ C * |ε|) (hg : ∀ i, |g i| ≤ G) (hq : ∀ i, |qcoeff M p d i| ≤ Q)
    (hb : ∀ i, |controlField M p y i - controlField M p x i| ≤ H * |ε|)
    (htay : |ℓ (total y) - ℓ (total x) - deriv ℓ (total x) * total (y - x)| ≤
      L * |total (y - x)| ^ 2) :
    |(ℓ (total y) - ℓ (total x) - deriv ℓ (total x) * total (y - x)) + ∑ i, g i *
      (qcoeff M p d i * total (y - x) * (y - x) i +
        ε * u * (controlField M p y i - controlField M p x i))| ≤
      |ε| ^ 2 * (err₀ n C L G Q + err₁ n G H * |u|) := by
  have hΔ := (total_bound (y - x)).trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n))
  have hzi i : |(y - x) i| ≤ C * |ε| := (norm_le_pi_norm (y - x) i).trans hz
  apply (abs_add_le _ _).trans
  apply (add_le_add htay (Finset.abs_sum_le_sum_abs _ _)).trans
  let B := G * (Q * (n * (C * |ε|)) * (C * |ε|) + |ε| * |u| * (H * |ε|))
  calc _ ≤ L * (n * (C * |ε|)) ^ 2 + ∑ _i : Fin n, B := by
         apply add_le_add
         · gcongr
         · apply Finset.sum_le_sum
           intro i _
           rw [abs_mul]
           apply mul_le_mul (hg i) _ (abs_nonneg _) hG
           apply (abs_add_le _ _).trans
           simp only [abs_mul]
           gcongr <;> first | exact hq i | exact hzi i | exact hb i
    _ = _ := by
      simp only [B, err₀, err₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private lemma single_bound {M T ε C L G Q H : ℝ} {p : Params n} {X Y g : ℝ → V n} {ℓ D δ : ℝ → ℝ}
    (hT : 0 ≤ T) (hc : Continuous ℓ) (hδ : IntervalIntegrable δ volume 0 T)
    (hX : IsSolution M p T D (initialState p) X)
    (hY : IsSolution M p T (D + ε • δ) (initialState p) Y)
    (hg : IsAdjoint M p T ℓ D X g) (hC : 0 ≤ C) (hL : 0 ≤ L) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hz : ∀ t ∈ Icc 0 T, ‖Y t - X t‖ ≤ C * |ε|) (hgb : ∀ t ∈ Icc 0 T, ∀ i, |g t i| ≤ G)
    (hq : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i, |qcoeff M p (D t) i| ≤ Q)
    (hb : ∀ t ∈ Icc 0 T, ∀ i, |controlField M p (Y t) i - controlField M p (X t) i| ≤ H * |ε|)
    (htay : ∀ t ∈ Icc 0 T, |ℓ (total (Y t)) - ℓ (total (X t)) -
      deriv ℓ (total (X t)) * total (Y t - X t)| ≤
      L * |total (Y t - X t)| ^ 2) :
    |(∫ t in (0 : ℝ)..T, ℓ (total (Y t))) - (∫ t in (0 : ℝ)..T, ℓ (total (X t))) -
      ε * ∫ t in (0 : ℝ)..T, pair (g t) (controlField M p (X t)) * δ t| ≤
      |ε| ^ 2 * (T * err₀ n C L G Q + err₁ n G H * ∫ t in (0 : ℝ)..T, |δ t|) := by
  rw [cost_residual hT hc hδ hX hY hg]
  let A := err₀ n C L G Q
  let B := err₁ n G H
  have hi := intervalIntegrable_const (c := A) (μ := volume) (a := 0) (b := T)
    |>.add (hδ.abs.const_mul B)
  conv_lhs => rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun t => |ε| ^ 2 * (A + B * |δ t|)) hT ?_ (hi.const_mul _)).trans_eq
  · rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hδ.abs.const_mul B),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hq] with t hqt ht
    have h := Ioc_subset_Icc_self ht
    exact residual_point hC hL hG hQ (hz t h) (hgb t h) (hqt h) (hb t h) (htay t h)

/-! ### Averaging the first variation -/

private lemma derivative_of_quadratic {f : ℝ → ℝ} {d K : ℝ}
    (h : ∀ᶠ ε : ℝ in 𝓝 0, |f ε - f 0 - ε * d| ≤ |ε| ^ 2 * K) : HasDerivAt f d 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have he : ∀ᶠ ε : ℝ in 𝓝 0, |ε| * K < c :=
    (show ContinuousAt (fun ε : ℝ => |ε| * K) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hc))
  filter_upwards [h, he] with ε hε hcε
  simpa only [sub_zero, smul_eq_mul, Real.norm_eq_abs] using
    hε.trans (by nlinarith [mul_le_mul_of_nonneg_right hcε.le (abs_nonneg ε)] :
      |ε| ^ 2 * K ≤ c * |ε|)

private lemma integral_eval {a b : ℝ} {f : ℝ → C(Θ, ℝ)}
    (hf : IntervalIntegrable f volume a b) (θ : Θ) :
    (∫ t in a..b, f t) θ = ∫ t in a..b, f t θ :=
      ((ContinuousMap.evalCLM ℝ θ).intervalIntegral_comp_comm hf).symm

private noncomputable def costCurve (ℓ : ℝ → ℝ) (h : Continuous ℓ)
    (x : C(ℝ × Θ, V n)) : C(ℝ, C(Θ, ℝ)) :=
  (⟨fun q => ℓ (total (x q)), h.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).comp x.continuous)⟩ :
    C(ℝ × Θ, ℝ)).curry

private lemma cost_eq_average [MeasurableSpace Θ] [BorelSpace Θ] (μ : ProbabilityMeasure Θ)
    {T M : ℝ}
    (hT : 0 ≤ T) {P : Θ → Params n} {D ℓ : ℝ → ℝ} (h : Continuous ℓ) {x : C(ℝ × Θ, V n)}
    (hx : ∀ θ t, t ∈ Icc 0 T → x (t, θ) = trajectory M (P θ) T D t) :
    ensembleCost (μ : Measure Θ) P M T ℓ D =
      continuousIntegralPositive (μ : Measure Θ) (∫ t in (0 : ℝ)..T, costCurve ℓ h x t) := by
  rw [continuousIntegralPositive_apply]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  rw [integral_eval ((costCurve ℓ h x).continuous.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  change ℓ (total (trajectory M (P θ) T D t)) = ℓ (total (x (t, θ)))
  rw [hx θ t ht]

private noncomputable def switchCurve (b : C(Θ, Q n)) (G x : C(ℝ × Θ, V n)) : C(ℝ, C(Θ, ℝ)) :=
  (⟨fun q => pair (G q) (poly (b q.2) (x q)), continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp G.continuous).mul ((continuous_apply i).comp
      (poly_smooth.continuous.comp ((b.continuous.comp continuous_snd).prodMk x.continuous)))
        ⟩ : C(ℝ × Θ, ℝ)).curry

-- A uniform affine approximation gives an integrable upper bound on a nonnegative cost.
omit [LocallyCompactSpace Θ] in
private lemma average_error [MeasurableSpace Θ] [BorelSpace Θ] (μ : ProbabilityMeasure Θ)
    {u : Θ → ℝ} (hu : AEStronglyMeasurable u (μ : Measure Θ)) (hu0 : ∀ θ, 0 ≤ u θ)
    (v : C(Θ, ℝ)) {c : ℝ} (h : ∀ θ, |u θ - v θ| ≤ c) :
    |(∫ θ, u θ ∂(μ : Measure Θ)) - continuousIntegralPositive (μ : Measure Θ) v| ≤ c := by
  have hv : Integrable v (μ : Measure Θ) :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hui := ((integrable_const c).add hv).mono_nonneg hu (Eventually.of_forall hu0)
    (Eventually.of_forall fun θ => sub_le_iff_le_add.mp ((abs_le.mp (h θ)).2))
  rw [continuousIntegralPositive_apply, ← integral_sub hui hv]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure Θ)) (f := fun θ => u θ - v θ)
      (C := c) (Eventually.of_forall h))

end WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

public section

namespace WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

/-- **Gradient of the ensemble cost** (Scagliotti et al., Proposition 2.5 and Corollary 2.6). Let
`Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a probability measure on `Θ`.
Let `P : Θ → Params n` be a continuous family (`IsContinuousFamily`) of parameter vectors that are
admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let
`D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let `D` be an admissible dose
(`admissibleDoses`), let `δ` be square integrable on `[0, T]`, and for every `θ` let `g^θ` solve
the backward adjoint equation `ġ = -ℓ'(N) 𝟏ᵀ - g ∂ₓF(X, D)`, `g(T) = 0` along the trajectory
`X_D^θ` (`IsAdjoint`, `trajectory`). Then `ε ↦ 𝒥(D + ε δ)` (`ensembleCost`) is differentiable at
`ε = 0` with derivative `∫₀ᵀ ψ(t) δ(t) dt`, where
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_D^θ(t)) dμ(θ)` (`switchingFunction`), so that `∇_D 𝒥 = ψ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.5,
Corollary 2.6 and equation (2.23). -/
theorem hasDerivAt_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    {D δ : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    (hδ : MemLp δ 2 (volume.restrict (Icc 0 T))) {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ D (trajectory Dmax (P θ) T D) (g θ)) :
    HasDerivAt (fun ε : ℝ => ensembleCost (μ : Measure Θ) P Dmax T ℓ (D + ε • δ))
      (∫ t in (0 : ℝ)..T, switchingFunction (μ : Measure Θ) P Dmax T D g t * δ t) 0 := by
  have hD' : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    (hD.1.integrable (by norm_num))
  have hδ' : IntervalIntegrable δ volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    (hδ.integrable (by norm_num))
  have hk' θ : (P θ).K ≠ 0 := (hKmin.trans_le (hadm θ).2.2.2.2.2.2.2.1.1).ne'
  obtain ⟨C, hC, X, hXc, hX, hnear⟩ := family_states hP hT hDmax hKmin hadm hD hδ
  let x := extendPath hT.le hXc
  have hx θ t (ht : t ∈ Icc 0 T) : x (t, θ) = trajectory Dmax (P θ) T D t :=
    (extendPath_eq _ _ ht θ).trans (hX θ ht).symm
  obtain ⟨G, hG⟩ := family_adjoints hT.le hD' (hℓ.continuous_deriv (by norm_num)) hP hk' hXc hX hg
  obtain ⟨ha, hb⟩ := coeff_cont hP hk' Dmax
  let a : C(Θ, Q n) := ⟨_, ha⟩
  let b : C(Θ, Q n) := ⟨_, hb⟩
  let S := switchCurve b G x
  let V₀ := ∫ t in (0 : ℝ)..T, δ t • S t
  have hS := hδ'.smul_continuousOn S.continuous.continuousOn
  have hs t (ht : t ∈ Icc 0 T) (θ : Θ) : S t θ =
    pair (g θ t) (controlField Dmax (P θ) (trajectory Dmax (P θ) T D t)) := by
    change pair (G (t, θ)) (poly (coeff₁ Dmax (P θ)) (x (t, θ))) = _
    rw [hG t ht θ, hx θ t ht, control_eq_poly]
  let avg := (continuousIntegralPositive (μ : Measure Θ)).toContinuousLinearMap
  have hsv : avg V₀ =
      ∫ t in (0 : ℝ)..T, switchingFunction (μ : Measure Θ) P Dmax T D g t * δ t := by
    unfold V₀
    rw [← avg.intervalIntegral_comp_comm hS]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [map_smul, smul_eq_mul, mul_comm (δ t)]
    congr 1
    change continuousIntegralPositive (μ : Measure Θ) (S t) = _
    rw [continuousIntegralPositive_apply]
    apply integral_congr_ae
    exact Eventually.of_forall (hs t (by simpa [uIcc_of_le hT.le] using ht))
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hXc
  let R := max A 0 + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨k, hk⟩ := familyPoly_lip b hR
  obtain ⟨L, hL, htay⟩ := taylor_bound hℓ (n * R)
  have hbox : IsCompact (Icc 0 T ×ˢ (univ : Set Θ)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn G.continuous.continuousOn
  let B' := max B 0
  let Q' := ‖a‖ + Dmax * ‖b‖
  have hQ' : 0 ≤ Q' := by dsimp [Q']; positivity
  have hqb θ : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i, |qcoeff Dmax (P θ) (D t) i| ≤ Q' := by
    filter_upwards [hD.2] with t ht i
    have hq : qcoeff Dmax (P θ) (D t) i = (a θ).2.1 i + D t * (b θ).2.1 i := by
      change qcoeff Dmax (P θ) (D t) i = (coeff₀ (P θ)).2.1 i + D t * (coeff₁ Dmax (P θ)).2.1 i
      dsimp [coeff₀, coeff₁, qcoeff]; ring
    rw [hq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg ht.1]
    have hcoef (c : C(Θ, Q n)) : |(c θ).2.1 i| ≤ ‖c‖ := (norm_le_pi_norm _ i).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans (c.norm_coe_le_norm θ)))
    exact add_le_add (hcoef a) (mul_le_mul ht.2 (hcoef b) (abs_nonneg _) hDmax.le)
  let K := T * err₀ n C L B' Q' + err₁ n B' (k * C) * ∫ t in (0 : ℝ)..T, |δ t|
  rw [← hsv]
  apply derivative_of_quadratic (K := K)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝 0, |ε| * C < 1 :=
    (show ContinuousAt (fun ε : ℝ => |ε| * C) 0 by fun_prop).eventually (gt_mem_nhds (by simp))
  filter_upwards [hnear, hsmall] with ε hε heps
  obtain ⟨Y, hYc, hYs, hY, hdist⟩ := hε
  let y := extendPath hT.le hYc
  have hy θ t (ht : t ∈ Icc 0 T) : y (t, θ) = trajectory Dmax (P θ) T (D + ε • δ) t :=
    (extendPath_eq _ _ ht θ).trans (hY θ ht).symm
  have hbX t (ht : t ∈ Icc 0 T) θ : ‖X t θ‖ ≤ R :=
    (ContinuousMap.norm_coe_le_norm _ _).trans
      ((hA t ht).trans (by dsimp [R]; linarith [le_max_left A 0]))
  have hbY t (ht : t ∈ Icc 0 T) θ : ‖Y t θ‖ ≤ R := by
    apply (ContinuousMap.norm_coe_le_norm _ _).trans
    have h := norm_le_norm_add_norm_sub (X t) (Y t)
    rw [← dist_eq_norm, dist_comm] at h
    dsimp [R]; linarith [le_max_left A 0, hdist t ht, hA t ht]
  let Z := ∫ t in (0 : ℝ)..T, costCurve ℓ hℓ.continuous x t
  let U θ := ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T (D + ε • δ) t))
  have humeas : AEStronglyMeasurable U (μ : Measure Θ) := by
    have htotal : Continuous (fun q => total (y q)) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp y.continuous
    have hm : StronglyMeasurable (fun q : Θ × ℝ => ℓ (total (y (q.2, q.1)))) :=
      (hℓ.continuous.comp (htotal.comp continuous_swap)).stronglyMeasurable
    apply (hm.integral_prod_right' (ν := volume.restrict (Ioc 0 T))).aestronglyMeasurable.congr
    refine Eventually.of_forall fun θ => ?_
    change (∫ t in Ioc (0 : ℝ) T, ℓ (total (y (t, θ)))) = U θ
    rw [← intervalIntegral.integral_of_le hT.le]
    exact intervalIntegral.integral_congr fun t ht => congrArg (fun z => ℓ (total z))
      (hy θ t (by simpa [uIcc_of_le hT.le] using ht))
  simp only [zero_smul, add_zero, cost_eq_average μ hT.le hℓ.continuous hx]
  change |(∫ θ, U θ ∂(μ : Measure Θ)) - avg Z - ε • avg V₀| ≤ _
  rw [sub_sub, ← map_smul, ← map_add]
  apply average_error μ humeas (fun θ => intervalIntegral.integral_nonneg hT.le (fun t _ => hℓ0 _))
  intro θ
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, ← sub_sub, Z, V₀,
    integral_eval ((costCurve ℓ hℓ.continuous x).continuous.intervalIntegrable _ _),
      integral_eval hS]
  let Xθ := trajectory Dmax (P θ) T D
  let Yθ := trajectory Dmax (P θ) T (D + ε • δ)
  have costX : (∫ t in (0 : ℝ)..T, costCurve ℓ hℓ.continuous x t θ) =
    ∫ t in (0 : ℝ)..T, ℓ (total (Xθ t)) :=
    intervalIntegral.integral_congr fun t ht => congrArg (fun u => ℓ (total u))
      (hx θ t (by simpa [uIcc_of_le hT.le] using ht))
  have costS : (∫ t in (0 : ℝ)..T, δ t * S t θ) =
    ∫ t in (0 : ℝ)..T, pair (g θ t) (controlField Dmax (P θ) (Xθ t)) * δ t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only; rw [hs t (by simpa [uIcc_of_le hT.le] using ht) θ, mul_comm]
  rw [costX, costS]
  have hySol : IsSolution Dmax (P θ) T (D + ε • δ) (initialState (P θ)) Yθ :=
    Classical.epsilon_spec ⟨_, hYs θ⟩
  have repY (t : ℝ) (ht : t ∈ Icc 0 T) : Yθ t = Y t θ := hY θ ht
  apply single_bound hT.le hℓ.continuous hδ'
    (trajectory_solution hT.le hKmin (hadm θ) hD) hySol (hg θ)
    hC hL (le_max_right B 0) hQ' _ _ (hqb θ)
  · intro t ht i
    rw [repY t ht, hX θ ht]
    have ha' := (hk.dist_le_mul (Y t) (X t)).trans (mul_le_mul_of_nonneg_left (hdist t ht) k.2)
    have h' := (dist_le_pi_dist _ _ i).trans
      ((ContinuousMap.dist_apply_le_dist (f := familyPoly b R (Y t))
      (g := familyPoly b R (X t)) θ).trans ha')
    change dist (poly (b θ) (truncate R (Y t θ)) i) (poly (b θ) (truncate R (X t θ)) i) ≤ _ at h'
    rw [truncate_eq (hbY t ht θ), truncate_eq (hbX t ht θ)] at h'
    change dist (poly (coeff₁ Dmax (P θ)) (Y t θ) i) (poly (coeff₁ Dmax (P θ)) (X t θ) i)
      ≤ (k : ℝ) * (|ε| * C) at h'
    simpa only [control_eq_poly, Real.dist_eq, mul_comm (|ε|), mul_assoc] using h'
  · intro t ht
    rw [total_delta, repY t ht, hX θ ht]
    exact htay _ (abs_le.mp ((total_bound _).trans
      (mul_le_mul_of_nonneg_left (hbX t ht θ) (Nat.cast_nonneg n))))
      _ (abs_le.mp ((total_bound _).trans
        (mul_le_mul_of_nonneg_left (hbY t ht θ) (Nat.cast_nonneg n))))
  · intro t ht
    rw [repY t ht, hX θ ht, ← dist_eq_norm, mul_comm]
    exact (ContinuousMap.dist_apply_le_dist θ).trans (hdist t ht)
  · intro t ht i
    rw [← hG t ht θ]
    exact (norm_le_pi_norm _ i).trans ((hB (t, θ) ⟨ht, mem_univ _⟩).trans (le_max_left _ _))

end WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted
