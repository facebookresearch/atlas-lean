/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Continuation
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic entropy of Fisher–KPP solutions

The entropy test is the negative reciprocal shifted away from zero. Its gradient
pairs with the diffusion to give the energy of a regularized logarithm. The same
estimate applies to a solution and to its complement.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Set Filter Function Topology ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {T ε : ℝ}

private def logReg (ε r : ℝ) := Real.log (ε + r) - Real.log (ε + 1)

private def invReg (ε r : ℝ) := (ε + max r 0)⁻¹

private lemma log_nonpos (hε : 0 < ε) {r : ℝ} (hr : r ∈ Icc 0 1) : logReg ε r ≤ 0 := by
  exact sub_nonpos.mpr (Real.log_le_log (add_pos_of_pos_of_nonneg hε hr.1)
    (add_le_add le_rfl hr.2))

private lemma log_le (hε : 0 < ε) {r : ℝ} (hr : r ∈ Ioc 0 1) : |logReg ε r| ≤ |Real.log r| := by
  have hp := hr.1
  rw [abs_of_nonpos (log_nonpos hε (Ioc_subset_Icc_self hr)),
    abs_of_nonpos (Real.log_nonpos hp.le hr.2), neg_le_neg_iff, logReg,
    ← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log hp
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hr.2]

private lemma log_support (hε : 0 < ε) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -invReg ε x * (y - x) ≤ -logReg ε y - -logReg ε x := by
  have hh := Real.log_le_sub_one_of_pos (show 0 < (ε + y) / (ε + x) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hh
  have he : (ε + y) / (ε + x) - 1 = invReg ε x * (y - x) := by
    rw [invReg, max_eq_left hx]
    field_simp
    ring
  rw [he] at hh
  unfold logReg
  linarith

private lemma inv_cont (hε : 0 < ε) : Continuous (invReg ε) := by
  exact (continuous_const.add (continuous_id.max continuous_const)).inv₀ fun x =>
    (add_pos_of_pos_of_nonneg hε (le_max_right x 0)).ne'

private lemma inv_bound (hε : 0 < ε) (x : ℝ) : |invReg ε x| ≤ ε⁻¹ := by
  have h := le_add_of_nonneg_right (a := ε) (le_max_right x 0)
  rw [invReg, abs_of_pos (inv_pos.mpr (hε.trans_le h))]
  exact inv_anti₀ hε h

private lemma log_primitive (hε : 0 < ε) {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in (0 : ℝ)..x, invReg ε r) = logReg ε x - logReg ε 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := logReg ε) ?_
    ((inv_cont hε).intervalIntegrable _ _)
  rw [uIcc_of_le hx]
  intro r hr
  have hp := add_pos_of_pos_of_nonneg hε hr.1
  have hh : HasDerivAt (fun t => ε + t) 1 r := (hasDerivAt_id' r).const_add ε
  rw [invReg, max_eq_left hr.1, ← one_div]
  exact (hh.log hp.ne').sub_const (Real.log (ε + 1))

private lemma inv_primitive (hε : 0 < ε) {x : ℝ} (hx : 0 ≤ x) :
    (∫ r in (0 : ℝ)..x, invReg ε r ^ 2) = -invReg ε x - -invReg ε 0 := by
  rw [show invReg ε x = (ε + x)⁻¹ by simp [invReg, hx],
    show invReg ε 0 = (ε + 0)⁻¹ by simp [invReg]]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(ε + t)⁻¹)
    ?_ (((inv_cont hε).pow 2).intervalIntegrable _ _)
  rw [uIcc_of_le hx]
  intro r hr
  have hp := add_pos_of_pos_of_nonneg hε hr.1
  have hh : HasDerivAt (fun t => ε + t) 1 r := (hasDerivAt_id' r).const_add ε
  have he := (hh.inv hp.ne').neg
  simp only [neg_div, neg_neg, one_div] at he
  rw [invReg, max_eq_left hr.1, inv_pow]
  exact he

private lemma primitive_shift (hΩ : IsSmoothBoundedDomain Ω) {g : ℝ → ℝ}
    (hg : Continuous g) {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, |g x| ≤ C) {F : ℝ → ℝ}
    (hF : ∀ x, 0 ≤ x → (∫ r in (0 : ℝ)..x, g r) = F x - F 0)
    (v : Lp (V Ω) 2 (times T)) :
    ∃ z : ℝ → V Ω, MemLp z 2 (times T) ∧ ∀ t, ∀ᵐ r ∂(volume.restrict Ω),
      0 ≤ coord Ω none (v t) r → coord Ω none (z t) r = F (coord Ω none (v t) r) ∧
      ∀ i, coord Ω (some i) (z t) r = g (coord Ω none (v t) r) * coord Ω (some i) (v t) r := by
  obtain ⟨w, hm, hw⟩ := primitive_path hΩ hg (C := ⟨C, hc⟩) hb v
  obtain ⟨k, hk⟩ := smooth_energy hΩ.isBounded (contDiff_const (c := F 0))
  refine ⟨fun t => w t + k, hm.add (memLp_const k), fun t => ?_⟩
  have hd (i) : ∀ᵐ r ∂(volume.restrict Ω),
      coord Ω (some i) (w t + k) r = g (coord Ω none (v t) r) * coord Ω (some i) (v t) r := by
    rw [map_add]
    filter_upwards [(hw t).2 i, hk.2.2 i, Lp.coeFn_add (coord Ω (some i) (w t))
      (coord Ω (some i) k)] with r hr hr' he
    rw [he, Pi.add_apply, hr, hr']
    simp [MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.partialDeriv]
  filter_upwards [(hw t).1, hk.2.1, ae_all_iff.mpr hd,
    Lp.coeFn_add (coord Ω none (w t)) (coord Ω none k)] with r hr hr' hi he
  intro hp
  refine ⟨?_, hi⟩
  rw [map_add, he, Pi.add_apply, hr, hr', hF _ hp, sub_add_cancel]

private lemma entropy_tests (hΩ : IsSmoothBoundedDomain Ω) (hε : 0 < ε)
    (v : Lp (V Ω) 2 (times T)) :
    ∃ z w : ℝ → V Ω, MemLp z 2 (times T) ∧ MemLp w 2 (times T) ∧
      ∀ t, ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ coord Ω none (v t) r →
        coord Ω none (z t) r = -invReg ε (coord Ω none (v t) r) ∧
        coord Ω none (w t) r = logReg ε (coord Ω none (v t) r) ∧
        ∀ i, coord Ω (some i) (v t) r * coord Ω (some i) (z t) r =
          coord Ω (some i) (w t) r ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := primitive_shift hΩ (inv_cont hε) (by positivity : 0 ≤ ε⁻¹)
    (inv_bound hε) (F := logReg ε) (fun _ hx => log_primitive hε hx) v
  have hb (x) : |invReg ε x ^ 2| ≤ (ε⁻¹) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (inv_bound hε x) _
  obtain ⟨z, hz, hz'⟩ := primitive_shift hΩ ((inv_cont hε).pow 2) (sq_nonneg _) hb
    (F := fun x => -invReg ε x) (fun _ hx => inv_primitive hε hx) v
  refine ⟨z, w, hz, hw, fun t => ?_⟩
  filter_upwards [hz' t, hw' t] with r h1 h2
  intro hr
  refine ⟨(h1 hr).1, (h2 hr).1, fun i => ?_⟩
  rw [(h1 hr).2, (h2 hr).2, Pi.pow_apply]
  ring

private def ent (Ω : Set (E d)) (ε : ℝ) (u : E d → ℝ) :=
  ∫ r in Ω, -logReg ε (u r)

variable {u : ℝ → E d → ℝ} {y : ℝ → H Ω} {A : V Ω →L[ℝ] V Ω} {D : E d → ℝ}
    {x : H Ω} {f v : Lp (V Ω) 2 (times T)} {Q : ℝ → E d → ℝ} {B K : ℝ}

private lemma ent_cont (hΩ : IsSmoothBoundedDomain Ω) (hε : 0 < ε)
    (hc : ContinuousOn y (Icc 0 T)) (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t)
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ∈ Icc 0 1) :
    ContinuousOn (fun t => ent Ω ε (u t)) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, IntegrableOn (fun r => -logReg ε (u t r)) Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let F := fun x => ∫ s in (0 : ℝ)..x, invReg ε s
  have hl : LipschitzWith ⟨ε⁻¹, by positivity⟩ F :=
    primitive_lipschitz (inv_cont hε) (inv_bound hε)
  have h0 : F 0 = 0 := by simp [F]
  let k := Lp.const 2 (volume.restrict Ω) (logReg ε 0)
  let e := Lp.const 2 (volume.restrict Ω) (1 : ℝ)
  let p := fun t => -(hl.compLp h0 (y t) + k)
  have hp (t) (ht : t ∈ Icc 0 T) :
      p t =ᵐ[volume.restrict Ω] fun r => -logReg ε (u t r) := by
    filter_upwards [hy t ht, hu t ht, hl.coeFn_compLp h0 (y t),
      Lp.coeFn_const 2 (volume.restrict Ω) (logReg ε 0), Lp.coeFn_add (hl.compLp h0 (y t)) k,
      Lp.coeFn_neg (hl.compLp h0 (y t) + k)] with r he hn hf hk ha hneg
    unfold p
    rw [hneg, Pi.neg_apply, ha, Pi.add_apply, hf, comp_apply, ← he]
    unfold k F
    rw [hk, Function.const_apply, log_primitive hε hn.1, sub_add_cancel]
  have hpc : ContinuousOn p (Icc 0 T) :=
    (((hl.lipschitzWith_compLp h0).continuous.comp_continuousOn hc).add continuousOn_const).neg
  have hj : ContinuousOn (fun t => ⟪e, p t⟫) (Icc 0 T) := continuousOn_const.inner hpc
  refine ⟨hj.congr ?_, fun t ht =>
    ((Lp.memLp (p t)).integrable one_le_two).congr (hp t ht)⟩
  intro t ht
  change ent Ω ε (u t) = ⟪e, p t⟫
  rw [ent, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hp t ht, Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)] with r hr he
  change e r = (1 : ℝ) at he
  simp only [RCLike.inner_apply, hr, he, conj_trivial, mul_one]

private lemma ent_subgradient (hε : 0 < ε) {a b : E d → ℝ} {x y : H Ω} {z : V Ω}
    (ha : a =ᵐ[volume.restrict Ω] x) (hb : b =ᵐ[volume.restrict Ω] y)
    (hna : ∀ᵐ r ∂(volume.restrict Ω), a r ∈ Icc 0 1)
    (hnb : ∀ᵐ r ∂(volume.restrict Ω), b r ∈ Icc 0 1)
    (hia : IntegrableOn (fun r => -logReg ε (a r)) Ω)
    (hib : IntegrableOn (fun r => -logReg ε (b r)) Ω)
    (hz : ∀ᵐ r ∂(volume.restrict Ω), coord Ω none z r = -invReg ε (a r)) :
    ⟪z, (coord Ω none).adjoint y - (coord Ω none).adjoint x⟫ ≤ ent Ω ε b - ent Ω ε a := by
  rw [← map_sub, adjoint_inner_right, L2.inner_def, ent, ent, ← integral_sub hib hia]
  refine integral_mono_ae (L2.integrable_inner _ _) (hib.sub hia) ?_
  filter_upwards [ha, hb, hna, hnb, hz, Lp.coeFn_sub y x] with r h1 h2 h3 h4 h5 h6
  simp only [RCLike.inner_apply, conj_trivial, h5, h6, Pi.sub_apply, ← h1, ← h2]
  rw [mul_comm]
  exact log_support hε h3.1 h4.1

private lemma ent_forcing (hε : 0 < ε) (hB : 0 ≤ B) {a q : E d → ℝ} {z b : V Ω}
    (hm : MemLp q 2 (volume.restrict Ω)) (hq : ∀ w, ⟪b, w⟫ = ∫ r in Ω, q r * coord Ω none w r)
    (ha : ∀ᵐ r ∂(volume.restrict Ω), a r ∈ Icc 0 1)
    (hb : ∀ᵐ r ∂(volume.restrict Ω), -B * a r ≤ q r)
    (hz : ∀ᵐ r ∂(volume.restrict Ω), coord Ω none z r = -invReg ε (a r))
    (hΩ : IsSmoothBoundedDomain Ω) : ⟪z, b⟫ ≤ volume.real Ω * B := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  rw [real_inner_comm, hq, ← smul_eq_mul, ← setIntegral_const]
  refine integral_mono_ae (hm.integrable_mul (Lp.memLp _)) (integrable_const B) ?_
  filter_upwards [ha, hb, hz] with r hr hr' he
  have h := add_pos_of_pos_of_nonneg hε hr.1
  change q r * coord Ω none z r ≤ B
  rw [he, invReg, max_eq_left hr.1, mul_neg, ← div_eq_mul_inv, ← neg_div, div_le_iff₀ h]
  nlinarith

private lemma ent_diffusion (hA : HasForm Ω D A) {v z w : V Ω}
    (h : ∀ᵐ r ∂(volume.restrict Ω), ∀ i,
      coord Ω (some i) v r * coord Ω (some i) z r = coord Ω (some i) w r ^ 2) :
    ⟪z, A v⟫ = ⟪w, A w⟫ := by
  rw [real_inner_comm (A v), real_inner_comm (A w), hA, hA]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [h] with r hr
  rw [mul_assoc, hr, sq, mul_assoc]

private lemma ent_dissipation (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hε : 0 < ε) (hB : 0 ≤ B) (hA : HasForm Ω D A) (he : Evolution (coord Ω none) A T x f v y)
    (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t)
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ∈ Icc 0 1)
    (hf : ∀ᵐ t ∂times T, MemLp (Q t) 2 (volume.restrict Ω) ∧
      ∀ z, ⟪f t, z⟫ = ∫ r in Ω, Q t r * coord Ω none z r)
    (hb : ∀ᵐ t ∂times T, ∀ᵐ r ∂(volume.restrict Ω), -B * u t r ≤ Q t r) :
    ∃ w : ℝ → V Ω, MemLp w 2 (times T) ∧
      (∀ᵐ t ∂times T, coord Ω none (w t) =ᵐ[volume.restrict Ω] fun r => logReg ε (u t r)) ∧
      ∀ t ∈ Icc 0 T, IntegrableOn (fun r => -logReg ε (u t r)) Ω ∧
        ent Ω ε (u t) + (∫ s in Ioc 0 t, ⟪w s, A (w s)⟫) ≤
          ent Ω ε (u 0) + t * (volume.real Ω * B) := by
  obtain ⟨z, w, hz, hw, hzw⟩ := entropy_tests hΩ hε v
  obtain ⟨hc, hi⟩ := ent_cont hΩ hε he.cont hy hu
  have hh : ∀ᵐ t ∂times T, (∀ᵐ r ∂(volume.restrict Ω),
      coord Ω none (z t) r = -invReg ε (u t r) ∧ coord Ω none (w t) r = logReg ε (u t r) ∧
      ∀ i, coord Ω (some i) (v t) r * coord Ω (some i) (z t) r =
        coord Ω (some i) (w t) r ^ 2) := by
    filter_upwards [he.val, ae_restrict_mem measurableSet_Ioo] with t ht hm
    have ht' := Ioo_subset_Icc_self hm
    have hs := hy t ht'
    rw [ht] at hs
    filter_upwards [hs, hu t ht', hzw t] with r hr hu' hh
    rw [hr] at hu' ⊢
    exact hh hu'.1
  have hg : MemLp (fun t => f t - A (v t)) 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  have hp : Primitive T (fun t => ent Ω ε (u t)) (fun t => ⟪z t, f t - A (v t)⟫) := by
    refine convex_chain hT hg he.equation hz hc ?_
    filter_upwards [hh, ae_restrict_mem measurableSet_Ioo] with t ht hm
    have ht' := Ioo_subset_Icc_self hm
    intro s hs
    exact ent_subgradient hε (hy t ht') (hy s hs) (hu t ht') (hu s hs) (hi t ht') (hi s hs)
      (ht.mono fun _ hr => hr.1)
  have hpair {a b : ℝ → V Ω} (ha : MemLp a 2 (times T)) (hb : MemLp b 2 (times T)) :
      Integrable (fun t => ⟪a t, b t⟫) (times T) := by
    refine (ha.norm.integrable_mul hb.norm).mono'
      (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  refine ⟨w, hw, hh.mono fun _ ht => ht.mono fun _ hr => hr.2.1, fun t ht => ⟨hi t ht, ?_⟩⟩
  have hs : volume.restrict (Ioc 0 t) ≤ times T := by
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hle : ∀ᵐ s ∂times T, ⟪z s, f s - A (v s)⟫ + ⟪w s, A (w s)⟫ ≤ volume.real Ω * B := by
    filter_upwards [hh, hf, hb, ae_restrict_mem measurableSet_Ioo] with s hss hfs hbs hm
    rw [inner_sub_right, ent_diffusion hA (v := v s) (z := z s) (w := w s)
      (hss.mono fun _ hr => hr.2.2), sub_add_cancel]
    exact ent_forcing hε hB hfs.1 hfs.2 (hu s (Ioo_subset_Icc_self hm)) hbs
      (hss.mono fun _ hr => hr.1) hΩ
  have hj := (hpair hz hg).mono_measure hs
  have hk := (hpair hw (hw.continuousLinearMap_comp A)).mono_measure hs
  have h := integral_mono_ae (hj.add hk) (integrable_const (volume.real Ω * B))
    (hle.filter_mono (ae_mono hs))
  simp only [Pi.add_apply] at h
  rw [integral_add hj hk, setIntegral_const, Real.volume_real_Ioc, sub_zero,
    max_eq_left ht.1, smul_eq_mul] at h
  linarith only [hp 0 t le_rfl ht.1 ht.2, h]

/-! ### Uniform estimates -/

private lemma path_bound (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3)
    (hD : Diffusion (coord Ω none) A K) (M : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ w : ℝ → V Ω,
      ∀ hm : MemLp w 2 (times T),
      (∀ᵐ t ∂times T, (∫ r in Ω, |coord Ω none (w t) r|) ≤ M) →
      (∫ t in Ioc 0 T, ⟪w t, A (w t)⟫) ≤ M → ‖hm.toLp w‖ ≤ L := by
  obtain ⟨C, hC, H⟩ := energy_bound_of_L1 hΩ hd
  have hK := hD.nonneg
  let R := C * ((times T).real univ * M ^ 2 + K * |M|)
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨Real.sqrt R, Real.sqrt_nonneg _, fun w hm hl hdiss => ?_⟩
  have hi : Integrable (fun t => ⟪w t, A (w t)⟫) (times T) := by
    have ha := hm.continuousLinearMap_comp A
    refine (hm.norm.integrable_mul ha.norm).mono'
      (hm.aestronglyMeasurable.inner ha.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  have hsq : ‖hm.toLp w‖ ^ 2 = ∫ t, ‖w t‖ ^ 2 ∂times T := by
    refine (real_inner_self_eq_norm_sq (hm.toLp w)).symm.trans ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  have hle : (∫ t, ‖w t‖ ^ 2 ∂times T) ≤
      ∫ t, C * (M ^ 2 + K * ⟪w t, A (w t)⟫) ∂times T := by
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
      (((integrable_const _).add (hi.const_mul K)).const_mul C) ?_
    filter_upwards [hl] with t ht
    refine (H _).trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) ht 2) ?_) hC)
    have h := hD.estimate (w t)
    rw [norm_sq_energy] at h
    exact le_of_add_le_add_left h
  rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul K),
    integral_const, smul_eq_mul, integral_const_mul] at hle
  rw [integral_Ioc_eq_integral_Ioo] at hdiss
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg R)
  rw [Real.sq_sqrt hR, hsq]
  exact hle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hdiss.trans (le_abs_self _)) hK)) hC)

private lemma uniform_entropy (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    (he : Evolution (coord Ω none) A T x f v y) (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t)
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ∈ Icc 0 1)
    (hf : ∀ᵐ t ∂times T, MemLp (Q t) 2 (volume.restrict Ω) ∧
      ∀ z, ⟪f t, z⟫ = ∫ r in Ω, Q t r * coord Ω none z r)
    (hb : ∀ᵐ t ∂times T, ∀ᵐ r ∂(volume.restrict Ω), -B * u t r ≤ Q t r)
    (hp : ∀ᵐ r ∂(volume.restrict Ω), 0 < u 0 r)
    (hi : IntegrableOn (fun r => |Real.log (u 0 r)|) Ω) :
    ∃ M L : ℝ, 0 ≤ L ∧ ∀ ε > 0,
      (∀ t ∈ Icc 0 T, IntegrableOn (fun r => -logReg ε (u t r)) Ω ∧ ent Ω ε (u t) ≤ M) ∧
      ∃ w : Lp (V Ω) 2 (times T), ‖w‖ ≤ L ∧
        ∀ᵐ t ∂times T, coord Ω none (w t) =ᵐ[volume.restrict Ω] fun r => logReg ε (u t r) := by
  let M := (∫ r in Ω, |Real.log (u 0 r)|) + T * (volume.real Ω * B)
  obtain ⟨L, hL, H⟩ := path_bound (T := T) hΩ hd hD M
  refine ⟨M, L, hL, fun ε hε => ?_⟩
  obtain ⟨w, hw, hwe, hj⟩ := ent_dissipation hΩ hT hε hB hA he hy hu hf hb
  have hinit : ent Ω ε (u 0) ≤ ∫ r in Ω, |Real.log (u 0 r)| := by
    refine integral_mono_ae (hj 0 ⟨le_rfl, hT.le⟩).1 hi ?_
    filter_upwards [hp, hu 0 ⟨le_rfl, hT.le⟩] with r hr hr'
    exact (neg_le_abs _).trans (log_le hε ⟨hr, hr'.2⟩)
  have hsum (t) (ht : t ∈ Icc 0 T) :
      ent Ω ε (u t) + (∫ s in Ioc 0 t, ⟪w s, A (w s)⟫) ≤ M :=
    (hj t ht).2.trans (add_le_add hinit (mul_le_mul_of_nonneg_right ht.2 (by positivity)))
  have hle (t) (ht : t ∈ Icc 0 T) : ent Ω ε (u t) ≤ M :=
    (le_add_of_nonneg_right (integral_nonneg fun s => hD.positive (w s))).trans (hsum t ht)
  refine ⟨fun t ht => ⟨(hj t ht).1, hle t ht⟩, hw.toLp w, H _ hw ?_ ?_, ?_⟩
  · filter_upwards [hwe, ae_restrict_mem measurableSet_Ioo] with t ht hm
    refine le_trans (integral_congr_ae ?_).le (hle t (Ioo_subset_Icc_self hm))
    filter_upwards [ht, hu _ (Ioo_subset_Icc_self hm)] with r hr hr'
    rw [hr, abs_of_nonpos (log_nonpos hε hr')]
  · have ht : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have hn : 0 ≤ ent Ω ε (u T) := integral_nonneg_of_ae
      ((hu T ht).mono fun _ hr => neg_nonneg.mpr (log_nonpos hε hr))
    exact (le_add_of_nonneg_left hn).trans (hsum T ht)
  · filter_upwards [hw.coeFn_toLp, hwe] with t ht ht'
    rw [ht]; exact ht'

private def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private lemma log_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => logReg (step n) r) atTop (𝓝 (Real.log r)) := by
  have ht : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (x : ℝ) (hx : 0 < x) : Tendsto (fun n => Real.log (step n + x)) atTop
      (𝓝 (Real.log x)) := by
    have ha : Tendsto (fun n => step n + x) atTop (𝓝 x) := by simpa using ht.add_const x
    exact (Real.continuousAt_log hx.ne').tendsto.comp ha
  simpa only [logReg, Real.log_one, sub_zero] using (h r hr).sub (h 1 zero_lt_one)

private lemma log_zero : Tendsto (fun n => -logReg (step n) 0) atTop atTop := by
  have ht : Tendsto step atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall step_pos⟩
  have hl := Real.tendsto_log_nhdsGT_zero.comp ht
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hl.eventually (eventually_le_atBot (-b))] with n hn
  change Real.log (step n) ≤ -b at hn
  rw [logReg, add_zero]
  linarith [Real.log_nonneg (show 1 ≤ step n + 1 by linarith [step_pos n])]

private lemma log_slice {u : E d → ℝ} (hu : ∀ᵐ r ∂(volume.restrict Ω), u r ∈ Icc 0 1)
    (hm : AEStronglyMeasurable u (volume.restrict Ω)) {M : ℝ}
    (h : ∀ ε > 0, IntegrableOn (fun r => -logReg ε (u r)) Ω ∧ ent Ω ε u ≤ M) :
    (∀ᵐ r ∂(volume.restrict Ω), 0 < u r) ∧ IntegrableOn (fun r => |Real.log (u r)|) Ω := by
  let μ := volume.restrict Ω
  let g := fun n r => ENNReal.ofReal (-logReg (step n) (u r))
  let b := fun r => liminf (fun n => g n r) atTop
  have hg (n) : AEMeasurable (g n) μ :=
    (h _ (step_pos n)).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hb : (∫⁻ r, b r ∂μ) ≤ ENNReal.ofReal M := by
    refine (lintegral_liminf_le' (u := atTop) hg).trans ?_
    have he (n) : (∫⁻ r, g n r ∂μ) ≤ ENNReal.ofReal M := by
      obtain ⟨hi, hle⟩ := h _ (step_pos n)
      unfold g
      rw [← ofReal_integral_eq_lintegral_ofReal hi (hu.mono fun _ hr =>
        neg_nonneg.mpr (log_nonpos (step_pos n) hr))]
      exact ENNReal.ofReal_le_ofReal hle
    exact (liminf_le_limsup_of_frequently_le (v := fun _ => ENNReal.ofReal M)
      (Eventually.of_forall he).frequently).trans_eq (limsup_const _)
  have hfin := hb.trans_lt ENNReal.ofReal_lt_top
  have hp : ∀ᵐ r ∂μ, 0 < u r := by
    filter_upwards [hu, ae_lt_top' (AEMeasurable.liminf hg) hfin.ne] with r hr ht
    refine hr.1.lt_of_ne fun he => ht.ne ?_
    simp only [g, ← he]
    exact (ENNReal.tendsto_ofReal_atTop.comp log_zero).liminf_eq
  have he : (fun r => ENNReal.ofReal |Real.log (u r)|) =ᵐ[μ] b := by
    filter_upwards [hp, hu] with r hr hu'
    rw [abs_of_nonpos (Real.log_nonpos hr.le hu'.2)]
    exact (ENNReal.tendsto_ofReal (log_limit hr).neg).liminf_eq.symm
  refine ⟨hp, hm.aemeasurable.log.aestronglyMeasurable.norm,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r => abs_nonneg _)).mpr ?_⟩
  exact (lintegral_congr_ae he).trans_lt hfin

/-! ### Recovering the logarithmic gradient -/

/-- Every uniformly bounded sequence in a real Hilbert space has a subsequence with
all scalar products converging to the corresponding scalar products of one vector.
This rescales `WeakSequentialCompactness.exists_subseq_tendsto_inner` from the unit ball. -/
public theorem weak_extraction {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {v : ℕ → X} {L : ℝ} (hv : ∀ n, ‖v n‖ ≤ L) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ z : X, ∀ w,
      Tendsto (fun n => ⟪v (m n), w⟫) atTop (𝓝 ⟪z, w⟫) := by
  let c := L + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hv 0)) zero_lt_one
  have hh (n) : ‖c⁻¹ • v n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, mul_one]
    exact (hv n).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨m, hm, z, -, hz⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner
    (𝕜 := ℝ) (fun n => c⁻¹ • v n) hh
  refine ⟨m, hm, c • z, fun w => ?_⟩
  simpa only [real_inner_smul_left, mul_inv_cancel_left₀ hc.ne'] using (hz w).const_mul c

/-- A strong limit of the images of a bounded sequence under a continuous linear map
between real Hilbert spaces belongs to the range of that map. -/
public theorem limit_in_range {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) {v : ℕ → X} {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M) {y : Y}
    (hy : Tendsto (fun n => L (v n)) atTop (𝓝 y)) : ∃ z, L z = y := by
  obtain ⟨m, hm, z, hz⟩ := weak_extraction hv
  refine ⟨z, ext_inner_right ℝ fun w => ?_⟩
  have he := hz (L.adjoint w)
  simp_rw [adjoint_inner_right] at he
  exact tendsto_nhds_unique he ((hy.comp hm.tendsto_atTop).inner tendsto_const_nhds)

set_option maxHeartbeats 500000 in
-- The map is a composition of the cylinder isometry with the value map on Bochner paths.
/-- A contractive continuous linear map from square-integrable spatial energy paths
to real square-integrable cylinder fields realizing their value coordinates almost
everywhere on a smooth bounded domain. -/
public theorem cylinder_map (hΩ : IsSmoothBoundedDomain Ω) (T : ℝ) :
    ∃ L : Lp (V Ω) 2 (times T) →L[ℝ] Lp ℝ 2 (cylinder Ω T), (∀ v, ‖L v‖ ≤ ‖v‖) ∧
      ∀ v, ∀ᵐ t ∂times T, coord Ω none (v t) =ᵐ[volume.restrict Ω] fun r => L v (t, r) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨J, hJ⟩ := cylinder_equiv (μ := volume.restrict Ω) (times T)
  let i := coord Ω none
  let B := i.compLpL 2 (times T)
  refine ⟨J.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L B, fun v => ?_, fun v => ?_⟩
  · change ‖J.symm (B v)‖ ≤ ‖v‖
    rw [J.symm.norm_map]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [i.coeFn_compLpL v] with t ht
    change ‖i.compLpL 2 (times T) v t‖ ≤ _
    rw [ht]; exact norm_coord_le _ _
  · have he := hJ (J.symm (B v))
    rw [J.apply_symm_apply] at he
    filter_upwards [i.coeFn_compLpL v, he] with t ht ht'
    change B v t = i (v t) at ht
    rw [ht] at ht'
    exact ht'

/-- A bounded sequence of spatial energy paths whose cylinder values converge in `L²`
on a smooth bounded domain has a limit field admitting a weak spatial gradient. -/
public theorem gradient_of_limit (hΩ : IsSmoothBoundedDomain Ω)
    {L : Lp (V Ω) 2 (times T) →L[ℝ] Lp ℝ 2 (cylinder Ω T)}
    (hL : ∀ v, ∀ᵐ t ∂times T, coord Ω none (v t) =ᵐ[volume.restrict Ω] fun r => L v (t, r))
    {v : ℕ → Lp (V Ω) 2 (times T)} {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M)
    (hu : MemLp (uncurry u) 2 (cylinder Ω T))
    (ht : Tendsto (fun n => L (v n)) atTop (𝓝 (hu.toLp _))) :
    ∃ Du, IsSpatialWeakGradient Ω T u Du := by
  obtain ⟨z, hz⟩ := limit_in_range (X := ↥(Lp (V Ω) 2 (times T)))
    (Y := ↥(Lp ℝ 2 (cylinder Ω T))) (v := v) (y := hu.toLp _) L hv ht
  refine gradient_of_values hΩ hu z ?_
  have hh := hL z
  rw [hz] at hh
  filter_upwards [hh, Measure.ae_ae_of_ae_prod hu.coeFn_toLp] with t ht he
  exact ht.trans he

private lemma strong_log {v : ℕ → Lp ℝ 2 (cylinder Ω T)} {M : ℝ} (hv : ∀ n, ‖v n‖ ≤ M)
    (hm : AEStronglyMeasurable (uncurry u) (cylinder Ω T))
    (hu : ∀ᵐ p ∂cylinder Ω T, u p.1 p.2 ∈ Ioc 0 1)
    (he : ∀ n, v n =ᵐ[cylinder Ω T] fun p => logReg (step n) (u p.1 p.2))
    (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ h : MemLp (fun p => Real.log (u p.1 p.2)) 2 (cylinder Ω T),
      Tendsto v atTop (𝓝 (h.toLp _)) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let g := fun p : ℝ × E d => Real.log (u p.1 p.2)
  have hg : AEStronglyMeasurable g (cylinder Ω T) := hm.aemeasurable.log.aestronglyMeasurable
  have ht : ∀ᵐ p ∂cylinder Ω T, Tendsto (fun n => v n p) atTop (𝓝 (g p)) := by
    filter_upwards [hu, ae_all_iff.mpr he] with p hp h
    simp_rw [h]
    exact log_limit hp.1
  have hmem : MemLp g 2 (cylinder Ω T) := by
    have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2)
      (fun n => Lp.aestronglyMeasurable (v n)) _ hg ht
    have hn (n) : eLpNorm (v n) 2 (cylinder Ω T) ≤ ENNReal.ofReal M := by
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hv n)
    exact (hlim.trans ((liminf_le_limsup_of_frequently_le (v := fun _ => ENNReal.ofReal M)
      (Eventually.of_forall hn).frequently).trans_eq (limsup_const _))).trans_lt
        ENNReal.ofReal_lt_top
  refine ⟨hmem, (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hmem).mpr ?_⟩
  refine tendsto_Lp_finite_of_tendsto_ae one_le_two (by norm_num)
    (fun n => Lp.aestronglyMeasurable (v n)) hmem ?_ ht
  refine (unifIntegrable_const one_le_two (by norm_num) hmem).ae_mono
    (fun n => Lp.aestronglyMeasurable (v n)) (fun n => ?_)
  filter_upwards [hu, he n] with p hp hh
  simp only [hh, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (log_le (step_pos n) hp)

/-- Suppose a variational solution on a smooth bounded domain of dimension at most
three has values in `[0,1]` almost everywhere in space at every time and an a.e.
measurable cylinder representative. Assume a positive time horizon, a gradient diffusion
with the energy estimate, and forcing at least `-B u` for almost every spatial point at
almost every time for some `B ≥ 0`. Then almost everywhere strict positivity and
integrability of the absolute logarithm at time zero persist at every time, and the
logarithm has a square-integrable weak spatial gradient on the cylinder. -/
public theorem Carries.logarithm (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    {u₀ : E d → ℝ} (he : Carries A T u₀ u Q)
    (hm : AEStronglyMeasurable (uncurry u) (cylinder Ω T))
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ∈ Icc 0 1)
    (hb : ∀ᵐ t ∂times T, ∀ᵐ r ∂(volume.restrict Ω), -B * u t r ≤ Q t r)
    (hp : ∀ᵐ r ∂(volume.restrict Ω), 0 < u 0 r)
    (hi : IntegrableOn (fun r => |Real.log (u 0 r)|) Ω) :
    (∀ t ∈ Icc 0 T, (∀ᵐ r ∂(volume.restrict Ω), 0 < u t r) ∧
      IntegrableOn (fun r => |Real.log (u t r)|) Ω) ∧
      ∃ Dl, IsSpatialWeakGradient Ω T (fun t r => Real.log (u t r)) Dl := by
  obtain ⟨x, v, f, y, hv, -, hy, hf⟩ := he
  obtain ⟨M, R, hR, H⟩ := uniform_entropy hΩ hd hT hD hA hB hv hy hu hf hb hp hi
  have hs (t) (ht : t ∈ Icc 0 T) := log_slice (hu t ht)
    ((Lp.aestronglyMeasurable (y t)).congr (hy t ht).symm) (M := M) (fun ε hε => (H ε hε).1 t ht)
  refine ⟨hs, ?_⟩
  have hpos : ∀ᵐ p ∂cylinder Ω T, u p.1 p.2 ∈ Ioc 0 1 := by
    apply ae_cylinder (p := fun r => r ∈ Ioc 0 1) measurableSet_Ioc hm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    filter_upwards [(hs t ht').1, hu t ht'] with r hr hr'
    exact ⟨hr, hr'.2⟩
  choose w hw hw' using fun n => (H _ (step_pos n)).2
  obtain ⟨L, hnorm, hL⟩ := cylinder_map hΩ T
  have hfield (n) : L (w n) =ᵐ[cylinder Ω T] fun p => logReg (step n) (u p.1 p.2) := by
    let l := fun t r => L (w n) (t, r) - logReg (step n) (u t r)
    have hmeas : AEStronglyMeasurable (uncurry l) (cylinder Ω T) := by
      have hl : Measurable (logReg (step n)) :=
        (measurable_const.add measurable_id).log.sub measurable_const
      exact (Lp.aestronglyMeasurable _).sub
        (hl.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
    have hh : ∀ᵐ p ∂cylinder Ω T, l p.1 p.2 = 0 := by
      apply ae_cylinder (p := fun a => a = 0) (measurableSet_singleton 0) hmeas
      filter_upwards [hL (w n), hw' n] with t ht he
      filter_upwards [ht, he] with r hr hr'
      exact sub_eq_zero.mpr (hr.symm.trans hr')
    exact hh.mono fun _ h => sub_eq_zero.mp h
  have hn (n) := (hnorm (w n)).trans (hw n)
  obtain ⟨h, ht⟩ := strong_log (v := fun n => L (w n)) hn hm hpos hfield hΩ
  exact gradient_of_limit (u := fun t r => Real.log (u t r)) (v := w) (L := L) hΩ hL hw h ht

/-! ### The two entropy terms -/

variable {u₀ u₁ : E d → ℝ} {a u' Q' : ℝ → E d → ℝ} {d₀ : ℝ}

/-- Subtracting two variational solutions with the same diffusion subtracts their
traces, their initial data, and their pointwise forcing fields. -/
public theorem Carries.sub (hu : Carries A T u₀ u Q) (hu' : Carries A T u₁ u' Q') :
    Carries A T (u₀ - u₁) (u - u') (Q - Q') := by
  obtain ⟨x, v, f, y, he, hx, hy, hf⟩ := hu
  obtain ⟨x', v', f', y', he', hx', hy', hf'⟩ := hu'
  refine ⟨_, _, _, _, he.sub he', (hx.sub hx').trans (Lp.coeFn_sub x x').symm,
    fun t ht => ((hy t ht).sub (hy' t ht)).trans (Lp.coeFn_sub _ _).symm, ?_⟩
  filter_upwards [hf, hf', Lp.coeFn_sub f f'] with t ht ht' hsub
  refine ⟨ht.1.sub ht'.1, fun z => ?_⟩
  rw [hsub, Pi.sub_apply, inner_sub_left, ht.2, ht'.2]
  have hm := Lp.memLp (coord Ω none z)
  refine (integral_sub (ht.1.integrable_mul hm) (ht'.1.integrable_mul hm)).symm.trans ?_
  simp only [Pi.sub_apply, Pi.mul_apply, sub_mul]

private lemma complement (hΩ : IsSmoothBoundedDomain Ω) (hA : HasForm Ω D A)
    (hu : FisherPath A T a u₀ u) :
    FisherPath A T (fun t r => -a t r) (fun r => 1 - u₀ r) (fun t r => 1 - u t r) := by
  have h := (carries_affine (T := T) hΩ hA 1 0).sub hu
  have he : (fun t r => -a t r * (1 - u t r) * (1 - (1 - u t r))) =
      (fun _ _ => 0) - (fun t r => a t r * u t r * (1 - u t r)) := by
    funext t r
    simp only [Pi.sub_apply]
    ring
  unfold FisherPath
  rw [he]
  simp only [mul_zero, add_zero] at h
  exact h

private lemma fisher_one_log (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : Diffusion (coord Ω none) A K) (hA : HasForm Ω D A) (hB : 0 ≤ B)
    (he : FisherPath A T a u₀ u) (ha : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B)
    (hm : AEStronglyMeasurable (uncurry u) (cylinder Ω T))
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ r ∂(volume.restrict Ω), u t r ∈ Icc 0 1)
    (hp : ∀ᵐ r ∂(volume.restrict Ω), 0 < u 0 r)
    (hi : IntegrableOn (fun r => |Real.log (u 0 r)|) Ω) :
    (∀ t ∈ Icc 0 T, (∀ᵐ r ∂(volume.restrict Ω), 0 < u t r) ∧
      IntegrableOn (fun r => |Real.log (u t r)|) Ω) ∧
      ∃ Dl, IsSpatialWeakGradient Ω T (fun t r => Real.log (u t r)) Dl := by
  refine Carries.logarithm hΩ hd hT hD hA hB he hm hu ?_ hp hi
  filter_upwards [Measure.ae_ae_of_ae_prod ha, ae_restrict_mem measurableSet_Ioo] with t hb ht
  filter_upwards [hb, hu t (Ioo_subset_Icc_self ht)] with r hr h
  change |a t r| ≤ B at hr
  have hle : -B ≤ a t r * (1 - u t r) := by
    have h1 := (abs_le.mp hr).1
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h.2)
    nlinarith [h.1]
  rw [mul_right_comm (a t r)]
  exact mul_le_mul_of_nonneg_right hle h.1

private lemma initial_logs (h₀ : LogEntropyFinite Ω u₀) (he : u 0 =ᵐ[volume.restrict Ω] u₀) :
    (∀ᵐ r ∂(volume.restrict Ω), 0 < u 0 r ∧ u 0 r < 1) ∧
    IntegrableOn (fun r => |Real.log (u 0 r)|) Ω ∧
    IntegrableOn (fun r => |Real.log (1 - u 0 r)|) Ω := by
  have hm := h₀.1.congr he.symm
  have hi : IntegrableOn (fun r => |Real.log (u 0 r)| + |Real.log (1 - u 0 r)|) Ω := by
    refine h₀.2.2.congr ?_
    filter_upwards [he] with r hr
    rw [hr]
  have hm' : AEStronglyMeasurable (fun r => 1 - u 0 r) (volume.restrict Ω) :=
    aestronglyMeasurable_const.sub hm
  refine ⟨?_, hi.mono' hm.aemeasurable.log.aestronglyMeasurable.norm ?_,
    hi.mono' hm'.aemeasurable.log.aestronglyMeasurable.norm ?_⟩
  · filter_upwards [he, h₀.2.1] with r hr hr'
    rwa [hr]
  · filter_upwards with r
    simp only [Real.norm_eq_abs, abs_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · filter_upwards with r
    simp only [Real.norm_eq_abs, abs_abs]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- For positive time, a smooth bounded domain in dimension at most three, admissible
diffusivity, bounded growth rate and `L²` initial data of finite logarithmic entropy,
every weak Fisher–KPP solution takes values in `[0,1]` almost everywhere. The entropy
is finite at every time and both logarithms have weak spatial gradients in `L²`. -/
public theorem fisher_entropy (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : IsAdmissibleDiffusivity Ω D d₀) (ha : MemLp (uncurry a) ⊤ (cylinder Ω T))
    (hinit : MemLp u₀ 2 (volume.restrict Ω)) (h₀ : LogEntropyFinite Ω u₀)
    (hu : IsFisherKPPWeakSolution Ω D a u₀ T u) :
    (∀ᵐ p ∂cylinder Ω T, 0 ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ 1) ∧
    (∀ t ∈ Icc 0 T, LogEntropyFinite Ω (u t)) ∧
    (∃ Dl, IsSpatialWeakGradient Ω T (fun t r => Real.log (u t r)) Dl) ∧
    ∃ Dl, IsSpatialWeakGradient Ω T (fun t r => Real.log (1 - u t r)) Dl := by
  obtain ⟨A, hA, hdiff⟩ := diffusion_exists hD
  have he : FisherPath A T a u₀ u := carries_fisher hΩ hd hT hD.memLp_top hA ha hinit hu
  let B := lpNorm (uncurry a) ⊤ (cylinder Ω T)
  have hB : 0 ≤ B := lpNorm_nonneg
  have hb : ∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B := ae_le_lpNorm_exponent_top ha
  have hn := he.nonneg hΩ hd hT hdiff hA hB hb (h₀.2.1.mono fun _ hr => hr.1.le)
  have hle := he.affine hΩ hd hT hdiff hA hB hb (b := 1) (m := 0)
    (h₀.2.1.mono fun _ hr => hr.2.le) (Eventually.of_forall fun _ => by simp)
  have hs (t) (ht : t ∈ Icc 0 T) : ∀ᵐ r ∂(volume.restrict Ω), u t r ∈ Icc 0 1 := by
    filter_upwards [hn t ht, hle t ht] with r hr hr'
    exact ⟨hr, by simpa using hr'⟩
  obtain ⟨Du, hw⟩ := hu
  have hm : AEStronglyMeasurable (uncurry u) (cylinder Ω T) := by
    rw [cylinder_eq]; exact hw.spatialWeakGradient.memLp.aestronglyMeasurable
  obtain ⟨hp, hi, hi'⟩ := initial_logs (u := u) h₀ hw.initial
  obtain ⟨hl, hg⟩ := fisher_one_log hΩ hd hT hdiff hA hB he hb hm hs
    (hp.mono fun _ h => h.1) hi
  have hs' (t) (ht : t ∈ Icc 0 T) : ∀ᵐ r ∂(volume.restrict Ω), 1 - u t r ∈ Icc 0 1 :=
    (hs t ht).mono fun _ h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  obtain ⟨hl', hg'⟩ := fisher_one_log hΩ hd hT hdiff hA hB (complement hΩ hA he)
    (hb.mono fun p h => by simpa using h) (aestronglyMeasurable_const.sub hm) hs'
    (hp.mono fun _ h => sub_pos.mpr h.2) hi'
  refine ⟨ae_cylinder (p := fun x => x ∈ Icc 0 1) measurableSet_Icc hm
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hs t (Ioo_subset_Icc_self ht)),
    fun t ht => ⟨(hw.memLp_slice t ht).aestronglyMeasurable, ?_,
      (hl t ht).2.add (hl' t ht).2⟩, hg, hg'⟩
  filter_upwards [(hl t ht).1, (hl' t ht).1] with r hr hr'
  exact ⟨hr, sub_pos.mp hr'⟩

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
