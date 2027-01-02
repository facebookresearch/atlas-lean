/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.LimitEstimates

/-!
# Large-time limit of the seeded clone population

Let `f` be a nonnegative, right-continuous source on `[0, ∞)` with finite left limits at
positive times. Suppose `f(t) / (t^r exp(δt)) → x` with `x > 0`, `δ > 0`, and `r ≥ 0`.
For net clone growth `λ = b - d`, normalization by `t^r exp(δt)` when `λ < δ` and by
`t^(r+1) exp(δt)` when `λ = δ` gives the almost-sure limits `x / (δ - λ)` and `x / (r + 1)`,
respectively. When `δ < λ`, discounting by `exp(-λt)` gives a strictly positive, integrable
almost-sure limit whose mean is the integral of the discounted source.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open MathlibExt.Analysis.WeightedPrimitive
open ProbabilityTheory.PoissonFutureReward
open MeasureTheory.RightContinuousMartingale

section
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

/-- Real-valued count of type-one cells descended from a single founder. -/
private abbrev cloneCount (b d : ℝ≥0) (t : ℝ) (w : Steps 1) : ℝ :=
  cellCount (cloneRates b d) 1 1 w t
private abbrev discountedClone (b d : ℝ≥0) (t : ℝ≥0) (w : Steps 1) :=
  disc (lrate b d) t * cloneCount b d t w

private lemma clone_set_mean (b d : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) (A : Set (Steps 1)) (hA :
    MeasurableSet[historyFiltration b d origin s] A) :
    (∫ w in A, cloneCount b d t w ∂cloneLaw b d) = exp ((lrate b d) * ((t : ℝ) - s)) * ∫ w in A,
      cloneCount b d s w ∂cloneLaw b d := by
  classical
  let Q := cloneLaw b d
  have hAm := (historyFiltration b d origin).le s A hA
  have h := clone_history_weight b d origin hst (H := A.indicator (fun _ => 1))
    (measurable_const.indicator hA)
  have e (r : ℝ≥0) (w : Steps 1) : yc b d origin r w * A.indicator (fun _ => 1) w =
    A.indicator (yc b d origin r) w := by by_cases h : w ∈ A <;> simp [h]
  simp_rw [e, lintegral_indicator hAm] at h
  have k (r : ℝ≥0) : (∫ w in A, cloneCount b d r w ∂Q) =
      (∫⁻ w in A, yc b d origin r w ∂Q).toReal := by
    have he := integral_toReal (μ := Q.restrict A) (meas_yc b d origin r).aemeasurable
      (.of_forall fun _ => ENNReal.natCast_lt_top _)
    change (∫ w in A, (traj b d origin w r 1 : ℝ) ∂Q) = _
    simpa only [yc, ENNReal.toReal_natCast] using he
  rw [k t, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, ←k s]

private lemma clone_martingale (b d : ℝ≥0) : Martingale (discountedClone b d)
    (historyFiltration b d origin) (cloneLaw b d) := by
  let Q := cloneLaw b d
  have hi (t : ℝ≥0) : Integrable (discountedClone b d t) Q :=
    (single_clone_mean b d t.coe_nonneg).1.const_mul _
  have had : StronglyAdapted (historyFiltration b d origin) (discountedClone b d) := by
    intro t
    have hY := Filtration.stronglyAdapted_natural (u := trajectory b d origin)
      (fun u => (measurable_traj b d origin u).stronglyMeasurable) t
    have hN : Measurable[historyFiltration b d origin t] (fun w => traj b d origin w t 1) :=
      (measurable_pi_apply (1 : Fin 2)).comp hY.measurable
    exact ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hN).stronglyMeasurable.const_mul _
  refine ⟨had, fun s t hst => EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq
    ((historyFiltration b d origin).le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_) (had s).aestronglyMeasurable)⟩
  unfold discountedClone
  rw [integral_const_mul, integral_const_mul, clone_set_mean b d hst A hA, ←mul_assoc]
  unfold disc; rw [← exp_add]; congr 2; ring

private lemma exists_clone_limit_mean_one (b d : ℝ≥0) (hl : 0 < lrate b d) : ∃ W : Steps 1 → ℝ,
    Measurable W ∧ Integrable W (cloneLaw b d) ∧
    (∀ᵐ w ∂cloneLaw b d, Tendsto (fun t : ℝ => disc (lrate b d) t * cloneCount b d t w)
      atTop (𝓝 (W w))) ∧
      (∫ w, W w ∂cloneLaw b d) = 1 := by
  let Q := cloneLaw b d
  let l := lrate b d
  have hm := clone_martingale b d
  obtain ⟨C, hC, hbound⟩ := second_bound b d (2 * l) (by linarith only [hl]) le_rfl
  have h2 (t : ℝ≥0) : MemLp (discountedClone b d t) 2 Q :=
    (single_clone_variance b d t.coe_nonneg).1.const_mul _
  have hr : RightContinuousPaths (discountedClone b d) Q := by
    filter_upwards [clone_intervals b d] with w hw t
    have hpath : ContinuousWithinAt (fun u : ℝ => cloneCount b d u w) (Ici (t : ℝ)) t := by
      obtain ⟨v, hv, hh⟩ := hw.1 t t.coe_nonneg
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds hv)] with u hu hu'
      exact congrArg Nat.cast (hh u ⟨hu, hu'⟩).symm
    exact ((by unfold disc; fun_prop : Continuous (disc l)).comp
      NNReal.continuous_coe).continuousWithinAt.mul
      (hpath.comp NNReal.continuous_coe.continuousWithinAt (fun u hu => hu))
  have hE (t : ℝ≥0) : energy (discountedClone b d) Q t ≤ C := by
    have h := single_clone_moment b d t.coe_nonneg (fun n : ℕ => sq_nonneg (n : ℝ))
      (hasSum_sq_prob b.coe_nonneg t.coe_nonneg)
    unfold energy discountedClone; simp_rw [mul_pow]; rw [integral_const_mul, h.2]
    change disc l t ^ 2 * cloneSecond b d t ≤ C
    calc
      _ ≤ disc l t ^ 2 * (C * exp (2 * l * t)) :=
        mul_le_mul_of_nonneg_left (hbound _ t.coe_nonneg) (sq_nonneg _)
      _ = C := by
        unfold disc
        rw [← exp_nat_mul, mul_left_comm, ← exp_add]
        push_cast
        ring_nf
        simp
  obtain ⟨V, hV, hlim, hmean⟩ := exists_ae_tendsto_of_bounded_energy hm hr h2 hE
  let W := hV.aestronglyMeasurable.mk V
  have heq : V =ᵐ[Q] W := hV.aestronglyMeasurable.ae_eq_mk
  refine ⟨W, hV.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hV.congr heq, ?_, ?_⟩
  · filter_upwards [hlim, heq] with w hw he; rw [←he]; exact from_nnreal hw
  · rw [←integral_congr_ae heq]
    apply tendsto_nhds_unique hmean
    have h1 (t : ℝ≥0) : (∫ w, discountedClone b d t w ∂Q) = 1 := by
      unfold discountedClone; rw [integral_const_mul,
        (single_clone_mean b d t.coe_nonneg).2]; unfold disc; rw [← exp_add]; simp [lrate]
    exact tendsto_const_nhds.congr (fun n : ℕ => (h1 n).symm)

end

section
open MeasureTheory ProbabilityTheory Filter Set Topology Real Finset
open Domains.Biology.CancerGenomics.SequentialMutants
open scoped NNReal ENNReal

private lemma cumulative_unbounded {f : ℝ → ℝ} {r δ x : ℝ} (hi : LocallyIntervalIntegrable f) (hr :
    0 ≤ r) (hx : 0 < x) (hδ : 0 < δ) (hf : HasSourceGrowth f r δ x) :
    Tendsto (prim f) atTop atTop := by
  have hW : Tendsto (weight r δ) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using le_mul_of_one_le_left
      (exp_pos _).le (one_le_rpow ht hr)
  have hg : Tendsto f atTop atTop := (hf.pos_mul_atTop hx hW).congr' (by
    filter_upwards [hW.eventually_gt_atTop 0] with t ht using div_mul_cancel₀ _ ht.ne')
  obtain ⟨C, hC⟩ := prim_mono_const (g := fun _ => 1) (fun t _ => intervalIntegrable_const) hi
    (hg.eventually_ge_atTop 1)
  apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_add (tendsto_const_nhds (x := -C)))
  filter_upwards [hC] with t ht
  simp [prim] at ht; unfold prim; dsimp only [id_eq]; linarith

private lemma dominates_clone (f : ℝ → ℝ) (b d : ℝ≥0) (w : SeedInput) (hw :
    Tendsto (fun j => epoch j w.1) atTop atTop) (k : ℕ) (t : ℝ)
    (ht : epoch k w.1 ≤ prim f t) :
    cloneCount b d (t - seedTime f w.1 k) (w.2 k) ≤ seededClones f b d w t := by
  let g (j : ℕ) :=
    if epoch j w.1 ≤ prim f t then cloneCount b d (t - seedTime f w.1 j) (w.2 j) else 0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.eventually_gt_atTop (prim f t))
  have hsum : Summable g := summable_of_ne_finset_zero (s := range N)
    (fun j hj => ite_eq_right ((hN j (le_of_not_gt (mt Finset.mem_range.mpr hj))).not_ge))
  have hg (j : ℕ) : 0 ≤ g j := by
    unfold g cloneCount
    split_ifs <;> positivity
  have h := hsum.le_tsum k (fun j _ => hg j)
  change g k ≤ _ at h
  exact (ite_eq_left ht : g k = _).ge.trans h

/-- For a positive growing source and supercritical clones, any almost-sure limit of the
discounted population is strictly positive almost surely. -/
private lemma positive_limit {f : ℝ → ℝ} (hi : LocallyIntervalIntegrable f) {r δ x : ℝ}
    (hr : 0 ≤ r) (hx : 0 < x) (hδ : 0 < δ) (hf : HasSourceGrowth f r δ x)
    (b d : ℝ≥0) (hl : 0 < lrate b d) (V : SeedInput → ℝ)
    (hV : ∀ᵐ w ∂seedInputMeasure b d, Tendsto (fun t : ℝ => seededClones f b d w t / exp
      (lrate b d * t)) atTop (𝓝 (V w))) :
    ∀ᵐ w ∂seedInputMeasure b d, 0 < V w := by
  obtain ⟨W, hm, hint, hw, hmean⟩ := exists_clone_limit_mean_one b d hl
  let Q := cloneLaw b d; let R := seqLaw Q
  have expProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P := Measure.infinitePi fun _ : ℕ => expMeasure 1
  have mp : MeasurePreserving (Prod.snd : SeedInput → ℕ → Steps 1) (seedInputMeasure b d) R :=
    measurePreserving_snd (μ := P) (ν := R)
  have eval (k : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => Q) k
  have iind : iIndepFun (fun k (y : ℕ → Steps 1) => W (y k)) R := iIndepFun_infinitePi (fun _ => hm)
  have hll := strong_law_ae_real (fun k (y : ℕ → Steps 1) => W (y k))
    ((eval 0).hasLaw.integrable_comp hint)
    (fun _ _ hij => iind.indepFun hij) (fun k => ((eval k).hasLaw.identDistrib (eval 0).hasLaw).comp
      hm)
  have h1 : (∫ y, W (y 0) ∂R) = 1 := ((eval 0).hasLaw.integral_comp hm.aestronglyMeasurable).trans
    hmean
  rw [h1] at hll
  have hpc : ∀ᵐ y ∂R, ∃ k, 0 < W (y k) := hll.mono fun y hy => by
    by_contra! hn
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto' hy fun n => div_nonpos_of_nonpos_of_nonneg
      (sum_nonpos fun k _ => hn k) (Nat.cast_nonneg n)
    norm_num at hle
  have hall : ∀ᵐ y ∂R, ∀ k, Tendsto (fun t => disc (lrate b d) t * cloneCount b d t (y k)) atTop
    (𝓝 (W (y k))) :=
    ae_all_iff.mpr fun k => (eval k).quasiMeasurePreserving.ae hw
  filter_upwards [mp.quasiMeasurePreserving.ae hpc, mp.quasiMeasurePreserving.ae hall, hV,
    ae_locally_finite b d] with w hex hcl hlim hloc
  obtain ⟨k, hk⟩ := hex
  let τ := seedTime f w.1 k
  let l := lrate b d
  have hshift : Tendsto (fun t : ℝ => t - τ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -τ))
  have hm' := ((hcl k).comp hshift).const_mul (disc l τ)
  refine (mul_pos (exp_pos _) hk).trans_le (le_of_tendsto_of_tendsto hm' hlim ?_)
  filter_upwards [(cumulative_unbounded hi hr hx hδ hf).eventually_ge_atTop (epoch k w.1)] with t ht
  have hz := dominates_clone f b d w hloc k t ht
  change disc l τ * (disc l (t - τ) * cloneCount b d (t - τ) (w.2 k)) ≤ _
  rw [←mul_assoc, show disc l τ * disc l (t - τ) =
    disc l t by unfold disc; rw [← exp_add]; congr 1; ring]
  calc _ ≤ disc l t * seededClones f b d w t := mul_le_mul_of_nonneg_left hz (exp_pos _).le
    _ = _ := by unfold disc; rw [exp_neg, div_eq_mul_inv, mul_comm]

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

namespace WantedExt.Biology.CancerGenomics.SequentialMutantsWanted
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open Domains.Biology.CancerGenomics.SequentialMutants
open Domains.Biology.CancerGenomics.SequentialMutants.Seeded
open scoped NNReal

/-- **Large-time number of mutants seeded by a deterministic source.** Let `f` be nonnegative on
`[0, ∞)`, right-continuous at every `t ≥ 0` with a left limit at every `t > 0`, and let
`x > 0`, `δ > 0`, `r ≥ 0` with `f(t) / (t^r e^{δ t}) → x` as `t → ∞`. For clone rates `b`, `d`
with `λ = b - d`, almost surely under `seedInputMeasure b d` the population
`Z(t) = seededClones f b d ω t` satisfies `Z(t) / (t^r e^{δ t}) → x / (δ - λ)` if `λ < δ`, and
`Z(t) / (t^{r+1} e^{δ t}) → x / (r + 1)` if `λ = δ`; if `δ < λ`, there is an integrable random
variable `V` with mean `∫_0^∞ e^{-λ s} f(s) ds` such that almost surely `0 < V` and
`e^{-λ t} Z(t) → V`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1. -/
public theorem ae_tendsto_seededClones (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hfr : ∀ t, 0 ≤ t → ContinuousWithinAt f (Set.Ici t) t)
    (hfl : ∀ t, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) {x δ r : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hr : 0 ≤ r) (hlim : Tendsto (fun t => f t / (t ^ r * exp (δ * t))) atTop (𝓝 x))
    (b d : ℝ≥0) :
    ((b : ℝ) - d < δ → ∀ᵐ ω ∂seedInputMeasure b d,
        Tendsto (fun t => seededClones f b d ω t / (t ^ r * exp (δ * t))) atTop
          (𝓝 (x / (δ - ((b : ℝ) - d))))) ∧
      ((b : ℝ) - d = δ → ∀ᵐ ω ∂seedInputMeasure b d,
        Tendsto (fun t => seededClones f b d ω t / (t ^ (r + 1) * exp (δ * t))) atTop
          (𝓝 (x / (r + 1)))) ∧
      (δ < (b : ℝ) - d → ∃ V : SeedInput → ℝ,
        (∀ᵐ ω ∂seedInputMeasure b d, 0 < V ω ∧
          Tendsto (fun t => seededClones f b d ω t / exp (((b : ℝ) - d) * t)) atTop
            (𝓝 (V ω))) ∧
        Integrable V (seedInputMeasure b d) ∧
        ∫ ω, V ω ∂seedInputMeasure b d = ∫ s in Set.Ioi 0, exp (-(((b : ℝ) - d) * s)) * f s) := by
  refine ⟨slow_limit hf0 hfr hfl hr hδ hlim b d, critical_limit hf0 hfr hfl hr hδ hlim b d, ?_⟩
  intro hfit
  obtain ⟨V, hV, hi, hm⟩ := fast_limit hf0 hfr hfl hδ hlim b d hfit
  have hp := positive_limit (source_interval hfr hfl) hr hx hδ hlim b d (hδ.trans hfit) V hV
  exact ⟨V, hp.and hV, hi, hm⟩

end WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

end
