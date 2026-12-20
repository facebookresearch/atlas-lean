/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching
import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Branching property for the drug-sanctuary process

Start with a solution `F` of the four backward equations in the unit cube. The product
`Φ(n,t) = ∏ k, F t k ^ n k` solves the linear backward equation on counts. Integrating that
equation gives the first-step identity, including the fictitious jump at zero total rate.
Iterate it for a finite number of jumps, using `Φ` for the remaining horizon. The total rate
plus one is a Lyapunov function, so almost surely these approximations eventually equal the
path payoff. This identifies `Φ` with the population generating function, in particular for
each one-cell initial condition.
-/

noncomputable section

namespace WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

open Domains.Biology.CancerGenomics.DrugSanctuaryBranching
open MathlibExt.Probability.Process MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal ENNReal

/-! ### First-step identity and its iteration -/

private lemma renewal_of_deriv {u v : ℝ → ℝ} {q t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0))
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt u (q * (v s - u s)) (Ici s) s) :
    u 0 * Real.exp (-(q * t)) + q * ∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) * v (t - s) =
      u t := by
  let w := fun s => Real.exp (-(q * (t - s)))
  have hw : Continuous w := by unfold w; fun_prop
  have hdw (s : ℝ) : HasDerivAt w (w s * q) s := by
    have h := (((hasDerivAt_id' s).const_sub t).const_mul q).neg.exp
    simpa [w] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := w * u)
    (f' := fun s => q * (w s * v s)) ht
    (hw.continuousOn.mul (hu.mono Icc_subset_Ici_self)) (fun s hs => by
      convert ((hdw s).hasDerivWithinAt.mul ((hd s hs.1.le).mono Ioi_subset_Ici_self)) using 1
      ring) (ContinuousOn.intervalIntegrable_of_Icc ht
        (continuousOn_const.mul (hw.continuousOn.mul (hv.mono Icc_subset_Ici_self))))
  rw [intervalIntegral.integral_const_mul] at h
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun s => w s * v s) t
  simp only [w, sub_sub_cancel, sub_self, sub_zero] at hsub
  simp only [Pi.mul_apply, w, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] at h
  rw [hsub, h]
  ring

section Iteration

variable {S : Type*} {q : S → ℝ} {φ : S → ℝ → ℝ}

-- If the jump budget runs out, use the candidate value at the remaining time.
private def stoppedPayoff (q : S → ℝ) (φ : S → ℝ → ℝ) :
    ℕ → S → ℝ → (ℕ → (S → S) × ℝ) → ℝ
  | 0, x, t, _ => φ x (max t 0)
  | m + 1, x, t, ω => if t < (ω 0).2 / q x then φ x 0
      else stoppedPayoff q φ m ((ω 0).1 x) (t - (ω 0).2 / q x) (ctmcShift 1 ω)

private lemma stoppedPayoff_eq (m : ℕ) (x : S) (t : ℝ) (ω : ℕ → (S → S) × ℝ)
    (hlt : t < JumpHold.jumpTime q x ω m) :
    stoppedPayoff q φ m x t ω = φ (JumpHold.stateAt q m x t ω) 0 := by
  induction m generalizing x t ω with
  | zero =>
    simp only [JumpHold.jumpTime, Finset.range_zero, Finset.sum_empty] at hlt
    simp [stoppedPayoff, max_eq_right hlt.le, JumpHold.stateAt]
  | succ m ih =>
    rw [JumpHold.jumpTime_succ_eq] at hlt
    simp only [stoppedPayoff, JumpHold.stateAt]
    split_ifs
    · rfl
    · exact ih _ _ _ (by linarith)

private lemma norm_stoppedPayoff (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (m : ℕ) (x : S) (t : ℝ) (ω : ℕ → (S → S) × ℝ) : ‖stoppedPayoff q φ m x t ω‖ ≤ 1 := by
  induction m generalizing x t ω with
  | zero => exact hb _ _ (le_max_right _ _)
  | succ m ih =>
    rw [stoppedPayoff]
    split_ifs
    · exact hb _ _ le_rfl
    · exact ih _ _ _

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma measurable_stoppedPayoff (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (m : ℕ) :
    Measurable fun z : S × ℝ × (ℕ → (S → S) × ℝ) => stoppedPayoff q φ m z.1 z.2.1 z.2.2 := by
  induction m with
  | zero =>
    refine measurable_from_prod_countable_right fun x => ?_
    have h : Continuous fun t : ℝ => φ x (max t 0) :=
      (hc x).comp_continuous (continuous_id'.max continuous_const) (fun _ => le_max_right _ _)
    exact h.measurable.comp measurable_fst
  | succ m ih =>
    refine measurable_from_prod_countable_right fun x => ?_
    have hz : Measurable fun p : ℝ × (ℕ → (S → S) × ℝ) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have he := hz.snd.div_const (q x)
    have hsh : Measurable (ctmcShift (ι := S) 1) :=
      Measurable.of_eval fun k => measurable_pi_apply (1 + k)
    simp only [stoppedPayoff]
    exact Measurable.ite (measurableSet_lt measurable_fst he) measurable_const
      (ih.comp (((measurable_pi_apply x).comp hz.fst).prodMk
        ((measurable_fst.sub he).prodMk (hsh.comp measurable_snd))))

private lemma integral_stoppedPayoff {K : S → PMF S} (hq : ∀ x, 0 < q x)
    (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (hr : ∀ x t, 0 ≤ t → φ x 0 * Real.exp (-(q x * t)) + q x *
      ∫ s in (0 : ℝ)..t, Real.exp (-(q x * s)) * (∫ y, φ y (t - s) ∂(K x).toMeasure) = φ x t)
    (m : ℕ) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, stoppedPayoff q φ m x t ω ∂JumpHold.inputMeasure K) = φ x t := by
  induction m generalizing x t with
  | zero => simp [stoppedPayoff, max_eq_left ht]
  | succ m ih =>
    let G := fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
      if t < p.1.2 / q x then φ x 0 else stoppedPayoff q φ m (p.1.1 x) (t - p.1.2 / q x) p.2
    have hm : Measurable G := by
      have he : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => p.1.2 / q x :=
        measurable_fst.snd.div_const _
      exact Measurable.ite (measurableSet_lt measurable_const he) measurable_const
        ((measurable_stoppedPayoff (q := q) hc m).comp
          (((measurable_pi_apply x).comp measurable_fst.fst).prodMk
            ((measurable_const.sub he).prodMk measurable_snd)))
    have hi : Integrable G ((JumpHold.stepMeasure K).prod (JumpHold.inputMeasure K)) := by
      refine .of_bound hm.aestronglyMeasurable 1 (.of_forall fun p => ?_)
      unfold G
      split_ifs
      · exact hb _ _ le_rfl
      · exact norm_stoppedPayoff hb _ _ _ _
    have hm' : Measurable fun ω : ℕ → (S → S) × ℝ => (ω 0, ctmcShift 1 ω) :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
    have := isProbabilityMeasure_expMeasure (r := 1) one_pos
    have hstep := hi.integral_prod_left
    rw [JumpHold.stepMeasure] at hstep
    change (∫ ω, G (ω 0, ctmcShift 1 ω) ∂JumpHold.inputMeasure K) = _
    rw [← integral_map hm'.aemeasurable hm.aestronglyMeasurable, JumpHold.inputMeasure_map_first,
      integral_prod _ hi, JumpHold.stepMeasure, integral_prod_symm _ hstep, ← hr x t ht]
    refine integral_expMeasure_renewal (f := fun s => ∫ y, φ y s ∂(K x).toMeasure)
      (hq x) ht hstep.integral_prod_right fun e _ => ?_
    by_cases he : t < e / q x
    · simp [G, he]
    · have hs := sub_nonneg.mpr (not_lt.mp he)
      simp only [G, he, ↓reduceIte, ih _ _ hs]
      rw [← Measure.infinitePi_map_eval (fun y => (K y).toMeasure) x,
        integral_map (measurable_pi_apply x).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]

private lemma integral_path_of_backward {K : S → PMF S} (hq : ∀ x, 0 < q x)
    (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (hm : ∀ x, ContinuousOn (fun t => ∫ y, φ y t ∂(K x).toMeasure) (Ici 0))
    (hd : ∀ x t, 0 ≤ t → HasDerivWithinAt (φ x)
      (q x * ((∫ y, φ y t ∂(K x).toMeasure) - φ x t)) (Ici t) t)
    (x : S) {t : ℝ} (ht : 0 ≤ t)
    (hne : ∀ᵐ ω ∂JumpHold.inputMeasure K, Tendsto (JumpHold.jumpTime q x ω) atTop atTop) :
    (∫ ω, φ (JumpHold.path q x ω t) 0 ∂JumpHold.inputMeasure K) = φ x t := by
  have hint := integral_stoppedPayoff (K := K) hq hc hb
    (fun z _ hs => renewal_of_deriv hs (hc z) (hm z) (hd z))
  have hlim := tendsto_integral_of_dominated_convergence (μ := JumpHold.inputMeasure K)
    (F := fun m => stoppedPayoff q φ m x t) (f := fun ω => φ (JumpHold.path q x ω t) 0)
    (fun _ => 1) (fun m => ((measurable_stoppedPayoff (q := q) hc m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (integrable_const _) (fun m => .of_forall fun ω => norm_stoppedPayoff hb m x t ω) (by
      filter_upwards [hne] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually_gt_atTop t] with m hm'
      rw [stoppedPayoff_eq m x t ω hm', JumpHold.stateAt_eq_path ht hm'])
  exact tendsto_nhds_unique hlim (by simpa only [fun m => hint m x t ht] using
    (tendsto_const_nhds (x := φ x t) (f := atTop (α := ℕ))))

end Iteration

/-! ### The one-step law and non-explosion -/

open EventJumpHold

private abbrev Counts := CellType → ℕ

variable {P : Params} {x : CellType → ℝ} {F : ℝ → CellType → ℝ}

private lemma jump_mean (hP : P.IsValid) (n : Counts) (f : Counts → ℝ) :
    holdRate (eventRate P) n *
      ((∫ y, f y ∂(jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure) - f n) =
      ∑ e, eventRate P e n * (f (successor e n) - f n) := by
  by_cases h : totalRate (eventRate P) n = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun e _ => eventRate_nonneg hP e n)).mp h
    simp [jumpPMF, h, PMF.toMeasure_pure, fun e => hz e (Finset.mem_univ e)]
  · have hm : Measurable (fun e => successor e n) := measurable_of_countable _
    rw [jumpPMF, dite_eq_right h, ← PMF.toMeasure_map _ _ hm,
      integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      PMF.integral_eq_sum, holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h, mul_sub,
      Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnn : 0 ≤ totalRate (eventRate P) n := Fintype.sum_nonneg fun i => eventRate_nonneg hP i n
    rw [eventPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal
      (div_nonneg (eventRate_nonneg hP e n) hnn), smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ h]

-- Every event adds at most one cell in each coordinate. Hence the increase in the total
-- rate is bounded by the total rate of the vector of ones, independently of the counts.
private lemma ae_jumpTime_population (hP : P.IsValid) (n : Counts) :
    ∀ᵐ ω ∂stepLaw P hP, Tendsto (JumpHold.jumpTime (holdRate (eventRate P)) n ω) atTop atTop := by
  let r := totalRate (eventRate P)
  have hr (y : Counts) : 0 ≤ r y := Fintype.sum_nonneg fun e => eventRate_nonneg hP e y
  let V : Counts → ℝ≥0 := fun y => ⟨r y + 1, by linarith [hr y]⟩
  have hq (y : Counts) : holdRate (eventRate P) y ≤ (V y : ℝ) := by
    change _ ≤ r y + 1
    unfold holdRate
    split_ifs
    · linarith [hr y]
    · exact le_add_of_nonneg_right zero_le_one
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := V)
    (holdRate_pos _ (eventRate_nonneg hP)) (hr 1) ?_ ?_ n
  · intro y
    let K := jumpPMF (eventRate P) successor (eventRate_nonneg hP) y
    have hs : ∀ᵐ z ∂K.toMeasure, z ∈ K.support := by
      rw [← K.restrict_toMeasure_support]
      exact ae_restrict_mem K.support_countable.measurableSet
    have hb : ∫⁻ z, (V z : ℝ≥0∞) ∂K.toMeasure ≤ ENNReal.ofReal ((V y : ℝ) + r 1) := by
      refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((V y : ℝ) + r 1)) ?_)
        (by simp)
      filter_upwards [hs] with z hz
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      change r z + 1 ≤ r y + 1 + r 1
      have hzy : z ≤ y + 1 := by
        unfold K jumpPMF at hz
        split_ifs at hz
        · simp only [PMF.support_pure, mem_singleton_iff] at hz
          subst z
          exact le_self_add
        · obtain ⟨e, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
          intro i
          simp only [successor, Pi.add_apply, Pi.one_apply]
          split_ifs <;> simp [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> split_ifs <;> omega
      suffices r z ≤ r y + r 1 by linarith
      unfold r totalRate
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have he (w : Counts) : eventRate P e w = (w e.1 : ℝ) * eventRate P e 1 := by
        simp [eventRate]
      rw [he z, he y, ← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show z e.1 ≤ y e.1 + 1 from hzy _))
        (eventRate_nonneg hP _ _)
    have hp := (holdRate_pos _ (eventRate_nonneg hP) y).le
    refine (mul_le_mul_right hb _).trans ?_
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (add_nonneg hp (hr 1))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right (hq y) (hr 1)])
  · exact fun m => ⟨m, fun y hy => (hq y).trans (by exact_mod_cast hy.le)⟩

/-! ### Lifting the four equations to the count space -/

private def weight (z : CellType → ℝ) (n : Counts) : ℝ := ∏ i, z i ^ n i

private lemma weight_add_cell (z : CellType → ℝ) (n : Counts) (k : CellType) :
    weight z (n + Pi.single k 1) = weight z n * z k := by
  simp only [weight, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  simp [Pi.single_apply, pow_ite]

-- Factor out the contribution of all but the acting cell, without dividing by `z k`:
-- zeros among the dummy variables are allowed.
private lemma contribution (P : Params) (z : CellType → ℝ) (n : Counts) (k : CellType) :
    (∑ i : Fin 4, eventRate P (k, i) n * (weight z (successor (k, i) n) - weight z n)) =
      (∏ j ∈ Finset.univ.erase k, z j ^ n j) *
        ((n k : ℝ) * z k ^ (n k - 1) * backwardField P z k) := by
  by_cases hk : n k = 0
  · simp [eventRate, hk]
  have hle : Pi.single k 1 ≤ n := by
    intro j
    by_cases hj : j = k
    · subst j; simpa using Nat.one_le_iff_ne_zero.mpr hk
    · simp [hj]
  have hsplit : weight z n = weight z (n - Pi.single k 1) * z k := by
    rw [← weight_add_cell]
    exact congrArg (weight z) (funext fun j => (Nat.sub_add_cancel (hle j)).symm)
  have hrest : weight z (n - Pi.single k 1) =
      (∏ j ∈ Finset.univ.erase k, z j ^ n j) * z k ^ (n k - 1) := by
    unfold weight
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    · simp
  rw [Fin.sum_univ_four]
  norm_num only [eventRate, successor, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  simp only [weight_add_cell, hsplit, hrest, backwardField]
  ring

private lemma weight_backward (hP : P.IsValid) (hF : IsBackwardSolution P x F)
    (n : Counts) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t => weight (F t) n)
      (holdRate (eventRate P) n * ((∫ y, weight (F s) y
        ∂(jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure) - weight (F s) n))
      (Ici s) s := by
  rw [jump_mean hP n (weight (F s)), Fintype.sum_prod_type]
  simp only [contribution]
  simpa only [weight, smul_eq_mul] using HasDerivWithinAt.fun_finsetProd
    (u := Finset.univ) (f := fun k t => F t k ^ n k)
    (f' := fun k => (n k : ℝ) * F s k ^ (n k - 1) * backwardField P (F s) k)
    (fun k _ => (hasDerivWithinAt_pi.mp (hF.2.2 s hs) k).fun_pow (n k))

private lemma populationGF_weight (hP : P.IsValid) (hF : IsBackwardSolution P x F)
    (hbox : ∀ t ∈ Ici (0 : ℝ), F t ∈ Icc 0 1) (n : Counts) {t : ℝ} (ht : 0 ≤ t) :
    populationGF P hP x n t = weight (F t) n := by
  let φ := fun (y : Counts) (s : ℝ) => weight (F s) y
  have hc (y : Counts) : ContinuousOn (φ y) (Ici 0) := by
    unfold φ weight
    exact continuousOn_finsetProd _ fun k _ => (continuousOn_pi.mp hF.2.1 k).pow _
  have hb (y : Counts) (s : ℝ) (hs : 0 ≤ s) : ‖φ y s‖ ≤ 1 := by
    have h0 (k : CellType) : 0 ≤ F s k := (hbox s hs).1 k
    have h1 (k : CellType) : F s k ≤ 1 := (hbox s hs).2 k
    unfold φ weight
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun k _ => pow_nonneg (h0 k) _))]
    exact Finset.prod_le_one₀ (fun k _ => pow_nonneg (h0 k) _)
      (fun k _ => pow_le_one₀ (h0 k) (h1 k))
  let K := jumpPMF (eventRate P) successor (eventRate_nonneg hP)
  have hm (y : Counts) : ContinuousOn (fun s => ∫ z, φ z s ∂(K y).toMeasure) (Ici 0) := by
    have hq := holdRate_pos _ (eventRate_nonneg hP) y
    have he : (fun s => ∫ z, φ z s ∂(K y).toMeasure) = fun s =>
        (∑ e, eventRate P e y * (φ (successor e y) s - φ y s)) / holdRate (eventRate P) y +
          φ y s := by
      funext s
      rw [← jump_mean hP y (fun z => φ z s), mul_div_cancel_left₀ _ hq.ne', sub_add_cancel]
    rw [he]
    exact ((continuousOn_finsetSum _ fun e _ =>
      continuousOn_const.mul ((hc (successor e y)).sub (hc y))).div_const _).add (hc y)
  have h := integral_path_of_backward (holdRate_pos _ (eventRate_nonneg hP)) hc hb hm
    (weight_backward hP hF) n ht (ae_jumpTime_population hP n)
  simp only [φ, hF.1] at h
  exact h

/-- **Branching property of the drug-sanctuary model.** For parameters in the ranges of
`Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`, `m > 0`,
`0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`), dummy variables `x ∈ [0, 1]⁴`, initial counts `n₀` and a
time `t ≥ 0`, the generating function of the population started from `n₀` is the product
`∏_k F_k(X; t) ^ n₀_k` of the generating functions of the lineages of one cell.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" and "Generating function approach"; S1 Text,
section "Analysis", Eq. (6). -/
public theorem populationGF_eq_prod (P : Params) (hP : P.IsValid) (x : CellType → ℝ)
    (hx : x ∈ Icc 0 1) (n₀ : CellType → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    populationGF P hP x n₀ t = ∏ k, generatingFunction P hP x k t ^ n₀ k := by
  obtain ⟨F, hF, hbox⟩ := exists_isBackwardSolution hP hx
  have hcell (k : CellType) : generatingFunction P hP x k t = F t k := by
    rw [generatingFunction, populationGF_weight hP hF hbox _ ht]
    simp [weight, Pi.single_apply, pow_ite]
  simp only [hcell]
  exact populationGF_weight hP hF hbox _ ht

end WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted
