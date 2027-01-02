/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugSanctuaryBranching
import Domains.Biology.Dynamics.StochasticCRNRegeneration
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Backward equations for the drug-sanctuary generating functions

Start with a solution of the four equations in the unit cube. Its product over all cells
satisfies a linear backward equation on count vectors. Integrating this equation over the
first holding time lets us replace the product by its mean after one step. Iterate up to a
fixed number of jumps, then use non-explosion to reach the observation time.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration (measurable_ctmcShift_pi)
open MathlibExt.Probability.Process.EventJumpHold
open Domains.Biology.CancerGenomics.DrugSanctuaryBranching
open scoped NNReal ENNReal

namespace WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted

/-! ### Verification of a bounded solution on the jump chain -/

-- The integrating factor turns the backward equation into a first-step identity.
private lemma renewal_of_backward {v b : ℝ → ℝ} {q t : ℝ} (ht : 0 ≤ t)
    (hv : Continuous v) (hb : Continuous b)
    (hd : ∀ u, 0 ≤ u → HasDerivWithinAt v (q * (b u - v u)) (Ici u) u) :
    v 0 * Real.exp (-(q * t)) + q * (∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) * b (t - s)) =
      v t := by
  let w := fun u => Real.exp (-(q * (t - u)))
  have hw : Continuous w := by unfold w; fun_prop
  have h : (∫ u in (0 : ℝ)..t, q * (w u * b u)) = w t * v t - w 0 * v 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hw.mul hv).continuousOn ?_ ((continuous_const.mul (hw.mul hb)).intervalIntegrable _ _)
    intro u hu
    have hw' : HasDerivAt w (w u * q) u := by
      simpa [w] using (((hasDerivAt_id' u).const_sub t).const_mul q).neg.exp
    convert hw'.hasDerivWithinAt.mul ((hd u hu.1.le).mono Ioi_subset_Ici_self) using 1
    ring
  rw [intervalIntegral.integral_const_mul] at h
  have hrev := intervalIntegral.integral_comp_sub_left (fun u => w u * b u) t (a := 0) (b := t)
  simp only [sub_self, sub_zero, w, sub_sub_cancel] at hrev h
  rw [hrev, h, mul_zero, neg_zero, Real.exp_zero]
  ring

section Verification

variable {S : Type*} {q : S → ℝ} {V : S → ℝ → ℝ}

-- Evaluate V at the time remaining when we run out of steps. If the observation
-- time comes first, use the terminal payoff V(·, 0) instead.
private noncomputable def capped (q : S → ℝ) (V : S → ℝ → ℝ) :
    ℕ → S → ℝ → (ℕ → (S → S) × ℝ) → ℝ
  | 0, x, t, _ => V x t
  | m + 1, x, t, ω => if t < (ω 0).2 / q x then V x 0 else
      capped q V m ((ω 0).1 x) (t - (ω 0).2 / q x) (ctmcShift 1 ω)

private lemma capped_norm (hb : ∀ x t, ‖V x t‖ ≤ 1) (m : ℕ) (x : S) (t : ℝ)
    (ω : ℕ → (S → S) × ℝ) : ‖capped q V m x t ω‖ ≤ 1 := by
  induction m generalizing x t ω with
  | zero => exact hb x t
  | succ m ih =>
    rw [capped]
    split
    · exact hb x 0
    · exact ih _ _ _

private lemma capped_eq {m : ℕ} {x : S} {t : ℝ} {ω : ℕ → (S → S) × ℝ}
    (ht : 0 ≤ t) (hm : t < JumpHold.jumpTime q x ω m) :
    capped q V m x t ω = V (JumpHold.stateAt q m x t ω) 0 := by
  induction m generalizing x t ω with
  | zero => exact (not_lt_of_ge ht (by simpa [JumpHold.jumpTime] using hm)).elim
  | succ m ih =>
    rw [capped, JumpHold.stateAt]
    split
    · rfl
    · rename_i h
      rw [JumpHold.jumpTime_succ_eq] at hm
      exact ih (sub_nonneg.mpr (le_of_not_gt h)) (by linarith)

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] {K : S → PMF S}

private lemma measurable_capped (hc : ∀ x, Continuous (V x)) (m : ℕ) :
    Measurable fun p : S × ℝ × (ℕ → (S → S) × ℝ) => capped q V m p.1 p.2.1 p.2.2 := by
  induction m with
  | zero =>
    apply measurable_from_prod_countable_right
    intro x
    exact (hc x).measurable.comp measurable_fst
  | succ m ih =>
    apply measurable_from_prod_countable_right
    intro x
    simp only [capped]
    have h0 : Measurable fun p : ℝ × (ℕ → (S → S) × ℝ) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have he := h0.snd.div_const (q x)
    refine Measurable.ite (measurableSet_lt measurable_fst he) measurable_const ?_
    exact ih.comp (((measurable_pi_apply x).comp h0.fst).prodMk
      ((measurable_fst.sub he).prodMk ((measurable_ctmcShift_pi 1).comp measurable_snd)))

private lemma integral_capped (hq : ∀ x, 0 < q x) (hc : ∀ x, Continuous (V x))
    (hb : ∀ x t, ‖V x t‖ ≤ 1)
    (hd : ∀ x t, 0 ≤ t → HasDerivWithinAt (V x)
      (q x * ((∫ y, V y t ∂(K x).toMeasure) - V x t)) (Ici t) t)
    (m : ℕ) (x : S) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, capped q V m x t ω ∂JumpHold.inputMeasure K = V x t := by
  induction m generalizing x t with
  | zero => simp [capped]
  | succ m ih =>
    let H := fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
      if t < p.1.2 / q x then V x 0 else capped q V m (p.1.1 x) (t - p.1.2 / q x) p.2
    have hH : Measurable H := by
      have he : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => p.1.2 / q x :=
        measurable_fst.snd.div_const _
      refine Measurable.ite (measurableSet_lt measurable_const he) measurable_const ?_
      exact (measurable_capped (q := q) hc m).comp
        (((measurable_pi_apply x).comp measurable_fst.fst).prodMk
          ((measurable_const.sub he).prodMk measurable_snd))
    have hI : Integrable H ((JumpHold.stepMeasure K).prod (JumpHold.inputMeasure K)) := by
      refine Integrable.of_bound hH.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      unfold H
      split
      · exact hb _ _
      · exact capped_norm hb _ _ _ _
    let b := fun u => ∫ y, V y u ∂(K x).toMeasure
    have hbc : Continuous b := continuous_of_dominated (F := fun u y => V y u)
      (fun _ => (measurable_of_countable _).aestronglyMeasurable)
      (fun u => Eventually.of_forall fun y => hb y u) (integrable_const 1)
      (Eventually.of_forall hc)
    have hi := hI.integral_prod_left
    have hp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    unfold JumpHold.stepMeasure at hi
    calc
      _ = ∫ p, H p ∂(JumpHold.stepMeasure K).prod (JumpHold.inputMeasure K) := by
        rw [← JumpHold.inputMeasure_map_first, integral_map
          ((measurable_pi_apply 0).prodMk (measurable_ctmcShift_pi 1)).aemeasurable
          hH.aestronglyMeasurable]
        rfl
      _ = V x 0 * Real.exp (-(q x * t)) + q x *
          (∫ s in (0 : ℝ)..t, Real.exp (-(q x * s)) * b (t - s)) := by
        rw [integral_prod H hI, JumpHold.stepMeasure, integral_prod_symm _ hi]
        refine integral_expMeasure_renewal (hq x) ht hi.integral_prod_right ?_
        intro e _
        by_cases he : t < e / q x
        · simp [H, he]
        · simp only [H, he, ↓reduceIte, ih _ (sub_nonneg.mpr (le_of_not_gt he))]
          have hm := integral_map (μ := Measure.infinitePi fun y => (K y).toMeasure)
            (measurable_pi_apply x).aemeasurable
            (measurable_of_countable (fun y => V y (t - e / q x))).aestronglyMeasurable
          rw [Measure.infinitePi_map_eval] at hm
          exact hm.symm
      _ = V x t := renewal_of_backward ht (hc x) hbc (hd x)

private lemma integral_terminal (hq : ∀ x, 0 < q x) (hc : ∀ x, Continuous (V x))
    (hb : ∀ x t, ‖V x t‖ ≤ 1)
    (hd : ∀ x t, 0 ≤ t → HasDerivWithinAt (V x)
      (q x * ((∫ y, V y t ∂(K x).toMeasure) - V x t)) (Ici t) t)
    (x : S) (hne : ∀ᵐ ω ∂JumpHold.inputMeasure K, Tendsto (JumpHold.jumpTime q x ω) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, V (JumpHold.path q x ω t) 0 ∂JumpHold.inputMeasure K = V x t := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := JumpHold.inputMeasure K)
    (F := fun m => capped q V m x t) (f := fun ω => V (JumpHold.path q x ω t) 0) (fun _ => 1)
    (fun m => ((measurable_capped hc m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (integrable_const 1) (fun m => Eventually.of_forall (capped_norm hb m x t)) (by
      filter_upwards [hne] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually_gt_atTop t] with m hm
      rw [capped_eq ht hm, JumpHold.stateAt_eq_path ht hm])
  simp_rw [integral_capped hq hc hb hd _ x ht] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Verification

/-! ### Linear growth of the event rates -/

private abbrev Counts := CellType → ℕ

private lemma nonexplosion {P : Params} (hP : P.IsValid) (n₀ : Counts) :
    ∀ᵐ ω ∂stepLaw P hP, Tendsto (JumpHold.jumpTime (holdRate (eventRate P)) n₀ ω) atTop atTop := by
  let V := fun n : Counts => (∑ k, (n k : ℝ≥0)) + 1
  let c := totalRate (eventRate P) 1 + 1
  have htot : 0 ≤ totalRate (eventRate P) 1 := Fintype.sum_nonneg fun e => eventRate_nonneg hP e 1
  have hc : 0 ≤ c := add_nonneg htot zero_le_one
  have hq := holdRate_pos _ (eventRate_nonneg hP)
  have hle (n : Counts) : holdRate (eventRate P) n ≤ c * (V n : ℝ) := by
    have hv : (1 : ℝ) ≤ V n := NNReal.one_le_coe.mpr (le_add_of_nonneg_left zero_le)
    have hrate : totalRate (eventRate P) n ≤ totalRate (eventRate P) 1 * (V n : ℝ) := by
      rw [totalRate, totalRate, Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      have hk : (n e.1 : ℝ≥0) ≤ V n := le_trans
        (Finset.single_le_sum (f := fun k => (n k : ℝ≥0)) (fun _ _ => zero_le) (Finset.mem_univ _))
        (le_add_of_nonneg_right zero_le_one)
      rw [show eventRate P e n = eventRate P e 1 * (n e.1 : ℝ) by simp [eventRate, mul_comm]]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (eventRate_nonneg hP e 1)
    unfold holdRate c
    split
    · exact one_le_mul_of_one_le_of_one_le (by linarith) hv
    · exact hrate.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := V) hq hc ?_ ?_ n₀
  · intro n
    -- Each event adds at most one cell, including migration from an empty type.
    have hadd (k : CellType) : V (n + Pi.single k 1) = V n + 1 := by
      simp [V, Pi.single_apply, Finset.sum_add_distrib]
    have hmono : Monotone V := by
      intro a b hab
      exact add_le_add_left (Finset.sum_le_sum fun k _ => Nat.cast_le.mpr (hab k)) _
    have hstep (e : CellType × Fin 4) : V (successor e n) ≤ V n + 1 := by
      unfold successor
      split_ifs
      · exact (hmono tsub_le_self).trans (le_add_of_nonneg_right zero_le_one)
      · exact (hadd _).le
      · exact (hadd _).le
      · exact (hmono (add_le_add_left tsub_le_self _)).trans (hadd _).le
    let K := jumpPMF (eventRate P) successor (eventRate_nonneg hP) n
    have hs : ∀ᵐ y ∂K.toMeasure, V y ≤ V n + 1 := by
      rw [ae_iff_prob_eq_one (measurable_of_countable _),
        PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete]
      unfold K jumpPMF
      split
      · rw [PMF.support_pure, singleton_subset_iff]
        exact le_add_of_nonneg_right zero_le_one
      · rw [PMF.support_map]
        rintro _ ⟨e, _, rfl⟩
        exact hstep e
    have hi : (∫⁻ y, (V y : ℝ≥0∞) ∂K.toMeasure) ≤ ↑(V n + 1) := by
      calc
        _ ≤ ∫⁻ _y, (↑(V n + 1) : ℝ≥0∞) ∂K.toMeasure :=
          lintegral_mono_ae (hs.mono fun _ hy => ENNReal.coe_le_coe.mpr hy)
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    refine (mul_le_mul_right hi _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (hq n).le, ← ENNReal.ofReal_mul (add_nonneg (hq n).le hc)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    linarith [hle n]
  · intro m
    exact ⟨c * m, fun n hn => (hle n).trans (mul_le_mul_of_nonneg_left hn.le hc)⟩

/-! ### The count-vector generator -/

private lemma jump_generator {P : Params} (hP : P.IsValid) (n : Counts) (g : Counts → ℝ) :
    holdRate (eventRate P) n *
        ((∫ y, g y ∂(jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure) - g n) =
      ∑ e, eventRate P e n * (g (successor e n) - g n) := by
  by_cases hz : totalRate (eventRate P) n = 0
  · have he := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun e _ => eventRate_nonneg hP e n)).mp hz
    rw [jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ hz, PMF.toMeasure_pure, integral_dirac,
      sub_self, mul_zero]
    exact (Finset.sum_eq_zero fun e h => by rw [he e h, zero_mul]).symm
  have hm : Measurable (fun e => successor e n) := measurable_of_countable _
  have ht : 0 ≤ totalRate (eventRate P) n := Fintype.sum_nonneg fun e => eventRate_nonneg hP e n
  rw [holdRate_eq_totalRate_of_totalRate_ne_zero _ _ hz, jumpPMF, dite_eq_right hz,
    ← PMF.toMeasure_map _ _ hm, integral_map hm.aemeasurable
      (measurable_of_countable g).aestronglyMeasurable, PMF.integral_eq_sum, mul_sub,
    Finset.mul_sum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eventPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (eventRate_nonneg hP e n) ht), smul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ hz]

-- Group by the type of the acting cell. Removing one copy of that type avoids
-- division by a generating function, which may vanish on the boundary of the cube.
private lemma events_of_type (P : Params) (n : Counts) (y : CellType → ℝ) (k : CellType) :
    (∑ i : Fin 4, eventRate P (k, i) n *
      ((∏ j, y j ^ successor (k, i) n j) - ∏ j, y j ^ n j)) =
    (∏ j ∈ Finset.univ.erase k, y j ^ n j) *
      ((n k : ℝ) * y k ^ (n k - 1) * backwardField P y k) := by
  by_cases hk : n k = 0
  · simp [eventRate, hk]
  let W := fun m : Counts => ∏ j, y j ^ m j
  have hadd (m : Counts) (i : CellType) : W (m + Pi.single i 1) = W m * y i := by
    simp only [W, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    simp [Pi.single_apply, pow_ite]
  have hsub : W (n - Pi.single k 1) = (∏ j ∈ Finset.univ.erase k, y j ^ n j) * y k ^ (n k - 1) := by
    unfold W
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, tsub_zero]
  have hn : W n = W (n - Pi.single k 1) * y k := by
    rw [← hadd, tsub_add_cancel_of_le]
    intro i
    by_cases hi : i = k
    · simpa [hi] using Nat.one_le_iff_ne_zero.mpr hk
    · simp [Pi.single_eq_of_ne hi]
  change (∑ i : Fin 4, eventRate P (k, i) n * (W (successor (k, i) n) - W n)) = _
  rw [Fin.sum_univ_four]
  norm_num only [eventRate, successor, Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    hadd, hn, hsub, backwardField]
  ring

private lemma product_backward {P : Params} (hP : P.IsValid) {F : ℝ → CellType → ℝ}
    {t : ℝ} (hd : HasDerivWithinAt F (backwardField P (F t)) (Ici t) t) (n : Counts) :
    HasDerivWithinAt (fun u => ∏ k, F u k ^ n k)
      (holdRate (eventRate P) n *
        ((∫ y, ∏ k, F t k ^ y k
          ∂(jumpPMF (eventRate P) successor (eventRate_nonneg hP) n).toMeasure)
          - ∏ k, F t k ^ n k)) (Ici t) t := by
  rw [jump_generator hP n (fun m => ∏ k, F t k ^ m k), Fintype.sum_prod_type]
  simp_rw [events_of_type]
  exact HasDerivWithinAt.fun_finsetProd (f := fun k u => F u k ^ n k)
    (fun k _ => (hasDerivWithinAt_pi.mp hd k).fun_pow (n k))

/-- **Backward equations of the drug-sanctuary branching process.** For parameters in the
ranges of `Params.IsValid` (`β_j, α_j ≥ 0`, `D_j ≥ 0` with `D_0 < D_1`, `IC₅₀ > 0`, `ρ > 1`,
`m > 0`, `0 ≤ s < 1`, `v ≥ 0`, `0 ≤ u ≤ 1`) and dummy variables `x ∈ [0, 1]⁴`, the generating
functions `t ↦ (F_k(X; t))_k` of the lineages of one cell solve the backward equations from `x`
on `[0, ∞)`: they equal `x` at `t = 0`, are continuous on `[0, ∞)` and have right derivative
`backwardField P (F t)` at every `t ≥ 0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach", Eq. (4) and the initial
condition `F_{ij}(X; 0) = x_{ij}`; S1 Text, section "Analysis", Eqs. (2)-(4). -/
public theorem isBackwardSolution_generatingFunction (P : Params) (hP : P.IsValid)
    (x : CellType → ℝ) (hx : x ∈ Icc 0 1) :
    IsBackwardSolution P x (fun t k => generatingFunction P hP x k t) := by
  obtain ⟨F, hF, hbox⟩ := exists_isBackwardSolution hP hx
  -- Extend by the initial value for negative times to get a global bound.
  let G := fun t : ℝ => F (max 0 t)
  have hG : Continuous G := hF.2.1.comp_continuous (continuous_const.max continuous_id)
    (fun t => le_max_left 0 t)
  have hGF : EqOn G F (Ici 0) := fun t ht => by simp [G, max_eq_right (mem_Ici.mp ht)]
  let V := fun (n : Counts) (t : ℝ) => ∏ k, G t k ^ n k
  have hc (n : Counts) : Continuous (V n) := by unfold V; fun_prop
  have hb (n : Counts) (t : ℝ) : ‖V n t‖ ≤ 1 := by
    have hy : G t ∈ Icc 0 1 := hbox _ (le_max_left 0 t)
    have hp (k : CellType) : 0 ≤ G t k ^ n k := pow_nonneg (hy.1 k) _
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => hp k)]
    exact Finset.prod_le_one₀ (fun k _ => hp k) (fun k _ => pow_le_one₀ (hy.1 k) (hy.2 k))
  have heq : EqOn (fun t k => generatingFunction P hP x k t) F (Ici 0) := by
    intro t ht
    funext k
    have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt G (backwardField P (G u)) (Ici u) u := by
      rw [hGF hu]
      exact (hF.2.2 u hu).congr (fun v hv => hGF (hu.trans hv)) (hGF hu)
    have h := integral_terminal (holdRate_pos _ (eventRate_nonneg hP)) hc hb
      (fun n u hu => product_backward hP (hd u hu) n) (Pi.single k 1) (nonexplosion hP _) ht
    have h0 : G 0 = x := (hGF le_rfl).trans hF.1
    unfold V at h
    rw [hGF ht] at h
    simp only [h0] at h
    simpa [Pi.single_apply, pow_ite, generatingFunction, populationGF, population, stepLaw] using h
  refine ⟨heq le_rfl |>.trans hF.1, hF.2.1.congr heq, fun t ht => ?_⟩
  rw [heq ht]
  exact (hF.2.2 t ht).congr (fun u hu => heq ((mem_Ici.mp ht).trans hu)) (heq ht)

end WantedExt.Biology.CancerGenomics.DrugSanctuaryBranchingWanted
