/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TypeGraphHittingTime
import Domains.Biology.Dynamics.StochasticCRNNonExplosion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.Analysis.ODE.ExponentialRenewal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# The centred first target arrival on a type graph

On a finite acyclic type graph with distinct root and target, positive root fitness and strictly
lower fitness at every intermediate type, start from `z` root cells. If the target seeding rates
tend to zero with positive total target weight at every index, the centred hitting-time tail
converges to `hittingLimit` at each real offset.

## References

* [M. D. Nicholson and T. Antal, *Competing evolutionary paths in growing populations with
  applications to multidrug resistance* (Theorem 1, equation (4))][nicholsonAntal2019].
-/

namespace WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted

-- The one-step integration and its iteration adapt the corresponding helpers in
-- DrugSanctuaryBranchingPopulationGFEqProd, with killing at the first target hit.
namespace Horizon

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

section Iteration

variable {S : Type*} {q : S → ℝ} {φ : S → ℝ → ℝ} {A : Set S}

-- If the jump budget runs out, use the candidate value at the remaining time.
open scoped Classical in
private noncomputable def stoppedPayoff (A : Set S) (q : S → ℝ) (φ : S → ℝ → ℝ) :
    ℕ → S → ℝ → (ℕ → (S → S) × ℝ) → ℝ
  | 0, x, t, _ => φ x (max t 0)
  | m + 1, x, t, ω => if x ∈ A then 0 else if t < (ω 0).2 / q x then φ x 0
      else stoppedPayoff A q φ m ((ω 0).1 x) (t - (ω 0).2 / q x) (ctmcShift 1 ω)

private lemma norm_stoppedPayoff (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (m : ℕ) (x : S) (t : ℝ) (ω : ℕ → (S → S) × ℝ) : ‖stoppedPayoff A q φ m x t ω‖ ≤ 1 := by
  induction m generalizing x t ω with
  | zero => exact hb _ _ (le_max_right _ _)
  | succ m ih =>
    rw [stoppedPayoff]
    split_ifs
    · simp
    · exact hb _ _ le_rfl
    · exact ih _ _ _

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma measurable_stoppedPayoff (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (m : ℕ) :
    Measurable fun z : S × ℝ × (ℕ → (S → S) × ℝ) => stoppedPayoff A q φ m z.1 z.2.1 z.2.2 := by
  induction m with
  | zero =>
    refine measurable_from_prod_countable_right fun x => ?_
    have h : Continuous fun t : ℝ => φ x (max t 0) :=
      (hc x).comp_continuous (continuous_id'.max continuous_const) (fun _ => le_max_right _ _)
    exact h.measurable.comp measurable_fst
  | succ m ih =>
    refine measurable_from_prod_countable_right fun x => ?_
    classical
    by_cases hx : x ∈ A
    · simp only [stoppedPayoff, hx, ↓reduceIte]; exact measurable_const
    have hz : Measurable fun p : ℝ × (ℕ → (S → S) × ℝ) => p.2 0 :=
      (measurable_pi_apply 0).comp measurable_snd
    have he := hz.snd.div_const (q x)
    have hsh : Measurable (ctmcShift (ι := S) 1) :=
      Measurable.of_eval fun k => measurable_pi_apply (1 + k)
    simp only [stoppedPayoff, hx, ↓reduceIte]
    exact Measurable.ite (measurableSet_lt measurable_fst he) measurable_const
      (ih.comp (((measurable_pi_apply x).comp hz.fst).prodMk
        ((measurable_fst.sub he).prodMk (hsh.comp measurable_snd))))

private lemma integral_stoppedPayoff {K : S → PMF S} (hq : ∀ x, 0 < q x)
    (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (hdead : ∀ x ∈ A, ∀ t ≥ 0, φ x t = 0)
    (hr : ∀ x ∉ A, ∀ t, 0 ≤ t → φ x 0 * Real.exp (-(q x * t)) + q x *
      ∫ s in (0 : ℝ)..t, Real.exp (-(q x * s)) * (∫ y, φ y (t - s) ∂(K x).toMeasure) = φ x t)
    (m : ℕ) (x : S) (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, stoppedPayoff A q φ m x t ω ∂JumpHold.inputMeasure K) = φ x t := by
  induction m generalizing x t with
  | zero => simp [stoppedPayoff, max_eq_left ht]
  | succ m ih =>
    classical
    by_cases hx : x ∈ A
    · simp [stoppedPayoff, hx, hdead x hx t ht]
    let G := fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
      if t < p.1.2 / q x then φ x 0 else stoppedPayoff A q φ m (p.1.1 x) (t - p.1.2 / q x) p.2
    have hm : Measurable G := by
      have he : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => p.1.2 / q x :=
        measurable_fst.snd.div_const _
      exact Measurable.ite (measurableSet_lt measurable_const he) measurable_const
        ((measurable_stoppedPayoff (A := A) (q := q) hc m).comp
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
    have hExpProb := isProbabilityMeasure_expMeasure (r := 1) one_pos
    have hstep := hi.integral_prod_left
    rw [JumpHold.stepMeasure] at hstep
    simp only [stoppedPayoff, hx, ↓reduceIte]
    change (∫ ω, G (ω 0, ctmcShift 1 ω) ∂JumpHold.inputMeasure K) = _
    rw [← integral_map hm'.aemeasurable hm.aestronglyMeasurable, JumpHold.inputMeasure_map_first,
      integral_prod _ hi, JumpHold.stepMeasure, integral_prod_symm _ hstep, ← hr x hx t ht]
    refine integral_expMeasure_renewal (f := fun s => ∫ y, φ y s ∂(K x).toMeasure)
      (hq x) ht hstep.integral_prod_right fun e _ => ?_
    by_cases he : t < e / q x
    · simp [G, he]
    · have hs := sub_nonneg.mpr (not_lt.mp he)
      simp only [G, he, ↓reduceIte, ih _ _ hs]
      rw [← Measure.infinitePi_map_eval (fun y => (K y).toMeasure) x,
        integral_map (measurable_pi_apply x).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]

private def safe (A : Set S) (q : S → ℝ) (x : S) (t : ℝ) (ω : ℕ → (S → S) × ℝ) : Prop :=
  ∀ j, JumpHold.jumpTime q x ω j ≤ t → ctmcJumpChain x ω j ∉ A

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem safe_shift {x : S} {t : ℝ} {ω : ℕ → (S → S) × ℝ} (ht : 0 ≤ t) :
    safe A q x t ω ↔ x ∉ A ∧ safe A q ((ω 0).1 x) (t - (ω 0).2 / q x) (ctmcShift 1 ω) := by
  constructor
  · intro h
    refine ⟨h 0 (by simpa [JumpHold.jumpTime]), fun j hj => ?_⟩
    rw [← JumpHold.ctmcJumpChain_succ_eq]
    apply h (j + 1)
    rw [JumpHold.jumpTime_succ_eq]
    linarith
  · rintro ⟨hx, hs⟩ (_ | j) hj
    · exact hx
    · rw [JumpHold.ctmcJumpChain_succ_eq]
      rw [JumpHold.jumpTime_succ_eq] at hj
      exact hs j (by linarith)

open scoped Classical in
omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem payoff_safe (hq : ∀ x, 0 < q x) (hinit : ∀ x ∉ A, φ x 0 = 1)
    (m : ℕ) (x : S) (t : ℝ) (ω : ℕ → (S → S) × ℝ) (hE : ∀ j, 0 ≤ (ω j).2)
    (ht : 0 ≤ t) (hm : t < JumpHold.jumpTime q x ω m) :
    stoppedPayoff A q φ m x t ω = if safe A q x t ω then 1 else 0 := by
  induction m generalizing x t ω with
  | zero => simp [JumpHold.jumpTime, not_lt_of_ge ht] at hm
  | succ m ih =>
    have hE' (j : ℕ) : 0 ≤ (ctmcShift 1 ω j).2 := hE (1 + j)
    rw [stoppedPayoff, safe_shift ht]
    by_cases hx : x ∈ A
    · simp [hx]
    · simp only [hx, ↓reduceIte, not_false_eq_true, true_and]
      split_ifs with htime hsafe hsafe
      · exact hinit x hx
      · exact (hsafe (fun j hj =>
        False.elim (by linarith [JumpHold.jumpTime_nonneg hq hE' ((ω 0).1 x) j]))).elim
      · rw [JumpHold.jumpTime_succ_eq] at hm
        rw [ih _ _ _ hE' (by linarith [not_lt.mp htime]) (by linarith), ite_eq_left hsafe]
      · rw [JumpHold.jumpTime_succ_eq] at hm
        rw [ih _ _ _ hE' (by linarith [not_lt.mp htime]) (by linarith), ite_eq_right hsafe]

private theorem measurable_safe (x : S) (t : ℝ) : MeasurableSet {ω | safe A q x t ω} := by
  have hY (n : ℕ) : Measurable fun ω => ctmcJumpChain x ω n := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hev : Measurable fun p : S × (S → S) => p.2 p.1 :=
        measurable_from_prod_countable_right fun y => measurable_pi_apply y
      exact hev.comp (ih.prodMk (measurable_pi_apply n).fst)
  have hT (n : ℕ) : Measurable fun ω => JumpHold.jumpTime q x ω n :=
    Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply j).snd.div ((measurable_of_countable q).comp (hY j))
  simp only [safe, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  have hA : MeasurableSet A := A.to_countable.measurableSet
  simp_rw [imp_iff_not_or]
  exact (measurableSet_le (hT n) (measurable_const (a := t))).compl.union ((hY n) hA).compl

private theorem finite_horizon {K : S → PMF S} (hq : ∀ x, 0 < q x)
    (hc : ∀ x, ContinuousOn (φ x) (Ici 0)) (hb : ∀ x t, 0 ≤ t → ‖φ x t‖ ≤ 1)
    (hdead : ∀ x ∈ A, ∀ t ≥ 0, φ x t = 0) (hinit : ∀ x ∉ A, φ x 0 = 1)
    (hm : ∀ x, ContinuousOn (fun t => ∫ y, φ y t ∂(K x).toMeasure) (Ici 0))
    (hd : ∀ x ∉ A, ∀ t ≥ 0, HasDerivWithinAt (φ x)
      (q x * ((∫ y, φ y t ∂(K x).toMeasure) - φ x t)) (Ici t) t)
    (x : S) {t : ℝ} (ht : 0 ≤ t)
    (hne : ∀ᵐ ω ∂JumpHold.inputMeasure K, Tendsto (JumpHold.jumpTime q x ω) atTop atTop) :
    (JumpHold.inputMeasure K).real {ω | safe A q x t ω} = φ x t := by
  classical
  let B := {ω | safe A q x t ω}
  have hB : MeasurableSet B := measurable_safe x t
  have hint := integral_stoppedPayoff (K := K) hq hc hb hdead
    (fun z hz _ hs => MathlibExt.Analysis.ODE.renewal_of_deriv hs (hc z) (hm z) (hd z hz))
  let F (m : ℕ) := stoppedPayoff A q φ m x t
  have hlim := tendsto_integral_of_dominated_convergence (μ := JumpHold.inputMeasure K)
    (F := F) (f := B.indicator (fun _ => (1 : ℝ))) (fun _ => 1)
    (fun m => ((measurable_stoppedPayoff (A := A) (q := q) hc m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (integrable_const _) (fun m => .of_forall fun ω => norm_stoppedPayoff hb m x t ω) (by
      filter_upwards [hne, JumpHold.ae_clock_nonneg K] with ω hω hE
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω.eventually_gt_atTop t] with m hm'
      exact (payoff_safe hq hinit m x t ω hE ht hm').symm)
  have hIB : (∫ a, B.indicator (fun _ => (1 : ℝ)) a ∂JumpHold.inputMeasure K) =
      (JumpHold.inputMeasure K).real B := integral_indicator_one hB
  rw [hIB] at hlim
  apply tendsto_nhds_unique hlim
  exact tendsto_const_nhds.congr fun n => (hint n x t ht).symm

end Iteration
end Horizon

namespace FirstTarget

open Domains.Biology.CancerGenomics.TypeGraphHittingTime
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open MeasureTheory ProbabilityTheory Filter Topology Set EventJumpHold
open scoped ENNReal NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

private def origin : Event V → V
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr (i, _)) => i

-- Each event increases each coordinate by at most one. The total rate plus one is therefore
-- a Lyapunov function, including at zero-rate states with fictitious holding rate one.
private theorem nonexplosion (M : Model V) (n : V → ℕ) :
    ∀ᵐ ω ∂M.inputMeasure, Tendsto (JumpHold.jumpTime (holdRate M.eventRate) n ω) atTop atTop := by
  let r := totalRate M.eventRate
  have hr (y : (V → ℕ)) : 0 ≤ r y := Fintype.sum_nonneg fun e => M.eventRate_nonneg e y
  let L : (V → ℕ) → ℝ≥0 := fun y => ⟨r y + 1, by linarith [hr y]⟩
  have hq (y : (V → ℕ)) : holdRate M.eventRate y ≤ (L y : ℝ) := by
    change _ ≤ r y + 1
    unfold holdRate
    split_ifs
    · linarith [hr y]
    · exact le_add_of_nonneg_right zero_le_one
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := L)
    (holdRate_pos _ M.eventRate_nonneg) (hr 1) ?_ ?_ n
  · intro y
    let K := jumpPMF M.eventRate eventSucc M.eventRate_nonneg y
    have hs : ∀ᵐ z ∂K.toMeasure, z ∈ K.support := by
      rw [← K.restrict_toMeasure_support]
      exact ae_restrict_mem K.support_countable.measurableSet
    have hb : ∫⁻ z, (L z : ℝ≥0∞) ∂K.toMeasure ≤ ENNReal.ofReal ((L y : ℝ) + r 1) := by
      refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((L y : ℝ) + r 1)) ?_)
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
          rcases e with x | x | ⟨x, u⟩ <;> simp only [eventSucc, Pi.add_apply, Pi.one_apply] <;>
            rw [Function.update_apply] <;> split_ifs <;> subst_vars <;> omega
      suffices r z ≤ r y + r 1 by linarith
      unfold r totalRate
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => ?_
      have he (w : V → ℕ) : M.eventRate e w = M.eventRate e 1 * (w (origin e) : ℝ) := by
        rcases e with x | x | ⟨x, u⟩ <;> simp [Model.eventRate, origin]
      rw [he z, he y]
      calc M.eventRate e 1 * (z (origin e) : ℝ) ≤ M.eventRate e 1 * ((y (origin e) : ℝ) + 1) :=
             mul_le_mul_of_nonneg_left (by exact_mod_cast hzy (origin e)) (M.eventRate_nonneg _ _)
           _ = _ := by ring
    have hp := (holdRate_pos _ M.eventRate_nonneg y).le
    refine (mul_le_mul_right hb _).trans ?_
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (add_nonneg hp (hr 1))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right (hq y) (hr 1)])
  · exact fun m => ⟨m, fun y hy => (hq y).trans (by exact_mod_cast hy.le)⟩

private noncomputable abbrev jumpTimes (M : Model V) (z : ℕ) :=
  JumpHold.jumpTime (holdRate M.eventRate) (M.initialState z)
private abbrev jumpStates (M : Model V) (z : ℕ) := ctmcJumpChain (M.initialState z)

private theorem positive_clocks (M : Model V) : ∀ᵐ ω ∂M.inputMeasure, ∀ j, 0 < (ω j).2 := by
  have hp : IsProbabilityMeasure M.inputMeasure := by unfold Model.inputMeasure; infer_instance
  refine ae_all_iff.mpr fun j => ?_
  have hLaw : HasLaw (fun ω => (ω j).2) (expMeasure 1) M.inputMeasure :=
    ⟨(measurable_pi_apply j).snd.aemeasurable, JumpHold.inputMeasure_map_clock _ j⟩
  have h := measureReal_le_of_hasLaw_expMeasure one_pos hLaw (le_refl (0 : ℝ))
  simp only [mul_zero, neg_zero, Real.exp_zero, sub_self] at h
  rw [ae_iff]
  simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h

private theorem jump_hit (M : Model V) (z : ℕ) : ∀ᵐ ω ∂M.inputMeasure,
    M.hittingTime z ω = ⨅ (j : ℕ) (_ : 0 < jumpStates M z ω j M.target),
      ENNReal.ofReal (jumpTimes M z ω j) := by
  classical
  filter_upwards [positive_clocks M, nonexplosion M (M.initialState z)] with ω hω hdiv
  have hq := holdRate_pos M.eventRate M.eventRate_nonneg
  have h0 (j) := JumpHold.jumpTime_nonneg hq (fun j => (hω j).le) (M.initialState z) j
  have hlt (j) : jumpTimes M z ω j < jumpTimes M z ω (j + 1) := by
    simp only [jumpTimes, JumpHold.jumpTime, Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (div_pos (hω j) (hq _))
  have hp {t : ℝ} {j : ℕ} (hlo : jumpTimes M z ω j ≤ t) (hhi : t < jumpTimes M z ω (j + 1)) :
      M.population z ω t = jumpStates M z ω j :=
    JumpHold.path_eq_ctmcJumpChain hq (fun j => (hω j).le) hlo hhi
  apply le_antisymm
  · refine le_iInf₂ fun j hj => iInf₂_le (jumpTimes M z ω j) ⟨h0 j, ?_⟩
    rwa [hp le_rfl (hlt j)]
  · refine le_iInf₂ fun t ht => ?_
    have hex : ∃ j, t < jumpTimes M z ω j := (hdiv.eventually_gt_atTop t).exists
    have hhi := Nat.find_spec hex
    have hpos : 0 < Nat.find hex := by
      by_contra! h
      rw [Nat.le_zero.mp h] at hhi
      simp [jumpTimes, JumpHold.jumpTime, not_lt_of_ge ht.1] at hhi
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hj] at hhi
    have hlo : jumpTimes M z ω j ≤ t :=
      le_of_not_gt (Nat.find_min hex (by omega : j < Nat.find hex))
    have htgt : 0 < jumpStates M z ω j M.target := by rw [← hp hlo hhi]; exact ht.2
    exact (iInf₂_le j htgt).trans (ENNReal.ofReal_le_ofReal hlo)

end FirstTarget

namespace Scalar

open Real Set

-- The linear input produces X(t) = D (exp(Lt) - 1) / L. Its logistic transform X/(1 + aX/L)
-- has input D/(1 + aX/L)² instead of D; the comparison below bounds that discrepancy.
private noncomputable def amp (L D t : ℝ) := D / L * (exp (L * t) - 1)
private noncomputable def profile (L a D t : ℝ) := amp L D t / (1 + (a / L) * amp L D t)

private lemma amp_nonneg {L D t : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (ht : 0 ≤ t) : 0 ≤ amp L D t :=
  mul_nonneg (div_nonneg hD hL.le) (sub_nonneg.mpr (one_le_exp (mul_nonneg hL.le ht)))

private lemma amp_le {L D t : ℝ} (hL : 0 < L) (hD : 0 ≤ D) : amp L D t ≤ D / L * exp (L * t) :=
  mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (div_nonneg hD hL.le)

private lemma profile_deriv {L a D t : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hD : 0 ≤ D) (ht : 0 ≤ t) :
    HasDerivAt (profile L a D) (L * profile L a D t - a * profile L a D t ^ 2 +
      D / (1 + (a / L) * amp L D t) ^ 2) t := by
  have hX : HasDerivAt (amp L D) (L * amp L D t + D) t := by
    apply (((((hasDerivAt_id' t).const_mul L).exp.sub_const 1).const_mul (D / L))).congr_deriv
    unfold amp; field_simp; ring
  have hpos : 0 < 1 + (a / L) * amp L D t := by positivity [amp_nonneg hL hD ht]
  apply (hX.div (((hX.const_mul (a / L)).const_add 1)) hpos.ne').congr_deriv
  unfold profile
  generalize amp L D t = X at *
  field_simp
  ring

private lemma profile_input_err {L a D t : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hD : 0 ≤ D) (ht : 0 ≤ t) :
    |D - D / (1 + a / L * amp L D t) ^ 2| ≤ (2 * a / L ^ 2) * D ^ 2 * exp (L * t) := by
  let z := a / L * amp L D t
  have hz : 0 ≤ z := mul_nonneg (div_nonneg ha hL.le) (amp_nonneg hL hD ht)
  have hh : 0 < (1 + z) ^ 2 := by positivity
  have hlo : D / (1 + z) ^ 2 ≤ D :=
    (div_le_iff₀ hh).mpr (by nlinarith [mul_nonneg hD hz, mul_nonneg hD (sq_nonneg z)])
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have he : D - D / (1 + z) ^ 2 ≤ 2 * D * z := by
    suffices h : D - 2 * D * z ≤ D / (1 + z) ^ 2 by linarith
    apply (le_div_iff₀ hh).mpr
    nlinarith [mul_nonneg hD (sq_nonneg z), mul_nonneg (mul_nonneg hD hz) (sq_nonneg z)]
  calc _ ≤ 2 * D * z := he
       _ ≤ 2 * D * (a / L * (D / L * exp (L * t))) := mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_left (amp_le hL hD) (div_nonneg ha hL.le)) (by positivity)
       _ = _ := by ring

-- At contact the exponential barrier grows strictly faster than the error.
private lemma upper_barrier {L θ A D : ℝ} (hθ : 0 < θ) (hA : 0 ≤ A) (hD : 0 < D)
    (p dp : ℝ → ℝ) (hp : ∀ u ≥ 0, HasDerivAt p (dp u) u) (p0 : p 0 = 0)
    (hbound : ∀ u ≥ 0, 0 ≤ p u → dp u ≤ L * p u + A * D ^ 2 * exp ((L + θ) * u))
    {t : ℝ} (ht : 0 ≤ t) : p t ≤ ((A + 1) / θ) * D ^ 2 * exp ((L + θ) * t) := by
  let C := (A + 1) / θ * D ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hd (u) : HasDerivAt (fun r => C * exp ((L + θ) * r))
      ((L + θ) * (C * exp ((L + θ) * u))) u := by
    apply ((((hasDerivAt_id' u).const_mul (L + θ)).exp).const_mul C).congr_deriv
    ring
  apply image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
    (fun u hu => (hp u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hp u hu.1).hasDerivWithinAt) (by simp [p0, hC.le]) hd _ ⟨ht, le_rfl⟩
  intro u hu hu'
  have h := hbound u hu.1 (hu' ▸ mul_nonneg hC.le (exp_pos _).le)
  rw [hu'] at h
  have he : θ * C = (A + 1) * D ^ 2 := by dsimp [C]; field_simp
  nlinarith [congrArg (· * exp ((L + θ) * u)) he,
    mul_pos (sq_pos_of_pos hD) (exp_pos ((L + θ) * u))]

private lemma compare_profile {L a θ A D : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hθ : 0 < θ)
    (hA : 0 ≤ A) (hD : 0 < D) (g dg : ℝ → ℝ) (hg : ∀ u ≥ 0, HasDerivAt g (dg u) u)
    (hg0 : g 0 = 0) (hn : ∀ u ≥ 0, 0 ≤ g u)
    (herr : ∀ u ≥ 0, |dg u - (L * g u - a * g u ^ 2 + D)| ≤ A * D ^ 2 * exp ((L + θ) * u))
    {t : ℝ} (ht : 0 ≤ t) : |g t - profile L a D t| ≤
      ((A + 2 * a / L ^ 2 + 1) / θ) * D ^ 2 * exp ((L + θ) * t) := by
  let y := profile L a D
  let dy u := L * y u - a * y u ^ 2 + D / (1 + a / L * amp L D u) ^ 2
  have hyd (u) (hu : 0 ≤ u) : HasDerivAt y (dy u) u := profile_deriv hL ha hD.le hu
  have hy0 : y 0 = 0 := by simp [y, profile, amp]
  have hy (u) (hu : 0 ≤ u) : 0 ≤ y u := by dsimp [y, profile]; positivity [amp_nonneg hL hD.le hu]
  let C := A + 2 * a / L ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hres (u) (hu : 0 ≤ u) : |(dg u - dy u) -
      ((L - a * (g u + y u)) * (g u - y u))| ≤ C * D ^ 2 * exp ((L + θ) * u) := by
    have hid : (dg u - dy u) - ((L - a * (g u + y u)) * (g u - y u)) =
        (dg u - (L * g u - a * g u ^ 2 + D)) + (D - D / (1 + a / L * amp L D u) ^ 2) := by
      unfold dy
      ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    have h1 := herr u hu
    have h2 := profile_input_err (L := L) (a := a) (D := D) hL ha hD.le hu
    have h3 : (2 * a / L ^ 2) * D ^ 2 * exp (L * u) ≤ (2 * a / L ^ 2) * D ^ 2 * exp ((L + θ) * u) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg hθ.le hu]))
        (by positivity)
    dsimp [C]; linarith only [h1, h2.trans h3]
  rw [abs_le]; constructor
  · have h := upper_barrier (L := L) hθ hC hD (fun u => y u - g u) (fun u => dy u - dg u)
      (fun u hu => (hyd u hu).sub (hg u hu)) (by rw [hy0, hg0, sub_self]) (fun u hu hv => ?_) ht
    · linarith only [h]
    · have he := (abs_le.mp (hres u hu)).1
      nlinarith only [he, mul_nonneg (mul_nonneg ha (add_nonneg (hn u hu) (hy u hu))) hv]
  · refine upper_barrier (L := L) hθ hC hD (fun u => g u - y u) (fun u => dg u - dy u)
      (fun u hu => (hg u hu).sub (hyd u hu)) (by rw [hy0, hg0, sub_self]) (fun u hu hv => ?_) ht
    have he := (abs_le.mp (hres u hu)).2
    nlinarith only [he, mul_nonneg (mul_nonneg ha (add_nonneg (hn u hu) (hy u hu))) hv]

end Scalar

open Domains.Biology.CancerGenomics.TypeGraphHittingTime
open MeasureTheory Filter Topology Real
open scoped NNReal

namespace WeightedBalance

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
private noncomputable def edge (M : Model V) (x y : V) : ℝ :=
  if M.graph.Adj x y then M.trans x y else 0

-- Remove only transitions into the target. The resulting amplitudes do not depend on the
-- seeding rates, even when there are outgoing edges from the target.
private noncomputable abbrev unseeded (M : Model V) := M.withSeeding 0
private noncomputable abbrev w (M : Model V) (x : V) := (unseeded M).growthAmplitude x

private theorem weighted_incoming (M : Model V) (hG : M.graph.IsAcyclic) (y : V)
    (hyr : y ≠ M.root) :
    ∑ x, M.growthAmplitude x * edge M x y = M.totalWeight y := by
  classical
  rw [M.totalWeight_eq_sum_parents hG hyr, Digraph.parentsOf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : M.graph.Adj x y <;> simp [edge, h]

private theorem zero_target (M : Model V) (hM : M.Assumptions) : w M M.target = 0 := by
  classical
  have h : (unseeded M).totalWeight M.target = 0 := by
    rw [M.totalWeight_withSeeding_target hM.acyclic hM.root_ne_target]; simp
  change (if M.target = M.root then 1 else (unseeded M).totalWeight M.target / _) = 0
  rw [ite_eq_right hM.root_ne_target.symm, h, zero_div]

private theorem parent_root_weight (M : Model V) (hG : M.graph.IsAcyclic) {x : V}
    (hx : M.graph.Adj x M.root) : M.growthAmplitude x = 0 := by
  classical
  have hnr : x ≠ M.root := fun he => hG.irrefl _ (he ▸ hx)
  have hpaths : M.graph.pathsBetween M.root x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hreach := Digraph.reflTransGen_of_mem_pathsBetween hp
      (List.mem_of_head? (Digraph.mem_pathsBetween.mp hp).2.2.1)
    exact hG _ (Relation.TransGen.tail' hreach hx)
  simp [Model.growthAmplitude, hnr, Model.totalWeight, hpaths]

-- The left eigenvector identity includes the root and the target: their incoming sums vanish.
private theorem balance (M : Model V) (hM : M.Assumptions) (y : V) :
    ∑ x, w M x * edge (unseeded M) x y = (M.rootFitness - M.fitness y) * w M y := by
  classical
  by_cases hyr : y = M.root
  · subst y
    rw [show M.rootFitness - M.fitness M.root = 0 by exact sub_self _, zero_mul]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : M.graph.Adj x M.root
    · rw [show w M x = 0 from parent_root_weight (unseeded M) hM.acyclic hx, zero_mul]
    · simp [edge, hx, unseeded, Model.withSeeding]
  · rw [weighted_incoming (unseeded M) hM.acyclic y hyr]
    by_cases hyt : y = M.target
    · subst y
      rw [zero_target M hM, mul_zero, M.totalWeight_withSeeding_target hM.acyclic hM.root_ne_target]
      simp
    · have hne := (sub_pos.mpr (hM.fitness_lt y hyr hyt)).ne'
      change _ = _ * (if y = M.root then 1 else (unseeded M).totalWeight y /
        (M.rootFitness - M.fitness y))
      rw [ite_eq_right hyr]
      field_simp

private theorem weighted_source (M : Model V) (hM : M.Assumptions) (s : V → ℝ≥0) :
    ∑ x, w M x * edge (M.withSeeding s) x M.target = (M.withSeeding s).totalWeight M.target := by
  classical
  have comp : (unseeded M).withSeeding s = M.withSeeding s := by
    simp only [unseeded, Model.withSeeding]
    congr 1
    funext x y
    split_ifs <;> rfl
  conv_rhs => rw [← comp]
  change _ = ((unseeded M).withSeeding s).totalWeight (unseeded M).target
  rw [(unseeded M).totalWeight_withSeeding_target hM.acyclic hM.root_ne_target, Digraph.parentsOf,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : M.graph.Adj x M.target <;> simp [edge, w, unseeded, Model.withSeeding, h]

private noncomputable def forcing (M : Model V) (s : V → ℝ≥0) (v : V → ℝ) (x : V) : ℝ :=
  edge (M.withSeeding s) x M.target + ∑ y, edge (unseeded M) x y * v y

private noncomputable def loss (M : Model V) (s : V → ℝ≥0) (v : V → ℝ) (x : V) : ℝ :=
  M.birth x * v x ^ 2 + v x * forcing M s v x

private noncomputable def field (M : Model V) (s : V → ℝ≥0) (v : V → ℝ) (x : V) : ℝ :=
  M.fitness x * v x + forcing M s v x - loss M s v x

private theorem sum_forcing (M : Model V) (hM : M.Assumptions) (s : V → ℝ≥0) (v : V → ℝ) :
    ∑ x, w M x * forcing M s v x = (M.withSeeding s).totalWeight M.target +
      ∑ y, (M.rootFitness - M.fitness y) * w M y * v y := by
  simp only [forcing, mul_add, Finset.sum_add_distrib, weighted_source M hM, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← balance M hM y, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

private theorem sum_field (M : Model V) (hM : M.Assumptions) (s : V → ℝ≥0) (v : V → ℝ) :
    ∑ x, w M x * field M s v x = M.rootFitness * (∑ x, w M x * v x) +
      (M.withSeeding s).totalWeight M.target - ∑ x, w M x * loss M s v x := by
  simp only [field, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_forcing M hM, Finset.mul_sum]
  congr 1
  rw [add_left_comm, add_comm _ ((M.withSeeding s).totalWeight M.target)]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem weights_nonneg (M : Model V) (hM : M.Assumptions) (y : V) : 0 ≤ w M y := by
  classical
  induction y using (Digraph.isAcyclic_iff_wellFounded.mp hM.acyclic).induction with
  | h y ih =>
    by_cases hyr : y = M.root
    · simp [w, Model.growthAmplitude, unseeded, Model.withSeeding, hyr]
    by_cases hyt : y = M.target
    · rw [hyt, zero_target M hM]
    have hsum : 0 ≤ ∑ x, w M x * edge (unseeded M) x y := by
      refine Finset.sum_nonneg fun x _ => ?_
      by_cases he : M.graph.Adj x y
      · have hn : 0 ≤ edge (unseeded M) x y := by
          rw [edge, ite_eq_left (show (unseeded M).graph.Adj x y from he)]
          positivity
        exact mul_nonneg (ih x he) hn
      · simp [edge, unseeded, Model.withSeeding, he]
    rw [balance M hM y] at hsum
    exact nonneg_of_mul_nonneg_right hsum (sub_pos.mpr (hM.fitness_lt y hyr hyt))

private noncomputable def mass (M : Model V) (v : V → ℝ) : ℝ := ∑ x, w M x * v x

-- Multiply each non-root amplitude by 2 raised to its topological rank. On every contributing
-- incoming edge the earlier rank costs a factor of at least two, giving an exponent below λ.
private theorem tilted_weights (M : Model V) (hM : M.Assumptions) :
    ∃ (b : V → ℝ) (θ C : ℝ), 0 < θ ∧ θ < M.rootFitness ∧ b M.root = 0 ∧ b M.target = 0 ∧
      (∀ y, 0 ≤ b y) ∧ (∀ y ≠ M.root, w M y ≤ b y) ∧ (∀ y, b y ≤ C * w M y) ∧
      ∀ y, M.fitness y * b y + ∑ x, b x * edge (unseeded M) x y ≤ θ * b y := by
  classical
  let m := max 0 (Finset.univ.sup' ⟨M.root, Finset.mem_univ _⟩
    (fun y => if y = M.root ∨ y = M.target then 0 else M.fitness y))
  have hm : m < M.rootFitness := by
    refine max_lt hM.rootFitness_pos ((Finset.sup'_lt_iff _).mpr fun y _ => ?_)
    split_ifs with hy
    · exact hM.rootFitness_pos
    · exact hM.fitness_lt y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))
  let θ := (m + M.rootFitness) / 2
  have hm0 : 0 ≤ m := le_max_left _ _
  have hθ : 0 < θ := by dsimp only [θ]; linarith [hM.rootFitness_pos]
  obtain ⟨ord, hord⟩ := hM.acyclic.exists_isTopologicalOrder
  let c (y : V) : ℝ := 2 ^ (ord y).val
  let b (y : V) : ℝ := if y = M.root then 0 else c y * w M y
  have hc (y) : 1 ≤ c y := one_le_pow₀ (by norm_num)
  have hb (y) : 0 ≤ b y := by dsimp [b]; split_ifs <;> positivity [weights_nonneg M hM y, hc y]
  have hedge (x y) : 0 ≤ edge (unseeded M) x y := by unfold edge; split_ifs <;> positivity
  have hcol (y) : ∑ x, b x * edge (unseeded M) x y ≤
      (c y / 2) * ((M.rootFitness - M.fitness y) * w M y) := by
    rw [← balance M hM, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases he : M.graph.Adj x y
    · have hcxy : 2 * c x ≤ c y := by
        simpa [c, pow_succ, mul_comm] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show (ord x).val + 1 ≤ (ord y).val from hord he))
      have hb' : b x ≤ c y / 2 * w M x := by
        dsimp only [b]; split_ifs
        · positivity [weights_nonneg M hM x, hc y]
        · exact mul_le_mul_of_nonneg_right (by linarith) (weights_nonneg M hM x)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb' (hedge x y)
    · have hz : edge (unseeded M) x y = 0 := by simp [edge, unseeded, Model.withSeeding, he]
      simp [hz]
  refine ⟨b, θ, 2 ^ Fintype.card V, hθ, by dsimp [θ]; linarith, by simp [b],
    by simp [b, zero_target M hM], hb,
    fun y hy => ?_, fun y => ?_, fun y => ?_⟩
  · simpa [b, hy] using le_mul_of_one_le_left (weights_nonneg M hM y) (hc y)
  · dsimp only [b]; split_ifs
    · positivity [weights_nonneg M hM y]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (ord y).isLt.le)
        (weights_nonneg M hM y)
  · have h := hcol y
    by_cases hy : y = M.root ∨ y = M.target
    · rcases hy with rfl | rfl
      · simpa [b, Model.rootFitness] using h
      · simpa [b, zero_target M hM] using h
    · have hmy : M.fitness y ≤ m := by
        refine le_trans ?_ (le_max_right _ _)
        simpa only [ite_eq_right hy] using Finset.le_sup'
          (fun y => if y = M.root ∨ y = M.target then 0 else M.fitness y) (Finset.mem_univ y)
      have hyr : y ≠ M.root := fun he => hy (Or.inl he)
      have hb' : b y = c y * w M y := by simp [b, hyr]
      rw [hb']
      calc M.fitness y * (c y * w M y) + _ ≤ M.fitness y * (c y * w M y) + _ :=
             add_le_add_right h _
           _ = ((M.rootFitness + M.fitness y) / 2) * (c y * w M y) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [θ]; linarith)
             (mul_nonneg (zero_le_one.trans (hc y)) (weights_nonneg M hM y))

-- At zero the hit probability can only increase; at one its derivative is minus the death rate.
-- The target coordinate is held at zero and is excluded from the non-target equations.
private theorem exists_candidate (M : Model V) (s : V → ℝ≥0) : ∃ v : ℝ → V → ℝ, v 0 = 0 ∧
    (∀ t ≥ 0, v t ∈ Set.Icc 0 1) ∧ ∀ t ≥ 0, ∀ x ≠ M.target,
      HasDerivAt (fun u => v u x) (field M s (v t) x) t := by
  classical
  let F (a : V → ℝ) (x : V) := if x = M.target then 0 else field M s a x
  have hdiff : ContDiff ℝ 1 F := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = M.target
    · simpa [F, hj] using (contDiff_const (𝕜 := ℝ) (c := (0 : ℝ)) (n := 1) (E := V → ℝ))
    · simp only [F, ite_eq_right hj, field, loss, forcing]
      fun_prop
  have hin (a : V → ℝ) (ha : a ∈ Set.Icc 0 1) (i : V) :
      (a i = 0 → 0 ≤ F a i) ∧ (a i = 1 → F a i ≤ 0) := by
    by_cases h : i = M.target
    · simp [F, h]
    · have hedge (P : Model V) (x y : V) : 0 ≤ edge P x y := by
        unfold edge; split_ifs <;> positivity
      have hf : 0 ≤ forcing M s a i := add_nonneg (hedge _ _ _) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hedge _ _ _) (ha.1 j))
      constructor
      · intro h0; simpa [F, h, field, loss, h0] using hf
      · intro h1
        simp only [F, ite_eq_right h, field, loss, h1, one_pow, mul_one, one_mul, Model.fitness]
        linarith [(M.death i).coe_nonneg]
  obtain ⟨K, hK⟩ := hdiff.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : V → ℝ) 1) isCompact_Icc
  obtain ⟨v, hv, hb, hd⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    zero_le_one hK hin 0 (show (0 : V → ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  refine ⟨v, hv, hb, fun t ht x hx => ?_⟩
  simpa only [F, ite_eq_right hx] using (hasDerivAt_pi.mp (hd t ht) x)

private theorem weighted_field_le (M : Model V) (hM : M.Assumptions) (s : V → ℝ≥0)
    (b : V → ℝ) (θ C : ℝ) (hb : ∀ x, 0 ≤ b x) (hC : ∀ x, b x ≤ C * w M x)
    (hθ : ∀ y, M.fitness y * b y + ∑ x, b x * edge (unseeded M) x y ≤ θ * b y)
    (v : V → ℝ) (hv : ∀ x, 0 ≤ v x) :
    ∑ x, b x * field M s v x ≤ θ * ∑ x, b x * v x + C * (M.withSeeding s).totalWeight M.target := by
  have he (P : Model V) (x y : V) : 0 ≤ edge P x y := by
    classical unfold edge; split_ifs <;> positivity
  have hl (x : V) : 0 ≤ loss M s v x := by
    apply add_nonneg (mul_nonneg (M.birth x).coe_nonneg (sq_nonneg _))
    exact mul_nonneg (hv x) (add_nonneg (he _ _ _)
      (Finset.sum_nonneg fun y _ => mul_nonneg (he _ _ _) (hv y)))
  have hs : ∑ x, b x * edge (M.withSeeding s) x M.target ≤
      C * (M.withSeeding s).totalWeight M.target := by
    rw [← weighted_source M hM, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_right (hC x) (he _ _ _)).trans_eq (mul_assoc _ _ _)
  have ht : (∑ x, b x * (M.fitness x * v x)) + (∑ x, ∑ y, b x * (edge (unseeded M) x y * v y)) ≤
      θ * ∑ y, b y * v y := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    calc _ = (M.fitness y * b y + ∑ x, b x * edge (unseeded M) x y) * v y := by
               rw [add_mul, Finset.sum_mul]; simp only [mul_assoc]; rw [mul_left_comm]
         _ ≤ _ := (mul_le_mul_of_nonneg_right (hθ y) (hv y)).trans_eq (mul_assoc _ _ _)
  simp only [field, mul_sub, mul_add, forcing, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.mul_sum] at ht
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun x _ => mul_nonneg (hb x) (hl x))]

-- The tilted non-root mass grows at most like the seeding weight times exp(θt), with θ < λ.
private theorem tilted_bound (M : Model V) (hM : M.Assumptions) :
    ∃ b : V → ℝ, ∃ θ C : ℝ, 0 < θ ∧ θ < M.rootFitness ∧ (∀ y, 0 ≤ b y) ∧
      (∀ y ≠ M.root, w M y ≤ b y) ∧ ∀ (s : V → ℝ≥0) (v : ℝ → V → ℝ), v 0 = 0 →
      (∀ t ≥ 0, ∀ y, 0 ≤ v t y) → (∀ t ≥ 0, ∀ y ≠ M.target, HasDerivAt (fun u => v u y)
        (field M s (v t) y) t) → ∀ t ≥ 0, ∑ x, b x * v t x ≤
          exp (θ * t) * (C * (M.withSeeding s).totalWeight M.target / θ) := by
  obtain ⟨b, θ, C, hp, hlt, hr, htarget, hb, hw, hC, hθ⟩ := tilted_weights M hM
  refine ⟨b, θ, C, hp, hlt, hb, hw, fun s v h0 hv hd t ht => ?_⟩
  have hde (u : ℝ) (hu : 0 ≤ u) : HasDerivAt (fun τ => ∑ x, b x * v τ x)
      (∑ x, b x * field M s (v u) x) u := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    by_cases he : x = M.target
    · simp only [he, htarget, zero_mul]; exact hasDerivAt_const _ _
    · exact (hd u hu x he).const_mul _
  have h := le_gronwallBound_of_liminf_deriv_right_le (a := 0) (b := t) (δ := 0)
    (fun u hu => (hde u hu.1).continuousAt.continuousWithinAt)
    (fun u hu _ hr => (hde u hu.1).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [h0]) (fun u hu => weighted_field_le M hM s b θ C hb hC hθ _ (hv u hu.1))
    t ⟨ht, le_rfl⟩
  simp only [sub_zero, gronwallBound_of_K_ne_0 hp.ne', zero_mul, zero_add] at h
  have hc : 0 ≤ C := by
    have hwroot : w M M.root = 1 := by simp [w, unseeded, Model.growthAmplitude, Model.withSeeding]
    simpa only [hr, hwroot, mul_one] using hC M.root
  have hphi : 0 ≤ (M.withSeeding s).totalWeight M.target := by
    rw [← weighted_source M hM]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (weights_nonneg M hM x) ?_
    classical unfold edge; split_ifs <;> positivity
  nlinarith only [h, div_nonneg (mul_nonneg hc hphi) hp.le]

private theorem centring_rescale (M : Model V) (hM : M.Assumptions) (s : V → ℝ≥0)
    (hφ : 0 < (M.withSeeding s).totalWeight M.target) :
    exp (M.rootFitness * (M.withSeeding s).centring) * (M.withSeeding s).totalWeight M.target =
      M.rootFitness ^ 2 / M.birth M.root := by
  have hlam := hM.rootFitness_pos
  have hα : (0 : ℝ) < M.birth M.root := (M.death M.root).coe_nonneg.trans_lt (sub_pos.mp hlam)
  change exp (M.rootFitness * (log (_ / (_ * _)) / M.rootFitness)) * _ = _
  rw [mul_div_cancel₀ _ hlam.ne']
  change exp (log (M.rootFitness ^ 2 /
      ((M.birth M.root : ℝ) * (M.withSeeding s).totalWeight M.target))) * _ = _
  rw [exp_log (by positivity)]
  field_simp

private theorem slower_scale (M : Model V) (hM : M.Assumptions) (s : ℕ → V → ℝ≥0)
    (hs : Tendsto s atTop (𝓝 0)) (hφ : ∀ k, 0 < (M.withSeeding (s k)).totalWeight M.target)
    {θ : ℝ} (hθ : θ < M.rootFitness) (t : ℝ) :
    Tendsto (fun k => exp (θ * ((M.withSeeding (s k)).centring + t)) *
      (M.withSeeding (s k)).totalWeight M.target) atTop (𝓝 0) := by
  have hc := M.tendsto_centring_withSeeding hM.acyclic hM.root_ne_target hM.rootFitness_pos s hs hφ
  have hneg := tendsto_neg_atTop_atBot.comp (hc.const_mul_atTop (sub_pos.mpr hθ))
  have hr := (tendsto_exp_atBot.comp hneg).const_mul
    ((M.rootFitness ^ 2 / M.birth M.root) * exp (θ * t))
  rw [mul_zero] at hr
  refine hr.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← centring_rescale M hM (s k) (hφ k)]
  set m := (M.withSeeding (s k)).centring
  generalize (M.withSeeding (s k)).totalWeight M.target = a
  calc exp (M.rootFitness * m) * a * exp (θ * t) * exp (-((M.rootFitness - θ) * m)) =
        (exp (M.rootFitness * m) * exp (θ * t) * exp (-((M.rootFitness - θ) * m))) * a := by ring
       _ = _ := by rw [← exp_add, ← exp_add]; congr 2; ring

private noncomputable def intermediateMass (M : Model V) (v : V → ℝ) :=
  ∑ x ∈ Finset.univ.erase M.root, w M x * v x
private abbrev rootBirth (M : Model V) : ℝ := M.birth M.root
private noncomputable abbrev targetWeight (M : Model V) (s : V → ℝ≥0) :=
  (M.withSeeding s).totalWeight M.target
private noncomputable def weightedLoss (M : Model V) (s : V → ℝ≥0) (v : V → ℝ) :=
  ∑ x, w M x * loss M s v x

private lemma weight_root (M : Model V) : w M M.root = 1 := by
  simp [w, unseeded, Model.growthAmplitude, Model.withSeeding]
private lemma mass_split (M : Model V) (v : V → ℝ) :
    mass M v = intermediateMass M v + v M.root := by
  simpa only [mass, intermediateMass, weight_root, one_mul] using
    (Finset.sum_erase_add Finset.univ (fun x => w M x * v x) (Finset.mem_univ M.root)).symm
omit [Fintype V] [DecidableEq V] in
private lemma edge_nonneg (P : Model V) (x y : V) : 0 ≤ edge P x y := by
  classical unfold edge; split_ifs <;> positivity
private lemma forcing_nonneg (M : Model V) (s : V → ℝ≥0) {v : V → ℝ} (hn : ∀ x, 0 ≤ v x) (x : V) :
    0 ≤ forcing M s v x := add_nonneg (edge_nonneg _ _ _)
      (Finset.sum_nonneg fun y _ => mul_nonneg (edge_nonneg _ _ _) (hn y))
private lemma weightedLoss_nonneg (M : Model V) (hM : M.Assumptions) (s : V → ℝ≥0) {v : V → ℝ}
    (hn : ∀ x, 0 ≤ v x) :
    0 ≤ weightedLoss M s v := Finset.sum_nonneg fun x _ => mul_nonneg (weights_nonneg M hM x)
      (add_nonneg (mul_nonneg (M.birth x).coe_nonneg (sq_nonneg _))
        (mul_nonneg (hn x) (forcing_nonneg M s hn x)))

-- After weighting, the leading nonlinear loss is the root birth rate times the squared mass.
-- The other losses have an extra factor of the seeding weight or the intermediate mass. Types
-- with zero amplitude contribute nothing, regardless of their one-cell hitting probabilities.
private lemma error_bound (M : Model V) (hM : M.Assumptions) : ∃ K : ℝ, 0 < K ∧
    ∀ (s : V → ℝ≥0) (v : V → ℝ), 0 ≤ targetWeight M s → (∀ x, 0 ≤ v x) →
      |rootBirth M * mass M v ^ 2 - weightedLoss M s v| ≤
        K * mass M v * (targetWeight M s + intermediateMass M v) := by
  classical
  let h (x : V) : ℝ := max (M.birth x : ℝ) (max (M.rootFitness - M.fitness x) (w M x)⁻¹)
  let C := max 1 (Finset.univ.sup' ⟨M.root, Finset.mem_univ _⟩ h)
  have hc : 1 ≤ C := le_max_left _ _
  have hc0 : 0 < C := zero_lt_one.trans_le hc
  have hbound (x) : h x ≤ C := (Finset.le_sup' h (Finset.mem_univ x)).trans (le_max_right _ _)
  have ha (x) : (M.birth x : ℝ) ≤ C := (le_max_left _ _).trans (hbound x)
  have hgap (x) : M.rootFitness - M.fitness x ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hbound x)
  have hinv (x) : (w M x)⁻¹ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (hbound x)
  refine ⟨2 * C + 2 * C ^ 2 + C, by positivity, fun s v hD hn => ?_⟩
  let g := mass M v
  let B := intermediateMass M v
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ => mul_nonneg (weights_nonneg M hM _) (hn x)
  have hg : 0 ≤ g := Finset.sum_nonneg fun x _ => mul_nonneg (weights_nonneg M hM _) (hn x)
  have hspl : g = B + v M.root := mass_split M v
  have hxr (x) (hw : 0 < w M x) : v x ≤ C * g := by
    calc v x = (w M x)⁻¹ * (w M x * v x) := (inv_mul_cancel_left₀ hw.ne' _).symm
         _ ≤ C * g := mul_le_mul (hinv x) (Finset.single_le_sum
           (f := fun y => w M y * v y) (fun y _ => mul_nonneg (weights_nonneg M hM _) (hn y))
           (Finset.mem_univ x)) (mul_nonneg hw.le (hn x)) hc0.le
  have hF : (∑ x, w M x * forcing M s v x) ≤ targetWeight M s + C * B := by
    rw [sum_forcing M hM, ← Finset.sum_erase_add _ _ (Finset.mem_univ M.root)]
    simp only [show M.rootFitness - M.fitness M.root = 0 from sub_self _, zero_mul, add_zero]
    apply add_le_add_right
    dsimp only [B, intermediateMass]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hgap x) (mul_nonneg (weights_nonneg M hM _) (hn _))
  let N := ∑ x ∈ Finset.univ.erase M.root, w M x * (M.birth x * v x ^ 2)
  let F := ∑ x, w M x * (v x * forcing M s v x)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun x _ =>
    mul_nonneg (weights_nonneg M hM _) (mul_nonneg (M.birth x).coe_nonneg (sq_nonneg _))
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun x _ =>
    mul_nonneg (weights_nonneg M hM _) (mul_nonneg (hn _) (forcing_nonneg M s hn x))
  have hN : N ≤ (C * (C * g)) * B := by
    dsimp only [N, B, intermediateMass]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (weights_nonneg M hM x).eq_or_lt with hz | hp
    · simp [← hz]
    · calc _ = ((M.birth x : ℝ) * v x) * (w M x * v x) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (ha x) (hxr x hp) (hn x) hc0.le)
             (mul_nonneg hp.le (hn x))
  have hF' : F ≤ C * g * (targetWeight M s + C * B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hF (mul_nonneg hc0.le hg))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases (weights_nonneg M hM x).eq_or_lt with hz | hp
    · simp [← hz]
    · calc _ = v x * (w M x * forcing M s v x) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (hxr x hp)
             (mul_nonneg hp.le (forcing_nonneg M s hn x))
  have hLs : weightedLoss M s v = rootBirth M * v M.root ^ 2 + N + F := by
    simp only [weightedLoss, loss, mul_add, Finset.sum_add_distrib, N, F]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ M.root), weight_root, one_mul]; ring
  have hroot : 0 ≤ rootBirth M := (M.birth M.root).coe_nonneg
  have hlin : rootBirth M * (g ^ 2 - v M.root ^ 2) ≤ 2 * C * g * B := by
    calc _ = rootBirth M * (g + v M.root) * B := by rw [hspl]; ring
         _ ≤ (C * (2 * g)) * B :=
           mul_le_mul_of_nonneg_right
             (mul_le_mul (ha _) (by linarith) (by linarith [hn M.root]) hc0.le) hB
         _ = _ := by ring
  have hdif : 0 ≤ rootBirth M * (g ^ 2 - v M.root ^ 2) :=
    mul_nonneg hroot (sub_nonneg.mpr (pow_le_pow_left₀ (hn _) (by linarith) _))
  change |rootBirth M * g ^ 2 - weightedLoss M s v| ≤ _ * g * (targetWeight M s + B)
  rw [hLs, abs_le]
  have hbig : 2 * C * g * B + C * (C * g) * B + C * g * (targetWeight M s + C * B) ≤
      (2 * C + 2 * C ^ 2 + C) * g * (targetWeight M s + B) := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc0.le hg) hD) hc0.le,
      mul_nonneg (mul_nonneg hc0.le hg) hD, mul_nonneg (mul_nonneg hc0.le hg) hB]
  constructor <;> nlinarith [mul_nonneg (mul_nonneg hc0.le hg) hB,
    mul_nonneg (mul_nonneg (mul_nonneg hc0.le hc0.le) hg) hB,
    mul_nonneg (mul_nonneg hc0.le hg) hD]

open Scalar

private structure Curve (M : Model V) (s : V → ℝ≥0) (v : ℝ → V → ℝ) : Prop where
  init : v 0 = 0
  box : ∀ t ≥ 0, v t ∈ Set.Icc 0 1
  deriv : ∀ t ≥ 0, ∀ x ≠ M.target, HasDerivAt (fun u => v u x) (field M s (v t) x) t

private lemma weighted_deriv (M : Model V) (hM : M.Assumptions) (s : V → ℝ≥0)
    (v : ℝ → V → ℝ) (h : Curve M s v) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun r => mass M (v r))
      (M.rootFitness * mass M (v t) + targetWeight M s - weightedLoss M s (v t)) t := by
  rw [show M.rootFitness * mass M (v t) + targetWeight M s - weightedLoss M s (v t) = _ from
    (sum_field M hM s (v t)).symm]
  refine HasDerivAt.fun_sum fun x _ => ?_
  by_cases he : x = M.target
  · simp only [he, zero_target M hM, zero_mul]; exact hasDerivAt_const _ _
  · exact (h.deriv t ht x he).const_mul _

-- Compare the full weighted mass against the scalar profile. The subdominant growth bound
-- controls both the error in its differential equation and its difference from the root value.
private lemma root_profile_error (M : Model V) (hM : M.Assumptions) :
    ∃ θ A B : ℝ, 0 < θ ∧ θ < M.rootFitness ∧
    ∀ (s : V → ℝ≥0) (v : ℝ → V → ℝ), 0 < targetWeight M s → Curve M s v → ∀ t ≥ 0,
      |v t M.root - profile M.rootFitness (rootBirth M) (targetWeight M s) t| ≤
        (A * (exp (M.rootFitness * t) * targetWeight M s) + B) *
          (exp (θ * t) * targetWeight M s) := by
  obtain ⟨b, θ, C, hp, hlt, hb, hw, hB⟩ := tilted_bound M hM
  obtain ⟨K, hK, hres⟩ := error_bound M hM
  let L := M.rootFitness
  have hL : 0 < L := hM.rootFitness_pos
  let B := |C| / θ
  have hBn : 0 ≤ B := div_nonneg (abs_nonneg _) hp.le
  let A := K / L * (1 + B)
  have hAn : 0 ≤ A := mul_nonneg (div_nonneg hK.le hL.le) (by linarith)
  refine ⟨θ, (A + 2 * rootBirth M / L ^ 2 + 1) / θ, B, hp, hlt, fun s v hφ h t ht => ?_⟩
  let d := targetWeight M s
  let g r := mass M (v r)
  let dg r := L * g r + d - weightedLoss M s (v r)
  have hgd (r) (hr : 0 ≤ r) : HasDerivAt g (dg r) r := weighted_deriv M hM s v h r hr
  have hgn (r) (hr : 0 ≤ r) : 0 ≤ g r := Finset.sum_nonneg fun x _ =>
    mul_nonneg (weights_nonneg M hM _) ((h.box r hr).1 x)
  have h0 : g 0 = 0 := by simp [g, mass, h.init]
  have hgb (r) (hr : 0 ≤ r) : g r ≤ exp (L * r) * (d / L) := by
    have hh := le_gronwallBound_of_liminf_deriv_right_le (a := 0) (b := r) (δ := 0)
      (K := L) (ε := d) (fun u hu => (hgd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu _ hlt => (hgd u hu.1).hasDerivWithinAt.liminf_right_slope_le hlt)
      h0.le (fun u hu => sub_le_self _ (weightedLoss_nonneg M hM s (h.box u hu.1).1))
      r ⟨hr, le_rfl⟩
    simp only [sub_zero, gronwallBound_of_K_ne_0 hL.ne', zero_mul, zero_add] at hh
    nlinarith only [hh, div_nonneg (show 0 ≤ d from hφ.le) hL.le]
  have hoff (r) (hr : 0 ≤ r) : intermediateMass M (v r) ≤ B * (exp (θ * r) * d) := by
    have hb' := hB s v h.init (fun u hu => (h.box u hu).1) h.deriv r hr
    calc intermediateMass M (v r) ≤ ∑ x ∈ Finset.univ.erase M.root, b x * v r x := Finset.sum_le_sum
             fun x hx => mul_le_mul_of_nonneg_right (hw x (Finset.mem_erase.mp hx).1)
               ((h.box r hr).1 x)
         _ ≤ ∑ x, b x * v r x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
             fun x _ _ => mul_nonneg (hb x) ((h.box r hr).1 x)
         _ ≤ _ := hb'
         _ ≤ exp (θ * r) * (|C| * d / θ) := mul_le_mul_of_nonneg_left
             (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hφ.le) hp.le)
               (exp_pos _).le
         _ = _ := by dsimp [B]; ring
  have hh (r) (hr : 0 ≤ r) : |dg r - (L * g r - rootBirth M * g r ^ 2 + d)| ≤
      A * d ^ 2 * exp ((L + θ) * r) := by
    have he : dg r - (L * g r - rootBirth M * g r ^ 2 + d) =
        rootBirth M * g r ^ 2 - weightedLoss M s (v r) := by
      dsimp only [dg]
      ring
    have hx : d ≤ exp (θ * r) * d := le_mul_of_one_le_left hφ.le (one_le_exp (mul_nonneg hp.le hr))
    have hoy : d + intermediateMass M (v r) ≤ (1 + B) * (exp (θ * r) * d) := by
      linarith only [hoff r hr, hx]
    have ho0 : 0 ≤ intermediateMass M (v r) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (weights_nonneg M hM _) ((h.box r hr).1 x)
    rw [he]
    calc _ ≤ K * g r * (d + intermediateMass M (v r)) := hres s _ hφ.le (h.box r hr).1
         _ ≤ (K * (exp (L * r) * (d / L))) * ((1 + B) * (exp (θ * r) * d)) :=
           mul_le_mul (mul_le_mul_of_nonneg_left (hgb r hr) hK.le) hoy (add_nonneg hφ.le ho0)
             (by positivity)
         _ = _ := by simp only [A, add_mul, exp_add]; ring
  have ha : 0 ≤ rootBirth M := (M.birth M.root).coe_nonneg
  have hy := compare_profile hL ha hp hAn hφ g dg hgd h0 hgn hh ht
  have ho : 0 ≤ intermediateMass M (v t) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (weights_nonneg M hM _) ((h.box t ht).1 x)
  have he : v t M.root - profile L (rootBirth M) d t =
      (g t - profile L (rootBirth M) d t) - intermediateMass M (v t) := by
    dsimp only [g]; rw [mass_split]; ring
  calc _ = _ := congrArg abs he
       _ ≤ |g t - profile L (rootBirth M) d t| + |intermediateMass M (v t)| := abs_sub _ _
       _ ≤ _ := add_le_add hy ((abs_of_nonneg ho).le.trans (hoff t ht))
       _ = _ := by rw [add_mul L θ, exp_add]; dsimp only [d, L]; ring

private lemma root_limit (M : Model V) (hM : M.Assumptions) (s : ℕ → V → ℝ≥0)
    (hs : Tendsto s atTop (𝓝 0)) (hφ : ∀ k, 0 < targetWeight M (s k)) (t : ℝ)
    (v : ℕ → ℝ → V → ℝ) (hv : ∀ k, Curve M (s k) (v k)) :
    Tendsto (fun k => v k ((M.withSeeding (s k)).centring + t) M.root) atTop
      (𝓝 ((M.rootFitness / rootBirth M) * exp (M.rootFitness * t) /
        (1 + exp (M.rootFitness * t)))) := by
  obtain ⟨θ, A, B, hp, hlt, hErr⟩ := root_profile_error M hM
  let L := M.rootFitness
  let α := rootBirth M
  let T k := (M.withSeeding (s k)).centring + t
  let d k := targetWeight M (s k)
  have hL : 0 < L := hM.rootFitness_pos
  have ha : 0 < α := (M.death M.root).coe_nonneg.trans_lt (sub_pos.mp hL)
  have hT : ∀ᶠ k in atTop, 0 ≤ T k := by
    have hc := M.tendsto_centring_withSeeding hM.acyclic hM.root_ne_target hL s hs hφ
    filter_upwards [hc.eventually_ge_atTop (-t)] with k hk
    dsimp [T]; linarith
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [zero_mul, exp_zero, one_mul] using slower_scale M hM s hs hφ (θ := 0) hL t
  have hscale (k) : exp (L * T k) * d k = L ^ 2 / α * exp (L * t) := by
    rw [show L * T k = L * (M.withSeeding (s k)).centring + L * t by dsimp only [T]; ring, exp_add,
      mul_right_comm, centring_rescale M hM (s k) (hφ k)]
  let m := L / α * exp (L * t)
  have hx : Tendsto (fun k => amp L (d k) (T k)) atTop (𝓝 m) := by
    have key := ((tendsto_const_nhds (x := L ^ 2 / α * exp (L * t))).sub hd).div_const L
    have hid : (L ^ 2 / α * exp (L * t) - 0) / L = m := by dsimp only [m]; field_simp; ring
    rw [hid] at key
    refine key.congr fun k => ?_
    rw [← hscale k, amp]; ring
  have hden : 0 < 1 + α / L * m := by dsimp [m]; positivity
  have hprof := hx.div ((tendsto_const_nhds (x := (1 : ℝ))).add (hx.const_mul (α / L))) hden.ne'
  change Tendsto (fun k => profile L α (d k) (T k)) atTop (𝓝 (m / (1 + α / L * m))) at hprof
  have hdiff : Tendsto (fun k => |v k (T k) M.root - profile L α (d k) (T k)|) atTop (𝓝 0) := by
    have hz := (slower_scale M hM s hs hφ hlt t).const_mul (A * (L ^ 2 / α * exp (L * t)) + B)
    rw [mul_zero] at hz
    refine squeeze_zero' (.of_forall fun k => abs_nonneg _) ?_ hz
    filter_upwards [hT] with k hk
    simpa only [hscale k] using (show |v k (T k) M.root - profile L α (d k) (T k)| ≤
      (A * (exp (L * T k) * d k) + B) * (exp (θ * T k) * d k) from
        hErr (s k) (v k) (hφ k) (hv k) _ hk)
  have hsub : Tendsto (fun k => v k (T k) M.root - profile L α (d k) (T k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using hdiff.neg) hdiff
      (fun k => neg_abs_le _) (fun k => le_abs_self _)
  have hconv := hsub.add hprof
  have hm : α / L * m = exp (L * t) := by dsimp [m]; field_simp
  simpa only [Pi.add_apply, sub_add_cancel, zero_add, hm] using hconv

end WeightedBalance

namespace Bridge
open Domains.Biology.CancerGenomics.TypeGraphHittingTime
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open MeasureTheory ProbabilityTheory Filter Set Topology
open Horizon FirstTarget WeightedBalance EventJumpHold
open scoped NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma jump_mean (M : Model V) (n : V → ℕ) (f : (V → ℕ) → ℝ) :
    holdRate M.eventRate n *
      ((∫ y, f y ∂(jumpPMF M.eventRate eventSucc M.eventRate_nonneg n).toMeasure) - f n) =
      ∑ e, M.eventRate e n * (f (eventSucc e n) - f n) := by
  by_cases h : totalRate M.eventRate n = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun e _ => M.eventRate_nonneg e n)).mp h
    simp [jumpPMF, h, PMF.toMeasure_pure, fun e => hz e (Finset.mem_univ e)]
  · let mE : MeasurableSpace (Event V) := ⊤
    have discE : DiscreteMeasurableSpace (Event V) := ⟨fun _ => trivial⟩
    have hm : Measurable (fun e => eventSucc e n) := measurable_of_countable _
    rw [jumpPMF, dite_eq_right h, ← PMF.toMeasure_map _ _ hm,
      integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      PMF.integral_eq_sum, holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h, mul_sub,
      Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hnn : 0 ≤ totalRate M.eventRate n := Fintype.sum_nonneg fun i => M.eventRate_nonneg i n
    rw [eventPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal
      (div_nonneg (M.eventRate_nonneg e n) hnn), smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ h]

private def productValue (u : V → ℝ) (n : V → ℕ) := ∏ x, u x ^ n x
private def rest (u : V → ℝ) (n : V → ℕ) (i : V) := ∏ j ∈ Finset.univ.erase i, u j ^ n j
private def coeff (u : V → ℝ) (n : V → ℕ) (i : V) := rest u n i * (n i * u i ^ (n i - 1))

private lemma productValue_split (u : V → ℝ) (n : V → ℕ) (i : V) :
    productValue u n = rest u n i * u i ^ n i :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

private lemma productValue_update (u : V → ℝ) (n : V → ℕ) (i : V) (k : ℕ) :
    productValue u (Function.update n i k) = rest u n i * u i ^ k := by
  rw [productValue_split _ _ i, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma productValue_add (u : V → ℝ) (n : V → ℕ) (i : V) :
    productValue u (Function.update n i (n i + 1)) = productValue u n * u i := by
  rw [productValue_update, productValue_split _ _ i, pow_succ, mul_assoc]

private lemma coeff_mul (u : V → ℝ) (n : V → ℕ) (i : V) :
    coeff u n i * u i = n i * productValue u n := by
  by_cases h : n i = 0
  · simp [coeff, h]
  · rw [coeff, productValue_split _ _ i, ← mul_assoc, mul_assoc _ (u i ^ _), ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
    ring

-- Factor out the other cells without division: some survival factors can be zero.
private lemma gen_coord (M : Model V) (u : V → ℝ) (n : V → ℕ) (x : V) :
    (M.birth x * n x * (productValue u (Function.update n x (n x + 1)) - productValue u n) +
      M.death x * n x * (productValue u (Function.update n x (n x - 1)) - productValue u n)) +
      (∑ y, edge M x y * n x *
        (productValue u (Function.update n y (n y + 1)) - productValue u n)) =
      coeff u n x * (M.birth x * u x * (u x - 1) + M.death x * (1 - u x) +
        u x * ∑ y, edge M x y * (u y - 1)) := by
  have hD : (n x : ℝ) * productValue u (Function.update n x (n x - 1)) = coeff u n x := by
    rw [productValue_update, coeff]; ring
  simp only [productValue_add]
  have hC := coeff_mul u n x
  have hsum : (∑ y, edge M x y * n x * (productValue u n * u y - productValue u n)) =
      (coeff u n x * u x) * ∑ y, edge M x y * (u y - 1) := by
    rw [hC, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  linear_combination (M.birth x * (1 - u x) + M.death x) * hC + M.death x * hD

private def oneCellSurvival (M : Model V) (v : V → ℝ) (x : V) := if x = M.target then 0 else 1 - v x

private lemma mutation_term (M : Model V) (s : V → ℝ≥0) (v : V → ℝ) (x : V) :
    ∑ y, edge (M.withSeeding s) x y * (oneCellSurvival M v y - 1) = -forcing M s v x := by
  classical
  have hh (y : V) : edge (M.withSeeding s) x y * (oneCellSurvival M v y - 1) =
      -(if y = M.target then edge (M.withSeeding s) x M.target else 0) -
        edge (unseeded M) x y * v y := by
    by_cases ht : y = M.target
    · subst y; simp [oneCellSurvival, edge, unseeded, Model.withSeeding]
    · simp [oneCellSurvival, edge, unseeded, Model.withSeeding, ht]
  simp only [hh, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ,
    ↓reduceIte, forcing, neg_add_rev]; ring

private lemma generator (M : Model V) (s : V → ℝ≥0) (v : V → ℝ) (n : V → ℕ)
    (ht : n M.target = 0) : ∑ e, (M.withSeeding s).eventRate e n *
      (productValue (oneCellSurvival M v) (eventSucc e n) - productValue (oneCellSurvival M v) n) =
      ∑ x, coeff (oneCellSurvival M v) n x * (if x = M.target then 0 else -field M s v x) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_assoc]
  trans coeff (oneCellSurvival M v) n x *
      ((M.withSeeding s).birth x * oneCellSurvival M v x * (oneCellSurvival M v x - 1) +
    (M.withSeeding s).death x * (1 - oneCellSurvival M v x) +
      oneCellSurvival M v x * ∑ y, edge (M.withSeeding s) x y * (oneCellSurvival M v y - 1))
  · exact gen_coord (M.withSeeding s) _ n x
  rw [mutation_term]
  by_cases hx : x = M.target
  · simp [hx, coeff, ht]
  · simp only [oneCellSurvival, ite_eq_right hx, field, loss, Model.fitness, Model.withSeeding]
    ring

private lemma tail_iff_safe (M : Model V) (z : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂M.inputMeasure, (ENNReal.ofReal t < M.hittingTime z ω) ↔
      safe {n | 0 < n M.target} (holdRate M.eventRate) (M.initialState z) t ω := by
  classical
  filter_upwards [jump_hit M z, positive_clocks M] with ω hω hE
  have hmono : Monotone (jumpTimes M z ω) := monotone_nat_of_le_succ fun j => by
    simp only [jumpTimes, JumpHold.jumpTime, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (hE j).le (holdRate_pos _ M.eventRate_nonneg _).le)
  rw [hω]
  constructor
  · intro h j hle hhit
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle)) (h.trans_le (iInf₂_le j hhit))
  · intro h
    by_cases hex : ∃ j, 0 < jumpStates M z ω j M.target
    · have hlt : t < jumpTimes M z ω (Nat.find hex) :=
        lt_of_not_ge fun hle => h _ hle (Nat.find_spec hex)
      apply ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hlt).trans_le
      exact le_iInf₂ fun j hj => ENNReal.ofReal_le_ofReal (hmono (Nat.find_min' hex hj))
    · rw [iInf₂_eq_top.mpr (fun j hj => (hex ⟨j, hj⟩).elim)]
      exact ENNReal.ofReal_lt_top

-- The product solves the killed backward equation on count vectors, with initial payoff one
-- on target-free states and zero otherwise. The cutoff in `finite_horizon` is at elapsed time.
private lemma finite_product (M : Model V) (s : V → ℝ≥0) (v : ℝ → V → ℝ)
    (h0 : v 0 = 0) (hb : ∀ t ≥ 0, v t ∈ Icc 0 1)
    (hd : ∀ t ≥ 0, ∀ x ≠ M.target, HasDerivAt (fun u => v u x) (field M s (v t) x) t)
    (z : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (M.withSeeding s).inputMeasure.real {ω | ENNReal.ofReal t < (M.withSeeding s).hittingTime z ω} =
      oneCellSurvival M (v t) M.root ^ z := by
  classical
  let P := M.withSeeding s
  let φ (n : V → ℕ) (u : ℝ) := productValue (oneCellSurvival M (v u)) n
  let A := {n : V → ℕ | 0 < n M.target}
  let q := holdRate P.eventRate
  let K := jumpPMF P.eventRate eventSucc P.eventRate_nonneg
  have hcU (x : V) : ContinuousOn (fun r => oneCellSurvival M (v r) x) (Ici 0) := by
    by_cases hx : x = M.target
    · simpa only [oneCellSurvival, hx, ite_true] using
        (continuousOn_const (c := (0 : ℝ)) (s := Ici (0 : ℝ)))
    · simp only [oneCellSurvival, ite_eq_right hx]
      exact continuousOn_const.sub (fun u hu => (hd u hu x hx).continuousAt.continuousWithinAt)
  have hc (n : V → ℕ) : ContinuousOn (φ n) (Ici 0) :=
    continuousOn_finsetProd _ fun x _ => (hcU x).pow _
  have hbU (u : ℝ) (hu : 0 ≤ u) (x : V) : oneCellSurvival M (v u) x ∈ Icc 0 1 := by
    have lo := (hb u hu).1 x
    have hi := (hb u hu).2 x
    change 0 ≤ v u x at lo
    change v u x ≤ 1 at hi
    by_cases hx : x = M.target <;> simp [oneCellSurvival, hx, lo, hi]
  have hB (n : V → ℕ) (u : ℝ) (hu : 0 ≤ u) : ‖φ n u‖ ≤ 1 := by
    change ‖∏ x, oneCellSurvival M (v u) x ^ n x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun x _ => pow_nonneg (hbU u hu x).1 _)]
    exact Finset.prod_le_one₀ (fun x _ => pow_nonneg (hbU u hu x).1 _)
      (fun x _ => pow_le_one₀ (hbU u hu x).1 (hbU u hu x).2)
  have hz (n : V → ℕ) (hn : n ∈ A) (u : ℝ) (_ : 0 ≤ u) : φ n u = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ M.target)
      (by simp [oneCellSurvival, zero_pow (Nat.ne_of_gt hn)])
  have hi (n : V → ℕ) (hn : n ∉ A) : φ n 0 = 1 := by
    refine Finset.prod_eq_one fun x _ => ?_
    have hn' : n M.target = 0 := Nat.eq_zero_of_not_pos hn
    by_cases he : x = M.target <;> simp [oneCellSurvival, h0, he, hn']
  have hK (n : V → ℕ) : ContinuousOn (fun u => ∫ y, φ y u ∂(K n).toMeasure) (Ici 0) := by
    have key (u : ℝ) : (∫ y, φ y u ∂(K n).toMeasure) =
        (∑ e, P.eventRate e n * (φ (eventSucc e n) u - φ n u)) / q n + φ n u := by
      rw [← jump_mean P n (fun y => φ y u),
        mul_div_cancel_left₀ _ (holdRate_pos _ P.eventRate_nonneg n).ne', sub_add_cancel]
    simp_rw [key]
    exact ((continuousOn_finsetSum _ fun e _ => continuousOn_const.mul
      ((hc _).sub (hc _))).div_const _).add (hc n)
  have hD (n : V → ℕ) (hn : n ∉ A) (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt (φ n)
      (q n * ((∫ y, φ y u ∂(K n).toMeasure) - φ n u)) (Ici u) u := by
    have hDU (x : V) : HasDerivAt (fun a => oneCellSurvival M (v a) x)
        (if x = M.target then 0 else -field M s (v u) x) u := by
      by_cases hx : x = M.target
      · simpa only [oneCellSurvival, hx, ite_true] using (hasDerivAt_const u (0 : ℝ))
      · simpa [oneCellSurvival, hx] using (hd u hu x hx).const_sub 1
    have hj := jump_mean P n (fun y => φ y u)
    rw [show q n * ((∫ y, φ y u ∂(K n).toMeasure) - φ n u) = _ from hj]
    change HasDerivWithinAt (φ n) (∑ e, (M.withSeeding s).eventRate e n *
      (productValue (oneCellSurvival M (v u)) (eventSucc e n) -
        productValue (oneCellSurvival M (v u)) n)) (Ici u) u
    rw [generator _ _ _ _ (Nat.eq_zero_of_not_pos hn)]
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun x a => oneCellSurvival M (v a) x ^ n x)
      (fun x _ => (hDU x).fun_pow (n x))).hasDerivWithinAt.congr_deriv ?_
    exact Finset.sum_congr rfl fun x _ => by simp only [coeff, rest, smul_eq_mul]; ring
  have hf := finite_horizon (K := K) (holdRate_pos _ P.eventRate_nonneg) hc hB hz hi hK hD
    (P.initialState z) ht (nonexplosion P _)
  have hset := tail_iff_safe P z t ht
  change P.inputMeasure.real _ = _
  rw [Measure.real, measure_congr (show {ω | ENNReal.ofReal t < P.hittingTime z ω}
      =ᵐ[P.inputMeasure]
    {ω | safe A q (P.initialState z) t ω} from hset)]
  change (JumpHold.inputMeasure K).real _ = _
  rw [hf]
  simp [φ, productValue, Model.initialState, Pi.single_apply, pow_ite, P, Model.withSeeding]

end Bridge

open MeasureTheory ProbabilityTheory Filter Topology Real
open Domains.Biology.CancerGenomics.TypeGraphHittingTime
open scoped NNReal ENNReal

/-- **Limit law of the centred target hitting time.** Let `M` be a model whose type graph is
acyclic, whose root is not the target, whose root fitness is positive, `λ > 0`, and in which
every type other than the root and the target is less fit than the root, `λ(x) < λ`. Start from
`z` root cells. Let `s_k → 0` be target seeding rates such that the total target weight `φ_N` of
`M.withSeeding s_k` (the model with `ν(x, N) = s_k(x)` and all other rates unchanged) is
positive for every `k`, and let `μ_k` and `T_k` be its centring and target hitting time. Then for
every real `t`,

$$P\big(T_k > \mu_k + t\big) \to
  \Big(\frac{\lambda/\alpha}{1 + e^{\lambda t}} + \frac{\beta}{\alpha}\Big)^z,$$

with the root's `α`, `β` and `λ = α - β`. The event is written `ENNReal.ofReal (μ_k + t) < T_k`
in `ℝ≥0∞`, which is `T_k > μ_k + t` when `μ_k + t ≥ 0`; this holds for all large `k`, since
`μ_k → ∞` (`Model.tendsto_centring_withSeeding`).

Source: M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with
applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866,
Theorem 1, equation (4). -/
public theorem tendsto_hittingTime {V : Type*} [Fintype V] [DecidableEq V]
    (M : Model V) (hM : M.Assumptions) (z : ℕ) (s : ℕ → V → ℝ≥0)
    (hs : Tendsto s atTop (𝓝 0))
    (hphi : ∀ k, 0 < (M.withSeeding (s k)).totalWeight M.target) (t : ℝ) :
    Tendsto (fun k => (M.withSeeding (s k)).inputMeasure.real
        {ω | ENNReal.ofReal ((M.withSeeding (s k)).centring + t) <
          (M.withSeeding (s k)).hittingTime z ω})
      atTop (𝓝 (hittingLimit (M.birth M.root) (M.death M.root) z t)) := by
  classical
  choose v h0 hb hd using fun k => WeightedBalance.exists_candidate M (s k)
  have hv (k) : WeightedBalance.Curve M (s k) (v k) := ⟨h0 k, hb k, hd k⟩
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (WeightedBalance.root_limit M hM s hs hphi t v hv)).pow z
  have hL := hM.rootFitness_pos
  have ha : (0 : ℝ) < M.birth M.root := (M.death M.root).coe_nonneg.trans_lt (sub_pos.mp hL)
  have hind : 1 - M.rootFitness / (M.birth M.root : ℝ) * exp (M.rootFitness * t) /
      (1 + exp (M.rootFitness * t)) =
        M.rootFitness / M.birth M.root / (1 + exp (M.rootFitness * t)) +
        M.death M.root / M.birth M.root := by
    have hpos : 0 < 1 + exp (M.rootFitness * t) := by positivity
    have hid : M.rootFitness = (M.birth M.root : ℝ) - M.death M.root := rfl
    generalize exp (M.rootFitness * t) = e at *
    rw [hid]
    field_simp
    ring
  change Tendsto _ _ (𝓝 ((1 - M.rootFitness / (M.birth M.root : ℝ) * exp (M.rootFitness * t) /
    (1 + exp (M.rootFitness * t))) ^ z)) at h
  rw [hind] at h
  refine h.congr' ?_
  have hc := M.tendsto_centring_withSeeding hM.acyclic hM.root_ne_target hL s hs hphi
  filter_upwards [hc.eventually_ge_atTop (-t)] with k hk
  rw [Bridge.finite_product M (s k) (v k) (h0 k) (hb k) (hd k) z _ (by linarith)]
  simp [Bridge.oneCellSurvival, hM.root_ne_target]

end WantedExt.Biology.CancerGenomics.TypeGraphHittingTimeWanted
