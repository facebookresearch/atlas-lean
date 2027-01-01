/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SeededClones.CloneMoments
public import MathlibExt.Probability.Process.PoissonFutureReward
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition

/-!
# Restarting a clone at a fixed time

Let `X` be the clone count path with birth and death rates `b, d ≥ 0`. For a nonnegative
extended-real measurable test `F` of a count vector and a path, let `R(y) = E_y[F(y, X)]`,
where `E_y` refers to a fresh path started from `y`. For any initial vector `x` and deterministic
time `s ≥ 0`, the joint law of the state and future path satisfies
`E_x[F(X(s), u ↦ X(s + u))] = E_x[R(X(s))]`, with `u ≥ 0`.

## References

* [M. D. Nicholson, D. Cheek and T. Antal, *Sequential mutations in exponentially growing
  populations* (Methods, Lemma 1)][nicholson2023sequential].
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.CancerGenomics.SequentialMutants.Seeded

open ProbabilityTheory.PoissonFutureReward

section
open ProbabilityTheory.IsRateMatrix (measurable_ctmcCons)
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Real
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Probability.Process.EventJumpHold
open scoped NNReal ENNReal

private abbrev Step (S : Type*) := (S → S) × ℝ
private abbrev Stream (S : Type*) := ℕ → Step S

private lemma prepend_tail {S : Type*} (w : Stream S) : ctmcCons (w 0) (ctmcShift 1 w) = w := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [ctmcCons, ctmcShift, Nat.add_comm]

private lemma prepend_preserving {S : Type*} [MeasurableSpace S] (K : S → PMF S) :
    MeasurePreserving (fun p : Step S × Stream S => ctmcCons p.1 p.2)
      ((JumpHold.stepMeasure K).prod (JumpHold.inputMeasure K)) (JumpHold.inputMeasure K) := by
  refine ⟨measurable_ctmcCons, ?_⟩
  unfold JumpHold.inputMeasure
  rw [← ctmc_map_first_infinitePi (JumpHold.stepMeasure K), Measure.map_map measurable_ctmcCons
    ((measurable_pi_apply 0).prodMk (Measurable.of_eval (fun k => measurable_pi_apply (1 + k))))]
  simp only [Function.comp_def, prepend_tail, Measure.map_id']

private lemma first_path {S : Type*} (q : S → ℝ) (x : S) (a : Step S) (w : Stream S) {u : ℝ} (hu :
    0 ≤ u)
    (hdiv : Tendsto (JumpHold.jumpTime q (a.1 x) w) atTop atTop) :
    JumpHold.path q x (ctmcCons a w) u = if u < a.2 / q x then x else JumpHold.path q (a.1 x) w
      (u - a.2 / q x) := by
  have hT (n : ℕ) : JumpHold.jumpTime q x (ctmcCons a w) (n + 1) = a.2 / q x +
    JumpHold.jumpTime q (a.1 x) w n := by
    rw [JumpHold.jumpTime_succ_eq, ctmcShift_one_ctmcCons]; rfl
  split_ifs with h
  · have h1 : u < JumpHold.jumpTime q x (ctmcCons a w) (0 + 1) := by simpa only [hT, jumpTime_zero,
    add_zero] using h
    rw [← JumpHold.stateAt_eq_path hu h1, JumpHold.stateAt]
    exact ite_eq_left h
  · obtain ⟨n, hn⟩ := (hdiv.eventually_gt_atTop (u - a.2 / q x)).exists
    have h' : u < JumpHold.jumpTime q x (ctmcCons a w) (n + 1) := by rw [hT]; linarith
    rw [← JumpHold.stateAt_eq_path hu h', JumpHold.stateAt, show ctmcCons a w 0 = a from rfl,
      ite_eq_right h, ctmcShift_one_ctmcCons]
    exact JumpHold.stateAt_eq_path (sub_nonneg.mpr (le_of_not_gt h)) hn

private lemma path_residual {S : Type*} {q : S → ℝ} {x : S} (hq : 0 < q x) (a : Step S) (w :
    Stream S)
    {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hdiv : Tendsto (JumpHold.jumpTime q (a.1 x) w) atTop atTop) :
    JumpHold.path q x (ctmcCons a w) (s + u) = JumpHold.path q x
      (ctmcCons (a.1, a.2 - q x * s) w) u := by
  rw [first_path q x a w (add_nonneg hs hu) hdiv, first_path q x (a.1, a.2 - q x * s) w hu hdiv]
  have ht : (a.2 - q x * s) / q x = a.2 / q x - s := by rw [sub_div, mul_div_cancel_left₀ _ hq.ne']
  simp only [ht, show u < a.2 / q x - s ↔ s + u < a.2 / q x by constructor <;> intro h <;> linarith]
  split_ifs <;> try rfl
  congr 1
  ring

/-- Clone count trajectories indexed by nonnegative time. -/
abbrev PathSpace := ℝ≥0 → Counts
/-- The future count trajectory from a fixed observation time. -/
abbrev future (b d : ℝ≥0) (x : Counts) (w : Steps 1) (s : ℝ) : PathSpace :=
    fun u => cpath b d x w (s + u)

private lemma meas_future (b d : ℝ≥0) (x : Counts) :
    Measurable (fun p : ℝ × Steps 1 => future b d x p.2 p.1) :=
  Measurable.of_eval fun u => (meas_cpath b d x).comp
    ((measurable_fst.add_const (u : ℝ)).prodMk measurable_snd)

private lemma residual_input {S : Type*} [MeasurableSpace S] (K : S → PMF S) {c : ℝ} (hc : 0 ≤ c)
    (H : Stream S → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ w, if c < (w 0).2 then H (ctmcCons ((w 0).1, (w 0).2 - c) (ctmcShift 1 w)) else 0
      ∂JumpHold.inputMeasure K) =
      ENNReal.ofReal (exp (-c)) * ∫⁻ w, H w ∂JumpHold.inputMeasure K := by
  let μ := JumpHold.inputMeasure K
  let R := Measure.infinitePi fun x => (K x).toMeasure
  let J (a : Step S) (w : Stream S) := H (ctmcCons a w)
  have hJ : Measurable (Function.uncurry J) := hH.comp measurable_ctmcCons
  let I (a : Step S) := ∫⁻ w, J a w ∂μ
  have hI : Measurable I := hJ.lintegral_prod_right'
  let sh (a : Step S) : Step S := (a.1, a.2 - c)
  have hmsh : Measurable sh := measurable_fst.prodMk (measurable_snd.sub_const _)
  let g (w : Stream S) := if c < (w 0).2 then H (ctmcCons (sh (w 0)) (ctmcShift 1 w)) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_lt measurable_const
    (measurable_pi_apply 0).snd)
    (hJ.comp ((hmsh.comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval (fun k => measurable_pi_apply (1 + k))))) measurable_const
  change (∫⁻ w, g w ∂μ) = _
  rw [← (prepend_preserving K).lintegral_comp hg, ← (prepend_preserving K).lintegral_comp hH,
    lintegral_prod (fun p : Step S × Stream S => g (ctmcCons p.1 p.2))
      (hg.comp measurable_ctmcCons).aemeasurable,
    lintegral_prod (fun p : Step S × Stream S => H (ctmcCons p.1 p.2)) hJ.aemeasurable]
  have hstep (a : Step S) : (∫⁻ w, g (ctmcCons a w) ∂μ) = if c < a.2 then I (sh a) else 0 := by
    simp only [g, ctmcCons, ctmcShift_one_ctmcCons]; split_ifs <;> simp [I, J]
  change (∫⁻ a, ∫⁻ w, g (ctmcCons a w) ∂μ ∂JumpHold.stepMeasure K) = _
  simp_rw [hstep]
  change (∫⁻ a, (if c < a.2 then I (sh a) else 0) ∂R.prod (expMeasure 1)) = _ * ∫⁻ a,
    I a ∂R.prod (expMeasure 1)
  have expProbability : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure one_pos
  rw [lintegral_prod (fun a : Step S => if c < a.2 then I (sh a) else 0)
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (hI.comp hmsh) measurable_const).aemeasurable, lintegral_prod I hI.aemeasurable,
    ← lintegral_const_mul _ (hI.lintegral_prod_right' (ν := expMeasure 1))]
  apply lintegral_congr
  intro ξ
  exact residual_clock hc (fun e => I (ξ, e)) (hI.comp (measurable_const.prodMk measurable_id))

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Real
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Probability.Process.EventJumpHold
open scoped NNReal ENNReal

/-- Law of the sequence of steps driving one clone. -/
abbrev cloneLaw (b d : ℝ≥0) := exactMeasure (cloneRates b d) 1
private abbrev jumpT (b d : ℝ≥0) (x : Counts) (w : Steps 1) := JumpHold.jumpTime (clock b d) x w
private abbrev delay (b d : ℝ≥0) (x : Counts) (a : Step Counts) := a.2 / clock b d x
private abbrev Payoff := Counts → ℝ → Steps 1 → ℝ≥0∞

private def cutPay (b d : ℝ≥0) (F : Payoff) (n : ℕ) (x : Counts) (s : ℝ) (w : Steps 1) :=
  if s < jumpT b d x w n then F x s w else 0

private def MeasurablePayoff (F : Payoff) := ∀ x, Measurable (Function.uncurry (F x))

private def RespectsFirstJump (b d : ℝ≥0) (F : Payoff) := ∀ x s, 0 ≤ s → ∀ a : Step Counts,
    delay b d x a ≤ s →
  ∀ᵐ w ∂cloneLaw b d, F x s (ctmcCons a w) = F (a.1 x) (s - delay b d x a) w

private lemma meas_cutPay (b d : ℝ≥0) {F : Payoff} (hF : MeasurablePayoff F) (n : ℕ) :
    MeasurablePayoff (cutPay b d F n) := by
  intro x
  exact Measurable.ite (measurableSet_lt measurable_fst ((Finset.measurable_sum _ fun j _ =>
    measurable_holdingTime (clock b d) x j).comp measurable_snd)) (hF x) measurable_const

private lemma cut_step_ae (b d : ℝ≥0) {F : Payoff} (hp : RespectsFirstJump b d F) (n : ℕ) (x :
    Counts) (s : ℝ) (hs : 0 ≤ s) (a : Step Counts) :
    let h := delay b d x
    ∀ᵐ w ∂cloneLaw b d, cutPay b d F (n + 1) x s (ctmcCons a w) =
      (if s < h a then F x s (ctmcCons a w) else 0) +
      (if s < h a then 0 else cutPay b d F n (a.1 x) (s - h a) w) := by
  intro h
  have ht (w : Steps 1) : jumpT b d x (ctmcCons a w) (n + 1) = h a + jumpT b d (a.1 x) w n := by
    unfold jumpT; rw [JumpHold.jumpTime_succ_eq, ctmcShift_one_ctmcCons]; rfl
  by_cases hsa : s < h a
  · filter_upwards [JumpHold.ae_clock_nonneg (jumps b d)] with w hclock
    have hnn := JumpHold.jumpTime_nonneg (holdRate_pos _ (eventRate_nonneg (cloneRates b d) 1))
      hclock (a.1 x) n
    have hlt : s < jumpT b d x (ctmcCons a w) (n + 1) := (ht w) ▸ (lt_add_of_lt_of_nonneg hsa hnn)
    simp only [cutPay, ite_eq_left hlt, ite_eq_left hsa, add_zero]
  · filter_upwards [hp x s hs a (le_of_not_gt hsa)] with w hw
    have hiff : s < jumpT b d x (ctmcCons a w) (n + 1) ↔ s - h a < jumpT b d (a.1 x) w n :=
      by rw [ht]; constructor <;> intro H <;> linarith
    simp only [cutPay, ite_eq_right hsa, zero_add, hw, hiff]
    rfl

private lemma decomp_mp {A W : Type*} [MeasurableSpace A] [MeasurableSpace W] {ν : Measure A} {μ :
    Measure W}
    [SFinite μ] (cons : A × W → W) (mp : MeasurePreserving cons (ν.prod μ) μ)
    {C G : W → ℝ≥0∞} {L : A × W → ℝ≥0∞} (hc : Measurable C) (hg : Measurable G) (hl : Measurable L)
    (he : ∀ a, ∀ᵐ w ∂μ, C (cons (a, w)) = G (cons (a, w)) + L (a, w)) :
    (∫⁻ w, C w ∂μ) = (∫⁻ w, G w ∂μ) + ∫⁻ a, ∫⁻ w, L (a, w) ∂μ ∂ν := by
  rw [← mp.lintegral_comp hc, ← mp.lintegral_comp hg, ← lintegral_prod L hl.aemeasurable,
    ← lintegral_add_left (f := fun p => G (cons p)) (hg.comp mp.measurable),
    lintegral_prod (fun p => C (cons p)) (hc.comp mp.measurable).aemeasurable,
    lintegral_prod (fun p => G (cons p) + L p) ((hg.comp mp.measurable).add hl).aemeasurable]
  exact lintegral_congr fun a => lintegral_congr_ae (he a)

private lemma MeasurablePayoff.slice {F : Payoff} (hF : MeasurablePayoff F) (x : Counts) (s : ℝ) :
    Measurable (F x s) := by
  change Measurable (Function.uncurry (F x) ∘ (fun w : Steps 1 => (s, w)))
  exact (hF x).comp (measurable_const.prodMk measurable_id)

private lemma cut_step (b d : ℝ≥0) {F : Payoff} (hF : MeasurablePayoff F) (hp :
    RespectsFirstJump b d F) (n : ℕ) (x : Counts) (s : ℝ) (hs : 0 ≤ s) :
    let μ := cloneLaw b d
    let ν := JumpHold.stepMeasure (jumps b d)
    (∫⁻ w, cutPay b d F (n + 1) x s w ∂μ) = (∫⁻ w, if s < delay b d x (w 0) then F x s w else 0 ∂μ)
      +
      ∫⁻ a, if s < delay b d x a then 0 else ∫⁻ w, cutPay b d F n (a.1 x)
        (s - delay b d x a) w ∂μ ∂ν := by
  let μ := cloneLaw b d
  let ν := JumpHold.stepMeasure (jumps b d)
  let h := delay b d x
  have hh : Measurable h := measurable_snd.div_const _
  let G (w : Steps 1) := if s < h (w 0) then F x s w else 0
  let L (p : Step Counts × Steps 1) := if s < h p.1 then 0 else cutPay b d F n (p.1.1 x)
    (s - h p.1) p.2
  have hG : Measurable G := Measurable.ite (measurableSet_lt measurable_const
    (hh.comp (measurable_pi_apply 0)))
    ((hF x).comp (measurable_const.prodMk measurable_id)) measurable_const
  have hmcut : Measurable (fun p : Counts × ℝ × Steps 1 => cutPay b d F n p.1 p.2.1 p.2.2) :=
    measurable_from_prod_countable_right (meas_cutPay b d hF n)
  let B (p : Step Counts × Steps 1) : Counts × ℝ × Steps 1 := (p.1.1 x, s - h p.1, p.2)
  have hB₁ : Measurable (fun p : Step Counts × Steps 1 => p.1.1 x) :=
    (measurable_pi_apply x).comp measurable_fst.fst
  have hB₂ : Measurable (fun p : Step Counts × Steps 1 => s - h p.1) :=
    measurable_const.sub (hh.comp measurable_fst)
  have hB : Measurable B := hB₁.prodMk (hB₂.prodMk measurable_snd)
  have hBL := hmcut.comp hB
  have hL : Measurable L := by
    change Measurable (fun p : Step Counts × Steps 1 => if s < h p.1 then 0 else
      ((fun z : Counts × ℝ × Steps 1 => cutPay b d F n z.1 z.2.1 z.2.2) ∘ B) p)
    exact Measurable.ite (p := fun p : Step Counts × Steps 1 => s < h p.1)
      (measurableSet_lt measurable_const (hh.comp measurable_fst)) measurable_const hBL
  let cons (p : Step Counts × Steps 1) := ctmcCons p.1 p.2
  have mp : MeasurePreserving cons (ν.prod μ) μ := prepend_preserving (jumps b d)
  have hc := (meas_cutPay b d hF (n + 1)).slice x s
  change (∫⁻ w, cutPay b d F (n + 1) x s w ∂μ) = (∫⁻ w, G w ∂μ) + _
  have hde := decomp_mp cons mp (C := cutPay b d F (n + 1) x s) (G := G) (L := L) hc hG hL
    (fun a => cut_step_ae b d hp n x s hs a)
  refine hde.trans (congrArg ((∫⁻ w, G w ∂μ) + ·) ?_)
  apply lintegral_congr
  intro a
  change (∫⁻ w, if s < h a then 0 else cutPay b d F n (a.1 x) (s - h a) w ∂μ) =
    if s < h a then 0 else _
  by_cases hsa : s < h a <;> simp only [hsa, ↓reduceIte, lintegral_zero]
  rfl

private lemma integral_cut_limit (b d : ℝ≥0) {F : Payoff} (hF : MeasurablePayoff F) (x : Counts)
    (s : ℝ) :
    (∫⁻ w, F x s w ∂cloneLaw b d) = ⨆ n, ∫⁻ w, cutPay b d F n x s w ∂cloneLaw b d := by
  let μ := cloneLaw b d
  let C (n : ℕ) := cutPay b d F n x s
  have hmono : ∀ᵐ w ∂μ, Monotone (fun n => C n w) := by
    filter_upwards [JumpHold.ae_clock_nonneg (jumps b d)] with w hw
    intro i j hij
    have ht := jumpTime_mono (x := x) (holdRate_pos _ (eventRate_nonneg (cloneRates b d) 1)) hw hij
    change (if s < jumpT b d x w i then _ else 0) ≤ if s < jumpT b d x w j then _ else 0
    split_ifs with h h' h' <;> first | exact le_rfl | exact zero_le | exact
      (h' (h.trans_le ht)).elim
  have hsup : ∀ᵐ w ∂μ, F x s w = ⨆ n, C n w := by
    filter_upwards [nonexplosion b d x] with w hN
    obtain ⟨n, hn⟩ := (hN.eventually_gt_atTop s).exists
    apply le_antisymm
    · apply le_iSup_of_le n
      exact (ite_eq_left hn).ge
    · refine iSup_le fun n => ?_
      unfold C cutPay
      split_ifs <;> simp
  exact (lintegral_congr_ae hsup).trans (lintegral_iSup'
    (fun n => ((meas_cutPay b d hF n).slice x s).aemeasurable) hmono)

private lemma integral_eq_of_peel (b d : ℝ≥0) {F G : Payoff} (hF : MeasurablePayoff F) (hG :
    MeasurablePayoff G) (hpF : RespectsFirstJump b d F) (hpG : RespectsFirstJump b d G)
    (hbase : ∀ x s, 0 ≤ s → (∫⁻ w, if s < delay b d x (w 0) then F x s w else 0 ∂cloneLaw b d) =
      ∫⁻ w, if s < delay b d x (w 0) then G x s w else 0 ∂cloneLaw b d) (x : Counts) (s : ℝ) (hs :
        0 ≤ s) :
    (∫⁻ w, F x s w ∂cloneLaw b d) = ∫⁻ w, G x s w ∂cloneLaw b d := by
  rw [integral_cut_limit b d hF, integral_cut_limit b d hG]
  refine iSup_congr fun n => ?_
  induction n generalizing x s with
  | zero => simp [cutPay, jumpT, jumpTime_zero, not_lt.mpr hs]
  | succ n ih =>
    rw [cut_step b d hF hpF n x s hs, cut_step b d hG hpG n x s hs, hbase x s hs]
    congr 1
    apply lintegral_congr
    intro a
    split_ifs with h
    · rfl
    · exact ih _ _ (sub_nonneg.mpr (le_of_not_gt h))

end

section
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open Domains.Biology.CancerGenomics.SequentialMutants
open MathlibExt.Probability.Process.EventJumpHold
open scoped NNReal ENNReal

private lemma peel_path (b d : ℝ≥0) (x : Counts) (a : Step Counts) {s : ℝ} (hs : 0 ≤ s) (h :
    delay b d x a ≤ s) :
    ∀ᵐ w ∂cloneLaw b d, cpath b d x (ctmcCons a w) s = cpath b d (a.1 x) w (s - delay b d x a) ∧
      future b d x (ctmcCons a w) s = future b d (a.1 x) w (s - delay b d x a) := by
  filter_upwards [nonexplosion b d (a.1 x)] with w hw
  refine ⟨(first_path _ x a w hs hw).trans (ite_eq_right (not_lt.mpr h)), ?_⟩
  funext u
  unfold future cpath
  rw [first_path _ x a w (add_nonneg hs u.coe_nonneg) hw,
    ite_eq_right (not_lt.mpr (h.trans (le_add_of_nonneg_right u.coe_nonneg)))]
  congr 1
  ring

private lemma no_jump (b d : ℝ≥0) (x : Counts) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ w ∂cloneLaw b d, s < delay b d x (w 0) → cpath b d x w s = x ∧
      future b d x w s =
        future b d x (ctmcCons ((w 0).1, (w 0).2 - clock b d x * s) (ctmcShift 1 w)) 0 := by
  have mp : MeasurePreserving (ctmcShift (ι := Counts) 1) (cloneLaw b d) (cloneLaw b d) :=
    ⟨Measurable.of_eval (fun k => measurable_pi_apply (1 + k)), ctmc_map_shift_infinitePi
      (JumpHold.stepMeasure (jumps b d)) 1⟩
  filter_upwards [mp.quasiMeasurePreserving.ae (ae_all_iff.mpr (nonexplosion b d))] with w hw h
  have hq := holdRate_pos _ (eventRate_nonneg (cloneRates b d) 1) x
  have h0 := first_path _ x (w 0) (ctmcShift 1 w) hs (hw ((w 0).1 x))
  rw [prepend_tail, ite_eq_left h] at h0
  refine ⟨h0, ?_⟩
  funext u
  have H := path_residual hq (w 0) (ctmcShift 1 w) hs u.coe_nonneg (hw ((w 0).1 x))
  simpa only [future, prepend_tail, zero_add] using H

/-- Mean of a test of the current count and a freshly restarted path. -/
def restartKernel (b d : ℝ≥0) (F : Counts × PathSpace → ℝ≥0∞) (x : Counts) :=
  ∫⁻ w, F (x, future b d x w 0) ∂cloneLaw b d

private def directPay (b d : ℝ≥0) (F : Counts × PathSpace → ℝ≥0∞) : Payoff :=
  fun x s w => F (cpath b d x w s, future b d x w s)

private def kernelPay (b d : ℝ≥0) (F : Counts × PathSpace → ℝ≥0∞) : Payoff :=
  fun x s w => restartKernel b d F (cpath b d x w s)

private lemma meas_future_fixed (b d : ℝ≥0) (x : Counts) (s : ℝ) :
    Measurable (fun w => future b d x w s) := by
  change Measurable ((fun p : ℝ × Steps 1 => future b d x p.2 p.1) ∘ fun w => (s, w))
  exact (meas_future b d x).comp (measurable_const.prodMk measurable_id)

private lemma no_jump_integrals (b d : ℝ≥0) (F : Counts × PathSpace → ℝ≥0∞) (hF : Measurable F) (x :
    Counts) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ w, if s < delay b d x (w 0) then directPay b d F x s w else 0 ∂cloneLaw b d) =
      ∫⁻ w, if s < delay b d x (w 0) then kernelPay b d F x s w else 0 ∂cloneLaw b d := by
  let c := clock b d x * s
  have hq := holdRate_pos _ (eventRate_nonneg (cloneRates b d) 1) x
  have hc : 0 ≤ c := mul_nonneg hq.le hs
  have hiff (w : Steps 1) : (s < delay b d x (w 0)) ↔ c < (w 0).2 := by
    rw [delay, lt_div_iff₀ hq, mul_comm]
  let H (w : Steps 1) := F (x, future b d x w 0)
  have hH : Measurable H := hF.comp (measurable_const.prodMk (meas_future_fixed b d x 0))
  have hmain := residual_input (jumps b d) hc H hH
  have hconst := residual_input (jumps b d) hc (fun _ => restartKernel b d F x) measurable_const
  calc
    _ = (∫⁻ w, if c < (w 0).2 then H (ctmcCons ((w 0).1, (w 0).2 - c) (ctmcShift 1 w)) else 0
      ∂cloneLaw b d) := by
      apply lintegral_congr_ae
      filter_upwards [no_jump b d x hs] with w hw
      by_cases h : s < delay b d x (w 0)
      · simp only [ite_eq_left h, ite_eq_left ((hiff w).mp h), directPay, (hw h).1, (hw h).2]; rfl
      · simp [h, mt (hiff w).mpr h]
    _ = ENNReal.ofReal (exp (-c)) * restartKernel b d F x := hmain
    _ = (∫⁻ w, if c < (w 0).2 then restartKernel b d F x else 0 ∂cloneLaw b d) := by
      change _ = ∫⁻ w, if c < (w 0).2 then restartKernel b d F x else 0 ∂JumpHold.inputMeasure
        (jumps b d)
      simpa using hconst.symm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [no_jump b d x hs] with w hw
      by_cases h : s < delay b d x (w 0)
      · simp [h, (hiff w).mp h, kernelPay, (hw h).1]
      · simp [h, mt (hiff w).mpr h]

/-- The joint law of the current count and subsequent trajectory is obtained by restarting from
the current count with fresh steps. -/
lemma clone_restart (b d : ℝ≥0) (F : Counts × PathSpace → ℝ≥0∞) (hF : Measurable F) (x : Counts)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ w, F (cpath b d x w s, future b d x w s) ∂cloneLaw b d) =
      ∫⁻ w, restartKernel b d F (cpath b d x w s) ∂cloneLaw b d := by
  apply integral_eq_of_peel b d (F := directPay b d F) (G := kernelPay b d F) _ _ _ _
    (no_jump_integrals b d F hF) x s hs
  · intro x; exact hF.comp ((meas_cpath b d x).prodMk (meas_future b d x))
  · intro x; exact (measurable_of_countable (restartKernel b d F)).comp (meas_cpath b d x)
  · intro x s hs a ha
    filter_upwards [peel_path b d x a hs ha] with w hw
    simp only [directPay, hw.1, hw.2]
  · intro x s hs a ha
    filter_upwards [peel_path b d x a hs ha] with w hw
    simp only [kernelPay, hw.1]

end

section
open MathlibExt.Probability.LinearBirthDeath
open Domains.Biology.CancerGenomics.SequentialMutants
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Real
open scoped NNReal ENNReal

private lemma convolution_sum {p q : ℕ → ℝ} {P Q : ℝ} (hp : HasSum p P) (hq : HasSum q Q)
    (hp₀ : ∀ n, 0 ≤ p n) (hq₀ : ∀ n, 0 ≤ q n) :
    HasSum (fun n => ∑ ij ∈ Finset.antidiagonal n, p ij.1 * q ij.2) (P * Q) := by
  have hpq := hp.summable.mul_of_nonneg hq.summable hp₀ hq₀
  have h := hp.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hq.summable hpq
  rw [hp.tsum_eq, hq.tsum_eq] at h
  rw [h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hpq).hasSum

private lemma transition_gf {b d t z : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (hz :
    z ∈ Set.Icc 0 1) (x : ℕ) :
    HasSum (fun n => transitionProb b d t x n * z ^ n) (gf b d z t ^ x) := by
  induction x with
  | zero =>
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    · funext n; simp [transitionProb, ite_mul]; split_ifs <;> simp_all
    · simp
  | succ x ih =>
    have hf := hasSum_kendall_gf hb hd hz ht
    have hc := convolution_sum hf ih
      (fun n => mul_nonneg (prob_nonneg hb hd ht n) (pow_nonneg hz.1 n))
      (fun n => mul_nonneg (transitionProb_nonneg hb hd ht x n) (pow_nonneg hz.1 n))
    rw [pow_succ']
    apply HasSum.congr_fun (f := fun n => ∑ ij ∈ Finset.antidiagonal n,
      (prob b d t ij.1 * z ^ ij.1) * (transitionProb b d t x ij.2 * z ^ ij.2)) hc
    intro n
    rw [transitionProb, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have h := Finset.mem_antidiagonal.mp hp
    rw [← h, pow_add]
    ring

private noncomputable def transitionPMF (b d : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (x : ℕ) : PMF ℕ := by
  have hs := hasSum_transitionProb b.coe_nonneg d.coe_nonneg ht x
  refine ⟨fun n => ENNReal.ofReal (transitionProb b d t x n),
    CompleteLattice.summable.hasSum_iff.mpr ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (transitionProb_nonneg b.coe_nonneg d.coe_nonneg ht x)
    hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

private theorem transition_law (b d : ℝ≥0) (x : Counts) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun w => cpath b d x w t 1) (transitionPMF b d ht (x 1)).toMeasure (cloneLaw b d) := by
  have hc : Measurable (fun w => cpath b d x w t) := by
    change Measurable ((fun p : ℝ × Steps 1 => cpath b d x p.2 p.1) ∘ fun w => (t, w))
    exact (meas_cpath b d x).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun w => cpath b d x w t 1) := (measurable_pi_apply (1 : Fin 2)).comp hc
  refine ⟨hm.aemeasurable, ext_pgf fun z hz => ?_⟩
  have h0 : gf b d z 0 = z := by simp [gf, area]
  have hpgf := clone_pgf_from x b d (gf b d z) (fun s hs => gf_mem b.coe_nonneg d.coe_nonneg hz hs)
    (fun s hs => gf_deriv b.coe_nonneg hz.2 hs) ht
  rw [h0] at hpgf
  rw [integral_map hm.aemeasurable measurable_from_nat.aestronglyMeasurable]
  refine hpgf.trans ?_
  rw [PMF.integral_eq_tsum (transitionPMF b d ht (x 1)) (fun n => z ^ n)
    (MathlibExt.Probability.integrable_pow_of_abs_le_one (X := fun n : ℕ => n) measurable_id
      (by simpa only [abs_of_nonneg hz.1] using hz.2)),
        ← (transition_gf b.coe_nonneg d.coe_nonneg ht hz (x 1)).tsum_eq]
  apply tsum_congr; intro n
  change _ = (ENNReal.ofReal (transitionProb b d t (x 1) n)).toReal * z ^ n
  rw [ENNReal.toReal_ofReal (transitionProb_nonneg b.coe_nonneg d.coe_nonneg ht (x 1) n)]

/-- The mean type-one count at a nonnegative age is its initial count times the exponential
growth factor. -/
lemma mean_from (b d : ℝ≥0) (x : Counts) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ w, (cpath b d x w t 1 : ℝ≥0∞) ∂cloneLaw b d) =
      ENNReal.ofReal ((x 1 : ℝ) * exp (((b : ℝ) - d) * t)) := by
  have hs := hasSum_mul_transitionProb b.coe_nonneg d.coe_nonneg ht (x 1)
  rw [(transition_law b d x ht).lintegral_comp (f := fun n :
    ℕ => (n : ℝ≥0∞)) measurable_from_nat.aemeasurable,
    lintegral_countable', ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (Nat.cast_nonneg _) (transitionProb_nonneg b.coe_nonneg d.coe_nonneg ht
        (x 1) n)) hs.summable]
  apply tsum_congr; intro n
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; rfl

end

end Domains.Biology.CancerGenomics.SequentialMutants.Seeded

end
