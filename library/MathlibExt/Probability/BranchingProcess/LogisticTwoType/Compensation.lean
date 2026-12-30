/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType
import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Compensation up to a jump cutoff and first exit

Start the jump–hold chain with a probability law on a countable space with measurable
singletons. Stop on leaving a finite set or at the given jump number. The exit state itself is
retained. For a positive time acceleration and finite rate measures, on any interval
`0 ≤ s ≤ t` the expected increment of a bounded real test equals the time integral of the expected
generator while active, also after multiplication by a bounded function of finitely many
earlier stopped observations.

The proof integrates each driving coordinate separately. When the next jump is later than the
observation times, its input can be omitted from the observations. Its clock contributes the
expected length of the part of the holding interval under consideration.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

/-! ### One holding interval -/

private def duration (s t b c : ℝ) : ℝ :=
  ∫ u in Set.Ioc s t, if b ≤ u ∧ u < c then (1 : ℝ) else 0

private lemma measurable_duration {Ω : Type*} [MeasurableSpace Ω] {b c : Ω → ℝ}
    (s t : ℝ) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun ω => duration s t (b ω) (c ω) := by
  have h : Measurable fun p : Ω × ℝ =>
      if b p.1 ≤ p.2 ∧ p.2 < c p.1 then (1 : ℝ) else 0 :=
    Measurable.ite ((measurableSet_le (hb.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hc.comp measurable_fst))) measurable_const measurable_const
  exact (StronglyMeasurable.integral_prod_right
    (f := fun ω u => if b ω ≤ u ∧ u < c ω then (1 : ℝ) else 0)
    (ν := volume.restrict (Set.Ioc s t)) h.stronglyMeasurable).measurable

private lemma duration_bound (s t b c : ℝ) :
    ‖duration s t b c‖ ≤ volume.real (Set.Ioc s t) := by
  simpa only [duration, one_mul] using norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Set.Ioc s t)
    (f := fun u => if b ≤ u ∧ u < c then (1 : ℝ) else 0)
    (C := 1) (by rw [Real.volume_Ioc]; finiteness) (fun u _ => by split <;> simp)

private lemma duration_zero {s c : ℝ} (h : c ≤ s) (t b : ℝ) : duration s t b c = 0 := by
  unfold duration
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  exact ite_eq_right fun h' => (h.trans hu.1.le).not_gt h'.2

private lemma clock_balance {s t q : ℝ} (hst : s ≤ t) (hq : 0 < q) (b : ℝ) :
    (expMeasure 1).real (Set.Ioc ((s - b) * q) ((t - b) * q)) =
      (∫ e, duration s t b (b + e / q) ∂expMeasure 1) * q := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let F (u : ℝ) := 1 - Real.exp (-((u - b) * q))
  have hc (u : ℝ) : (expMeasure 1).real (Set.Iic ((u - b) * q)) = F (max u b) := by
    rw [← cdf_eq_real, cdf_expMeasure_eq one_pos, one_mul]
    rcases le_total b u with h | h
    · rw [ite_eq_left (mul_nonneg (sub_nonneg.mpr h) hq.le), max_eq_left h]
    · rw [max_eq_right h]
      rcases h.eq_or_lt with rfl | h
      · simp [F]
      · rw [ite_eq_right (mul_neg_of_neg_of_pos (sub_neg.mpr h) hq).not_ge]
        simp [F]
  have hi : Integrable (Function.uncurry fun e u : ℝ =>
      if b ≤ u ∧ u < b + e / q then (1 : ℝ) else 0)
      ((expMeasure 1).prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
      (.of_forall fun p => by simp only [Function.uncurry]; split <;> simp)
    exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.add
        (measurable_fst.div_const q)))) measurable_const measurable_const
  have hi' (u : ℝ) :
      (∫ e, (if b ≤ u ∧ u < b + e / q then (1 : ℝ) else 0) ∂expMeasure 1) =
        (Set.Ici b).indicator (fun v => Real.exp (-((v - b) * q))) u := by
    by_cases h : b ≤ u
    · rw [Set.indicator_of_mem h]
      have he (e : ℝ) : u < b + e / q ↔ (u - b) * q < e := by
        rw [← lt_div_iff₀ hq]; constructor <;> intro <;> linarith
      simp only [h, true_and, he]
      change (∫ e, (Set.Ioi ((u - b) * q)).indicator (fun _ => (1 : ℝ)) e ∂expMeasure 1) = _
      rw [integral_indicator_const _ measurableSet_Ioi, ← Set.compl_Iic,
        probReal_compl_eq_one_sub measurableSet_Iic, hc, max_eq_left h, smul_eq_mul]
      unfold F
      ring
    · simp [h, Set.indicator, Set.mem_Ici]
  rw [show Set.Ioc ((s - b) * q) ((t - b) * q) =
    Set.Iic ((t - b) * q) \ Set.Iic ((s - b) * q) by ext; simp [and_comm],
    measureReal_sdiff (Set.Iic_subset_Iic.mpr (by gcongr)) measurableSet_Iic, hc, hc]
  unfold duration
  rw [integral_integral_swap hi]
  simp_rw [hi']
  rw [setIntegral_indicator measurableSet_Ici,
    setIntegral_congr_set (Filter.EventuallyEqSet.inter (.refl _ _) Ioi_ae_eq_Ici.symm),
    Set.Ioc_inter_Ioi]
  rcases le_total t b with h | h
  · rw [max_eq_right h, max_eq_right (hst.trans h), Set.Ioc_eq_empty h.not_gt,
      setIntegral_empty, zero_mul, sub_self]
  rw [max_eq_left h, ← intervalIntegral.integral_of_le (max_le hst h),
    ← intervalIntegral.integral_mul_const]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hd := (((hasDerivAt_id' u).sub_const b).mul_const q).neg.exp
  convert hd.const_sub 1 using 1
  simp only [Pi.neg_apply]
  ring

variable {S : Type*} [MeasurableSpace S]

/-- The generator with time accelerated by `K`, evaluated by integrating the increment of `f`
against the given rate measure. The integral is zero if the increment is not integrable. -/
def jumpGenerator (κ : S → Measure S) (K : ℝ) (f : S → ℝ) (x : S) : ℝ :=
  K * ∫ y, f y - f x ∂κ x

variable [Countable S] [MeasurableSingletonClass S] {κ : S → Measure S} {K : ℝ}
  {f : S → ℝ} {B : ℝ}

private lemma mean_jump (hκ : ∀ x, IsFiniteMeasure (κ x)) (hf : ∀ x, ‖f x‖ ≤ B)
    (x : S) (K : ℝ) :
    (∫ y, f y - f x ∂(jumpPMF κ x).toMeasure) * (holdRate κ x * K) =
      jumpGenerator κ K f x := by
  unfold jumpGenerator
  by_cases h0 : κ x Set.univ = 0
  · rw [show jumpPMF κ x = PMF.pure x by simp [jumpPMF, h0], PMF.toMeasure_pure,
      Measure.measure_univ_eq_zero.mp h0]
    simp
  have hi (μ : Measure S) [IsFiniteMeasure μ] : Integrable (fun y => f y - f x) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (B + B)
      (.of_forall fun y => (norm_sub_le _ _).trans (add_le_add (hf y) (hf x)))
  rw [PMF.integral_eq_tsum _ _ (hi _), integral_countable (hi (κ x)),
    ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [smul_eq_mul, smul_eq_mul, measureReal_def, ← holdRate_mul_jumpPMF h0 (measure_ne_top _ _) y]
  ring

private lemma one_step (hκ : ∀ x, IsFiniteMeasure (κ x)) (hf : ∀ x, ‖f x‖ ≤ B)
    (hK : 0 < K) {s t : ℝ} (hst : s ≤ t) (b : ℝ) (x : S) :
    (∫ a, ((if s < b + a.2 / (holdRate κ x * K) ∧ b + a.2 / (holdRate κ x * K) ≤ t
              then f (a.1 x) - f x else 0) -
            duration s t b (b + a.2 / (holdRate κ x * K)) * jumpGenerator κ K f x)
          ∂MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.stepMeasure
            (jumpPMF κ)) = 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let q := holdRate κ x * K
  have hq : 0 < q := mul_pos (holdRate_pos κ x) hK
  let μ := Measure.infinitePi fun x => (jumpPMF κ x).toMeasure
  let D := Set.Ioc ((s - b) * q) ((t - b) * q)
  have he (e : ℝ) : (s < b + e / q ∧ b + e / q ≤ t) ↔ e ∈ D := by
    simp only [D, Set.mem_Ioc, ← lt_div_iff₀ hq, ← div_le_iff₀ hq]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  let g (a : (S → S) × ℝ) := D.indicator (fun _ => f (a.1 x) - f x) a.2
  let d (e : ℝ) := duration s t b (b + e / q) * jumpGenerator κ K f x
  have hg : Integrable g (μ.prod (expMeasure 1)) := by
    have hm : Measurable fun a : (S → S) × ℝ => f (a.1 x) - f x :=
      ((Measurable.of_discrete (f := f)).comp (measurable_pi_apply x |>.comp
        measurable_fst)).sub_const _
    refine (Integrable.of_bound hm.aestronglyMeasurable (B + B)
      (.of_forall fun a => (norm_sub_le _ _).trans (add_le_add (hf _) (hf _)))).indicator
        (s := Prod.snd ⁻¹' D) (measurable_snd measurableSet_Ioc)
  have hd : Integrable (fun a : (S → S) × ℝ => d a.2) (μ.prod (expMeasure 1)) :=
    (Integrable.of_bound (measurable_duration s t measurable_const
      (measurable_const.add (measurable_snd.div_const q))).aestronglyMeasurable
      (volume.real (Set.Ioc s t)) (.of_forall fun _ => duration_bound _ _ _ _)).mul_const _
  change (∫ a, ((if s < b + a.2 / q ∧ b + a.2 / q ≤ t then f (a.1 x) - f x else 0) -
    d a.2) ∂μ.prod (expMeasure 1)) = 0
  have hr (a : (S → S) × ℝ) : (if a.2 ∈ D then f (a.1 x) - f x else 0) = g a :=
    (Set.indicator_apply (f := fun _ => f (a.1 x) - f x) D a.2).symm
  simp_rw [he, hr]
  rw [integral_sub hg hd, integral_prod g hg, integral_prod _ hd]
  simp only [g, d, integral_indicator_const _ (show MeasurableSet D from measurableSet_Ioc),
    smul_eq_mul, integral_const, probReal_univ, one_mul, integral_mul_const]
  rw [integral_const_mul, ← integral_map (μ := μ) (f := fun y : S => f y - f x)
    (measurable_pi_apply x).aemeasurable
    (Measurable.of_discrete (f := fun y => f y - f x)).aestronglyMeasurable,
    show μ.map (fun ξ => ξ x) = (jumpPMF κ x).toMeasure from Measure.infinitePi_map_eval _ x,
    show (expMeasure 1).real D = _ from clock_balance hst hq b, ← mean_jump hκ hf x K]
  dsimp [q]
  ring

/-! ### Replacing one driving input -/

private def replaceInput (n : ℕ) (ω : Sample S) (a : (S → S) × ℝ) : Sample S :=
  (ω.1, Function.update ω.2 n a)

private lemma replaceInput_preserving (κ : S → Measure S) (ν : Measure S)
    [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (Function.uncurry (replaceInput n))
      ((law κ ν).prod (MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.stepMeasure
        (jumpPMF κ))) (law κ ν) := by
  let σ := MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.stepMeasure (jumpPMF κ)
  let P := Measure.infinitePi (fun _ : ℕ => σ)
  let g (p : (ℕ → (S → S) × ℝ) × ((S → S) × ℝ)) := Function.update p.1 n p.2
  have mg : Measurable g := measurable_update'
  have hg : MeasurePreserving g (P.prod σ) P := by
    refine ⟨mg, ?_⟩
    let u (ω : ℕ → (S → S) × ℝ) := (ω 0, ctmcShift 1 ω)
    have hu : Measurable u := (measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
    have hu' : P.map u = σ.prod P := ctmc_map_first_infinitePi σ
    let l (i : ℕ) := if i = n then 0 else 1 + i
    have hl : Function.Injective l := by
      intro i j hij
      unfold l at hij
      split_ifs at hij <;> omega
    have heq : (g ∘ Prod.swap) ∘ u = fun ω i => ω (l i) := by
      funext ω i
      by_cases h : i = n <;> simp [g, u, l, ctmcShift, h]
    rw [← Measure.prod_swap, Measure.map_map mg measurable_swap, ← hu',
      Measure.map_map (mg.comp measurable_swap) hu, heq]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => σ) hl
  exact ((MeasurePreserving.id ν).prod hg).comp (measurePreserving_prodAssoc ν P σ)

/-! ### Embedded chain and stopping -/

variable {A : Set S} {ω : Sample S}

/-- The state after `n` steps of the embedded chain on the given sample. -/
def jumpState (n : ℕ) (ω : Sample S) : S :=
  ctmcJumpChain ω.1 ω.2 n

/-- The time of step `n` divided by the acceleration factor `K`, with step zero at time zero. -/
def arrival (κ : S → Measure S) (K : ℝ) (n : ℕ) (ω : Sample S) : ℝ :=
  MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.jumpTime
    (holdRate κ) ω.1 ω.2 n / K

/-- The chain has stayed in `A` through step `n`, including the initial state. -/
def inside (A : Set S) (n : ℕ) (ω : Sample S) : Prop :=
  ∀ j ≤ n, jumpState j ω ∈ A

/-- The last jump index by time `u` with at most the indicated number of steps, stopping on the
first visit to the complement of `A`. The index starts at zero and includes the exit jump. This
interpretation uses nonnegative clocks and time and positive acceleration. For negative time
and nonnegative arrival times the index is zero. -/
def stoppedIndex (κ : S → Measure S) (K : ℝ) (A : Set S) (u : ℝ) (ω : Sample S) : ℕ → ℕ
  | 0 => 0
  | n + 1 => by
    classical
    exact if inside A n ω ∧ arrival κ K (n + 1) ω ≤ u then n + 1
      else stoppedIndex κ K A u ω n

/-- State at `stoppedIndex`, with step budget `J`. -/
def stoppedState (κ : S → Measure S) (K : ℝ) (A : Set S) (J : ℕ) (u : ℝ) (ω : Sample S) : S :=
  jumpState (stoppedIndex κ K A u ω J) ω

/-- Evaluate `g` at the stopped state while the step budget has not been exhausted and the
state belongs to `A`, and return zero otherwise. -/
def activeValue (κ : S → Measure S) (K : ℝ) (A : Set S) (J : ℕ) (g : S → ℝ)
    (u : ℝ) (ω : Sample S) : ℝ := by
  classical
  exact if stoppedIndex κ K A u ω J < J ∧ stoppedState κ K A J u ω ∈ A
    then g (stoppedState κ K A J u ω) else 0

omit [Countable S] [MeasurableSingletonClass S] in
/-- For any real scale `K`, the arrival time at `n + 1` is the arrival time at `n` plus the
holding mark at `n` divided by `holdRate κ (jumpState n ω) * K`. -/
lemma arrival_succ (κ : S → Measure S) (K : ℝ) (n : ℕ) (ω : Sample S) :
    arrival κ K (n + 1) ω =
      arrival κ K n ω + (ω.2 n).2 / (holdRate κ (jumpState n ω) * K) := by
  simp only [arrival, MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.jumpTime,
    Finset.sum_range_succ, add_div,
    MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.holdingTime,
    jumpState]
  ring

omit [Countable S] [MeasurableSingletonClass S] in
/-- For every sample, rate kernel, and real scale `K`, the zeroth arrival time is zero. -/
lemma arrival_zero (κ : S → Measure S) (K : ℝ) (ω : Sample S) : arrival κ K 0 ω = 0 := by
  simp [arrival, MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.jumpTime]

omit [Countable S] [MeasurableSingletonClass S] in
/-- For `K > 0`, if all holding marks of the sample are strictly positive, the arrival times are
strictly increasing in the jump index. -/
lemma arrival_strictMono (κ : S → Measure S) (hK : 0 < K) (hω : ∀ n, 0 < (ω.2 n).2) :
    StrictMono fun n => arrival κ K n ω := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [arrival_succ]
  exact lt_add_of_pos_right _ (div_pos (hω _) (mul_pos (holdRate_pos _ _) hK))

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma replace_jumpState (n : ℕ) (ω : Sample S) (a : (S → S) × ℝ) {j : ℕ} (hj : j ≤ n) :
    jumpState j (replaceInput n ω a) = jumpState j ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((Function.update ω.2 n a) j).1 (jumpState j (replaceInput n ω a)) = _
    rw [Function.update_of_ne (show j ≠ n by omega), ih (by omega)]
    rfl

omit [Countable S] [MeasurableSingletonClass S] in
private lemma replace_arrival (κ : S → Measure S) (K : ℝ) (n : ℕ) (ω : Sample S)
    (a : (S → S) × ℝ) {j : ℕ} (hj : j ≤ n) :
    arrival κ K j (replaceInput n ω a) = arrival κ K j ω := by
  induction j with
  | zero => simp [arrival_zero]
  | succ j ih =>
    rw [arrival_succ, arrival_succ, ih (by omega), replace_jumpState _ _ _ (by omega)]
    simp [replaceInput, Function.update_of_ne (show j ≠ n by omega)]

omit [Countable S] [MeasurableSingletonClass S] in
private lemma stoppedIndex_le (κ : S → Measure S) (K : ℝ) (A : Set S) (u : ℝ) (ω : Sample S)
    (n : ℕ) : stoppedIndex κ K A u ω n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stoppedIndex]
    split <;> omega

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma replace_inside (A : Set S) (n : ℕ) (ω : Sample S) (a : (S → S) × ℝ)
    {j : ℕ} (hj : j ≤ n) : inside A j (replaceInput n ω a) ↔ inside A j ω := by
  unfold inside
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [replace_jumpState _ _ _ (hi.trans hj)]

omit [Countable S] [MeasurableSingletonClass S] in
private lemma replace_stoppedState (κ : S → Measure S) (K : ℝ) (A : Set S) (n : ℕ)
    (ω : Sample S) (a : (S → S) × ℝ) (u : ℝ) :
    stoppedState κ K A n u (replaceInput n ω a) = stoppedState κ K A n u ω := by
  classical
  have hi (j : ℕ) (hj : j ≤ n) :
      stoppedIndex κ K A u (replaceInput n ω a) j = stoppedIndex κ K A u ω j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [stoppedIndex, replace_inside _ _ _ _ (Nat.le_of_succ_le hj),
        replace_arrival _ _ _ _ _ hj, ih (Nat.le_of_succ_le hj)]
  unfold stoppedState
  rw [hi n le_rfl, replace_jumpState _ _ _ (stoppedIndex_le ..)]

/-- On a countable state space with measurable singletons, the jump state at each fixed index is
a measurable function of the sample. -/
lemma measurable_jumpState (n : ℕ) : Measurable (jumpState (S := S) n) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have h : Measurable (fun p : S × Sample S => (p.2.2 n).1 p.1) :=
      measurable_from_prod_countable_right fun j =>
        (measurable_pi_apply j).comp ((measurable_pi_apply n).comp measurable_snd).fst
    exact h.comp (ih.prodMk measurable_id)

/-- On a countable state space with measurable singletons, each arrival time is measurable in
the sample for arbitrary rates `κ` and real scale `K`. -/
lemma measurable_arrival (κ : S → Measure S) (K : ℝ) (n : ℕ) :
    Measurable (arrival κ K n) := by
  induction n with
  | zero =>
    rw [show arrival κ K 0 = fun _ => 0 from funext (arrival_zero κ K)]
    exact measurable_const
  | succ n ih =>
    simp only [show arrival κ K (n + 1) = _ from funext (arrival_succ κ K n)]
    exact ih.add (((measurable_pi_apply n).comp measurable_snd).snd.div
      (((Measurable.of_discrete (f := holdRate κ)).comp (measurable_jumpState n)).mul_const K))

private lemma measurableSet_inside (A : Set S) (n : ℕ) : MeasurableSet {ω | inside A n ω} := by
  simp only [inside, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurable_jumpState j MeasurableSet.of_discrete

private lemma measurable_stoppedIndex (κ : S → Measure S) (K : ℝ) (A : Set S) (J : ℕ) :
    Measurable fun p : ℝ × Sample S => stoppedIndex κ K A p.1 p.2 J := by
  induction J with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [stoppedIndex]
    exact Measurable.ite ((measurable_snd (measurableSet_inside A n)).inter
      (measurableSet_le ((measurable_arrival κ K (n + 1)).comp measurable_snd)
        measurable_fst)) measurable_const ih

/-- On a countable state space with measurable singletons, the stopped state is jointly
measurable in real time and sample for any rates `κ`, real scale `K`, stopping set `A`, and
budget `J`. -/
lemma measurable_stoppedState (κ : S → Measure S) (K : ℝ) (A : Set S) (J : ℕ) :
    Measurable (Function.uncurry (stoppedState κ K A J)) :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × Sample S => jumpState p.1 p.2)
    measurable_jumpState).comp ((measurable_stoppedIndex κ K A J).prodMk measurable_snd)

/-- On a countable state space with measurable singletons, for any rates `κ`, real scale `K`,
set `A`, budget `J`, and real function `g` on states, `activeValue κ K A J g` is jointly
measurable in time and sample. -/
lemma measurable_activeValue (κ : S → Measure S) (K : ℝ) (A : Set S) (J : ℕ) (g : S → ℝ) :
    Measurable (Function.uncurry (activeValue κ K A J g)) := by
  have h := measurable_stoppedState κ K A J
  exact Measurable.ite ((measurableSet_lt (measurable_stoppedIndex κ K A J) measurable_const).inter
    (h MeasurableSet.of_discrete)) ((Measurable.of_discrete (f := g)).comp h) measurable_const

/-- For a probability law on a countable state space with measurable singletons, all the
original clocks are almost surely strictly positive. Apply `PoissonProcess.ae_interarrival_pos`
to the exponential coordinate laws given by `ctmc_map_clock_infinitePi`. -/
lemma ae_positive_clocks (κ : S → Measure S) (ν : Measure S) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂law κ ν, ∀ n, 0 < (ω.2 n).2 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let σ := MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.stepMeasure (jumpPMF κ)
  have hσ : σ.map Prod.snd = expMeasure 1 := by
    simp [σ, MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.stepMeasure]
  refine PoissonProcess.ae_interarrival_pos (P := law κ ν) (T := fun n ω => (ω.2 n).2)
    (r := 1) one_pos ?_
  intro n
  refine ⟨((measurable_pi_apply n).comp measurable_snd).snd.aemeasurable, ?_⟩
  change (law κ ν).map (fun ω => (ω.2 n).2) = expMeasure 1
  rw [show (fun ω : Sample S => (ω.2 n).2) =
    (fun w : ℕ → (S → S) × ℝ => (w n).2) ∘ Prod.snd from rfl, ← Measure.map_map
    (measurable_pi_apply n).snd measurable_snd, law, Measure.map_snd_prod, measure_univ,
    one_smul]
  exact ctmc_map_clock_infinitePi σ hσ n

/-! ### Decomposition into increments -/

attribute [local instance low] Classical.propDecidable

section Deterministic

omit [Countable S] [MeasurableSingletonClass S]

variable {s t u : ℝ} {n J : ℕ}

/-- If all jump states through index `n` lie in `A` and arrival `n` is at most `u`, then the
stopped index at time `u` with budget `n` equals `n`. -/
lemma stoppedIndex_eq_of_inside (hA : inside A n ω) (h : arrival κ K n ω ≤ u) :
    stoppedIndex κ K A u ω n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [stoppedIndex, ite_eq_left ⟨fun j hj => hA j (Nat.le_succ_of_le hj), h⟩]

private lemma stoppedIndex_eq_iff (hu : 0 ≤ u) :
    stoppedIndex κ K A u ω n = n ∧ jumpState n ω ∈ A ↔
      inside A n ω ∧ arrival κ K n ω ≤ u := by
  refine ⟨fun ⟨he, ha⟩ => ?_, fun ⟨h, h'⟩ =>
    ⟨stoppedIndex_eq_of_inside h h', h n le_rfl⟩⟩
  cases n with
  | zero => exact ⟨fun i hi => by simpa [Nat.eq_zero_of_le_zero hi], by rwa [arrival_zero]⟩
  | succ n =>
    rw [stoppedIndex] at he
    split at he
    next h =>
      refine ⟨fun j hj => ?_, h.2⟩
      rcases hj.eq_or_lt with rfl | hj
      · exact ha
      · exact h.1 j (Nat.le_of_lt_succ hj)
    next =>
      have := stoppedIndex_le κ K A u ω n
      omega

/-- If the arrival times are nondecreasing, `n ≤ J`, and `u` is strictly before arrival `n + 1`,
then the stopped index at `u` is the same for budgets `J` and `n`. -/
lemma stoppedIndex_stable (hmono : Monotone fun j => arrival κ K j ω) (hn : n ≤ J)
    (hu : u < arrival κ K (n + 1) ω) :
    stoppedIndex κ K A u ω J = stoppedIndex κ K A u ω n := by
  induction J, hn using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [stoppedIndex, ite_eq_right (fun h => (hu.trans_le
      (hmono (Nat.succ_le_succ hj))).not_ge h.2), ih]

/-- If jump state `n` lies outside `A` and `n ≤ J`, then the stopped indices with budgets `J`
and `n` agree at every real time. -/
lemma stoppedIndex_of_exit (h : jumpState n ω ∉ A) (hn : n ≤ J) :
    stoppedIndex κ K A u ω J = stoppedIndex κ K A u ω n := by
  induction J, hn using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [stoppedIndex, ite_eq_right (fun h' => h (h'.1 n hj)), ih]

private lemma stopped_step (hmono : Monotone fun j => arrival κ K j ω)
    (A : Set S) (f : S → ℝ) (u : ℝ) (n : ℕ) :
    f (stoppedState κ K A (n + 1) u ω) - f (stoppedState κ K A n u ω) =
      (if inside A n ω ∧ arrival κ K (n + 1) ω ≤ u then f (jumpState (n + 1) ω) -
         f (jumpState n ω) else 0) := by
  unfold stoppedState
  rw [stoppedIndex]
  split_ifs with h
  · rw [stoppedIndex_eq_of_inside h.1 ((hmono (Nat.le_succ n)).trans h.2)]
  · exact sub_self _

private lemma active_step (hmono : Monotone fun j => arrival κ K j ω)
    (A : Set S) (g : S → ℝ) (hu : 0 ≤ u) (n : ℕ) :
    activeValue κ K A (n + 1) g u ω - activeValue κ K A n g u ω =
      (if inside A n ω ∧ arrival κ K n ω ≤ u ∧ u < arrival κ K (n + 1) ω
        then g (jumpState n ω) else 0) := by
  classical
  unfold activeValue stoppedState
  rw [stoppedIndex]
  have hle := stoppedIndex_le κ K A u ω n
  by_cases h : inside A n ω ∧ arrival κ K (n + 1) ω ≤ u
  · have hi := stoppedIndex_eq_of_inside h.1 ((hmono (Nat.le_succ n)).trans h.2)
    simp [h, hi]
  rw [ite_eq_right h]
  have hlt : stoppedIndex κ K A u ω n < n + 1 := Nat.lt_succ_of_le hle
  rcases hle.eq_or_lt with he | he
  · rw [he]
    have hb := stoppedIndex_eq_iff (κ := κ) (K := K) (A := A) (ω := ω) (n := n) hu
    rw [he, and_iff_right rfl] at hb
    by_cases hA : inside A n ω
    · simp [hb, hA, lt_of_not_ge (fun hc => h ⟨hA, hc⟩)]
    · simp [hb, hA]
  · have hb : ¬(inside A n ω ∧ arrival κ K n ω ≤ u) :=
      fun hh => he.ne (stoppedIndex_eq_of_inside hh.1 hh.2)
    rw [ite_eq_right (show ¬(inside A n ω ∧ arrival κ K n ω ≤ u ∧
      u < arrival κ K (n + 1) ω) from fun hh => hb ⟨hh.1, hh.2.1⟩)]
    simp [he, hlt]

end Deterministic

section Remainder

variable {s t : ℝ} {n J : ℕ}

-- The contribution of the next input to a compensated increment on (s,t].
private def remainderAt (κ : S → Measure S) (K : ℝ) (A : Set S) (f : S → ℝ)
    (s t : ℝ) (n : ℕ) (ω : Sample S) : ℝ :=
  if inside A n ω then
    (if s < arrival κ K (n + 1) ω ∧ arrival κ K (n + 1) ω ≤ t
      then f (jumpState (n + 1) ω) - f (jumpState n ω) else 0) -
    duration s t (arrival κ K n ω) (arrival κ K (n + 1) ω) * jumpGenerator κ K f (jumpState n ω)
  else 0

omit [Countable S] [MeasurableSingletonClass S] in
private lemma sum_remainderAt (hmono : Monotone fun j => arrival κ K j ω) (hs : 0 ≤ s)
    (hst : s ≤ t) (A : Set S) (f : S → ℝ) (J : ℕ) :
    ∑ n ∈ Finset.range J, remainderAt κ K A f s t n ω =
      f (stoppedState κ K A J t ω) - f (stoppedState κ K A J s ω) -
        ∫ u in Set.Ioc s t, activeValue κ K A J (jumpGenerator κ K f) u ω := by
  let g := jumpGenerator κ K f
  have hi (n : ℕ) : IntegrableOn (fun u => activeValue κ K A n g u ω) (Set.Ioc s t) := by
    induction n with
    | zero => simp [activeValue, stoppedIndex]
    | succ n ih =>
      have h : IntegrableOn (fun u =>
          if inside A n ω ∧ arrival κ K n ω ≤ u ∧ u < arrival κ K (n + 1) ω
          then g (jumpState n ω) else 0) (Set.Ioc s t) := by
        by_cases hA : inside A n ω
        · simp only [hA, true_and]
          refine Integrable.of_bound (Measurable.ite measurableSet_Ico measurable_const
            measurable_const).aestronglyMeasurable ‖g (jumpState n ω)‖
            (.of_forall fun u => ?_)
          split <;> simp
        · simp [hA]
      refine (ih.add h).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
      exact (add_comm _ _).trans (add_eq_of_eq_sub (active_step hmono A g
        (hs.trans hu.1.le) n).symm)
  induction J with
  | zero => simp [activeValue, stoppedIndex, stoppedState]
  | succ n ih =>
    have ht (u : ℝ) := stopped_step hmono A f u n
    have hd :
        (∫ u in Set.Ioc s t, activeValue κ K A (n + 1) g u ω) -
          (∫ u in Set.Ioc s t, activeValue κ K A n g u ω) =
          if inside A n ω then
            duration s t (arrival κ K n ω) (arrival κ K (n + 1) ω) * g (jumpState n ω)
          else 0 := by
      rw [← integral_sub (hi _) (hi _)]
      split_ifs with h
      · rw [duration, ← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        rw [active_step hmono A g (hs.trans hu.1.le)]
        simp [h]
      · refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        rw [active_step hmono A g (hs.trans hu.1.le)]
        simp [h]
    rw [Finset.sum_range_succ, ih, remainderAt]
    have ht' := ht t
    have hs' := ht s
    dsimp only [g] at hd
    by_cases hA : inside A n ω
    · rcases le_or_gt (arrival κ K (n + 1) ω) s with h | h
      · simp only [hA, h, h.trans hst, h.not_gt, and_self, false_and, ↓reduceIte] at ht' hs' hd ⊢
        linarith
      · rcases le_or_gt (arrival κ K (n + 1) ω) t with h' | h' <;>
          simp [hA, h, h.not_ge, h'] at ht' hs' hd ⊢ <;> linarith
    · simp [hA] at ht' hs' hd ⊢
      linarith

private lemma measurable_remainderAt (κ : S → Measure S) (K : ℝ) (A : Set S)
    (f : S → ℝ) (s t : ℝ) (n : ℕ) : Measurable (remainderAt κ K A f s t n) := by
  have h := measurable_arrival κ K (n + 1)
  have h' (g : S → ℝ) (i : ℕ) := (Measurable.of_discrete (f := g)).comp
    (measurable_jumpState i)
  exact Measurable.ite (measurableSet_inside A n)
    ((Measurable.ite ((measurableSet_lt measurable_const h).inter
      (measurableSet_le h measurable_const)) ((h' f _).sub (h' f _)) measurable_const).sub
      ((measurable_duration s t (measurable_arrival κ K n) h).mul (h' (jumpGenerator κ K f) n)))
    measurable_const

private lemma integral_replace_remainder (hκ : ∀ x, IsFiniteMeasure (κ x))
    (hf : ∀ x, ‖f x‖ ≤ B) (hK : 0 < K) (hst : s ≤ t)
    (A : Set S) (n : ℕ) (ω : Sample S) :
    (∫ a, remainderAt κ K A f s t n (replaceInput n ω a)
      ∂MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.stepMeasure
        (jumpPMF κ)) = 0 := by
  have h (a : (S → S) × ℝ) :
      jumpState (n + 1) (replaceInput n ω a) = a.1 (jumpState n ω) := by
    change (Function.update ω.2 n a n).1 (jumpState n (replaceInput n ω a)) = _
    rw [Function.update_self, replace_jumpState _ _ _ le_rfl]
  simp only [remainderAt, arrival_succ, h, replace_arrival _ _ _ _ _ le_rfl,
    replace_inside A n ω _ le_rfl, replace_jumpState n ω _ le_rfl,
    show ∀ a, (replaceInput n ω a).2 n = a from fun a => Function.update_self ..]
  by_cases hA : inside A n ω
  · simp only [hA, ↓reduceIte]
    exact one_step hκ hf hK hst _ _
  · simp [hA]

variable {ι : Type*} [Finite ι] {r : ι → ℝ} {G : (ι → S) → ℝ} {C : ℝ}

/-- Apply `G` to the stopped states at the times `r i`. The measurability and compensation
lemmas use a finite index type. -/
def observation (κ : S → Measure S) (K : ℝ) (A : Set S) (J : ℕ)
    (r : ι → ℝ) (G : (ι → S) → ℝ) (ω : Sample S) : ℝ :=
  G fun i => stoppedState κ K A J (r i) ω

/-- On a countable state space with measurable singletons, applying any real function `G` to the
stopped states at finitely many fixed real times gives a measurable observation for any rates,
scale, stopping set, and budget. -/
lemma measurable_observation (κ : S → Measure S) (K : ℝ) (A : Set S) (J : ℕ)
    (r : ι → ℝ) (G : (ι → S) → ℝ) : Measurable (observation κ K A J r G) :=
  (Measurable.of_discrete (f := G)).comp (Measurable.of_eval fun _i =>
    (measurable_stoppedState κ K A J).comp (measurable_const.prodMk measurable_id))

private lemma integrable_weighted_remainder (hf : ∀ x, ‖f x‖ ≤ B)
    (hG : ∀ z, ‖G z‖ ≤ C) (hA : A.Finite) (κ : S → Measure S)
    (ν : Measure S) [IsProbabilityMeasure ν] (K : ℝ) (J : ℕ) (r : ι → ℝ) (s t : ℝ) (n : ℕ) :
    Integrable (fun ω => observation κ K A J r G ω * remainderAt κ K A f s t n ω)
      (law κ ν) := by
  obtain ⟨D, hD⟩ := (hA.image fun x => ‖jumpGenerator κ K f x‖).bddAbove
  refine Integrable.of_bound ((measurable_observation κ K A J r G).mul
    (measurable_remainderAt κ K A f s t n)).aestronglyMeasurable
    (C * (B + B + volume.real (Set.Ioc s t) * |D|)) (.of_forall fun ω => ?_)
  rw [norm_mul]
  refine mul_le_mul (hG _) ?_ (norm_nonneg _) ((norm_nonneg _).trans
    (hG fun _ => ω.1))
  have hB := (norm_nonneg _).trans (hf ω.1)
  unfold remainderAt
  split
  next ha =>
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · split
      · exact (norm_sub_le _ _).trans (add_le_add (hf _) (hf _))
      · rw [norm_zero]; positivity
    · rw [norm_mul]
      exact mul_le_mul (duration_bound ..)
        ((hD (Set.mem_image_of_mem _ (ha n le_rfl))).trans (le_abs_self D))
        (norm_nonneg _) measureReal_nonneg
  next => rw [norm_zero]; positivity

private lemma integral_weighted_remainder (hκ : ∀ x, IsFiniteMeasure (κ x))
    (hf : ∀ x, ‖f x‖ ≤ B) (hG : ∀ z, ‖G z‖ ≤ C) (hA : A.Finite) (hK : 0 < K)
    (hst : s ≤ t) (hr : ∀ i, r i ≤ s) (ν : Measure S) [IsProbabilityMeasure ν] (hn : n ≤ J) :
    (∫ ω, observation κ K A J r G ω * remainderAt κ K A f s t n ω ∂law κ ν) = 0 := by
  have he : ∀ᵐ ω ∂law κ ν, observation κ K A J r G ω * remainderAt κ K A f s t n ω =
      observation κ K A n r G ω * remainderAt κ K A f s t n ω := by
    filter_upwards [ae_positive_clocks κ ν] with ω hω
    rcases le_or_gt (arrival κ K (n + 1) ω) s with h | h
    · simp [remainderAt, h.not_gt, duration_zero h]
    · have hm := (arrival_strictMono κ hK hω).monotone
      have hx (i : ι) : stoppedState κ K A J (r i) ω = stoppedState κ K A n (r i) ω := by
        unfold stoppedState
        rw [stoppedIndex_stable hm hn ((hr i).trans_lt h)]
      simp only [observation, hx]
  rw [integral_congr_ae he]
  have hp := replaceInput_preserving κ ν n
  have hi := integrable_weighted_remainder hf hG hA κ ν K n r s t n
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq]; exact hi.aestronglyMeasurable), integral_prod _]
  · simp only [Function.uncurry, observation, replace_stoppedState]
    simp_rw [integral_const_mul, integral_replace_remainder hκ hf hK hst, mul_zero, integral_zero]
  · exact hp.integrable_comp_of_integrable hi

/-- **Compensation for the stopped jump–hold chain.** Suppose the state space is countable
with measurable singletons, each rate measure is finite, the initial law is a probability
measure, and `K > 0`. Stop at the first exit from a finite set `A` or at step `J`, whichever
comes first. For `0 ≤ s ≤ t`, the expected increment of a bounded real test from `s` to `t`,
weighted by any bounded real function of finitely many stopped states at times `r i ≤ s`,
equals the integral of the expected generator with the same weight while still active.
At a state with zero total rate the mark is a self-transition and both contributions vanish. -/
theorem stopped_compensation (hκ : ∀ x, IsFiniteMeasure (κ x)) (hK : 0 < K) (hA : A.Finite)
    (ν : Measure S) [IsProbabilityMeasure ν] (J : ℕ) (hf : ∀ x, ‖f x‖ ≤ B)
    (hG : ∀ z, ‖G z‖ ≤ C) (hs : 0 ≤ s) (hst : s ≤ t) (hr : ∀ i, r i ≤ s) :
    (∫ ω, observation κ K A J r G ω * (f (stoppedState κ K A J t ω) -
      f (stoppedState κ K A J s ω)) ∂law κ ν) =
      ∫ u in Set.Ioc s t, ∫ ω, observation κ K A J r G ω *
        activeValue κ K A J (jumpGenerator κ K f) u ω ∂law κ ν := by
  let W := observation κ K A J r G
  let g := jumpGenerator κ K f
  have hm := measurable_observation κ K A J r G
  have hX (u : ℝ) := (Measurable.of_discrete (f := f)).comp
    ((measurable_stoppedState κ K A J).comp
      ((measurable_const (a := u)).prodMk (measurable_id (α := Sample S))))
  have hi : Integrable (fun ω => W ω * (f (stoppedState κ K A J t ω) -
      f (stoppedState κ K A J s ω))) (law κ ν) := by
    refine Integrable.of_bound (hm.mul ((hX t).sub (hX s))).aestronglyMeasurable (C * (B + B))
      (.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul (hG _) ((norm_sub_le _ _).trans (add_le_add (hf _) (hf _)))
      (norm_nonneg _) ((norm_nonneg _).trans (hG fun _ => ω.1))
  have hj : Integrable (Function.uncurry fun ω u => W ω * activeValue κ K A J g u ω)
      ((law κ ν).prod (volume.restrict (Set.Ioc s t))) := by
    obtain ⟨D, hD⟩ := (hA.image fun x => ‖g x‖).bddAbove
    refine Integrable.of_bound ((hm.comp measurable_fst).mul
      ((measurable_activeValue κ K A J g).comp measurable_swap)).aestronglyMeasurable
      (C * |D|) (.of_forall fun p => ?_)
    rw [Function.uncurry_apply_pair, norm_mul]
    refine mul_le_mul (hG _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hG fun _ => p.1.1))
    unfold activeValue
    split
    next h => exact (hD (Set.mem_image_of_mem _ h.2)).trans (le_abs_self D)
    next => simp
  have hj' : Integrable (fun ω => ∫ u in Set.Ioc s t, W ω * activeValue κ K A J g u ω)
      (law κ ν) := hj.integral_prod_left
  rw [← integral_integral_swap hj, ← sub_eq_zero, ← integral_sub hi hj']
  trans ∫ ω, ∑ n ∈ Finset.range J, W ω * remainderAt κ K A f s t n ω ∂law κ ν
  · refine integral_congr_ae ?_
    filter_upwards [ae_positive_clocks κ ν] with ω hω
    rw [← Finset.mul_sum, sum_remainderAt (arrival_strictMono κ hK hω).monotone hs hst,
      integral_const_mul, ← mul_sub]
  rw [integral_finsetSum _ fun n _ => integrable_weighted_remainder hf hG hA κ ν K J r s t n]
  exact Finset.sum_eq_zero fun n hn => integral_weighted_remainder hκ hf hG hA hK hst hr ν
    (Finset.mem_range.mp hn).le

end Remainder

end

end MathlibExt.Probability.LogisticBranching
