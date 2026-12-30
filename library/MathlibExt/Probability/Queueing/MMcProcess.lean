/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
public import MathlibExt.Probability.Queueing.MMsBalance
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Process.PoissonGeneratingFunctional
import Mathlib.Probability.Independence.InfinitePi

/-!
# The M/M/c queue-length process

Count all customers, including those in service. The clock counts exponential
interarrivals through the observation time, so the mark at an epoch has
already taken effect. The initial law is arbitrary.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace ProbabilityTheory

/-- The parameters of an M/M/c queue with unlimited waiting space.

Source: O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology
lecture notes, 2017, <https://iadan.win.tue.nl/2WB60/lecturenotes.pdf>, §1.2, p. 4 (arrival
and service assumptions); §2.2.3, p. 10 (exponential residual times and the minimum of
independent exponentials); §2.4, pp. 14 and 16 (Poisson processes and splitting); §4.4
(M/M/$c$ queue, with the all-servers-busy completion rate on p. 33). (not read; unverified) -/
structure MMcQueue where
  /-- Number of servers. -/
  servers : ℕ+
  /-- Arrival rate. -/
  arrival : ℝ≥0
  /-- Service rate of one busy server. -/
  service : ℝ≥0
  /-- The arrival rate is positive. -/
  arrival_pos : 0 < arrival
  /-- The service rate is positive. -/
  service_pos : 0 < service

namespace MMcQueue

open PoissonProcess

noncomputable section

variable (q : MMcQueue)

/-- The rate of the clock, including epochs which leave the queue unchanged. -/
def clockRate : ℝ≥0 := q.arrival + q.servers.val * q.service

/-- The clock has positive rate even when the initial queue is empty. -/
theorem clockRate_pos : 0 < q.clockRate :=
  q.arrival_pos.trans_le (le_add_of_nonneg_right bot_le)

/-- Initial length, successive clock gaps, and successive marks. -/
abbrev Sample := (ℕ × (ℕ → ℝ)) × (ℕ → ℝ)

/-- Gap before clock epoch number `i + 1`. -/
def gap (i : ℕ) (ω : Sample) : ℝ := ω.1.2 i

/-- Mark used at clock epoch number `i + 1`. -/
def mark (i : ℕ) (ω : Sample) : ℝ := ω.2 i

variable (ν : Measure ℕ)

/-- The product law of an initial length with law `ν`, independent exponential
clock gaps, and independent uniform marks on $[0,1)$.

Source: O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology
lecture notes, 2017, <https://iadan.win.tue.nl/2WB60/lecturenotes.pdf>, §1.2, p. 4 (arrival
and service assumptions); §2.2.3, p. 10 (exponential residual times and the minimum of
independent exponentials); §2.4, pp. 14 and 16 (Poisson processes and splitting); §4.4
(M/M/$c$ queue, with the all-servers-busy completion rate on p. 33). (not read; unverified) -/
def law : Measure Sample := (ν.prod (expSeq q.clockRate)).prod
  (Measure.infinitePi fun _ : ℕ => volume.restrict (Ico (0 : ℝ) 1))

variable [IsProbabilityMeasure ν]

/-- The exponential gap law has total mass one. -/
local instance expProbability : IsProbabilityMeasure (expMeasure q.clockRate) :=
  isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr q.clockRate_pos)

/-- The half-open interval has unit volume. -/
local instance markProbability : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- The product law is a probability law for every initial distribution. -/
instance lawProbability : IsProbabilityMeasure (q.law ν) := by
  unfold law expSeq
  infer_instance

private theorem gap_law (i : ℕ) : HasLaw (gap i) (expMeasure q.clockRate) (q.law ν) := by
  unfold law expSeq
  exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure q.clockRate) i).comp
    (measurePreserving_snd.comp measurePreserving_fst)).hasLaw

private theorem gap_indep : iIndepFun gap (q.law ν) := by
  rw [iIndepFun_iff_hasLaw_Pi_infinitePi (q.gap_law ν) (by unfold gap; fun_prop)]
  unfold law expSeq
  exact (measurePreserving_snd.comp measurePreserving_fst).hasLaw

/-- The number of clock epochs through time `t` is a Poisson process of rate
`clockRate`, by `PoissonProcess.isPoissonProcess_count`. -/
theorem isPoissonProcess_count : IsPoissonProcess (count gap) q.clockRate (q.law ν) :=
  PoissonProcess.isPoissonProcess_count q.clockRate_pos (q.gap_law ν) (q.gap_indep ν)

/-- Each clock mark is uniform on the half-open unit interval, by
`measurePreserving_eval_infinitePi` on the last factor. -/
theorem mark_law (i : ℕ) :
    HasLaw (mark i) (volume.restrict (Ico (0 : ℝ) 1)) (q.law ν) := by
  unfold law expSeq
  exact ((measurePreserving_eval_infinitePi
    (fun _ : ℕ => volume.restrict (Ico (0 : ℝ) 1)) i).comp measurePreserving_snd).hasLaw

/-- Marks at different epochs are mutually independent, by
`iIndepFun_iff_hasLaw_Pi_infinitePi` on the last factor. -/
theorem mark_indep : iIndepFun mark (q.law ν) := by
  rw [iIndepFun_iff_hasLaw_Pi_infinitePi (q.mark_law ν) (by unfold mark; fun_prop)]
  unfold law expSeq
  exact measurePreserving_snd.hasLaw

/-- The whole mark sequence is independent of the pair consisting of
the initial length and the clock path, by `indepFun_prod`. -/
theorem marks_indep_initial_clock :
    IndepFun (fun ω : Sample => (ω.1.1, fun t => count gap t ω))
      (fun ω i => mark i ω) (q.law ν) := by
  unfold law expSeq
  refine indepFun_prod
    (X := fun (x : ℕ × (ℕ → ℝ)) => (x.1, fun t => count (fun i (x : ℕ × (ℕ → ℝ)) => x.2 i) t x))
    (Y := id) (measurable_fst.prodMk ?_) measurable_id
  exact Measurable.of_eval fun t =>
    measurable_count (T := fun i (x : ℕ × (ℕ → ℝ)) => x.2 i) (by fun_prop) t

/-- Accept a mark in the half-open interval $[a,b)$. -/
def inBand (a b u : ℝ) : Bool := if a ≤ u ∧ u < b then true else false

private theorem band_process (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∀ d : ℝ≥0, (d : ℝ) = (b - a) * q.clockRate →
      IsPoissonProcess (thinning (count gap) (fun i ω => inBand a b (mark i ω))) d (q.law ν) := by
  intro d hd
  let p : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩
  have hd' : d = p * q.clockRate := by
    apply NNReal.eq
    exact hd
  rw [hd']
  have hm : Measurable (inBand a b) :=
    Measurable.ite measurableSet_Ico measurable_const measurable_const
  apply (q.isPoissonProcess_count ν).thinning
  · exact show b - a ≤ (1 : ℝ) by linarith
  · intro i
    exact hm.comp (show Measurable (mark i) by unfold mark; fun_prop)
  · intro i
    have he : {ω | inBand a b (mark i ω) = true} = {ω | mark i ω ∈ Ico a b} := by
      ext ω
      simp [inBand, mem_Ico]
    rw [he, (q.mark_law ν i).measureReal_eq (p := fun x => x ∈ Ico a b) measurableSet_Ico,
      measureReal_def]
    change ((volume.restrict (Ico (0 : ℝ) 1)) (Ico a b)).toReal = b - a
    rw [Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico ha hb), Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · exact (q.mark_indep ν).comp (fun _ => inBand a b) (fun _ => hm)
  · exact (q.marks_indep_initial_clock ν).comp measurable_snd
      (ψ := fun (y : ℕ → ℝ) (i : ℕ) => inBand a b (y i))
      (Measurable.of_eval fun i => hm.comp (measurable_pi_apply i))

/-- Almost surely the epochs are strictly separated and every mark lies
in the half-open unit interval. -/
theorem ae_inputs : ∀ᵐ ω ∂q.law ν, (∀ i, 0 < gap i ω) ∧ ∀ i, mark i ω ∈ Ico (0 : ℝ) 1 := by
  refine (ae_interarrival_pos q.clockRate_pos (q.gap_law ν)).and (ae_all_iff.mpr fun i => ?_)
  exact ((q.mark_law ν i).ae_iff (p := fun u => u ∈ Ico (0 : ℝ) 1)
    measurableSet_Ico.mem).mpr (ae_restrict_mem measurableSet_Ico)

/-- The probabilities of an arrival and of a non-null move, respectively,
are ordered and lie in the unit interval. -/
theorem thresholds (n : ℕ) :
    0 ≤ (q.arrival : ℝ) / q.clockRate ∧
    (q.arrival : ℝ) / q.clockRate ≤ (q.arrival + mmsDeathRate q.servers q.service n) /
      (q.clockRate : ℝ) ∧
    ((q.arrival : ℝ) + mmsDeathRate q.servers q.service n) / q.clockRate ≤ 1 := by
  have hr : (0 : ℝ) < q.clockRate := q.clockRate_pos
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hr.le, (div_le_one hr).mpr ?_⟩
  · unfold mmsDeathRate
    exact le_add_of_nonneg_right (by positivity)
  · simp only [clockRate, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, mmsDeathRate]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast min_le_right n q.servers.val) q.service.coe_nonneg)

/-- The clock epochs in the arrival band form a Poisson process of rate
equal to the arrival rate. -/
theorem arrivals :
    IsPoissonProcess (thinning (count gap)
      (fun i ω => inBand 0 (q.arrival / (q.clockRate : ℝ)) (mark i ω))) q.arrival (q.law ν) := by
  obtain ⟨ha, hab, hb⟩ := q.thresholds 0
  apply q.band_process ν _ _ le_rfl ha (hab.trans hb)
  have hr : (0 : ℝ) < q.clockRate := q.clockRate_pos
  simp [div_mul_cancel₀ _ hr.ne']

/-- With the occupancy frozen at `n`, the epochs in the service band have
Poisson rate `mmsDeathRate`. Only the current state's band triggers a departure. -/
theorem service_opportunities (n : ℕ) :
    IsPoissonProcess (thinning (count gap) (fun i ω => inBand (q.arrival / (q.clockRate : ℝ))
      (((q.arrival : ℝ) + mmsDeathRate q.servers q.service n) / q.clockRate) (mark i ω)))
      (⟨mmsDeathRate q.servers q.service n, by unfold mmsDeathRate; positivity⟩ : ℝ≥0)
      (q.law ν) := by
  obtain ⟨ha, hab, hb⟩ := q.thresholds n
  apply q.band_process ν _ _ ha hab hb
  have hr : (0 : ℝ) < q.clockRate := q.clockRate_pos
  rw [sub_mul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne', add_sub_cancel_left]
  rfl

/-- For `k + 1` busy servers in state `n`, the first of their independent
exponential residual service times has rate `mmsDeathRate`. If the vector of
residual times is independent of the arrival history `A`, the minimum is also
independent of that history. The distribution specializes
`competing_exponential_clocks` to equal rates. -/
theorem minimum_service {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (n : ℕ)
    {k : ℕ} (hk : min n q.servers.val = k + 1) {X : Fin (k + 1) → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) (hl : ∀ i, HasLaw (X i) (expMeasure q.service) P)
    (hi : iIndepFun X P) (A : Ω → ℝ≥0 → ℕ) (ha : IndepFun (fun ω i => X i ω) A P) :
    let Y := fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => X i ω)
    HasLaw Y (expMeasure (mmsDeathRate q.servers q.service n)) P ∧ IndepFun Y A P := by
  obtain ⟨_, _, _, h, _⟩ := competing_exponential_clocks (fun _ => (q.service : ℝ))
    (fun _ => q.service_pos) hm hl hi
  constructor
  · simpa [mmsDeathRate, hk] using h
  · have hm' : Continuous (fun x : Fin (k + 1) → ℝ => Finset.univ.inf' Finset.univ_nonempty x) :=
      Continuous.finset_inf'_apply (f := fun i (x : Fin (k + 1) → ℝ) => x i)
        Finset.univ_nonempty fun i _ => continuous_apply i
    exact ha.comp hm'.measurable measurable_id

/-- Update the total number in the system at one clock epoch. The strict
upper endpoints leave a third, null transition when a server is idle.

Source: O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology
lecture notes, 2017, <https://iadan.win.tue.nl/2WB60/lecturenotes.pdf>, §1.2, p. 4 (arrival
and service assumptions); §2.2.3, p. 10 (exponential residual times and the minimum of
independent exponentials); §2.4, pp. 14 and 16 (Poisson processes and splitting); §4.4
(M/M/$c$ queue, with the all-servers-busy completion rate on p. 33). (not read; unverified) -/
def step (n : ℕ) (u : ℝ) : ℕ :=
  if u < q.arrival / (q.clockRate : ℝ) then n + 1
  else if u < ((q.arrival : ℝ) + mmsDeathRate q.servers q.service n) / q.clockRate then n - 1
  else n

/-- For a nonnegative mark, the two bands used in `arrivals` and
`service_opportunities` implement precisely the queue update. -/
theorem step_eq_bands (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    q.step n u =
      if inBand 0 (q.arrival / (q.clockRate : ℝ)) u then n + 1
      else if inBand (q.arrival / (q.clockRate : ℝ))
          (((q.arrival : ℝ) + mmsDeathRate q.servers q.service n) / q.clockRate) u then n - 1
      else n := by
  by_cases h : u < q.arrival / (q.clockRate : ℝ)
  · simp [step, inBand, h, hu]
  · simp [step, inBand, h, le_of_not_gt h]

/-- At zero the service band is empty and a non-arrival leaves the system empty. -/
theorem step_zero (u : ℝ) :
    mmsDeathRate q.servers q.service 0 = 0 ∧
      q.step 0 u = if u < q.arrival / (q.clockRate : ℝ) then 1 else 0 := by
  simp [step, mmsDeathRate]

/-- State after exactly `k` clock epochs, counting null transitions. -/
def after (ω : Sample) : ℕ → ℕ
  | 0 => ω.1.1
  | k + 1 => q.step (after ω k) (mark k ω)

/-- The M/M/c queue length at time `t` under `q.law ν`. The state after
all epochs through `t` includes customers in service and has no upper bound.
No stability inequality on arrival and service rates is required.

Source: O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology
lecture notes, 2017, <https://iadan.win.tue.nl/2WB60/lecturenotes.pdf>, §1.2, p. 4 (arrival
and service assumptions); §2.2.3, p. 10 (exponential residual times and the minimum of
independent exponentials); §2.4, pp. 14 and 16 (Poisson processes and splitting); §4.4
(M/M/$c$ queue, with the all-servers-busy completion rate on p. 33). (not read; unverified) -/
def length (t : ℝ≥0) (ω : Sample) : ℕ := q.after ω (count gap t ω)

/-- The queue length at each nonnegative time is measurable. -/
theorem measurable_length (t : ℝ≥0) : Measurable (q.length t) := by
  have hm : Measurable (fun p : Sample × ℕ => q.after p.1 p.2) := by
    apply measurable_from_prod_countable_left
    intro k
    induction k with
    | zero => exact measurable_fst.fst
    | succ k ih =>
      have hs : Measurable (fun p : ℕ × ℝ => q.step p.1 p.2) :=
        measurable_from_prod_countable_right fun n => by
          change Measurable (q.step n)
          unfold step
          exact Measurable.ite measurableSet_Iio measurable_const
            (Measurable.ite measurableSet_Iio measurable_const measurable_const)
      exact hs.comp (ih.prodMk (show Measurable (mark k) by unfold mark; fun_prop))
  exact hm.comp (measurable_id.prodMk (measurable_count (T := gap) (by unfold gap; fun_prop) t))

/-- Any initial probability distribution is preserved at time zero. -/
theorem length_zero : HasLaw (q.length 0) ν (q.law ν) := by
  have h : HasLaw (fun ω : Sample => ω.1.1) ν (q.law ν) := by
    unfold law expSeq
    exact (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  apply h.congr
  filter_upwards [(q.isPoissonProcess_count ν).ae_zero] with ω hω
  simp [length, hω, after]

/-- If every clock gap is strictly positive, the queue on the half-open interval
from epoch `k` to epoch `k + 1` has the value after `k` updates, by
`PoissonProcess.count_of_gap`. Epoch zero denotes time zero. -/
theorem length_of_gap {ω : Sample} (hω : ∀ i, 0 < gap i ω) (k : ℕ) (t : ℝ≥0)
    (ht : arrivalTime gap k ω ≤ t ∧ t < arrivalTime gap (k + 1) ω) :
    q.length t ω = q.after ω k := by
  rw [length, count_of_gap gap t ω (fun i => (hω i).le) k ht]

/-- Almost surely only finitely many clock epochs occur through any bounded
time, by `PoissonProcess.ae_finite_arrivals` for the exponential gaps. -/
theorem finite_epochs :
    ∀ᵐ ω ∂q.law ν, ∀ t : ℝ≥0, {i | arrivalTime gap (i + 1) ω ≤ t}.Finite := by
  filter_upwards [ae_finite_arrivals q.clockRate_pos (q.gap_law ν) (q.gap_indep ν)]
    with ω hω t
  exact hω t

/-- Almost surely, at each time both the clock and the queue are constant on
a right neighbourhood, hence right-continuous. -/
theorem right_constant :
    ∀ᵐ ω ∂q.law ν, ∀ t : ℝ≥0, ∀ᶠ u in 𝓝[≥] t,
      count gap u ω = count gap t ω ∧ q.length u ω = q.length t ω := by
  filter_upwards [ae_interarrival_pos q.clockRate_pos (q.gap_law ν),
    ae_arrivalTime_tendsto q.clockRate_pos (q.gap_law ν) (q.gap_indep ν)] with ω hω hlim
  intro t
  obtain ⟨k, _, hk, hk'⟩ := hlim.exists_le_lt_succ (a := 0) (x := (t : ℝ))
    (by simpa only [arrivalTime_zero] using t.coe_nonneg)
  have hlt : ∀ᶠ u : ℝ≥0 in 𝓝[≥] t, (u : ℝ) < arrivalTime gap (k + 1) ω :=
    NNReal.continuous_coe.continuousWithinAt.eventually (gt_mem_nhds hk')
  filter_upwards [self_mem_nhdsWithin, hlt] with u hu hu'
  have hc := count_of_gap gap u ω (fun i => (hω i).le) k ⟨hk.trans hu, hu'⟩
  have ht := count_of_gap gap t ω (fun i => (hω i).le) k ⟨hk, hk'⟩
  simp only [length, hc, ht, and_self]

end

end MMcQueue

end ProbabilityTheory
