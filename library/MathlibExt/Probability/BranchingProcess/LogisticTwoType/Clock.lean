/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Compensation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First exits and divergence of jump times

For the countable chain of the compensation theorem, a bounded nonnegative test bounded away
from zero outside a finite set, with generator bounded above inside, gives a probability bound
for exit by a nonnegative time. For the two-type logistic chain with finite offspring measures,
positive competition and carrying capacity, finite first offspring moments suffice to apply
this estimate to the total population capped at the exit level. The quadratic death rate bounds
the drift above independently of the level. The initial law need not have a first moment.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

section Exit

variable {S : Type*} [MeasurableSpace S] {κ : S → Measure S} {K t : ℝ} {A : Set S}
  {ω : Sample S}

/-- The event that the embedded chain visits the complement of `A` at some step with
accelerated arrival time at most `t`, including step zero. -/
def exitBy (κ : S → Measure S) (K : ℝ) (A : Set S) (t : ℝ) : Set (Sample S) :=
  {ω | ∃ j, arrival κ K j ω ≤ t ∧ jumpState j ω ∉ A}

/-- For `K > 0` and a sample with all holding marks strictly positive, the stopped state at time
zero is the initial state for every rate kernel, stopping set, and jump budget. -/
lemma stoppedState_zero (κ : S → Measure S) (hK : 0 < K) (hω : ∀ n, 0 < (ω.2 n).2)
    (A : Set S) (J : ℕ) : stoppedState κ K A J 0 ω = ω.1 := by
  have hm := arrival_strictMono κ hK hω
  have h : 0 < arrival κ K (0 + 1) ω := by
    rw [← arrival_zero κ K ω]
    exact hm (Nat.zero_lt_succ _)
  rw [stoppedState, stoppedIndex_stable hm.monotone (Nat.zero_le J) h]
  rfl

private lemma stoppedState_outside (hmono : Monotone fun n => arrival κ K n ω)
    {J : ℕ} (h : ∃ j ≤ J, arrival κ K j ω ≤ t ∧ jumpState j ω ∉ A) :
    stoppedState κ K A J t ω ∉ A := by
  classical
  let P (j : ℕ) := jumpState j ω ∉ A
  obtain ⟨j, hj, ht, ha⟩ := h
  have hp : ∃ j, P j := ⟨j, ha⟩
  have hn := Nat.find_min' hp ha
  rw [stoppedState, stoppedIndex_of_exit (Nat.find_spec hp) (hn.trans hj)]
  have h' : stoppedIndex κ K A t ω (Nat.find hp) = Nat.find hp := by
    cases he : Nat.find hp with
    | zero => rfl
    | succ i =>
      rw [stoppedIndex, ite_eq_left]
      refine ⟨fun l hl => ?_, (hmono (he ▸ hn : i + 1 ≤ j)).trans ht⟩
      exact not_not.mp (Nat.find_min hp (m := l) (by omega))
  rw [h']
  exact Nat.find_spec hp

variable [Countable S] [MeasurableSingletonClass S]

/-- On a countable state space with measurable singletons, the event that some jump state
outside `A` has arrival time at most `t` is measurable for any rates `κ` and real scale `K`. -/
lemma measurableSet_exitBy (κ : S → Measure S) (K : ℝ) (A : Set S) (t : ℝ) :
    MeasurableSet (exitBy κ K A t) := by
  simp only [exitBy, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j =>
    (measurableSet_le (measurable_arrival κ K j) measurable_const).inter
      (measurable_jumpState j (MeasurableSet.of_discrete (s := Aᶜ)))

private lemma expected_active_le (κ : S → Measure S) (K : ℝ) (hA : A.Finite)
    (ν : Measure S) [IsProbabilityMeasure ν] (J : ℕ) {g : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ x ∈ A, g x ≤ c) (ht : 0 ≤ t) :
    (∫ u in Set.Ioc 0 t, ∫ ω, activeValue κ K A J g u ω ∂law κ ν) ≤ t * c := by
  obtain ⟨D, hD⟩ := (hA.image fun x => ‖g x‖).bddAbove
  have hm := measurable_activeValue κ K A J g
  have hb (u : ℝ) (ω : Sample S) : ‖activeValue κ K A J g u ω‖ ≤ |D| := by
    unfold activeValue
    split
    next h => exact (hD (Set.mem_image_of_mem _ h.2)).trans (le_abs_self D)
    next => simp
  have hi : Integrable (Function.uncurry (activeValue κ K A J g))
      ((volume.restrict (Set.Ioc 0 t)).prod (law κ ν)) :=
    Integrable.of_bound hm.aestronglyMeasurable |D| (.of_forall fun p => hb p.1 p.2)
  have hi' : IntegrableOn (fun u => ∫ ω, activeValue κ K A J g u ω ∂law κ ν)
      (Set.Ioc 0 t) := hi.integral_prod_left
  have hu (u : ℝ) : (∫ ω, activeValue κ K A J g u ω ∂law κ ν) ≤ c := by
    have h : Integrable (activeValue κ K A J g u) (law κ ν) :=
      Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        |D| (.of_forall (hb u))
    refine le_trans (integral_mono h (integrable_const c) fun ω => ?_) (by simp)
    simp only [activeValue]
    split
    next h' => exact hg _ h'.2
    next => exact hc
  exact (integral_mono hi' (integrable_const c) hu).trans (by
    simp [Real.volume_real_Ioc, max_eq_left ht])

/-- **Exit estimate.** For a countable space with measurable singletons, finite rate measures
and positive acceleration, start with a probability law `ν`. A bounded nonnegative test
at least `b` outside the finite set `A`, with generator at most `c ≥ 0` inside, bounds `b` times
the probability of exit by time `t ≥ 0` by its initial expectation plus `t * c`. -/
theorem exitBy_le (hκ : ∀ x, IsFiniteMeasure (κ x)) (hK : 0 < K) (hA : A.Finite)
    (ν : Measure S) [IsProbabilityMeasure ν] {f : S → ℝ} {B b c : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ B) (hf0 : ∀ x, 0 ≤ f x) (hb : ∀ x ∉ A, b ≤ f x)
    (hc : 0 ≤ c) (hg : ∀ x ∈ A, jumpGenerator κ K f x ≤ c) (ht : 0 ≤ t) :
    (law κ ν).real (exitBy κ K A t) * b ≤ (∫ x, f x ∂ν) + t * c := by
  let E (J : ℕ) : Set (Sample S) := {ω | ∃ j ≤ J, arrival κ K j ω ≤ t ∧ jumpState j ω ∉ A}
  have he (J : ℕ) : MeasurableSet (E J) := by
    simp only [E, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases h : j ≤ J
    · simp only [h, true_and]
      exact (measurableSet_le (measurable_arrival κ K j) measurable_const).inter
        (measurable_jumpState j (MeasurableSet.of_discrete (s := Aᶜ)))
    · simp [h]
  have hm : Monotone E := by
    rintro i j hij ω ⟨k, hk, h⟩
    exact ⟨k, hk.trans hij, h⟩
  have heq : exitBy κ K A t = ⋃ J, E J := by
    ext ω
    exact ⟨fun ⟨j, h⟩ => Set.mem_iUnion.mpr ⟨j, j, le_rfl, h⟩, fun h =>
      let ⟨_, j, _, hj⟩ := Set.mem_iUnion.mp h
      ⟨j, hj⟩⟩
  rw [heq]
  apply le_of_tendsto (((ENNReal.tendsto_toReal (measure_ne_top (law κ ν) _)).comp
    (tendsto_measure_iUnion_atTop hm)).mul_const b)
  refine .of_forall fun J => ?_
  change (law κ ν).real (E J) * b ≤ _
  have hi (u : ℝ) : Integrable (fun ω => f (stoppedState κ K A J u ω)) (law κ ν) :=
    Integrable.of_bound ((Measurable.of_discrete (f := f)).comp
      ((measurable_stoppedState κ K A J).comp (measurable_const.prodMk
        measurable_id))).aestronglyMeasurable B (.of_forall fun _ => hf _)
  have h0 : (∫ ω, f (stoppedState κ K A J 0 ω) ∂law κ ν) = ∫ x, f x ∂ν := by
    conv_rhs => rw [← law_map_fst κ ν]
    rw [integral_map measurable_fst.aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_positive_clocks κ ν] with ω hω
    rw [stoppedState_zero κ hK hω]
  have h := stopped_compensation hκ hK hA ν J hf
    (G := fun _ : Unit → S => (1 : ℝ)) (C := 1) (fun _ => by simp) le_rfl ht
    (r := fun _ => 0) (fun _ => le_rfl)
  simp only [observation, one_mul, integral_sub (hi t) (hi 0), h0] at h
  have hl := h.le.trans (expected_active_le κ K hA ν J hc hg ht)
  rw [← smul_eq_mul, ← integral_indicator_const b (he J)]
  refine le_trans (integral_mono_ae ((integrable_const b).indicator (he J)) (hi t) ?_)
    (by linarith)
  filter_upwards [ae_positive_clocks κ ν] with ω hω
  by_cases hω' : ω ∈ E J
  · rw [Set.indicator_of_mem hω']
    exact hb _ (stoppedState_outside (arrival_strictMono κ hK hω).monotone hω')
  · rw [Set.indicator_of_notMem hω']
    exact hf0 _

/-- On a countable space with measurable singletons, suppose that, starting under a probability
law `ν` with positive acceleration, the probabilities of exit by any fixed nonnegative time from
a sequence of finite sets tend to zero. Then the accelerated jump times diverge almost surely. -/
lemma ae_arrival_atTop_of_exit (κ : S → Measure S) (hK : 0 < K) (ν : Measure S)
    [IsProbabilityMeasure ν] (D : ℕ → Set S) (hD : ∀ R, (D R).Finite)
    (he : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun R => (law κ ν).real (exitBy κ K (D R) t)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂law κ ν, Tendsto (fun n => arrival κ K n ω) atTop atTop := by
  have hd : ∀ᵐ ω ∂law κ ν, ∀ t : ℕ, ∃ R, ω ∉ exitBy κ K (D R) t := by
    rw [ae_all_iff]
    intro t
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm (ge_of_tendsto (he t (by positivity)) (.of_forall fun R =>
      measureReal_mono fun ω h => ?_)) measureReal_nonneg
    exact not_not.mp fun hh => h ⟨R, hh⟩
  have hc : ∀ᵐ ω ∂law κ ν,
      Tendsto (fun n => ∑ k ∈ Finset.range n, (ω.2 k).2) atTop atTop := by
    refine ae_of_ae_map (p := fun w : ℕ → (S → S) × ℝ =>
      Tendsto (fun n => ∑ k ∈ Finset.range n, (w k).2) atTop atTop)
      (measurable_snd (α := S)).aemeasurable ?_
    rw [law, Measure.map_snd_prod, measure_univ, one_smul]
    refine ae_tendsto_sum_clock_infinitePi _ ?_
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    simp [MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.stepMeasure]
  filter_upwards [ae_positive_clocks κ ν, hd, hc] with ω hω hs hsum
  have hm := (arrival_strictMono κ hK hω).monotone
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨t, ht⟩ := exists_nat_gt b
  obtain ⟨R, hR⟩ := hs t
  obtain ⟨c, h⟩ := ((hD R).image (holdRate κ)).bddAbove
  filter_upwards [hsum.eventually (eventually_gt_atTop ((t : ℝ) * K * |c|))] with n hn
  by_contra! h'
  have hl (j : ℕ) (hj : j < n) : holdRate κ (jumpState j ω) ≤ |c| := by
    have hA : jumpState j ω ∈ D R :=
      not_not.mp fun ha => hR ⟨j, ((hm hj.le).trans h'.le).trans ht.le, ha⟩
    exact (h (Set.mem_image_of_mem _ hA)).trans (le_abs_self _)
  have he' : (∑ j ∈ Finset.range n, (ω.2 j).2) ≤ arrival κ K n ω * K * |c| := by
    rw [arrival, div_mul_cancel₀ _ hK.ne',
      MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold.jumpTime,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hp := holdRate_pos κ (jumpState j ω)
    change (ω.2 j).2 ≤ (ω.2 j).2 / holdRate κ (jumpState j ω) * |c|
    exact (div_mul_cancel₀ _ hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hl j (Finset.mem_range.mp hj)) (div_pos (hω j) hp).le)
  exact hn.not_ge (he'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h'.trans ht).le hK.le) (abs_nonneg _)))

end Exit

/-! ### The logistic rate measure -/

variable {μp μm : Measure ℕ} [IsFiniteMeasure μp] [IsFiniteMeasure μm]
  {m θp θm : ℝ≥0} {K : ℕ}

/-- For finite offspring measures `μp` and `μm`, nonnegative parameters `m`, `θp`, and `θm`, and
any natural capacity `K`, the rate measure at every pair of natural counts is finite. -/
instance instIsFiniteMeasureProdNatRateMeasure
    (μp μm : Measure ℕ) [IsFiniteMeasure μp] [IsFiniteMeasure μm]
    (m θp θm : ℝ≥0) (K : ℕ) (x : ℕ × ℕ) :
    IsFiniteMeasure (rateMeasure μp μm m θp θm K x) := by
  constructor
  rw [rateMeasure_univ]
  finiteness

/-- The generator accelerated by the carrying capacity, expanded for a bounded real test
and finite offspring measures. Each of the six terms integrates its own increment. -/
lemma jumpGenerator_rateMeasure (μp μm : Measure ℕ) [IsFiniteMeasure μp] [IsFiniteMeasure μm]
    (m θp θm : ℝ≥0) (K : ℕ) {f : ℕ × ℕ → ℝ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B)
    (x : ℕ × ℕ) :
    jumpGenerator (rateMeasure μp μm m θp θm K) K f x =
      K * (x.1 * (∫ i, f (x.1 - 1 + i, x.2) - f x ∂μp) +
        x.2 * (∫ i, f (x.1, x.2 - 1 + i) - f x ∂μm) +
        (x.1 : ℝ) * (x.1 + x.2) * m / K * (f (x.1 - 1, x.2) - f x) +
        (x.2 : ℝ) * (x.1 + x.2) * m / K * (f (x.1, x.2 - 1) - f x) +
        (x.1 : ℝ) * θp / K * (f (x.1 - 1, x.2 + 1) - f x) +
        (x.2 : ℝ) * θm / K * (f (x.1 + 1, x.2 - 1) - f x)) := by
  have hi (μ : Measure (ℕ × ℕ)) [IsFiniteMeasure μ] :
      Integrable (fun y => f y - f x) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (B + B)
      (.of_forall fun y => (norm_sub_le _ _).trans (add_le_add (hf y) (hf x)))
  unfold jumpGenerator rateMeasure
  rw [← ENNReal.coe_natCast x.1, ← ENNReal.coe_natCast x.2, ← ENNReal.smul_def,
    ← ENNReal.smul_def]
  iterate 5 rw [integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_nnreal_measure, smul_eq_mul, integral_dirac, NNReal.coe_div,
    NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.smul_def]
  rw [integral_map (measurable_from_nat (f := fun i => (x.1 - 1 + i, x.2))).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    integral_map (measurable_from_nat (f := fun i => (x.1, x.2 - 1 + i))).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]

/-- For finite offspring measures and a bounded test of the total number, mutation cancels,
and the two competition terms combine into a single quadratic death rate. -/
lemma jumpGenerator_total (μp μm : Measure ℕ) [IsFiniteMeasure μp] [IsFiniteMeasure μm]
    (m θp θm : ℝ≥0) (K : ℕ) {g : ℕ → ℝ} {B : ℝ} (hg : ∀ n, ‖g n‖ ≤ B)
    (a b : ℕ) :
    jumpGenerator (rateMeasure μp μm m θp θm K) K (fun x => g (x.1 + x.2)) (a, b) =
      K * (a * (∫ i, g (a + b - 1 + i) - g (a + b) ∂μp) +
        b * (∫ i, g (a + b - 1 + i) - g (a + b) ∂μm) +
        ((a : ℝ) + b) ^ 2 * m / K * (g (a + b - 1) - g (a + b))) := by
  rw [jumpGenerator_rateMeasure μp μm m θp θm K
    (f := fun x => g (x.1 + x.2)) (fun x => hg _)]
  have ha :
      a * (∫ i, g (a - 1 + i + b) - g (a + b) ∂μp) +
      (a : ℝ) * (a + b) * m / K * (g (a - 1 + b) - g (a + b)) +
      (a : ℝ) * θp / K * (g (a - 1 + (b + 1)) - g (a + b)) =
      a * (∫ i, g (a + b - 1 + i) - g (a + b) ∂μp) +
      (a : ℝ) * (a + b) * m / K * (g (a + b - 1) - g (a + b)) := by
    by_cases h : a = 0
    · simp [h]
    simp only [show ∀ i, a - 1 + i + b = a + b - 1 + i from fun i => by omega,
      show a - 1 + (b + 1) = a + b by omega, show a - 1 + b = a + b - 1 by omega,
      sub_self, mul_zero, add_zero]
  have hb :
      b * (∫ i, g (a + (b - 1 + i)) - g (a + b) ∂μm) +
      (b : ℝ) * (a + b) * m / K * (g (a + (b - 1)) - g (a + b)) +
      (b : ℝ) * θm / K * (g (a + 1 + (b - 1)) - g (a + b)) =
      b * (∫ i, g (a + b - 1 + i) - g (a + b) ∂μm) +
      (b : ℝ) * (a + b) * m / K * (g (a + b - 1) - g (a + b)) := by
    by_cases h : b = 0
    · simp [h]
    simp only [show ∀ i, a + (b - 1 + i) = a + b - 1 + i from fun i => by omega,
      show a + 1 + (b - 1) = a + b by omega, show a + (b - 1) = a + b - 1 by omega,
      sub_self, mul_zero, add_zero]
  congr 1
  dsimp only
  linear_combination ha + hb

private def capped (R n : ℕ) : ℝ := min (n : ℝ) R

private lemma capped_bound (R n : ℕ) : ‖capped R n‖ ≤ (R : ℝ) := by
  unfold capped
  rw [Real.norm_of_nonneg (by positivity)]
  exact min_le_right _ _

private lemma capped_increment_le {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h : Integrable (fun i : ℕ => (i : ℝ)) μ) {n R : ℕ} (hn : n < R) :
    (∫ i, capped R (n - 1 + i) - capped R n ∂μ) ≤ ∫ i, (i : ℝ) ∂μ := by
  have hi : Integrable (fun i => capped R (n - 1 + i)) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable R
      (.of_forall fun _ => capped_bound _ _)
  refine integral_mono (hi.sub (integrable_const _)) h fun i => ?_
  simp only [capped, min_eq_left (Nat.cast_le.mpr hn.le : (n : ℝ) ≤ R)]
  exact sub_le_iff_le_add.mpr ((min_le_left _ _).trans (by
    exact_mod_cast (show n - 1 + i ≤ i + n by omega)))

private lemma capped_generator_le (hm : 0 < m) (hK : 0 < K)
    (hp : Integrable (fun i : ℕ => (i : ℝ)) μp) (hn : Integrable (fun i : ℕ => (i : ℝ)) μm)
    (θp θm : ℝ≥0) (R : ℕ) (x : ℕ × ℕ) (hx : x.1 + x.2 < R) :
    jumpGenerator (rateMeasure μp μm m θp θm K) K (fun y => capped R (y.1 + y.2)) x ≤
      ((K : ℝ) * ((∫ i, (i : ℝ) ∂μp) + (∫ i, (i : ℝ) ∂μm))) ^ 2 / (4 * m) := by
  obtain ⟨a, b⟩ := x
  change a + b < R at hx
  rw [jumpGenerator_total μp μm m θp θm K (capped_bound R)]
  have hm' : 0 < (m : ℝ) := hm
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, mul_zero,
      zero_pow two_ne_zero]
    positivity
  have hd : capped R (a + b - 1) - capped R (a + b) = -1 := by
    unfold capped
    rw [min_eq_left (Nat.cast_le.mpr (by omega : a + b - 1 ≤ R)),
      min_eq_left (Nat.cast_le.mpr hx.le), Nat.cast_sub h, Nat.cast_one]
    ring
  rw [hd]
  let P := ∫ i, (i : ℝ) ∂μp
  let M := ∫ i, (i : ℝ) ∂μm
  have hP : 0 ≤ P := integral_nonneg fun _ => by positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => by positivity
  have hl := mul_le_mul_of_nonneg_left (capped_increment_le hp hx) (Nat.cast_nonneg (α := ℝ) a)
  have hr := mul_le_mul_of_nonneg_left (capped_increment_le hn hx) (Nat.cast_nonneg (α := ℝ) b)
  let z := (a : ℝ) + b
  refine le_trans (b := (K : ℝ) * (z * (P + M) + z ^ 2 * m / K * -1)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ hK'.le
    apply add_le_add_left
    refine (add_le_add hl hr).trans ?_
    dsimp only [z]
    nlinarith [mul_nonneg (Nat.cast_nonneg a) hM, mul_nonneg (Nat.cast_nonneg b) hP]
  · change _ ≤ ((K : ℝ) * (P + M)) ^ 2 / (4 * m)
    rw [mul_add, show (K : ℝ) * (z ^ 2 * m / K * -1) = -(z ^ 2 * m) by field_simp,
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((K : ℝ) * (P + M) - 2 * z * m)]

private lemma initial_capped (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν] :
    Tendsto (fun R : ℕ => (∫ x, capped R (x.1 + x.2) ∂ν) / R) atTop (𝓝 0) := by
  simp_rw [← integral_div]
  rw [show (0 : ℝ) = ∫ _ : ℕ × ℕ, (0 : ℝ) ∂ν from (integral_zero _ _).symm]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun _ => Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
    (fun R => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · cases R with
    | zero => simp
    | succ R =>
      rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ (by positivity),
        one_mul]
      exact capped_bound _ _
  · refine (tendsto_const_nhds (x := ((x.1 + x.2 : ℕ) : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop |>.congr' ?_
    filter_upwards [eventually_ge_atTop (x.1 + x.2)] with R hR
    rw [capped, min_eq_left (Nat.cast_le.mpr hR)]

/-- **Nonexplosion of the two-type logistic chain.** Let both offspring measures be finite
with finite first moments. With positive competition `m`, positive carrying capacity `K`,
nonnegative mutation rates, and any probability law on initial counts, the jump times
divided by `K` tend to infinity almost surely. -/
theorem ae_arrival_atTop_rateMeasure (hm : 0 < m) (hK : 0 < K)
    (hp : Integrable (fun i : ℕ => (i : ℝ)) μp) (hn : Integrable (fun i : ℕ => (i : ℝ)) μm)
    (θp θm : ℝ≥0) (ν : Measure (ℕ × ℕ)) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂law (rateMeasure μp μm m θp θm K) ν,
      Tendsto (fun n => arrival (rateMeasure μp μm m θp θm K) K n ω) atTop atTop := by
  let κ := rateMeasure μp μm m θp θm K
  let D (R : ℕ) := {x : ℕ × ℕ | x.1 + x.2 < R}
  let c := ((K : ℝ) * ((∫ i, (i : ℝ) ∂μp) + (∫ i, (i : ℝ) ∂μm))) ^ 2 / (4 * m)
  have hc : 0 ≤ c := by unfold c; positivity
  have hD (R : ℕ) : (D R).Finite := by
    refine ((Set.finite_Iio R).prod (Set.finite_Iio R)).subset fun x hx => ?_
    change x.1 + x.2 < R at hx
    exact ⟨show x.1 < R by omega, show x.2 < R by omega⟩
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ae_arrival_atTop_of_exit κ hK' ν D hD fun t ht => ?_
  have hl := (initial_capped ν).add (tendsto_const_nhds (x := t * c) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [← add_div, le_div_iff₀ (Nat.cast_pos.mpr hR)]
  refine exitBy_le (κ := κ) (fun _ => inferInstance) hK' (hD R) ν
    (f := fun x => capped R (x.1 + x.2)) (fun _ => capped_bound _ _)
    (fun _ => by unfold capped; positivity) (fun x hx => ?_) hc
    (capped_generator_le hm hK hp hn θp θm R) ht
  exact le_min (Nat.cast_le.mpr (le_of_not_gt hx)) le_rfl

end

end MathlibExt.Probability.LogisticBranching
