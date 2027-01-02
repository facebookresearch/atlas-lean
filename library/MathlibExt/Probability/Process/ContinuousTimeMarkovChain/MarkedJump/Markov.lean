/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.MarkedJump.PathLaw
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The Markov property of a marked jump process

For the law `pathLaw r m step` of a marked jump history on a countable state space, this file proves
that the state at time `t` is a Markov process in continuous time, and identifies its transition
kernels near time `0`. The Markov property assumes that the jump times almost surely tend to
infinity; `ae_tendsto_jumpTime` gives a criterion for that.

## Main definitions

* `transition r m step t`: the transition kernel over a time `t`.

## Main results

* `pathLaw_restart`: given the states up to time `s`, the state at time `s + t` depends only on the
  state at time `s`, through the law of the process started there.
* `transition_add`: the transition kernels form a semigroup.
* `tendsto_transition_sub_div`: the derivative of the transition probabilities at time `0`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedJump

variable {S E : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace E] {r : S → ℝ} {m : S → Measure E} {step : S → E → S}
  [∀ x, IsProbabilityMeasure (m x)]

/-- The Markov property at time `s`, on the event of exactly `n` jumps by time `s` and given the
first `n` jumps `ω`. -/
private lemma pathLaw_restart_aux (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x))
    (hT : ∀ x, ∀ᵐ ω ∂pathLaw r m step x, Tendsto (jumpTime ω) atTop atTop) {ι : Type*}
    (x y : S) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : ι → ℝ) (hu : ∀ i, u i ≤ s) (a : ι → S)
    {B : Set S} (n : ℕ) {ω : ℕ → ℝ × E} (hω : ∀ n, 0 < (ω n).1) :
    pathLaw r m step (chain step x ω n) {ω' | splice n ω ω' ∈
      {σ | jumpCount σ s = n ∧ (∀ i, path step x σ (u i) = a i) ∧ path step x σ s = y ∧
        path step x σ (s + t) ∈ B}} =
    pathLaw r m step (chain step x ω n) {ω' | splice n ω ω' ∈
      {σ | jumpCount σ s = n ∧ (∀ i, path step x σ (u i) = a i) ∧ path step x σ s = y}} *
      pathLaw r m step y {ω | path step y ω t ∈ B} := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  set z := chain step x ω n with hz
  -- the good continuations
  have hgood : ∀ᵐ ω' ∂pathLaw r m step z, (∀ n, 0 < (ω' n).1) ∧
      Tendsto (jumpTime ω') atTop atTop := (ae_pathLaw_pos hr hstep z).and (hT z)
  have hpos : ∀ ω' : ℕ → ℝ × E, (∀ n, 0 < (ω' n).1) → ∀ k, 0 < (splice n ω ω' k).1 := by
    intro ω' h k
    unfold splice
    split_ifs
    exacts [hω k, h _]
  have htend : ∀ ω' : ℕ → ℝ × E, Tendsto (jumpTime ω') atTop atTop →
      Tendsto (jumpTime (splice n ω ω')) atTop atTop := by
    intro ω' h
    refine (tendsto_add_atTop_iff_nat n).mp ?_
    simp_rw [add_comm _ n, jumpTime_splice_add]
    exact tendsto_atTop_add_const_left _ _ h
  have hn1 : ∀ ω', jumpTime (splice n ω ω') (n + 1) = jumpTime ω n + (ω' 0).1 := by
    intro ω'
    rw [jumpTime_splice_add, jumpTime_succ, jumpTime_zero, zero_add]
  have hcount : ∀ ω' : ℕ → ℝ × E, (∀ n, 0 < (ω' n).1) → Tendsto (jumpTime ω') atTop atTop →
      (jumpCount (splice n ω ω') s = n ↔ jumpTime ω n ≤ s ∧ s < jumpTime ω n + (ω' 0).1) := by
    intro ω' h1 h2
    rw [jumpCount_eq_iff_of_pos (hpos ω' h1) (htend ω' h2) hs, hn1,
      jumpTime_splice_of_le ω ω' le_rfl]
  -- up to time `s`, the path depends on the first `n` jumps only
  have hpast : ∀ ω' ω'' : ℕ → ℝ × E, s < jumpTime ω n + (ω' 0).1 → s < jumpTime ω n + (ω'' 0).1 →
      ∀ v ≤ s, path step x (splice n ω ω') v = path step x (splice n ω ω'') v := by
    intro ω' ω'' h1 h2 v hv
    obtain ⟨k, hk⟩ : ∃ k, jumpCount (splice n ω ω') v = k := ⟨_, rfl⟩
    have h3 : v < jumpTime (splice n ω ω') (k + 1) ∧
        ∀ m < k, jumpTime (splice n ω ω') (m + 1) ≤ v := by
      rcases (jumpCount_eq_iff _ v k).mp hk with h | ⟨_, h⟩
      · exact h
      · exact absurd (h n) (not_le.mpr (by rw [hn1]; linarith))
    have hkn : k ≤ n := by
      by_contra hlt
      have := h3.2 n (by omega)
      rw [hn1] at this
      linarith
    have hk' : jumpCount (splice n ω ω'') v = k := by
      refine (jumpCount_eq_iff _ v k).mpr (Or.inl ⟨?_, fun m hm => ?_⟩)
      · rcases hkn.lt_or_eq with h | rfl
        · have := h3.1
          rw [jumpTime_splice_of_le ω _ (by omega)] at this ⊢
          exact this
        · rw [hn1]
          linarith
      · have := h3.2 m hm
        rw [jumpTime_splice_of_le ω _ (by omega)] at this ⊢
        exact this
    rw [path, path, hk, hk', chain_splice_of_le _ _ _ _ hkn, chain_splice_of_le _ _ _ _ hkn]
  have hnow : ∀ ω' : ℕ → ℝ × E, (∀ n, 0 < (ω' n).1) → jumpTime ω n ≤ s →
      s < jumpTime ω n + (ω' 0).1 → path step x (splice n ω ω') s = z := by
    intro ω' h1 h2 h3
    rw [path_eq_chain step x (hpos ω' h1) (n := n)
      (by rwa [jumpTime_splice_of_le ω ω' le_rfl]) (by rwa [hn1]),
      chain_splice_of_le _ _ _ _ le_rfl]
  have hlater : ∀ ω' : ℕ → ℝ × E, Tendsto (jumpTime ω') atTop atTop → jumpTime ω n ≤ s →
      path step x (splice n ω ω') (s + t) = path step z (delay (s - jumpTime ω n) ω') t := by
    intro ω' h2 h3
    obtain ⟨k, hk⟩ : ∃ k, jumpCount (delay (s - jumpTime ω n) ω') t = k := ⟨_, rfl⟩
    have h5 : t < jumpTime (delay (s - jumpTime ω n) ω') (k + 1) ∧
        ∀ m < k, jumpTime (delay (s - jumpTime ω n) ω') (m + 1) ≤ t := by
      rcases (jumpCount_eq_iff _ t k).mp hk with h | ⟨_, h⟩
      · exact h
      · obtain ⟨j, hj⟩ := (((tendsto_add_atTop_iff_nat 1).mpr h2).eventually_gt_atTop
          (t + (s - jumpTime ω n))).exists
        have := h j
        rw [jumpTime_delay_succ] at this
        linarith
    have hd : ∀ j, jumpTime (splice n ω ω') (n + j + 1) =
        s + jumpTime (delay (s - jumpTime ω n) ω') (j + 1) := by
      intro j
      rw [add_assoc, jumpTime_splice_add, jumpTime_delay_succ]
      ring
    have h6 : jumpCount (splice n ω ω') (s + t) = n + k := by
      refine (jumpCount_eq_iff _ _ _).mpr (Or.inl ⟨?_, fun i hi => ?_⟩)
      · rw [hd]
        linarith [h5.1]
      · rcases lt_or_ge i n with h | h
        · rw [jumpTime_splice_of_le ω ω' (by omega)]
          linarith [jumpTime_le_jumpTime hω (show i + 1 ≤ n by omega)]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [hd]
          linarith [h5.2 j (by omega)]
    rw [path, h6, chain_splice_add, path, hk, chain_delay]
  by_cases hTn : jumpTime ω n ≤ s
  swap
  · have h0 : ∀ q : (ℕ → ℝ × E) → Prop, pathLaw r m step z
        {ω' | splice n ω ω' ∈ {σ | jumpCount σ s = n ∧ q σ}} = 0 := by
      intro q
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hgood] with ω' h h'
      exact hTn ((hcount ω' h.1 h.2).mp h'.1).1
    rw [h0, h0, zero_mul]
  by_cases hzy : z = y
  swap
  · have h0 : ∀ q : (ℕ → ℝ × E) → Prop, (∀ σ, q σ → path step x σ s = y) →
        pathLaw r m step z {ω' | splice n ω ω' ∈ {σ | jumpCount σ s = n ∧ q σ}} = 0 := by
      intro q hq
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hgood] with ω' h h'
      have h1 := (hcount ω' h.1 h.2).mp h'.1
      exact hzy ((hnow ω' h.1 h1.1 h1.2).symm.trans (hq _ h'.2))
    rw [h0 _ fun σ h => h.2.1, h0 _ fun σ h => h.2, zero_mul]
  subst hzy
  set v := s - jumpTime ω n with hv
  have hv0 : 0 ≤ v := sub_nonneg.mpr hTn
  by_cases hp : ∃ ω₁ : ℕ → ℝ × E, v < (ω₁ 0).1 ∧
      ¬ ∀ i, path step x (splice n ω ω₁) (u i) = a i
  · obtain ⟨ω₁, hω₁, hne⟩ := hp
    have h0 : ∀ q : (ℕ → ℝ × E) → Prop, (∀ σ, q σ → ∀ i, path step x σ (u i) = a i) →
        pathLaw r m step z {ω' | splice n ω ω' ∈ {σ | jumpCount σ s = n ∧ q σ}} = 0 := by
      intro q hq
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hgood] with ω' h h'
      have h1 := (hcount ω' h.1 h.2).mp h'.1
      exact hne fun i => (hpast ω₁ ω' (by linarith) h1.2 (u i) (hu i)).trans (hq _ h'.2 i)
    rw [h0 _ fun σ h => h.1, h0 _ fun σ h => h.1, zero_mul]
  · push Not at hp
    have hB : MeasurableSet {ω : ℕ → ℝ × E | path step z ω t ∈ B} :=
      (measurable_path hstep z t) (Set.to_countable B).measurableSet
    have h1 : pathLaw r m step z {ω' | splice n ω ω' ∈
        {σ | jumpCount σ s = n ∧ (∀ i, path step x σ (u i) = a i) ∧ path step x σ s = z ∧
          path step x σ (s + t) ∈ B}} =
        pathLaw r m step z {ω' | v < (ω' 0).1 ∧ delay v ω' ∈ {ω | path step z ω t ∈ B}} := by
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [hgood] with ω' h
      constructor
      · rintro ⟨h1, _, _, h4⟩
        have h5 := ((hcount ω' h.1 h.2).mp h1).2
        exact ⟨by linarith, (hlater ω' h.2 hTn) ▸ h4⟩
      · rintro ⟨h1, h2⟩
        have h5 : s < jumpTime ω n + (ω' 0).1 := by linarith
        refine ⟨(hcount ω' h.1 h.2).mpr ⟨hTn, h5⟩, hp ω' h1, hnow ω' h.1 hTn h5, ?_⟩
        rw [hlater ω' h.2 hTn]
        exact h2
    have h2 : pathLaw r m step z {ω' | splice n ω ω' ∈
        {σ | jumpCount σ s = n ∧ (∀ i, path step x σ (u i) = a i) ∧ path step x σ s = z}} =
        pathLaw r m step z {ω' | v < (ω' 0).1 ∧ delay v ω' ∈ Set.univ} := by
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [hgood] with ω' h
      constructor
      · rintro ⟨h1, _⟩
        have h5 := ((hcount ω' h.1 h.2).mp h1).2
        exact ⟨by linarith, Set.mem_univ _⟩
      · rintro ⟨h1, _⟩
        have h5 : s < jumpTime ω n + (ω' 0).1 := by linarith
        exact ⟨(hcount ω' h.1 h.2).mpr ⟨hTn, h5⟩, hp ω' h1, hnow ω' h.1 hTn h5⟩
    rw [h1, h2, pathLaw_delay hr hstep z hv0 hB, pathLaw_delay hr hstep z hv0 MeasurableSet.univ,
      measure_univ, mul_one]

/-- The probability of an event is the sum of its probabilities on the fibres of a measurable map
to a countable type. -/
private lemma measure_eq_tsum_fiber {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] (μ : Measure Ω) {f : Ω → T} (hf : Measurable f)
    {A : Set Ω} (hA : MeasurableSet A) : μ A = ∑' y, μ {ω | f ω = y ∧ ω ∈ A} := by
  have h : A = ⋃ y, {ω | f ω = y ∧ ω ∈ A} := by
    ext
    simp
  conv_lhs => rw [h]
  refine measure_iUnion (fun y y' hyy' => Set.disjoint_left.mpr fun ω h1 h2 => ?_) fun y => ?_
  · exact hyy' (h1.1.symm.trans h2.1)
  · exact (hf (measurableSet_singleton y)).inter hA

/-- **Markov property at a fixed time.** Let `S` be countable with measurable singletons, every
rate `r x` positive, every `m x` a probability measure and every map `step x` measurable, and
suppose that from every state the jump times almost surely tend to infinity. Let `0 ≤ s` and
`0 ≤ t`, let `u i ≤ s` be countably many times and `a i` states. For the process started at `x`, the
probability that it is at `a i` at each time `u i`, at `y` at time `s` and in `B` at time `s + t` is
the probability of the first two conditions times the probability that the process started at `y` is
in `B` at time `t`. -/
theorem pathLaw_restart (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x))
    (hT : ∀ x, ∀ᵐ ω ∂pathLaw r m step x, Tendsto (jumpTime ω) atTop atTop) {ι : Type*}
    [Countable ι] (x y : S) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : ι → ℝ) (hu : ∀ i, u i ≤ s)
    (a : ι → S) (B : Set S) :
    pathLaw r m step x {ω | (∀ i, path step x ω (u i) = a i) ∧ path step x ω s = y ∧
      path step x ω (s + t) ∈ B} =
    pathLaw r m step x {ω | (∀ i, path step x ω (u i) = a i) ∧ path step x ω s = y} *
      pathLaw r m step y {ω | path step y ω t ∈ B} := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  have hA : MeasurableSet {ω | ∀ i, path step x ω (u i) = a i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_path hstep x (u i) (measurableSet_singleton _)
  have h2 : MeasurableSet {ω | (∀ i, path step x ω (u i) = a i) ∧ path step x ω s = y} :=
    hA.inter (measurable_path hstep x s (measurableSet_singleton _))
  have h1 : MeasurableSet {ω | (∀ i, path step x ω (u i) = a i) ∧ path step x ω s = y ∧
      path step x ω (s + t) ∈ B} :=
    hA.inter ((measurable_path hstep x s (measurableSet_singleton _)).inter
      (measurable_path hstep x (s + t) (Set.to_countable B).measurableSet))
  rw [measure_eq_tsum_fiber _ (measurable_jumpCount s) h1,
    measure_eq_tsum_fiber _ (measurable_jumpCount s) h2, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  have hn : MeasurableSet {ω : ℕ → ℝ × E | jumpCount ω s = n} :=
    measurable_jumpCount s (measurableSet_singleton n)
  refine (pathLaw_apply_splice hr hstep x n (hn.inter h1)).trans (Eq.trans ?_
    (congrArg (· * pathLaw r m step y {ω | path step y ω t ∈ B})
      (pathLaw_apply_splice hr hstep x n (hn.inter h2)).symm))
  rw [← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pathLaw_pos hr hstep x] with ω hω
  exact pathLaw_restart_aux hr hstep hT x y hs ht u hu a n hω

/-- **Transition kernels of a marked jump process.** For a countable state space `S` with measurable
singletons, rates `r`, mark laws `m` and a transition rule `step`, the law of the state at time `t`
of the process started at `x`, as a kernel in `x`. -/
noncomputable def transition (r : S → ℝ) (m : S → Measure E) (step : S → E → S) (t : ℝ) :
    Kernel S S :=
  Kernel.ofFunOfCountable fun x => (pathLaw r m step x).map fun ω => path step x ω t

omit [∀ x, IsProbabilityMeasure (m x)] in
theorem transition_apply (hstep : ∀ x, Measurable (step x)) (t : ℝ) (x : S) (B : Set S) :
    transition r m step t x B = pathLaw r m step x {ω | path step x ω t ∈ B} :=
  Measure.map_apply (measurable_path hstep x t) (Set.to_countable B).measurableSet

theorem isMarkovKernel_transition (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (t : ℝ) :
    IsMarkovKernel (transition r m step t) := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  exact ⟨fun x => (Measure.isProbabilityMeasure_map_iff
    (measurable_path hstep x t).aemeasurable).2 inferInstance⟩

theorem transition_zero (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S) :
    transition r m step 0 x = Measure.dirac x := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  have h : (fun ω : ℕ → ℝ × E => path step x ω 0) =ᵐ[pathLaw r m step x] fun _ => x := by
    filter_upwards [ae_pathLaw_pos hr hstep x] with ω hω
    rw [path_eq_chain step x hω (n := 0) (jumpTime_zero ω).le
      (by rw [jumpTime_succ, jumpTime_zero, zero_add]; exact hω 0)]
    rfl
  change (pathLaw r m step x).map _ = _
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

/-- **Semigroup property.** Let `S` be countable with measurable singletons, every rate `r x`
positive, every `m x` a probability measure and every map `step x` measurable, and suppose that
from every state the jump times almost surely tend to infinity. For `0 ≤ s` and `0 ≤ t`, the law at
time `s + t` of the process started at `x` is obtained by running the process for a time `s` from
`x` and then for a time `t` from the state reached. -/
theorem transition_add (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x))
    (hT : ∀ x, ∀ᵐ ω ∂pathLaw r m step x, Tendsto (jumpTime ω) atTop atTop) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S) :
    transition r m step (s + t) x =
      (transition r m step s x).bind (transition r m step t) := by
  ext B hB
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable, lintegral_countable',
    transition_apply hstep, measure_eq_tsum_fiber _ (measurable_path hstep x s)
      (A := {ω | path step x ω (s + t) ∈ B}) (measurable_path hstep x (s + t) hB)]
  refine tsum_congr fun y => ?_
  have h := pathLaw_restart hr hstep hT x y hs ht (ι := Empty) (fun _ => 0) (fun i => i.elim)
    (fun i => i.elim) B
  simp only [IsEmpty.forall_iff, true_and] at h
  rw [transition_apply hstep, transition_apply hstep, mul_comm]
  exact h

omit [∀ x, IsProbabilityMeasure (m x)] [MeasurableSpace S] [Countable S]
  [MeasurableSingletonClass S] in
private lemma measurableSet_first (t : ℝ) {M : Set E} (hM : MeasurableSet M) :
    MeasurableSet {ω : ℕ → ℝ × E | (ω 0).1 ≤ t ∧ (ω 0).2 ∈ M} :=
  have h : MeasurableSet (Set.Iic t ×ˢ M) := measurableSet_Iic.prod hM
  h.preimage (measurable_pi_apply (0 : ℕ))

private lemma measureReal_le_add_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B C : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B ∨ ω ∈ C) :
    μ.real A ≤ μ.real B + μ.real C := by
  have h1 : μ A ≤ μ (B ∪ C) := measure_mono_ae (h.mono fun ω hω hA => hω hA)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (measureReal_union_le _ _)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private lemma expMeasure_real_Iic (hr : ∀ x, 0 < r x) (x : S) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure (r x)).real (Set.Iic t) = 1 - Real.exp (-(r x * t)) := by
  have := isProbabilityMeasure_expMeasure (hr x)
  rw [← cdf_eq_real, cdf_expMeasure_eq (hr x), ite_eq_left ht]

/-- The probability that the first jump comes by time `t` and has its mark in `M`. -/
private lemma pathLaw_real_first (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {t : ℝ} (ht : 0 ≤ t) {M : Set E} (hM : MeasurableSet M) :
    (pathLaw r m step x).real {ω | (ω 0).1 ≤ t ∧ (ω 0).2 ∈ M} =
      (1 - Real.exp (-(r x * t))) * (m x).real M := by
  have h : MeasurableSet (Set.Iic t ×ˢ M) := measurableSet_Iic.prod hM
  have h1 := pathLaw_eval_zero (m := m) hr hstep x h
  have h2 : (pathLaw r m step x).real {ω | (ω 0).1 ≤ t ∧ (ω 0).2 ∈ M} =
      (stepLaw r m x).real (Set.Iic t ×ˢ M) := congrArg ENNReal.toReal h1
  rw [h2, stepLaw, measureReal_prod_prod, expMeasure_real_Iic hr x ht]

/-- The probability that both of the first two waiting times are at most `t`. -/
private lemma pathLaw_real_second (hr : ∀ x, 0 < r x) (hstep : ∀ x, Measurable (step x)) (x : S)
    {t : ℝ} (ht : 0 ≤ t) :
    (pathLaw r m step x).real {ω | (ω 0).1 ≤ t ∧ (ω 1).1 ≤ t} =
      (1 - Real.exp (-(r x * t))) * ∫ e, (1 - Real.exp (-(r (step x e) * t))) ∂m x := by
  have hprob := fun y => isProbabilityMeasure_expMeasure (hr y)
  have hg : Measurable fun e => expMeasure (r (step x e)) (Set.Iic t) :=
    (Measurable.of_discrete (f := fun y => expMeasure (r y) (Set.Iic t))).comp (hstep x)
  have hA : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set E)) := measurableSet_Iic.prod .univ
  have h1 : {ω : ℕ → ℝ × E | (ω 0).1 ≤ t ∧ (ω 1).1 ≤ t} =
      {ω | ω 0 ∈ Set.Iic t ×ˢ Set.univ ∧ ω 1 ∈ Set.Iic t ×ˢ Set.univ} := by
    ext ω
    simp
  have h2 : ∀ y, stepLaw r m y (Set.Iic t ×ˢ Set.univ) = expMeasure (r y) (Set.Iic t) := by
    intro y
    rw [stepLaw, Measure.prod_prod, measure_univ, mul_one]
  rw [measureReal_def, h1, pathLaw_eval_zero_one hr hstep x hA hA]
  simp_rw [h2]
  rw [stepLaw, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod_symm (fun j : ℝ × E => expMeasure (r (step x j.2)) (Set.Iic t))
      (hg.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ hg, ENNReal.toReal_mul, mul_comm, ← measureReal_def,
    expMeasure_real_Iic hr x ht, ← integral_toReal hg.aemeasurable
      (ae_of_all _ fun e => measure_lt_top _ _)]
  simp_rw [← measureReal_def, fun e => expMeasure_real_Iic hr (step x e) ht]

/-- **Transition rates.** Let `S` be countable with measurable singletons, every rate `r x`
positive, every `m x` a probability measure and every map `step x` measurable. As `t` decreases to
`0`, the difference between the probability of being at `y` at time `t` from `x` and `1` if `y = x`,
`0` otherwise, divided by `t`, tends to

$$r(x)\,\bigl(m_x\{e : \mathrm{step}(x, e) = y\} - \mathbf 1_{y = x}\bigr).$$

Marks that leave `x` unchanged count in the first term when `y = x`. The rates may be unbounded, and
nothing is assumed about explosion. -/
theorem tendsto_transition_sub_div [DecidableEq S] (hr : ∀ x, 0 < r x)
    (hstep : ∀ x, Measurable (step x)) (x y : S) :
    Tendsto (fun t : ℝ => ((transition r m step t x).real {y} - if y = x then 1 else 0) / t)
      (𝓝[>] 0) (𝓝 (r x * ((m x).real {e | step x e = y} - if y = x then 1 else 0))) := by
  have := isMarkovKernel_pathLaw (m := m) hr hstep
  set q := (m x).real {e | step x e = y} with hq
  set δ : ℝ := if y = x then 1 else 0 with hδ
  set h : ℝ → ℝ := fun t => ∫ e, (1 - Real.exp (-(r (step x e) * t))) ∂m x with hh
  have hM : MeasurableSet {e | step x e = y} := hstep x (measurableSet_singleton y)
  -- the first two jumps
  have hbound : ∀ t : ℝ, 0 ≤ t → |(transition r m step t x).real {y} - δ -
      (q - δ) * (1 - Real.exp (-(r x * t)))| ≤ (1 - Real.exp (-(r x * t))) * h t := by
    intro t ht
    set P := pathLaw r m step x with hP
    have hE : (transition r m step t x).real {y} = P.real {ω | path step x ω t = y} :=
      congrArg ENNReal.toReal (transition_apply hstep t x {y})
    have hG : P.real {ω | t < (ω 0).1} = Real.exp (-(r x * t)) := by
      have h1 := pathLaw_real_first (m := m) hr hstep x ht MeasurableSet.univ
      have h2 : {ω : ℕ → ℝ × E | t < (ω 0).1} = {ω | (ω 0).1 ≤ t ∧ (ω 0).2 ∈ Set.univ}ᶜ := by
        ext
        simp
      rw [h2, probReal_compl_eq_one_sub (measurableSet_first t MeasurableSet.univ), h1,
        probReal_univ]
      ring
    have hJ := pathLaw_real_first (m := m) hr hstep x ht hM
    have hR := pathLaw_real_second (m := m) hr hstep x ht
    set W : Set (ℕ → ℝ × E) := {ω | (t < (ω 0).1 ∧ y = x) ∨ ((ω 0).1 ≤ t ∧ step x (ω 0).2 = y)}
      with hW
    have hWP : P.real W = δ * Real.exp (-(r x * t)) + (1 - Real.exp (-(r x * t))) * q := by
      have h1 := measurableSet_first t hM
      by_cases hyx : y = x
      · have h2 : W = {ω | t < (ω 0).1} ∪ {ω | (ω 0).1 ≤ t ∧ (ω 0).2 ∈ {e | step x e = y}} := by
          ext ω
          simp [hW, hyx]
        have h3 : Disjoint {ω : ℕ → ℝ × E | t < (ω 0).1}
            {ω | (ω 0).1 ≤ t ∧ (ω 0).2 ∈ {e | step x e = y}} :=
          Set.disjoint_left.mpr fun ω h4 h5 => not_le.mpr h4 h5.1
        rw [h2, measureReal_union h3 h1, hG, hJ, hδ, ite_eq_left hyx, one_mul]
      · have h2 : W = {ω | (ω 0).1 ≤ t ∧ (ω 0).2 ∈ {e | step x e = y}} := by
          ext ω
          simp [hW, hyx]
        rw [h2, hJ, hδ, ite_eq_right hyx, zero_mul, zero_add]
    have hgood : ∀ᵐ ω ∂P, (∀ n, 0 < (ω n).1) ∧ (t < (ω 0).1 → path step x ω t = x) ∧
        ((ω 0).1 ≤ t → path step x ω t = step x (ω 0).2 ∨ (ω 1).1 ≤ t) := by
      filter_upwards [ae_pathLaw_pos hr hstep x] with ω hω
      have h1 : jumpTime ω 1 = (ω 0).1 := by rw [jumpTime_succ, jumpTime_zero, zero_add]
      have h2 : jumpTime ω 2 = (ω 0).1 + (ω 1).1 := by rw [jumpTime_succ, h1]
      refine ⟨hω, fun h3 => ?_, fun h3 => ?_⟩
      · rw [path_eq_chain step x hω (n := 0) (by rwa [jumpTime_zero]) (by rwa [h1])]
        rfl
      · by_cases h4 : t < jumpTime ω 2
        · left
          rw [path_eq_chain step x hω (n := 1) (by rwa [h1]) h4]
          rfl
        · right
          rw [h2] at h4
          linarith [hω 0]
    have h1 : P.real {ω | path step x ω t = y} ≤ P.real W +
        P.real {ω | (ω 0).1 ≤ t ∧ (ω 1).1 ≤ t} := by
      refine measureReal_le_add_of_ae ?_
      filter_upwards [hgood] with ω hω h2
      rcases lt_or_ge t (ω 0).1 with h3 | h3
      · exact Or.inl (Or.inl ⟨h3, h2.symm.trans (hω.2.1 h3)⟩)
      · rcases hω.2.2 h3 with h4 | h4
        · exact Or.inl (Or.inr ⟨h3, h4.symm.trans h2⟩)
        · exact Or.inr ⟨h3, h4⟩
    have h2 : P.real W ≤ P.real {ω | path step x ω t = y} +
        P.real {ω | (ω 0).1 ≤ t ∧ (ω 1).1 ≤ t} := by
      refine measureReal_le_add_of_ae ?_
      filter_upwards [hgood] with ω hω h2
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ((hω.2.1 h3).trans h4.symm)
      · rcases hω.2.2 h3 with h5 | h5
        · exact Or.inl (h5.trans h4)
        · exact Or.inr ⟨h3, h5⟩
    rw [hWP, hR] at h1 h2
    rw [hE, abs_le]
    constructor <;> nlinarith
  -- the limits as `t` decreases to `0`
  have hexp : Tendsto (fun t : ℝ => (1 - Real.exp (-(r x * t))) / t) (𝓝[>] 0) (𝓝 (r x)) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(r x * t))) (r x) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul (r x)).neg).exp).const_sub 1
      simpa using this
    refine h1.tendsto_slope_zero_right.congr fun t => ?_
    simp [div_eq_inv_mul]
  have hh0 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    suffices h0 : Tendsto h (𝓝[>] 0) (𝓝 (∫ _e, (0 : ℝ) ∂m x)) by simpa using h0
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const 1) ?_
    · refine Eventually.of_forall fun t => Measurable.aestronglyMeasurable ?_
      exact (Measurable.of_discrete (f := fun y => 1 - Real.exp (-(r y * t)))).comp (hstep x)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ae_of_all _ fun e => ?_
      have h1 := Real.exp_pos (-(r (step x e) * t))
      have h2 : Real.exp (-(r (step x e) * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hr _).le (le_of_lt ht)))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · refine ae_of_all _ fun e => ?_
      have h1 : Continuous fun t : ℝ => 1 - Real.exp (-(r (step x e) * t)) := by fun_prop
      simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have herr : Tendsto (fun t : ℝ => ((transition r m step t x).real {y} - δ) / t -
      (q - δ) * ((1 - Real.exp (-(r x * t))) / t)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => (1 - Real.exp (-(r x * t))) / t * h t) ?_
      (by simpa using hexp.mul hh0)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos ht0,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hbound t ht0.le) ht0.le
  have := herr.add (hexp.const_mul (q - δ))
  simp only [sub_add_cancel, zero_add] at this
  rw [mul_comm]
  exact this

end ProbabilityTheory.MarkedJump
