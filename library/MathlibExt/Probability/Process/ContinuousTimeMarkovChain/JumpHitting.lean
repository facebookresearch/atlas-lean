/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw

/-!
# Hitting probabilities of the jump chain

Let `Q` be a rate matrix on a finite state space. If the σ-algebra on the state space is discrete
(`DiscreteMeasurableSpace`), then `ctmcJumpHitProb hQ T i` is the probability that the jump chain
started at `i` ever visits the set `T`. It is `1` on `T` and harmonic for `Q` off `T`
(`sum_mul_ctmcJumpHitProb_eq_zero`), and it is at most the probability that the continuous-time path
is in `T` at some positive time (`ctmcJumpHitProb_le_real_path`). For another σ-algebra the event
need not be measurable, and `ctmcJumpHitProb` is only its outer measure.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {Q : Matrix ι ι ℝ}

/-- The measure of the set of step sequences for which the jump chain started at `i` ever visits
`T`. If the σ-algebra on the finite state space is discrete, this is the probability of that event.
Otherwise the set need not be measurable, and this is only its outer measure. -/
noncomputable def ctmcJumpHitProb (hQ : IsRateMatrix Q) (T : Set ι) (i : ι) : ℝ :=
  (ctmcInputMeasure hQ).real {ω | ∃ m, ctmcJumpChain i ω m ∈ T}

omit [DiscreteMeasurableSpace ι] in
/-- `ctmcJumpHitProb` is nonnegative, for any σ-algebra on the state space. -/
theorem ctmcJumpHitProb_nonneg (hQ : IsRateMatrix Q) (T : Set ι) (i : ι) :
    0 ≤ ctmcJumpHitProb hQ T i := measureReal_nonneg

omit [DiscreteMeasurableSpace ι] in
/-- `ctmcJumpHitProb` is at most `1`, for any σ-algebra on the state space. -/
theorem ctmcJumpHitProb_le_one (hQ : IsRateMatrix Q) (T : Set ι) (i : ι) :
    ctmcJumpHitProb hQ T i ≤ 1 := measureReal_le_one

omit [DiscreteMeasurableSpace ι] in
/-- `ctmcJumpHitProb hQ T i` is `1` for `i ∈ T`, for any σ-algebra on the state space. -/
theorem ctmcJumpHitProb_of_mem (hQ : IsRateMatrix Q) {T : Set ι} {i : ι} (hi : i ∈ T) :
    ctmcJumpHitProb hQ T i = 1 := by
  have : {ω : ℕ → (ι → ι) × ℝ | ∃ m, ctmcJumpChain i ω m ∈ T} = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨0, hi⟩
  rw [ctmcJumpHitProb, this, probReal_univ]

omit [Fintype ι] [DecidableEq ι] in
private theorem measurableSet_jumpHit [Finite ι] (T : Set ι) (i : ι) :
    MeasurableSet {ω : ℕ → (ι → ι) × ℝ | ∃ m, ctmcJumpChain i ω m ∈ T} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun m =>
    measurable_ctmcJumpChain i m (DiscreteMeasurableSpace.forall_measurableSet T)

/-- The first-step equation, for the discrete σ-algebra: from a state `i ∉ T`, the probability that
the jump chain visits `T` is the mean, over the first step of the chain from `i`, of the
probabilities from the next state. -/
theorem ctmcJumpHitProb_eq_sum (hQ : IsRateMatrix Q) {T : Set ι} {i : ι} (hi : i ∉ T) :
    ctmcJumpHitProb hQ T i = ∑ j, ctmcJumpMatrix Q i j * ctmcJumpHitProb hQ T j := by
  set A : ι → Set (ℕ → (ι → ι) × ℝ) := fun k => {ω | ∃ m, ctmcJumpChain k ω m ∈ T} with hA
  set S : Set (((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ)) := {p | p.2 ∈ A (p.1.1 i)} with hS
  have hφ : Measurable fun ω : ℕ → (ι → ι) × ℝ => (ω 0, ctmcShift 1 ω) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun m => measurable_pi_apply (1 + m))
  have hf : Measurable fun s : (ι → ι) × ℝ => s.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hSU : S = ⋃ j : ι, {s : (ι → ι) × ℝ | s.1 i = j} ×ˢ A j := by
    ext p; simp [S]
  have hSm : MeasurableSet S := by
    rw [hSU]
    exact MeasurableSet.iUnion fun j =>
      (hf (measurableSet_singleton j)).prod (measurableSet_jumpHit T j)
  have hset : A i = (fun ω => (ω 0, ctmcShift 1 ω)) ⁻¹' S := by
    ext ω
    simp only [hA, hS, Set.mem_ofPred_eq, Set.mem_preimage]
    have h1 : ∀ m, ctmcJumpChain ((ω 0).1 i) (ctmcShift 1 ω) m = ctmcJumpChain i ω (1 + m) :=
      fun m => ctmcJumpChain_shift i ω 1 m
    constructor
    · rintro ⟨m, hm⟩
      cases m with
      | zero => exact absurd hm hi
      | succ m => exact ⟨m, by rw [h1, Nat.add_comm]; exact hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨1 + m, by rwa [h1] at hm⟩
  have hmain : ctmcInputMeasure hQ (A i) =
      ∑ j, hQ.ctmcJumpPMF i j * ctmcInputMeasure hQ (A j) := by
    rw [hset, ← Measure.map_apply hφ hSm, hQ.ctmc_map_first, hSU, measure_iUnion]
    · rw [tsum_fintype]
      refine sum_congr rfl fun j _ => ?_
      rw [Measure.prod_prod, ctmcStepMeasure_apply_eq]
    · intro j k hjk
      refine Set.disjoint_left.2 ?_
      rintro ⟨a, b⟩ h1 h2
      exact hjk (h1.1.symm.trans h2.1)
    · exact fun j => (hf (measurableSet_singleton j)).prod (measurableSet_jumpHit T j)
  rw [ctmcJumpHitProb, measureReal_def, hmain, ENNReal.toReal_sum fun j _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, ctmcJumpHitProb, measureReal_def]
  congr 1
  rw [IsRateMatrix.ctmcJumpPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (hQ.ctmcJumpMatrix_nonneg i j)]

/-- The backward equation, for the discrete σ-algebra: off `T`, the probability `h` that the jump
chain visits `T` is harmonic for the rate matrix, `∑ j, Q i j * (h j - h i) = 0`. -/
theorem sum_mul_ctmcJumpHitProb_eq_zero (hQ : IsRateMatrix Q) {T : Set ι} {i : ι} (hi : i ∉ T) :
    ∑ j, Q i j * (ctmcJumpHitProb hQ T j - ctmcJumpHitProb hQ T i) = 0 := by
  by_cases h0 : Q i i = 0
  · have hrow : ∀ k, Q i k = 0 := by
      intro k
      have hnn : ∀ l ∈ univ, 0 ≤ Q i l := fun l _ => by
        by_cases hl : i = l
        · subst hl; exact h0.ge
        · exact hQ.nonneg_of_ne hl
      exact (sum_eq_zero_iff_of_nonneg hnn).1 (hQ.sum_row i) k (mem_univ k)
    simp [hrow]
  · have h1 := ctmcJumpHitProb_eq_sum hQ hi
    have hw : ∀ k, Q i k = ctmcJumpMatrix Q i k * -Q i i - if i = k then -Q i i else 0 := by
      intro k
      by_cases hik : i = k
      · subst hik; simp [ctmcJumpMatrix, h0]
      · simp [ctmcJumpMatrix, h0, hik, div_mul_cancel₀ _ (neg_ne_zero.mpr h0)]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hQ.sum_row i, zero_mul, sub_zero]
    have h2 : ∑ k, Q i k * ctmcJumpHitProb hQ T k =
        ∑ k, (-Q i i * (ctmcJumpMatrix Q i k * ctmcJumpHitProb hQ T k) -
          if i = k then -Q i i * ctmcJumpHitProb hQ T k else 0) := by
      refine sum_congr rfl fun k _ => ?_
      rw [hw k]
      split_ifs <;> ring
    rw [h2, sum_sub_distrib, ← mul_sum, ← h1]
    simp

private theorem ae_step_absorbing (hQ : IsRateMatrix Q) {k : ι} (hk : Q k k = 0) :
    ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ m, (ω m).1 k = k := by
  rw [ae_all_iff]
  intro m
  have hf : Measurable fun s : (ι → ι) × ℝ => s.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  have h2 : ∀ᵐ a ∂ctmcStepMeasure hQ, a.1 k = k := by
    have h3 : MeasurableSet {a : (ι → ι) × ℝ | a.1 k = k} := hf (measurableSet_singleton k)
    rw [ae_iff, ← Set.compl_ofPred, prob_compl_eq_zero_iff h3, ctmcStepMeasure_apply_eq,
      IsRateMatrix.ctmcJumpPMF, PMF.ofFintype_apply]
    simp [ctmcJumpMatrix, hk]
  have hmap : (ctmcInputMeasure hQ).map (fun ω => ω m) = ctmcStepMeasure hQ :=
    Measure.infinitePi_map_eval _ m
  exact ae_of_ae_map (measurable_pi_apply m).aemeasurable (hmap ▸ h2)

omit [DiscreteMeasurableSpace ι] in
private theorem ae_clock_pos' (hQ : IsRateMatrix Q) :
    ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ m, 0 < (ω m).2 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  intro m
  have h1 : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    have h := cdf_expMeasure_eq one_pos 0
    rw [cdf_eq_real] at h
    simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self] at h
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Set.Iic 0 from Set.ext fun x => by simp]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have h2 : ∀ᵐ a ∂ctmcStepMeasure hQ, 0 < a.2 := by
    have hmap : (ctmcStepMeasure hQ).map Prod.snd = expMeasure 1 := by
      simp [ctmcStepMeasure, Measure.map_snd_prod]
    exact ae_of_ae_map measurable_snd.aemeasurable (hmap ▸ h1)
  have hmap : (ctmcInputMeasure hQ).map (fun ω => ω m) = ctmcStepMeasure hQ :=
    Measure.infinitePi_map_eval _ m
  exact ae_of_ae_map (measurable_pi_apply m).aemeasurable (hmap ▸ h2)

/-- For the discrete σ-algebra, the probability that the jump chain started at `i` visits `T` is at
most the probability that the path of the continuous-time chain started at `i` is in `T` at some
positive time. -/
theorem ctmcJumpHitProb_le_real_path (hQ : IsRateMatrix Q) (T : Set ι) (i : ι) :
    ctmcJumpHitProb hQ T i ≤
      (ctmcInputMeasure hQ).real {ω | ∃ t : ℝ≥0, 0 < t ∧ ctmcPath Q i ω t ∈ T} := by
  classical
  have habs : ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ k, Q k k = 0 → ∀ m, (ω m).1 k = k := by
    rw [ae_all_iff]
    intro k
    by_cases hk : Q k k = 0
    · filter_upwards [ae_step_absorbing hQ hk] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hk
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [habs, ae_clock_pos' hQ] with ω h1 h2 h3
  obtain ⟨m, hm, hmin⟩ : ∃ m, ctmcJumpChain i ω m ∈ T ∧ ∀ k < m, ctmcJumpChain i ω k ∉ T :=
    ⟨Nat.find h3, Nat.find_spec h3, fun k hk => Nat.find_min h3 hk⟩
  have hpos : ∀ k, 0 ≤ -Q k k := fun k => neg_nonneg.2 (hQ.diag_nonpos k)
  have hlt : ∀ k < m, Q (ctmcJumpChain i ω k) (ctmcJumpChain i ω k) ≠ 0 := by
    intro k hk h0
    have h4 : ∀ j, ctmcJumpChain i ω (k + j) = ctmcJumpChain i ω k := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        change (ω (k + j)).1 (ctmcJumpChain i ω (k + j)) = _
        rw [ih, h1 _ h0]
    exact hmin k hk (by rw [← h4 (m - k), Nat.add_sub_cancel' hk.le]; exact hm)
  have hfin : ctmcJumpTime Q i ω m ≠ ∞ := by
    rw [ctmcJumpTime]
    refine (ENNReal.sum_lt_top.2 fun k hk => ?_).ne
    rw [ctmcHoldingTime, ite_eq_right (hlt k (mem_range.1 hk))]
    exact ENNReal.ofReal_lt_top
  have hhold : 0 < ctmcHoldingTime Q i ω m := by
    rw [ctmcHoldingTime]
    split_ifs with h0
    · exact ENNReal.zero_lt_top
    · exact ENNReal.ofReal_pos.2 (div_pos (h2 m) (lt_of_le_of_ne (hpos _) (Ne.symm (by
        simpa using h0))))
  have hstep : ctmcJumpTime Q i ω m < ctmcJumpTime Q i ω (m + 1) := by
    rw [ctmcJumpTime, ctmcJumpTime, sum_range_succ]
    exact ENNReal.lt_add_right hfin hhold.ne'
  obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hstep
  refine ⟨t, ?_, ?_⟩
  · exact_mod_cast (zero_le (a := ctmcJumpTime Q i ω m)).trans_lt ht1
  · rw [ctmcPath_eq_of_mem i ω ht1.le ht2]
    exact hm

end ProbabilityTheory
