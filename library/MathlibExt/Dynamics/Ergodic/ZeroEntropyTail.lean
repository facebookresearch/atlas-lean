/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine

/-!
# Zero entropy: the tail of the itinerary determines the present

If a map preserving a probability measure has zero entropy relative to a finite partition `Q` into
measurable sets, then on a conull set the piece of `Q` containing a point is determined by its
itinerary from any later time on (`exists_conull_tail_determines`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.ZeroEntropyTail

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal
open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_congr partitionEntropy_preimage
  partitionEntropy_le_join isMeasurablePartition_iterateJoin partitionEntropy_iterateJoin_succ
  sum_measure_inter)

variable {α : Type*} [MeasurableSpace α]

/-- For nonnegative numbers `a i` of sum `c`, the mass outside the largest one is at most
`∑ -a i log (a i) + c log c`. -/
private theorem sub_max_le {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {i₀ : ι}
    (hmax : ∀ i, a i ≤ a i₀) :
    ∑ i, a i - a i₀ ≤ ∑ i, Real.negMulLog (a i) - Real.negMulLog (∑ i, a i) := by
  set c := ∑ i, a i with hc
  rcases (Finset.sum_nonneg fun i _ ↦ ha i).lt_or_eq with hpos | h0
  · have hterm : ∀ i, a i * (1 - a i₀ / c) ≤ Real.negMulLog (a i) + a i * Real.log c := by
      intro i
      rcases (ha i).lt_or_eq with hi | hi
      · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos hi)
        rw [Real.log_div hpos.ne' hi.ne', inv_div] at h1
        have h2 : a i / c ≤ a i₀ / c := div_le_div_of_nonneg_right (hmax i) hpos.le
        have h3 := mul_le_mul_of_nonneg_left (show 1 - a i₀ / c ≤ Real.log c - Real.log (a i) by
          linarith) hi.le
        rw [Real.negMulLog]
        linarith
      · rw [← hi]
        simp
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← hc] at hsum
    have h4 : c * (1 - a i₀ / c) = c - a i₀ := by
      rw [mul_sub, mul_one, mul_comm, div_mul_cancel₀ _ hpos.ne']
    rw [h4] at hsum
    have h5 : Real.negMulLog c = -(c * Real.log c) := by rw [Real.negMulLog]; ring
    rw [h5]
    linarith
  · have hall : ∀ i, a i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ha i).1 h0.symm i (Finset.mem_univ i)
    have hc0 : c = 0 := h0.symm
    simp [hall, hc0]

/-- For finite measurable partitions `R`, `W` modulo null sets of a probability space, with `R`
indexed by a nonempty `Fin r`, one can choose `f` so that the complement of `⋃ w, W w ∩ R (f w)` has
measure at most `ENNReal.ofReal (H(R ∨ W) - H(W))`. -/
private theorem exists_determined_of_condEntropy {μ : Measure α} [IsProbabilityMeasure μ] {r : ℕ}
    (hr : 0 < r) {R : Fin r → Set α} (hR : IsMeasurablePartition μ R)
    {κ : Type*} [Fintype κ] {W : κ → Set α} (hW : IsMeasurablePartition μ W) :
    ∃ f : κ → Fin r, μ (⋃ w, W w ∩ R (f w))ᶜ ≤ ENNReal.ofReal
      (partitionEntropy μ (fun p : Fin r × κ ↦ R p.1 ∩ W p.2) - partitionEntropy μ W) := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  choose f hf using fun w ↦ Finite.exists_max fun i ↦ (μ (R i ∩ W w)).toReal
  refine ⟨f, ?_⟩
  have hrow : ∀ w, (μ (W w)).toReal - (μ (R (f w) ∩ W w)).toReal ≤
      ∑ i, Real.negMulLog (μ (R i ∩ W w)).toReal - Real.negMulLog (μ (W w)).toReal := by
    intro w
    have hsum : ∑ i, (μ (R i ∩ W w)).toReal = (μ (W w)).toReal :=
      sum_measure_inter hR (hW.measurableSet w)
    have := sub_max_le (a := fun i ↦ (μ (R i ∩ W w)).toReal) (fun i ↦ ENNReal.toReal_nonneg)
      (i₀ := f w) (hf w)
    rwa [hsum] at this
  have htot := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hrow w
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at htot
  have hent : partitionEntropy μ (fun p : Fin r × κ ↦ R p.1 ∩ W p.2) =
      ∑ w, ∑ i, Real.negMulLog (μ (R i ∩ W w)).toReal := by
    unfold partitionEntropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsub : (⋃ w, W w ∩ R (f w))ᶜ ⊆ (⋃ w, W w)ᶜ ∪ ⋃ w, W w \ (R (f w) ∩ W w) := by
    intro x hx
    by_cases hxW : x ∈ ⋃ w, W w
    · obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hxW
      exact Or.inr (Set.mem_iUnion.2 ⟨w, hw, fun h ↦ hx (Set.mem_iUnion.2 ⟨w, hw, h.1⟩)⟩)
    · exact Or.inl hxW
  have hdiff : ∀ w, μ (W w \ (R (f w) ∩ W w)) =
      ENNReal.ofReal ((μ (W w)).toReal - (μ (R (f w) ∩ W w)).toReal) := by
    intro w
    rw [measure_sdiff Set.inter_subset_right
      ((hR.measurableSet _).inter (hW.measurableSet w)).nullMeasurableSet (measure_ne_top _ _),
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  calc μ (⋃ w, W w ∩ R (f w))ᶜ
      ≤ μ (⋃ w, W w)ᶜ + μ (⋃ w, W w \ (R (f w) ∩ W w)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 0 + ∑ w, μ (W w \ (R (f w) ∩ W w)) :=
        add_le_add hW.measure_compl_iUnion.le (measure_iUnion_fintype_le _ _)
    _ = ENNReal.ofReal (∑ w, ((μ (W w)).toReal - (μ (R (f w) ∩ W w)).toReal)) := by
        rw [zero_add, ENNReal.ofReal_sum_of_nonneg fun w _ ↦ sub_nonneg.2
          (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right))]
        exact Finset.sum_congr rfl fun w _ ↦ hdiff w
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_sub_distrib, hent]
        exact htot

/-- For a map preserving a probability measure and a finite measurable partition `Q`: if the entropy
relative to `Q` is zero, some one-step increment of the refinement entropies is as small as desired.
-/
private theorem exists_increment_lt {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {r : ℕ} {Q : Fin r → Set α} (hQ : IsMeasurablePartition μ Q)
    (h0 : entropyRel μ T Q = 0) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, partitionEntropy μ (iterateJoin T Q (m + 1)) -
      partitionEntropy μ (iterateJoin T Q m) < η := by
  by_contra! hno
  obtain ⟨L, hL, hlim⟩ := exists_tendsto_partitionEntropy hT hQ
  have hL0 : L = 0 := by
    rw [entropyRel_eq_ofReal_of_tendsto hlim, ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm h0 hL
  have hge : ∀ n : ℕ, n * η ≤ partitionEntropy μ (iterateJoin T Q n) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact partitionEntropy_nonneg _ _
    | succ n ih =>
      have := hno n
      push_cast
      linarith
  have hge' : η ≤ L := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by exact_mod_cast hn), mul_comm]
    exact hge n
  linarith

/-- For a map preserving a probability measure, of zero entropy relative to a finite measurable
partition `Q`, each positive iterate has zero entropy relative to `Q`. -/
private theorem entropyRel_iterate_eq_zero {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {r : ℕ} {Q : Fin r → Set α} (hQ : IsMeasurablePartition μ Q)
    (h0 : entropyRel μ T Q = 0) {N : ℕ} (hN : 0 < N) : entropyRel μ T^[N] Q = 0 := by
  obtain ⟨L, hL, hlim⟩ := exists_tendsto_partitionEntropy hT hQ
  have hL0 : L = 0 := by
    rw [entropyRel_eq_ofReal_of_tendsto hlim, ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm h0 hL
  subst hL0
  have hTN := hT.iterate N
  obtain ⟨L', hL', hlim'⟩ := exists_tendsto_partitionEntropy hTN hQ
  rw [entropyRel_eq_ofReal_of_tendsto hlim', ENNReal.ofReal_eq_zero]
  have hle : ∀ n : ℕ, partitionEntropy μ (iterateJoin T^[N] Q n) ≤
      partitionEntropy μ (iterateJoin T Q (N * n)) := by
    intro n
    have hQN := isMeasurablePartition_iterateJoin hTN hQ n
    have hQn := isMeasurablePartition_iterateJoin hT hQ (N * n)
    refine (partitionEntropy_le_join (μ := μ) hQN.measurableSet hQn).trans (le_of_eq ?_)
    -- the join is `Q^{N n}` since the latter refines the former up to null sets
    set π : (Fin (N * n) → Fin r) → (Fin n → Fin r) :=
      fun w k ↦ w ⟨N * k, Nat.mul_lt_mul_of_pos_left k.isLt hN⟩ with hπ
    have hsub : ∀ w, iterateJoin T Q (N * n) w ⊆ iterateJoin T^[N] Q n (π w) := by
      intro w x hx
      rw [mem_iterateJoin_iff] at hx ⊢
      intro k
      have := hx ⟨N * k, Nat.mul_lt_mul_of_pos_left k.isLt hN⟩
      rwa [← Function.iterate_mul]
    unfold partitionEntropy
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (π w)]
    · dsimp only
      rw [Set.inter_eq_right.2 (hsub w)]
    · intro v _ hv
      dsimp only
      have hnull : μ (iterateJoin T^[N] Q n v ∩ iterateJoin T Q (N * n) w) = 0 :=
        measure_mono_null (Set.inter_subset_inter_right _ (hsub w)) (hQN.aedisjoint hv)
      rw [hnull, ENNReal.toReal_zero, Real.negMulLog_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlim2 : Tendsto (fun n : ℕ ↦ N * (partitionEntropy μ (iterateJoin T Q (N * n)) /
      ((N * n : ℕ) : ℝ))) atTop (𝓝 (N * 0)) :=
    (hlim.comp (tendsto_id.const_mul_atTop' hN)).const_mul _
  rw [mul_zero] at hlim2
  refine le_of_tendsto_of_tendsto hlim' hlim2 (Eventually.of_forall fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : N * (partitionEntropy μ (iterateJoin T Q (N * n)) / ((N * n : ℕ) : ℝ)) =
        partitionEntropy μ (iterateJoin T Q (N * n)) / n := by
      push_cast
      field_simp
    simp only [this]
    exact div_le_div_of_nonneg_right (hle n) hn'.le

/-- **Zero entropy and the tail.** Let `T` preserve the probability measure `μ`, and let `Q` be a
finite partition of the space into measurable sets relative to which `T` has entropy zero. There is
a conull set such that two of its points whose itineraries through `Q` agree from some time on lie
in the same piece of `Q`. -/
theorem exists_conull_tail_determines {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {r : ℕ} (hr : 0 < r) {Q : Fin r → Set α}
    (hQm : ∀ j, MeasurableSet (Q j)) (hQd : Pairwise (Function.onFun Disjoint Q))
    (hQu : (⋃ j, Q j) = Set.univ) (h0 : entropyRel μ T Q = 0) :
    ∃ Z' : Set α, μ Z'ᶜ = 0 ∧ ∀ x ∈ Z', ∀ y ∈ Z', ∀ N : ℕ,
      (∀ n ≥ N, ∃ j, T^[n] x ∈ Q j ∧ T^[n] y ∈ Q j) → ∃ j, x ∈ Q j ∧ y ∈ Q j := by
  have hQ : IsMeasurablePartition μ Q :=
    isMeasurablePartition_of_exact μ hQm hQd hQu
  -- for each `N ≥ 1` and `k`, a window of multiples of `N` and a set of measure `≥ 1 - 2⁻ᵏ`
  have hex : ∀ N k : ℕ, ∃ (m : ℕ) (f : (Fin m → Fin r) → Fin r),
      μ (⋃ w, T^[N + 1] ⁻¹' iterateJoin T^[N + 1] Q m w ∩ Q (f w))ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro N k
    have hTN := hT.iterate (N + 1)
    obtain ⟨m, hm⟩ := exists_increment_lt hTN hQ
      (entropyRel_iterate_eq_zero hT hQ h0 N.succ_pos) (η := (1 / 2 : ℝ) ^ k) (by positivity)
    have hW := (isMeasurablePartition_iterateJoin hTN hQ m).preimage hTN
    obtain ⟨f, hf⟩ := exists_determined_of_condEntropy hr hQ hW
    refine ⟨m, f, hf.trans ?_⟩
    rw [partitionEntropy_iterateJoin_succ, partitionEntropy_preimage hTN
      (isMeasurablePartition_iterateJoin hTN hQ m).measurableSet]
    refine (ENNReal.ofReal_le_ofReal hm.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by norm_num)]
    congr 1
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  choose m f hf using hex
  have hae : ∀ᵐ x ∂μ, ∀ N : ℕ, ∀ᶠ k in atTop,
      x ∈ ⋃ w, T^[N + 1] ⁻¹' iterateJoin T^[N + 1] Q (m N k) w ∩ Q (f N k w) := by
    refine ae_all_iff.2 fun N ↦ ?_
    have hsum : ∑' k, μ (⋃ w, T^[N + 1] ⁻¹' iterateJoin T^[N + 1] Q (m N k) w ∩
        Q (f N k w))ᶜ ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (hf N))
      rw [ENNReal.tsum_geometric]
      simp
    filter_upwards [ae_eventually_notMem hsum] with x hx
    exact hx.mono fun k hk ↦ not_not.1 hk
  refine ⟨{x | ∀ N : ℕ, ∀ᶠ k in atTop,
    x ∈ ⋃ w, T^[N + 1] ⁻¹' iterateJoin T^[N + 1] Q (m N k) w ∩ Q (f N k w)}, ae_iff.1 hae,
    fun x hx y hy N hN ↦ ?_⟩
  obtain ⟨k, hxk, hyk⟩ := ((hx N).and (hy N)).exists
  obtain ⟨w, hxw, hxQ⟩ := Set.mem_iUnion.1 hxk
  obtain ⟨w', hyw, hyQ⟩ := Set.mem_iUnion.1 hyk
  have hww : w = w' := by
    funext l
    by_contra hne
    have h1 := mem_iterateJoin_iff.1 hxw l
    have h2 := mem_iterateJoin_iff.1 hyw l
    rw [← Function.iterate_mul, ← Function.iterate_add_apply] at h1 h2
    obtain ⟨j, hj1, hj2⟩ := hN ((N + 1) * l + (N + 1)) (by nlinarith [Nat.zero_le ((N + 1) * l)])
    have e1 : w l = j := by
      by_contra h
      exact Set.disjoint_left.1 (hQd h) h1 hj1
    have e2 : w' l = j := by
      by_contra h
      exact Set.disjoint_left.1 (hQd h) h2 hj2
    exact hne (e1.trans e2.symm)
  subst hww
  exact ⟨_, hxQ, hyQ⟩

end MathlibExt.Dynamics.Ergodic.ZeroEntropyTail
