/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Ergodic.ExtremeInvariant
public import MathlibExt.Dynamics.Ergodic.VariationalPrinciple
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.ConditionalEntropyBounds
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.LocalAction

/-!
# Exceptions to Littlewood's conjecture: semicontinuity of the entropy

For a diagonal matrix `a = aG s t` and a compact set `K₀` of unimodular lattices with `a K₀ ⊆ K₀`,
every finite measurable partition into sufficiently small pieces on `K₀` computes the entropy of `a`
for every `a`-invariant probability measure carried by `K₀` (`exists_entropy_le_entropyRel`), so the
entropy is upper semicontinuous on these measures (`entropy_usc_of_mapsTo`).

The proof uses almost-centralization in the middle of a long close orbit segment and recurrence
rather than assuming expansiveness.

## References

* [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of exceptions to
  Littlewood's conjecture* (Proposition 9.2 and Corollary 9.3)][einsiedler2006invariant];
  formalized here
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
open MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal

section SmallSets

open Metric

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Consider a finite Borel measure on a metric space, a finite family of measurable sets with null
frontiers and `σ > 0`. For some `ρ > 0`, the points that belong to a set of the family not
containing their `ρ`-ball have measure less than `σ`. -/
private theorem exists_measure_not_ball_subset_lt (μ : Measure Z) [IsFiniteMeasure μ] {q : ℕ}
    {Q : Fin q → Set Z} (hQm : ∀ j, MeasurableSet (Q j)) (hQfr : ∀ j, μ (frontier (Q j)) = 0)
    {σ : ℝ≥0∞} (hσ : σ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ μ {z | ∃ j, z ∈ Q j ∧ ¬ ball z ρ ⊆ Q j} < σ := by
  have hlim : Tendsto (fun r ↦ ∑ j, μ.restrict (Q j) (thickening r (Q j)ᶜ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ∀ j, Tendsto (fun r ↦ μ.restrict (Q j) (thickening r (Q j)ᶜ)) (𝓝[>] 0) (𝓝 0) := by
      intro j
      have h := tendsto_measure_thickening (μ := μ.restrict (Q j)) (s := (Q j)ᶜ)
        ⟨1, one_pos, measure_ne_top _ _⟩
      have hz : μ.restrict (Q j) (closure (Q j)ᶜ) = 0 := by
        rw [Measure.restrict_apply' (hQm j)]
        refine measure_mono_null (fun x hx ↦ ?_) (hQfr j)
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hx.2, hx.1⟩
      rwa [hz] at h
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ h0 j
  obtain ⟨ρ, hρσ, hρ⟩ :=
    ((hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hσ))).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, lt_of_le_of_lt ?_ hρσ⟩
  calc μ {z | ∃ j, z ∈ Q j ∧ ¬ ball z ρ ⊆ Q j} ≤ μ (⋃ j, thickening ρ (Q j)ᶜ ∩ Q j) := by
        refine measure_mono ?_
        rintro z ⟨j, hzj, hball⟩
        obtain ⟨w, hw, hwj⟩ := Set.not_subset.1 hball
        refine Set.mem_iUnion.2 ⟨j, mem_thickening_iff.2 ⟨w, hwj, ?_⟩, hzj⟩
        rw [dist_comm]
        exact mem_ball.1 hw
    _ ≤ ∑ j, μ (thickening ρ (Q j)ᶜ ∩ Q j) := measure_iUnion_fintype_le _ _
    _ = ∑ j, μ.restrict (Q j) (thickening ρ (Q j)ᶜ) :=
        Finset.sum_congr rfl fun j _ ↦ (Measure.restrict_apply' (hQm j)).symm

/-- For a map preserving a finite Borel measure on a second countable metric space and `ρ, σ > 0`,
there is `N` such that, outside a set of measure less than `σ`, points return at distance less than
`ρ` from themselves at one of the times `1, …, N`. -/
private theorem exists_measure_not_return_lt [SecondCountableTopology Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {T : Z → Z} (hT : MeasurePreserving T μ μ) {ρ : ℝ} (hρ : 0 < ρ)
    {σ : ℝ≥0∞} (hσ : σ ≠ 0) :
    ∃ N : ℕ, μ {z | ∀ n, 1 ≤ n → n ≤ N → ρ ≤ dist (T^[n] z) z} < σ := by
  set S : ℕ → Set Z := fun N ↦ {z | ∀ n, 1 ≤ n → n ≤ N → ρ ≤ dist (T^[n] z) z} with hS
  have hSm : ∀ N, MeasurableSet (S N) := by
    intro N
    have : S N = ⋂ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ N), {z | ρ ≤ dist (T^[n] z) z} := by
      ext z
      simp [hS]
    rw [this]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const ((hT.measurable.iterate n).dist measurable_id)
  have hanti : Antitone S := fun M N h z hz n h1 h2 ↦ hz n h1 (h2.trans h)
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun N ↦ (hSm N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hzero : μ (⋂ N, S N) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hT.conservative.ae_frequently_mem_of_mem_nhds)
    intro z hz hall
    obtain ⟨n, hn1, hn2⟩ := ((hall (ball z ρ) (ball_mem_nhds z hρ)).and_eventually
      (eventually_ge_atTop 1)).exists
    have h3 := Set.mem_iInter.1 hz n n hn2 le_rfl
    rw [mem_ball] at hn1
    linarith
  rw [hzero] at hlim
  exact (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hσ))).exists

end SmallSets

/-- For `a = aG s t` mapping compact `K₀` into itself, an invariant probability measure carried by
`K₀`, a sufficiently fine finite measurable partition `P` on `K₀` and a finite measurable partition
`Q` with null frontiers, for every `γ > 0` there is a window length `m` with
`windowCondEntropy < γ`. The proof first bounds the return time by `N` outside a small exceptional
set. For points of `K₀` agreeing through `P` at times `0, …, 2m`, almost-centralization at time `m`
transfers a sufficiently close return within the next `N` steps to a close return of the other point
at the same time. -/
private theorem exists_windowCondEntropy_lt {s t : ℝ} {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) :
    ∃ ε₀ > 0, ∀ (r : ℕ) (P : Fin r → Set X), (∀ i, MeasurableSet (P i)) →
      Pairwise (Function.onFun Disjoint P) → (⋃ i, P i) = Set.univ →
      (∀ i, ∀ x ∈ P i ∩ K₀, ∀ y ∈ P i ∩ K₀,
        @dist X (TopologicalSpace.metrizableSpaceMetric X).toDist x y < ε₀) →
      ∀ (q : ℕ) (Q : Fin q → Set X), (∀ j, MeasurableSet (Q j)) →
      Pairwise (Function.onFun Disjoint Q) → (⋃ j, Q j) = Set.univ →
      ∀ (ν : Measure X) [IsProbabilityMeasure ν],
        MeasurePreserving (fun x : X ↦ aG s t • x) ν ν → ν K₀ = 1 →
        (∀ j, ν (frontier (Q j)) = 0) →
        ∀ γ > 0, ∃ m : ℕ, windowCondEntropy ν (fun x : X ↦ aG s t • x) P Q m < γ := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hTi := smul_iterate_apply (α := X) (aG s t)
  obtain ⟨W, hWc, hWn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨ε₀, hε₀, horbit⟩ := exists_dist_lt_iterate_imp hK₀ (aG s t) hmaps hWn
  refine ⟨ε₀, hε₀, fun r P hPm hPd hPu hPdiam q Q hQm hQd hQu ν _ hν hνK hQfr γ hγ ↦ ?_⟩
  have hpow : ∀ x ∈ K₀, ∀ l : ℕ, (aG s t ^ l) • x ∈ K₀ := fun x hx l ↦ by
    rw [← hTi]
    exact Set.MapsTo.iterate (fun _ h ↦ hmaps _ h) l hx
  -- the constants
  obtain ⟨σ, hσ, hfano⟩ := exists_forall_partitionEntropy_join_sub_lt ν q hγ
  have hσ2 : σ / 2 ≠ 0 := (ENNReal.half_pos hσ).ne'
  obtain ⟨ρ, hρ, hB₁⟩ := exists_measure_not_ball_subset_lt ν hQm hQfr hσ2
  obtain ⟨V, hV, V', hV', hVV'⟩ := exists_nhds_dist_smul_lt hK₀ hWc hρ
  obtain ⟨ρ', hρ', hsmall⟩ := exists_dist_lt_imp_exists_smul hK₀ hV'
  obtain ⟨N, hB₂⟩ := exists_measure_not_return_lt ν hν (lt_min hρ hρ') hσ2
  obtain ⟨M, hM⟩ := exists_conj_mul_inv_mem s t hWc hV N
  set m := max M N with hm
  refine ⟨m, ?_⟩
  set T : X → X := fun x ↦ aG s t • x with hT
  -- the good set: at time `m`, well inside a piece of `Q` and about to return
  set B₁ : Set X := {z | ∃ j, z ∈ Q j ∧ ¬ Metric.ball z ρ ⊆ Q j} with hB₁def
  set B₂ : Set X := {z | ∀ n, 1 ≤ n → n ≤ N → min ρ ρ' ≤ dist (T^[n] z) z} with hB₂def
  set E : Set X := K₀ ∩ T^[m] ⁻¹' (B₁ ∪ B₂)ᶜ with hE
  have hEc : ν Eᶜ < σ := by
    have hle : ∀ B : Set X, ν (T^[m] ⁻¹' B) ≤ ν B := by
      intro B
      have h := Measure.le_map_apply (μ := ν) (hν.iterate m).measurable.aemeasurable B
      rwa [(hν.iterate m).map_eq] at h
    have hsub : Eᶜ ⊆ K₀ᶜ ∪ (T^[m] ⁻¹' B₁ ∪ T^[m] ⁻¹' B₂) := by
      intro x hx
      by_cases hxK : x ∈ K₀
      · refine Or.inr ?_
        by_contra hc
        exact hx ⟨hxK, fun h ↦ hc h⟩
      · exact Or.inl hxK
    have hKc : ν K₀ᶜ = 0 := (prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hνK
    calc ν Eᶜ ≤ ν K₀ᶜ + (ν (T^[m] ⁻¹' B₁) + ν (T^[m] ⁻¹' B₂)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ ≤ 0 + (ν B₁ + ν B₂) := add_le_add hKc.le (add_le_add (hle B₁) (hle B₂))
      _ < σ := by
          rw [zero_add]
          exact (ENNReal.add_lt_add hB₁ hB₂).trans_eq (ENNReal.add_halves σ)
  have hQp : IsMeasurablePartition ν Q :=
    isMeasurablePartition_of_exact ν hQm hQd hQu
  refine hfano (fun j ↦ T^[m] ⁻¹' Q j) (hQp.preimage (hν.iterate m)) (windowPart T P Q m)
    (measurableSet_windowPart hν.measurable hPm hQm m) (pairwise_disjoint_windowPart hPd hQd m)
    (iUnion_windowPart hPu hQu m) E
    (fun i ↦ lt_of_le_of_lt (measure_mono fun x hx ↦ hx.2) hEc) ?_
  rintro ⟨w, v⟩ i k ⟨x, ⟨hxW, hxK, hxE⟩, hxi⟩ ⟨y, ⟨hyW, hyK, hyE⟩, hyk⟩
  -- the orbits of `x` and `y` stay close on `0, …, 2m`
  have hclose : ∀ l ≤ 2 * m, dist ((aG s t ^ l) • x) ((aG s t ^ l) • y) < ε₀ := by
    intro l hl
    have h1 := mem_iterateJoin_iff.1 hxW.1 ⟨l, by omega⟩
    have h2 := mem_iterateJoin_iff.1 hyW.1 ⟨l, by omega⟩
    rw [hTi] at h1 h2
    exact hPdiam _ _ ⟨h1, hpow x hxK l⟩ _ ⟨h2, hpow y hyK l⟩
  obtain ⟨f, rfl, hf⟩ := horbit x hxK y (2 * m) hclose
  -- `aᵐ x` returns close to itself after `n` steps
  obtain ⟨n, hn1, hnN, hret⟩ :
      ∃ n, 1 ≤ n ∧ n ≤ N ∧ dist (T^[n] (T^[m] x)) (T^[m] x) < min ρ ρ' := by
    by_contra! h
    exact hxE (Or.inr h)
  have hnm : n ≤ m := hnN.trans (le_max_right _ _)
  -- so it returns to `Q i`
  have hxball : Metric.ball (T^[m] x) ρ ⊆ Q i := by
    by_contra h
    exact hxE (Or.inl ⟨i, hxi, h⟩)
  have hQi : T^[n] (T^[m] x) ∈ Q i :=
    hxball (Metric.mem_ball.2 (hret.trans_le (min_le_left _ _)))
  -- and `aᵐ y` returns to `Q k`
  have hyball : Metric.ball (T^[m] (f • x)) ρ ⊆ Q k := by
    by_contra h
    exact hyE (Or.inl ⟨k, hyk, h⟩)
  rw [hTi, hTi] at hret
  obtain ⟨g, hg, hgz⟩ := hsmall _ (hpow x hxK m) ((aG s t ^ n) • ((aG s t ^ m) • x))
    (by rw [dist_comm]; exact hret.trans_le (min_le_right _ _))
  have hd := hVV' _ (hM m (le_max_left _ _) f hf n hnN) g hg _ (hf m (by omega)) _ (hpow x hxK m)
  have e1 : (aG s t ^ (n + m) * f * (aG s t ^ (n + m))⁻¹ *
      (aG s t ^ m * f * (aG s t ^ m)⁻¹)⁻¹ * (aG s t ^ m * f * (aG s t ^ m)⁻¹) * g) •
        ((aG s t ^ m) • x) = (aG s t ^ (n + m)) • (f • x) := by
    rw [mul_smul _ g, ← hgz, inv_mul_cancel_right, smul_smul (aG s t ^ n), ← pow_add, mul_smul,
      inv_smul_smul, mul_smul]
  have e2 : (aG s t ^ m * f * (aG s t ^ m)⁻¹) • ((aG s t ^ m) • x) = (aG s t ^ m) • (f • x) := by
    rw [mul_smul, inv_smul_smul, mul_smul]
  rw [e1, e2] at hd
  have hQk : T^[n + m] (f • x) ∈ Q k := hyball (by
    rw [Metric.mem_ball, hTi, hTi]
    exact hd)
  -- the itineraries on `m + 1, …, 2m` agree
  have hidx : n - 1 + (m + 1) = n + m := by omega
  have h1 : T^[n + m] x ∈ Q (v ⟨n - 1, by omega⟩) := by
    have h := mem_iterateJoin_iff.1 hxW.2 ⟨n - 1, by omega⟩
    rwa [← Function.iterate_add_apply, hidx] at h
  have h2 : T^[n + m] (f • x) ∈ Q (v ⟨n - 1, by omega⟩) := by
    have h := mem_iterateJoin_iff.1 hyW.2 ⟨n - 1, by omega⟩
    rwa [← Function.iterate_add_apply, hidx] at h
  rw [← Function.iterate_add_apply] at hQi
  have hi : i = v ⟨n - 1, by omega⟩ := by
    by_contra hne
    exact Set.disjoint_left.1 (hQd hne) hQi h1
  have hk : k = v ⟨n - 1, by omega⟩ := by
    by_contra hne
    exact Set.disjoint_left.1 (hQd hne) hQk h2
  exact hi.trans hk.symm

/-- Partitions into small pieces compute the entropy of a diagonal element on a compact set that it
maps into itself: for `a = aG s t` and a compact `K₀` with `a K₀ ⊆ K₀` there is
`ε₀ > 0` such that, for every `a`-invariant probability measure carried by `K₀`, the entropy of `a`
is at most its entropy relative to any finite measurable partition whose pieces meet `K₀` in sets of
diameter less than `ε₀`; the reverse inequality is part of the definition of the entropy.

Source: [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of
exceptions to Littlewood's conjecture* (Proposition 9.2)][einsiedler2006invariant]. -/
theorem exists_entropy_le_entropyRel {s t : ℝ} {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) :
    ∃ ε₀ > 0, ∀ (r : ℕ) (P : Fin r → Set X), (∀ i, MeasurableSet (P i)) →
      Pairwise (Function.onFun Disjoint P) → (⋃ i, P i) = Set.univ →
      (∀ i, ∀ x ∈ P i ∩ K₀, ∀ y ∈ P i ∩ K₀,
        @dist X (TopologicalSpace.metrizableSpaceMetric X).toDist x y < ε₀) →
      ∀ (ν : Measure X) [IsProbabilityMeasure ν],
        MeasurePreserving (fun x : X ↦ aG s t • x) ν ν → ν K₀ = 1 →
        ksEntropy ν (fun x : X ↦ aG s t • x) ≤ entropyRel ν (fun x : X ↦ aG s t • x) P := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨ε₀, hε₀, hcore⟩ := exists_windowCondEntropy_lt hK₀ hmaps
  refine ⟨ε₀, hε₀, fun r P hPm hPd hPu hPdiam ν _ hν hνK ↦ ?_⟩
  unfold ksEntropy
  refine iSup_le fun r' ↦ iSup_le fun R ↦ iSup_le fun hR ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun γ hγ _ ↦ ?_
  have hγ2 : (0 : ℝ) < γ / 2 := half_pos (by exact_mod_cast hγ)
  -- `R` is almost refined by a small partition `Q` with null frontiers
  obtain ⟨ε₁, hε₁, happrox⟩ := exists_partitionEntropy_join_sub_lt ν hK₀ hνK hR hγ2
  obtain ⟨q, Q, hQm, hQd, hQu, hQdiam, hQfr⟩ :=
    exists_partition_null_frontier_of_isCompact ν hK₀ hε₁
  have hQp : IsMeasurablePartition ν Q :=
    isMeasurablePartition_of_exact ν hQm hQd hQu
  have h2 := happrox q Q hQm hQd hQu hQdiam
  -- which is almost determined by `P`
  obtain ⟨m, hm⟩ := hcore r P hPm hPd hPu hPdiam q Q hQm hQd hQu ν hν hνK hQfr _ hγ2
  calc entropyRel ν (fun x : X ↦ aG s t • x) R
      ≤ entropyRel ν (fun x : X ↦ aG s t • x) Q + ENNReal.ofReal
          (partitionEntropy ν (fun p : Fin r' × Fin q ↦ R p.1 ∩ Q p.2) - partitionEntropy ν Q) :=
        entropyRel_le_entropyRel_add hν hR hQp
    _ ≤ entropyRel ν (fun x : X ↦ aG s t • x) P +
          ENNReal.ofReal (windowCondEntropy ν (fun x : X ↦ aG s t • x) P Q m) +
          ENNReal.ofReal (γ / 2) :=
        add_le_add (entropyRel_le_entropyRel_add_window hν hPm hPd hPu hQm hQd hQu m)
          (ENNReal.ofReal_le_ofReal h2.le)
    _ ≤ entropyRel ν (fun x : X ↦ aG s t • x) P + ENNReal.ofReal (γ / 2) +
          ENNReal.ofReal (γ / 2) := by
        gcongr
    _ = entropyRel ν (fun x : X ↦ aG s t • x) P + γ := by
        rw [add_assoc, ← ENNReal.ofReal_add hγ2.le hγ2.le, add_halves, ENNReal.ofReal_coe_nnreal]

open MathlibExt.Dynamics.Ergodic MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy in
/-- Upper semicontinuity of the entropy of `aG s t` on its invariant probability measures carried
by a compact set that it maps into itself: a partition into small pieces with null
frontiers for the limit measure computes the entropy, which is then an infimum of functions
continuous at the limit.

Source: [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of
exceptions to Littlewood's conjecture* (Corollary 9.3)][einsiedler2006invariant]. -/
theorem entropy_usc_of_mapsTo {s t : ℝ} {K₀ : Set X} (hK₀ : IsCompact K₀)
    (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) :
    UpperSemicontinuousOn
      (fun ν : ProbabilityMeasure X ↦ ksEntropy (ν : Measure X) (fun x ↦ aG s t • x))
      {ν | (ν : Measure X) ∈ invariantProbabilityMeasures (fun _ : Unit ↦ fun x : X ↦ aG s t • x) ∧
        (ν : Measure X) K₀ = 1} := by
  obtain ⟨ε₀, hε₀, hgen⟩ := exists_entropy_le_entropyRel hK₀ hmaps
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set T : X → X := fun x ↦ aG s t • x with hT
  have hTc : Continuous T := continuous_const_smul _
  intro ν₀ hν₀ c hc
  obtain ⟨⟨hinv₀, -⟩, -⟩ := hν₀
  have hT₀ : MeasurePreserving T (ν₀ : Measure X) (ν₀ : Measure X) := hinv₀ ()
  obtain ⟨r, P, hPm, hPd, hPu, hPdiam, hPfr⟩ :=
    exists_partition_null_frontier_of_isCompact (ν₀ : Measure X) hK₀ hε₀
  have hPpart : ∀ ρ : Measure X, IsMeasurablePartition ρ P := fun ρ ↦
    isMeasurablePartition_of_exact ρ hPm hPd hPu
  have h₀ : entropyRel (ν₀ : Measure X) T P < c :=
    lt_of_le_of_lt (entropyRel_le_ksEntropy T (hPpart _)) hc
  obtain ⟨L, -, hLlim⟩ := exists_tendsto_partitionEntropy hT₀ (hPpart _)
  rw [entropyRel_eq_ofReal_of_tendsto hLlim] at h₀
  obtain ⟨n, hn, hn1⟩ :=
    (((ENNReal.tendsto_ofReal hLlim).eventually (gt_mem_nhds h₀)).and
      (eventually_ge_atTop 1)).exists
  have hfr : ∀ w, (ν₀ : Measure X) (frontier (iterateJoin T P n w)) = 0 :=
    measure_frontier_iterateJoin hTc hT₀ hPfr n
  have hcont : Tendsto (fun ν : ProbabilityMeasure X ↦
      partitionEntropy (ν : Measure X) (iterateJoin T P n)) (𝓝 ν₀)
      (𝓝 (partitionEntropy (ν₀ : Measure X) (iterateJoin T P n))) :=
    tendsto_partitionEntropy (μs := id) tendsto_id hfr
  have hev := (ENNReal.tendsto_ofReal (hcont.div_const (n : ℝ))).eventually (gt_mem_nhds hn)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with ν hνlt hν
  obtain ⟨⟨hinv, -⟩, hνK⟩ := hν
  calc ksEntropy (ν : Measure X) T ≤ entropyRel (ν : Measure X) T P :=
        hgen r P hPm hPd hPu hPdiam ν (hinv ()) hνK
    _ ≤ ENNReal.ofReal (partitionEntropy (ν : Measure X) (iterateJoin T P n) / n) :=
        entropyRel_le_ofReal_div (hinv ()) (hPpart _) (by omega)
    _ < c := hνlt

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
