/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Null measurability of the limit-average word value

Michaliszyn and Otop, *Non-deterministic weighted automata evaluated over Markov chains*,
JCSS 108 (2020), 118–136; corrected version arXiv:1908.04625v2, §2.1, Remark 2: the infimum
over runs of the upper limiting average is measurable for the completion of the word law.

We prove the stronger fact that the value is Borel measurable. A word has value below `x`
exactly when some rational `q < x`, some index `N` and some run keep every prefix mean from
`N` on at most `q`. For fixed `q` and `N` the existence of such a run is, by compactness of
the space of state sequences over a finite state set, the same as the existence, for every `k`,
of a state sequence satisfying the constraints up to step `k`; the latter condition only reads
finitely many letters.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory Filter
open scoped ENNReal

section Helpers

variable {α Q : Type*} [Fintype α] [Fintype Q]

open Classical in
/-- The weight of an edge, or zero if the edge is not enabled. -/
private noncomputable def edgeWeight (A : WeightedNFA α Q) (s : Q) (a : α) (t : Q) : ℚ :=
  if h : t ∈ A.step s a then A.weight s a t h else 0

/-- A state sequence starts correctly, follows the word up to step `k`, and has every prefix
mean with index in `[N, k)` at most `q`. -/
private def Good (A : WeightedNFA α Q) (q : ℚ) (N k : ℕ) (w : ℕ → α) (r : ℕ → Q) : Prop :=
  r 0 ∈ A.start ∧ (∀ i < k, r (i + 1) ∈ A.step (r i) (w i)) ∧
    ∀ n, N ≤ n → n < k →
      WeightedNFA.prefixMean (fun i => edgeWeight A (r i) (w i) (r (i + 1))) n ≤ q

private theorem prefixMean_congr {c c' : ℕ → ℚ} {n : ℕ} (h : ∀ i ≤ n, c i = c' i) :
    WeightedNFA.prefixMean c n = WeightedNFA.prefixMean c' n := by
  unfold WeightedNFA.prefixMean
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

private theorem good_mono {A : WeightedNFA α Q} {q : ℚ} {N k : ℕ} {w : ℕ → α} {r : ℕ → Q}
    (h : Good A q N (k + 1) w r) : Good A q N k w r :=
  ⟨h.1, fun i hi => h.2.1 i (by omega), fun n hN hn => h.2.2 n hN (by omega)⟩

private theorem good_of_word {A : WeightedNFA α Q} {q : ℚ} {N k : ℕ} {w w' : ℕ → α}
    {r : ℕ → Q} (hw : ∀ i < k, w i = w' i) (h : Good A q N k w r) : Good A q N k w' r := by
  refine ⟨h.1, fun i hi => hw i hi ▸ h.2.1 i hi, fun n hN hn => ?_⟩
  refine le_of_eq_of_le (prefixMean_congr fun i hi => ?_) (h.2.2 n hN hn)
  show edgeWeight A (r i) (w' i) (r (i + 1)) = edgeWeight A (r i) (w i) (r (i + 1))
  rw [hw i (by omega)]

private theorem good_of_states {A : WeightedNFA α Q} {q : ℚ} {N k : ℕ} {w : ℕ → α}
    {r r' : ℕ → Q} (hr : ∀ i ≤ k, r i = r' i) (h : Good A q N k w r) : Good A q N k w r' := by
  refine ⟨hr 0 (Nat.zero_le _) ▸ h.1, fun i hi => ?_, fun n hN hn => ?_⟩
  · rw [← hr i (by omega), ← hr (i + 1) (by omega)]
    exact h.2.1 i hi
  · refine le_of_eq_of_le (prefixMean_congr fun i hi => ?_) (h.2.2 n hN hn)
    show edgeWeight A (r' i) (w i) (r' (i + 1)) = edgeWeight A (r i) (w i) (r (i + 1))
    rw [hr i (by omega), hr (i + 1) (by omega)]

/-- A set of sequences that only reads the first `k` coordinates is measurable. -/
private theorem measurableSet_of_prefix {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (k : ℕ) (T : Set (ℕ → β))
    (h : ∀ w w', (∀ i < k, w i = w' i) → w ∈ T → w' ∈ T) : MeasurableSet T := by
  let π : (ℕ → β) → (Fin k → β) := fun w i => w i
  have hT : T = π ⁻¹' (π '' T) := by
    ext w
    refine ⟨fun hw => ⟨w, hw, rfl⟩, ?_⟩
    rintro ⟨v, hv, he⟩
    exact h v w (fun i hi => congrFun he ⟨i, hi⟩) hv
  rw [hT]
  exact (by fun_prop : Measurable π) (Set.toFinite _).measurableSet

/-- A set of sequences that only reads the first `k + 1` coordinates is closed. -/
private theorem isClosed_of_prefix {β : Type*} [TopologicalSpace β] [DiscreteTopology β]
    (k : ℕ) (T : Set (ℕ → β)) (h : ∀ r r', (∀ i ≤ k, r i = r' i) → r ∈ T → r' ∈ T) :
    IsClosed T := by
  let π : (ℕ → β) → (Fin (k + 1) → β) := fun r i => r i
  have hT : T = π ⁻¹' (π '' T) := by
    ext r
    refine ⟨fun hr => ⟨r, hr, rfl⟩, ?_⟩
    rintro ⟨v, hv, he⟩
    exact h v r (fun i hi => congrFun he ⟨i, Nat.lt_succ_of_le hi⟩) hv
  rw [hT]
  exact (isClosed_discrete _).preimage (continuous_pi fun i => continuous_apply _)

/-- Compactness: constraints satisfiable up to every step are satisfiable all at once. -/
private theorem exists_good_of_forall (A : WeightedNFA α Q) (q : ℚ) (N : ℕ) (w : ℕ → α)
    (h : ∀ k, ∃ r, Good A q N k w r) : ∃ r, ∀ k, Good A q N k w r := by
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  let K (k : ℕ) : Set (ℕ → Q) := {r | Good A q N k w r}
  have hcl (k : ℕ) : IsClosed (K k) :=
    isClosed_of_prefix k _ fun _ _ hr hg => good_of_states hr hg
  obtain ⟨r, hr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun _ _ hg => good_mono hg) h (hcl 0).isCompact hcl
  exact ⟨r, Set.mem_iInter.mp hr⟩

private theorem measurableSet_exists_good [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : WeightedNFA α Q) (q : ℚ) (N : ℕ) :
    MeasurableSet {w | ∃ r, ∀ k, Good A q N k w r} := by
  have he : {w | ∃ r, ∀ k, Good A q N k w r} = ⋂ k, {w | ∃ r, Good A q N k w r} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨r, hr⟩ k => ⟨r, hr k⟩, exists_good_of_forall A q N w⟩
  rw [he]
  exact MeasurableSet.iInter fun k => measurableSet_of_prefix k _
    fun _ _ hw ⟨r, hr⟩ => ⟨r, good_of_word hw hr⟩

private theorem edgeWeight_run (A : WeightedNFA α Q) {w : ℕ → α} (R : A.InfiniteRun w) :
    (fun i => edgeWeight A (R.state i) (w i) (R.state (i + 1))) =
      fun i => A.weight (R.state i) (w i) (R.state (i + 1)) (R.follows i) :=
  funext fun i => by simp [edgeWeight, R.follows i]

private theorem prefixMean_run_mem_Icc (A : WeightedNFA α Q) {w : ℕ → α} (R : A.InfiniteRun w) :
    ∃ lo hi : ℝ, ∀ n, WeightedNFA.prefixMean
      (fun i => A.weight (R.state i) (w i) (R.state (i + 1)) (R.follows i)) n ∈
        Set.Icc lo hi := by
  obtain ⟨lo, hi, hb⟩ := A.exists_weight_bounds
  refine ⟨lo, hi, WeightedNFA.prefixMean_mem_Icc _ _ _ fun i => ?_⟩
  obtain ⟨hl, hu⟩ := hb _ _ _ (R.follows i)
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem limAvgValue_lt_iff (A : WeightedNFA α Q) (w : ℕ → α) (x : EReal) :
    A.limAvgValue w < x ↔ ∃ q : ℚ, ∃ N : ℕ, ((q : ℝ) : EReal) < x ∧
      ∃ r, ∀ k, Good A q N k w r := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := iInf_lt_iff.mp h
    obtain ⟨q, hq, hqx⟩ := EReal.lt_iff_exists_rat_btwn.mp hR
    obtain ⟨lo, hi, hb⟩ := prefixMean_run_mem_Icc A R
    have hev := Filter.eventually_lt_of_limsup_lt (EReal.coe_lt_coe_iff.mp hq)
      (isBoundedUnder_of_eventually_le (a := hi) (Eventually.of_forall fun n => (hb n).2))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨q, N, hqx, R.state, fun k => ⟨R.starts, fun i _ => R.follows i, fun n hn _ => ?_⟩⟩
    rw [edgeWeight_run A R]
    exact (hN n hn).le
  · rintro ⟨q, N, hqx, r, hr⟩
    let R : A.InfiniteRun w :=
      ⟨r, (hr 0).1, fun i => (hr (i + 1)).2.1 i (Nat.lt_succ_self i)⟩
    obtain ⟨lo, hi, hb⟩ := prefixMean_run_mem_Icc A R
    have hle : A.runMean R ≤ q := by
      refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
        (Eventually.of_forall fun n => (hb n).1)) (Filter.eventually_atTop.mpr ⟨N, ?_⟩)
      intro n hn
      have := (hr (n + 1)).2.2 n hn (Nat.lt_succ_self n)
      rwa [edgeWeight_run A R] at this
    exact ((iInf_le _ R).trans (EReal.coe_le_coe_iff.mpr hle)).trans_lt hqx

private theorem measurable_limAvgValue [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : WeightedNFA α Q) : Measurable A.limAvgValue := by
  refine measurable_of_Iio fun x => ?_
  have he : A.limAvgValue ⁻¹' Set.Iio x = ⋃ q : ℚ, ⋃ N : ℕ,
      {_w : ℕ → α | ((q : ℝ) : EReal) < x} ∩ {w | ∃ r, ∀ k, Good A q N k w r} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, limAvgValue_lt_iff]
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun N =>
    (MeasurableSet.const _).inter (measurableSet_exists_good A q N)

end Helpers

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

section InfiniteWords
variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Remark 2: the infimum over runs is measurable for the completion of the word law. -/
public theorem nullMeasurable_limAvgValue (A : WeightedNFA α Q) (M : MarkovSource α S) :
    NullMeasurable A.limAvgValue M.wordLaw
    := (measurable_limAvgValue A).nullMeasurable

end InfiniteWords

end Cslib.Automata.WordProbability
