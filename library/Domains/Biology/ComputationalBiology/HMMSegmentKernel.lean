/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HMMSegmentDuration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Duration counters on a fixed segment-state graph

The counter is an auxiliary variable, not an extra segment state. At a segment boundary the
next state may even be the same state again: the duration below measures one sampled segment,
not a maximal run after erasing boundaries. `counterExit_marginals` shows that forgetting the
counter at boundaries recovers exactly the original transition kernel.

## References

* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proceedings of the IEEE 77 (1989), 257–286 (not read; unverified).
-/

@[expose] public section

open Finset Filter ProbabilityTheory Cslib.MachineLearning.Sequence.HiddenMarkov

namespace Domains.Biology.ComputationalBiology.HMMSegmentDuration

variable {S O : Type*} {D : ℕ}

/-- A duration table with `D` real parameters. Entry `i` gives the weight at duration `i+1`;
the weight is zero outside `1,...,D`. -/
def durationTable (p : Fin D → ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => if h : d < D then p ⟨d, h⟩ else 0

private theorem table_hasSum {p : Fin D → ℝ} (hp : ∑ i, p i = 1) :
    HasSum (durationTable p) 1 := by
  have hs : ∑ i ∈ range D, durationTable p (i + 1) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => durationTable p (i + 1))]
    simpa [durationTable] using hp
  rw [← hasSum_nat_add_iff' 1, sum_range_one, durationTable, sub_zero, ← hs]
  refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
  simp [durationTable, show ¬d < D by simpa using hd]

/-- Joint weight of duration `d` and next segment state `t` after entry to `s`. The sampled
counter `c` has weight `q c` and counts down to zero; the boundary transition to `t` has
weight `h.trans s t` independently of `c`. -/
noncomputable def counterExit (h : HMM S O ℝ) (q : ℕ → ℝ) (s : S) (d : ℕ) (t : S) : ℝ :=
  explicitDurationProb (fun c => q c * h.trans s t) d

/-- For a stochastic transition matrix and any probability law on positive durations,
the counter exit kernel is nonnegative and has duration marginal `q` and next-state marginal
`h.trans s`. A transition has positive weight at some positive duration exactly when it is an
edge of the original segment-state graph. Derived here. -/
theorem counterExit_marginals [Fintype S] {h : HMM S O ℝ} (hh : IsStochastic h)
    (s : S) {q : ℕ → ℝ} (hq : ∀ d, 0 ≤ q d) (h0 : q 0 = 0) (hs : HasSum q 1) :
    (∀ d t, 0 ≤ counterExit h q s d t) ∧
      (∀ d, ∑ t, counterExit h q s d t = q d) ∧
      (∀ t, HasSum (fun d => counterExit h q s d t) (h.trans s t)) ∧
      ∀ t, (∃ d, 0 < d ∧ 0 < counterExit h q s d t) ↔ 0 < h.trans s t := by
  have hp : ∃ d, 0 < q d := by
    by_contra! hn
    have hz : q = 0 := funext fun d => (hn d).antisymm (hq d)
    rw [hz] at hs
    exact one_ne_zero (hs.unique hasSum_zero)
  simp only [counterExit, explicitDurationProb_eq]
  refine ⟨fun d t => mul_nonneg (hq d) (hh.1 s t), fun d => ?_, fun t => ?_, fun t => ?_⟩
  · rw [← mul_sum, hh.2 s, mul_one]
  · simpa using hs.mul_right (h.trans s t)
  · constructor
    · rintro ⟨d, _, hd⟩
      exact pos_of_mul_pos_right hd (hq d)
    · intro ht
      obtain ⟨d, hd⟩ := hp
      exact ⟨d, Nat.pos_of_ne_zero (fun e => hd.ne' (e ▸ h0)), mul_pos hd ht⟩

/-- **Finite segment durations on a fixed graph.** For any probability law `q` supported on
`1,...,D`, entering state `s` of a stochastic segment model with a counter needs just one
vector of `D` nonnegative probabilities summing to one. Its duration marginal agrees with the
`D`-state ladder at every length, and summing out the duration gives the original transition
weight to each next state. The kernel comparison is derived here.

Source: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane
topology and signal peptide prediction using dynamic Bayesian networks*, PLoS Computational
Biology 4 (2008), e1000213, Background, Duration modeling (not read; unverified). -/
theorem finiteDuration_fixedGraph [Fintype S] {h : HMM S O ℝ} (hh : IsStochastic h) (s : S)
    {q : ℕ → ℝ} (hq : ∀ d, 0 ≤ q d) (hsupp : ∀ d, ¬(1 ≤ d ∧ d ≤ D) → q d = 0)
    (hsum : ∑ i : Fin D, q (i + 1) = 1) :
    ∃ p : Fin D → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ durationTable p = q ∧
      (∀ d, ∑ t, counterExit h (durationTable p) s d t =
        entryDurationProb (ladder D q) (univ.erase none) none d) ∧
      ∀ t, ∑' d, counterExit h (durationTable p) s d t = h.trans s t := by
  let p : Fin D → ℝ := fun i => q (i + 1)
  have eq : durationTable p = q := by
    funext d
    cases d with
    | zero => exact (hsupp 0 (by omega)).symm
    | succ d =>
      rw [durationTable]
      split
      · rfl
      · exact (hsupp _ (by omega)).symm
  have hqsum : HasSum q 1 := eq ▸ table_hasSum (p := p) hsum
  obtain ⟨_, hd, ht, _⟩ := counterExit_marginals hh s hq (hsupp 0 (by omega)) hqsum
  refine ⟨p, fun i => hq _, hsum, eq, ?_, ?_⟩
  · intro d
    rw [eq, hd, entryDurationProb_ladder]
    split
    · rfl
    · exact hsupp _ (by assumption)
  · intro t
    rw [eq, (ht t).tsum_eq]

/-- For `r ≥ 1` successive self-looping states of common exit probability `0 < p < 1`, the
entry duration has mean `r / p`, attains a mode at or after `r`, and is positive at every
duration from `r` onward. Mode existence is derived here.

Source: S. M. Reynolds et al., *Transmembrane topology and signal peptide prediction using
dynamic Bayesian networks*, PLoS Computational Biology 4 (2008), e1000213, Background,
Duration modeling (not read; unverified). -/
theorem selfLoopChain_mean_mode {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    let w := entryDurationProb (selfLoopChain r p) (univ.erase none) none
    HasSum (fun d : ℕ => (d : ℝ) * w d) (r / p) ∧
      (∃ m, r ≤ m ∧ ∀ d, w d ≤ w m) ∧ ∀ d, r ≤ d → 0 < w d := by
  dsimp only
  simp only [entryDurationProb_selfLoopChain hr]
  refine ⟨hasSum_mul_negBinomialTrialsPMF hr hp hp1.le, ?_,
    fun _ hd => negBinomialTrialsPMF_pos hd hp hp1⟩
  have hlim := (hasSum_negBinomialTrialsPMF hr hp hp1.le).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (negBinomialTrialsPMF_pos (le_refl r) hp hp1)))
  have hrN : r ∈ range (N + r + 1) := mem_range.mpr (by omega)
  obtain ⟨m, _, hm⟩ := exists_max_image _ (negBinomialTrialsPMF r p) ⟨r, hrN⟩
  have hmax (d) : negBinomialTrialsPMF r p d ≤ negBinomialTrialsPMF r p m := by
    by_cases hd : d < N
    · exact hm d (mem_range.mpr (by omega))
    · exact (hN d (le_of_not_gt hd)).le.trans (hm r hrN)
  exact ⟨m, le_of_forall_negBinomialTrialsPMF_le hp hmax, hmax⟩

end Domains.Biology.ComputationalBiology.HMMSegmentDuration
