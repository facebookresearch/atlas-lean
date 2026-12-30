/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AncestralNonexplosion
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# The killed ancestral selection graph and its line-counting chain
-/

@[expose] public section

namespace WantedExt.Biology.KilledAncestralSelectionGraphWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

noncomputable section

variable (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)

/-- For every initial count `n` and fixed nonnegative time `r`, the count is measurable
on the whole stream space, using `measurable_ncard` even for infinitely many completed holds. -/
theorem measurable_lineCount (n : ℕ) (r : ℝ≥0) :
    Measurable (fun ω => lineCount n ω r) := by
  have hm : Measurable (fun ω : JumpStream => {j : ℕ | jumpTime ω (j + 1) ≤ (r : ℝ)}) := by
    rw [measurable_set_iff]
    intro j
    exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_jumpTime (j + 1)) measurable_const)
  exact (measurable_from_prod_countable_right
    (f := fun z : ℕ × JumpStream => embeddedState n z.2 z.1)
    (measurable_embeddedState n)).comp ((measurable_ncard.comp hm).prodMk measurable_id)

lemma finite_events_of_tendsto {ω : JumpStream} (ht : Tendsto (jumpTime ω) atTop atTop)
    (r : ℝ≥0) : {j : ℕ | jumpTime ω (j + 1) ≤ (r : ℝ)}.Finite := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (r : ℝ)))
  refine (Set.finite_Iio m).subset fun j hj => ?_
  change j < m
  exact lt_of_not_ge fun h => (hm (j + 1) (by omega)).not_ge hj

lemma lineCount_zero {ω : JumpStream} (hp : ∀ j, 0 < (ω j).1) (n : ℕ) :
    lineCount n ω 0 = some n := by
  have he : {j : ℕ | jumpTime ω (j + 1) ≤ ((0 : ℝ≥0) : ℝ)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun j hj => ?_
    have h : 0 < jumpTime ω (j + 1) :=
      Finset.sum_pos (fun i _ => hp i) ⟨j, Finset.mem_range.mpr (by omega)⟩
    exact h.not_ge hj
  rw [lineCount, he, Set.ncard_empty, embeddedState]

lemma lineCount_absorbing {n : ℕ} {ω : JumpStream} {x : State}
    (ht : Tendsto (jumpTime ω) atTop atTop)
    (hx : ∀ j, embeddedState n ω j = x → embeddedState n ω (j + 1) = x)
    {r s : ℝ≥0} (h : r ≤ s) (hr : lineCount n ω r = x) : lineCount n ω s = x := by
  have hle := Set.ncard_le_ncard
    (show {j : ℕ | jumpTime ω (j + 1) ≤ (r : ℝ)} ⊆
      {j : ℕ | jumpTime ω (j + 1) ≤ (s : ℝ)} from
      fun _ hj => le_trans hj (show (r : ℝ) ≤ s from h)) (finite_events_of_tendsto ht s)
  have forward (i j : ℕ) (hi : embeddedState n ω i = x) (hij : i ≤ j) :
      embeddedState n ω j = x := by
    induction j, hij using Nat.le_induction with
    | base => exact hi
    | succ j _ ih => exact hx j ih
  exact forward _ _ hr hle

/-!
`markedLaw` records the individual events. At positive total rate, `markedLaw_event`
gives the law of each channel given the marked history. The constructor below returns
the count stream law `jumpLaw`, the pushforward of `markedLaw` by `forgetMarks`.
Holding times are positive almost surely by `jumpLaw_positive`, and event times
tend to infinity almost surely by `jumpLaw_nonexplosion`.

For any sample size, including zero, and nonnegative rates `σ` and `ϑ`, `jumpLaw`
allows arbitrary nonnegative mutation weights. The public constructor requires
mutation probabilities `ν 0` and `ν 1` in `[0, 1]` with sum one.
-/

/-- **Killed ancestral selection graph in the diffusion limit of the two-type Moran model.**
The backward-time law for a sample of `n` individuals, bundled with its defining conditions.
It starts with `n` lines. Each line branches at rate `σ`, is pruned at rate `ϑ ν₁`, and
kills the whole process at rate `ϑ ν₀`; each unordered pair coalesces at rate `1`.
The count takes values in `ℕ ∪ {Δ}`, with both `0` and `Δ` absorbing. Its rates are
`k σ`, `k.choose 2 + k ϑ ν₁`, and `k ϑ ν₀`, with no other jumps.
The predecessor rate at zero is zero, rather than a self-transition.

The conditional integral identity specifies the Markov jump-and-hold law given every finite
history: holding times are exponential and independent of the next event target conditional
on the current count. Positive durations and divergence of event times ensure nonexplosion;
measurable chronological reading gives the continuous-time chain. Rate-one self-loops at
zero exit rate only pad the stream.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 4, Definition 1 and
equation (6); numbering as in arXiv:1710.08209v1, pp. 8–10. We follow equation (6)'s
unordered-pair rate `k(k - 1)/2`, despite the ordered-pair wording in Definition 1. -/
public def killedAncestralSelectionGraph (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)
    (hν_le : ∀ a, ν a ≤ 1) (hν_sum : ν 0 + ν 1 = 1) (n : ℕ) :
    {P : Measure JumpStream //
      (∀ k : ℕ,
        jumpRate σ ϑ ν (some k) (some (k + 1)) = k * σ ∧
        jumpRate σ ϑ ν (some k) (some (k - 1)) =
          (k.choose 2 : ℝ≥0) + k * ϑ * ν 1 ∧
        jumpRate σ ϑ ν (some k) none = k * ϑ * ν 0 ∧
        ∀ y : State, y ≠ some (k + 1) → y ≠ some (k - 1) → y ≠ none →
          jumpRate σ ϑ ν (some k) y = 0) ∧
      (∀ y : State, jumpRate σ ϑ ν (some 0) y = 0 ∧ jumpRate σ ϑ ν none y = 0) ∧
      IsProbabilityMeasure P ∧
      (∀ j : ℕ, ∀ A : Set (Fin j → ℝ × State), MeasurableSet A →
        ∀ B : Set (ℝ × State), MeasurableSet B →
          P {ω | (fun i : Fin j => ω i) ∈ A ∧ ω j ∈ B} =
            ∫⁻ ω in {ω | (fun i : Fin j => ω i) ∈ A},
              stepLaw σ ϑ ν (embeddedState n ω j) B ∂P) ∧
      (∀ r : ℝ≥0, Measurable (fun ω => lineCount n ω r)) ∧
      (∀ᵐ ω ∂P,
        (∀ j, 0 < (ω j).1) ∧ Tendsto (jumpTime ω) atTop atTop ∧
        (∀ r : ℝ≥0, {j : ℕ | jumpTime ω (j + 1) ≤ (r : ℝ)}.Finite) ∧
        lineCount n ω 0 = some n ∧
        ∀ r s : ℝ≥0, r ≤ s →
          (lineCount n ω r = some 0 → lineCount n ω s = some 0) ∧
          (lineCount n ω r = none → lineCount n ω s = none))} := by
  -- Retain the mutation probability assumptions of the statement.
  let _ := hν_le
  let _ := hν_sum
  refine ⟨jumpLaw σ ϑ ν n, jump_rates σ ϑ ν, absorbing_rates σ ϑ ν, inferInstance,
    jumpLaw_history σ ϑ ν n, measurable_lineCount n, ?_⟩
  filter_upwards [jumpLaw_positive σ ϑ ν n, jumpLaw_nonexplosion σ ϑ ν n,
    jumpLaw_stays σ ϑ ν n (some 0) (Or.inl rfl), jumpLaw_stays σ ϑ ν n none (Or.inr rfl)]
    with ω hp ht hz hd
  exact ⟨hp, ht, finite_events_of_tendsto ht, lineCount_zero hp n,
    fun _ _ h => ⟨lineCount_absorbing ht hz h, lineCount_absorbing ht hd h⟩⟩

/-- For any sample size, nonnegative rates, and mutation probabilities in `[0, 1]`
summing to one, the count law is the projection of the graph in `markedLaw_event`. -/
theorem killedAncestralSelectionGraph_eq_map
    (hν_le : ∀ a, ν a ≤ 1) (hν_sum : ν 0 + ν 1 = 1) (n : ℕ) :
    (killedAncestralSelectionGraph σ ϑ ν hν_le hν_sum n).val =
      (markedLaw σ ϑ ν n).map forgetMarks := rfl

end
end WantedExt.Biology.KilledAncestralSelectionGraphWanted
