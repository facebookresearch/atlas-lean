/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.MoranChannels
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Jump rates and chronological reading of the killed ancestral selection graph

The diffusion-limit graph and its backward-time line-counting chain.
-/

@[expose] public section

namespace WantedExt.Biology.KilledAncestralSelectionGraphWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open WantedExt.Biology.MoranGraphicalRepresentationWanted (Channel)

/-- `some k` records `k` ancestral lines; `none` is the cemetery state `Δ`. -/
abbrev State := Option ℕ

instance : MeasurableSpace State := ⊤

/-- Event rates on the current `k` lines: `1` for each neutral channel `i j` with `i < j` (one for
each unordered pair of lines), `σ` for each diagonal selective channel `i i` (a branching of line
`i`), `ϑ * ν a` for each mutation channel at a line with type `a` (the pruning and killing marks),
and `0` for every other neutral or selective channel. These are diffusion parameters, rather than
finite Moran channel rates. -/
noncomputable def ancestralChannelRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (k : ℕ) :
    Channel k → ℝ≥0
  | .neutral i j => if i < j then 1 else 0
  | .selective i j => if i = j then σ else 0
  | .mutation _ a => ϑ * ν a

/-- The line count after an ancestral event on `k` lines: `k - 1` after a neutral channel (a
coalescence), `k + 1` after a selective channel (a branching), `k - 1` after a type-`1` mutation
mark (a pruning), and the cemetery state `Δ` after a type-`0` mutation mark, which kills the whole
process. Line indices are renewed after each event. -/
def ancestralTarget (k : ℕ) : Channel k → State
  | .neutral _ _ => some (k - 1)
  | .selective _ _ => some (k + 1)
  | .mutation _ a => if a = 0 then none else some (k - 1)

/-- The jump rate from `x` to `y`: `0` when `y = x` or `x` is the cemetery state `Δ`, and, for
`x = some k` and `y ≠ x`, the sum of `ancestralChannelRate σ ϑ ν k e` over the channels `e` on `k`
lines with `ancestralTarget k e = y`. -/
noncomputable def jumpRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (x y : State) : ℝ≥0 := by
  classical
  exact if x = y then 0 else
    match x with
    | none => 0
    | some k => ∑ e : Channel k,
        if ancestralTarget k e = y then ancestralChannelRate σ ϑ ν k e else 0

/-- The sum of ancestral event rates at a line count. -/
noncomputable def totalRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  ∑ e : Channel k, ancestralChannelRate σ ϑ ν k e

/-- Joint law of a holding duration and the next count. At positive total rate, the
duration is exponential with that rate and independent of the next count. Each
channel `e` contributes `ancestralChannelRate σ ϑ ν k e / totalRate σ ϑ ν k` to the
probability of `ancestralTarget k e`. Contributions to the same target add. At
zero total rate or in the cemetery, the count stays fixed and a rate-one
exponential clock pads the stream. -/
noncomputable def stepLaw (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) :
    State → Measure (ℝ × State)
  | none => (expMeasure 1).prod (Measure.dirac none)
  | some k =>
      if totalRate σ ϑ ν k = 0 then
        (expMeasure 1).prod (Measure.dirac (some k))
      else
        (expMeasure (totalRate σ ϑ ν k)).prod
          (∑ e : Channel k,
            ((ancestralChannelRate σ ϑ ν k e : ℝ≥0∞) / totalRate σ ϑ ν k) •
              Measure.dirac (ancestralTarget k e))

/-- Successive holding durations and next counts. -/
abbrev JumpStream := ℕ → ℝ × State

/-- The count before the `j`th holding duration, starting from the sample size `n`. -/
def embeddedState (n : ℕ) (ω : JumpStream) : ℕ → State
  | 0 => some n
  | j + 1 => (ω j).2

/-- Backward time of the `j`th event, with event zero at the sampling time. -/
noncomputable def jumpTime (ω : JumpStream) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (ω i).1

/-- Right-continuous reading of the jump stream at backward time `r`. Infinite event
counts are totalized to zero; the wanted law excludes them on bounded time intervals. -/
noncomputable def lineCount (n : ℕ) (ω : JumpStream) (r : ℝ≥0) : State :=
  embeddedState n ω {j : ℕ | jumpTime ω (j + 1) ≤ (r : ℝ)}.ncard

variable (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)

private lemma sum_channels {k : ℕ} (f : Channel k → ℝ≥0) :
    ∑ e, f e = (∑ j, ∑ i, f (.neutral i j)) +
      ((∑ i, ∑ j, f (.selective i j)) + ∑ i, ∑ a, f (.mutation i a)) := by
  let split : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin 2) ≃ Channel k :=
    { toFun := fun
        | .inl (j, i) => .neutral i j
        | .inr (.inl (i, j)) => .selective i j
        | .inr (.inr (i, a)) => .mutation i a
      invFun := fun
        | .neutral i j => .inl (j, i)
        | .selective i j => .inr (.inl (i, j))
        | .mutation i a => .inr (.inr (i, a))
      left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  rw [← Equiv.sum_comp split f]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private lemma pair_count (k : ℕ) :
    ∑ j : Fin k, ∑ i : Fin k, (if i < j then (1 : ℝ≥0) else 0) = k.choose 2 := by
  have h (j : Fin k) : ∑ i : Fin k, (if i < j then (1 : ℝ≥0) else 0) = (j.val : ℝ≥0) := by
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun i => i < j) = Finset.Iio j by ext; simp]
    simp [Fin.card_Iio]
  simp_rw [h]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
    Nat.choose_two_right]

/-- For any count `k`, nonnegative rates and mutation weights, and nonnegative test `f`,
sum the rates times `f` of the target by grouping births, downward jumps, and killings. -/
lemma sum_rate_target (k : ℕ) (f : State → ℝ≥0) :
    ∑ e, ancestralChannelRate σ ϑ ν k e * f (ancestralTarget k e) =
      k * σ * f (some (k + 1)) +
        (k.choose 2 + k * ϑ * ν 1) * f (some (k - 1)) + k * ϑ * ν 0 * f none := by
  rw [sum_channels]
  simp only [ancestralChannelRate, ancestralTarget, Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
  simp_rw [← Finset.sum_mul]
  rw [pair_count]
  simp
  ring

/-- With nonnegative parameters and any count `k`, the constant test in `sum_rate_target`
gives the sum of the branching, downward, and killing rates. -/
lemma totalRate_eq (k : ℕ) :
    totalRate σ ϑ ν k = k * σ + (k.choose 2 + k * ϑ * ν 1) + k * ϑ * ν 0 := by
  simpa [totalRate] using sum_rate_target σ ϑ ν k (fun _ => 1)

/-- At count `k` and nonnegative parameters, the indicator of any target `y` in
`sum_rate_target` gives its jump rate, with the self-transition excluded. -/
private lemma rate_eq (k : ℕ) (y : State) :
    jumpRate σ ϑ ν (some k) y =
      (if some (k + 1) = y then k * σ else 0) +
      (if some (k - 1) = y then k.choose 2 + k * ϑ * ν 1 else 0) +
      (if none = y then k * ϑ * ν 0 else 0) := by
  classical
  by_cases h : some k = y
  · subst y
    cases k <;> simp [jumpRate]
  · simp only [jumpRate, ite_eq_right h]
    simpa [mul_ite] using sum_rate_target σ ϑ ν k (fun x => if x = y then 1 else 0)

theorem jump_rates (k : ℕ) :
    jumpRate σ ϑ ν (some k) (some (k + 1)) = k * σ ∧
    jumpRate σ ϑ ν (some k) (some (k - 1)) = (k.choose 2 : ℝ≥0) + k * ϑ * ν 1 ∧
    jumpRate σ ϑ ν (some k) none = k * ϑ * ν 0 ∧
    ∀ y : State, y ≠ some (k + 1) → y ≠ some (k - 1) → y ≠ none →
      jumpRate σ ϑ ν (some k) y = 0 := by
  have h : k - 1 ≠ k + 1 := by omega
  refine ⟨by simp [rate_eq, h], by simp [rate_eq, Ne.symm h], by simp [rate_eq], ?_⟩
  intro y hy hz hw
  simp only [rate_eq, ite_eq_right hy.symm, ite_eq_right hz.symm, ite_eq_right hw.symm, zero_add]

theorem absorbing_rates (y : State) :
    jumpRate σ ϑ ν (some 0) y = 0 ∧ jumpRate σ ϑ ν none y = 0 := by
  rw [rate_eq]
  simp [jumpRate]

end WantedExt.Biology.KilledAncestralSelectionGraphWanted
