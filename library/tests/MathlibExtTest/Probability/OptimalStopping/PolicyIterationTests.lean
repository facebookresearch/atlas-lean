/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OptimalStopping.PolicyIteration

/-!
# Tests for the improvement of stopping rules

Deterministic rewards `1, 0, 3` at the dates `0, 1, 2` on any probability space, so that the
Snell envelope is `3, 3, 3`.

* The rule that stops at once has values `1, 0, 3`. With window `1` it is improved into the rule
  that stops at `0` and otherwise waits for `2`, with values `1, 3, 3`: the value is optimal from
  date `1` on after one round. A second round gives the rule that waits for `2`, with the
  optimal values `3, 3, 3`, which is kept by later rounds: two rounds are needed, as many as the
  dates after `0`.
* With window `2` one round from the rule that stops at once already gives the optimal rule.
-/

@[expose] public section

open MeasureTheory Filter

namespace MathlibExtTest.Probability.OptimalStopping.PolicyIteration

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0}

/-- The rewards `1, 0, 3`. -/
def g : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | _ => 3

/-- The rule that stops at once. -/
def stopNow : ℕ → Ω → ℕ := fun n _ => n

/-- The rule that stops at `0` and otherwise waits for `2`. -/
def stopFirst : ℕ → Ω → ℕ := fun n _ => if n = 0 then 0 else 2

/-- The rule that waits for `2`. -/
def waitLast : ℕ → Ω → ℕ := fun _ _ => 2

theorem hG : StronglyAdapted 𝒢 (fun n (_ : Ω) => g n) := fun _ => stronglyMeasurable_const

theorem hint : ∀ k, Integrable (fun (_ : Ω) => g k) μ := fun _ => integrable_const _

/-- A deterministic rule has measurable stopping events. -/
theorem measurableSet_det (τ : ℕ → ℕ) (n : ℕ) :
    MeasurableSet[𝒢 n] {ω : Ω | (fun m (_ : Ω) => τ m) n ω = n} := by
  by_cases h : τ n = n
  · simp [h]
  · simp [h]

/-- The maximum over a window of length `2` and `3`. -/
theorem sup'_range_two (f : ℕ → ℝ) :
    (Finset.range 2).sup' Finset.nonempty_range_add_one f = max (f 0) (f 1) := by
  simp [Finset.range_add_one, Finset.sup'_insert, max_comm]

theorem sup'_range_three (f : ℕ → ℝ) :
    (Finset.range 3).sup' Finset.nonempty_range_add_one f = max (f 0) (max (f 1) (f 2)) := by
  simp [Finset.range_add_one, Finset.sup'_insert, max_comm]
  exact max_assoc _ _ _

/-- The look-ahead values of a deterministic rule. -/
theorem lookahead_det (τ : ℕ → ℕ) (w n : ℕ) (x : Ω) :
    (Finset.range (w + 1)).sup' Finset.nonempty_range_add_one
      (fun j => μ[fun ω' => g ((fun m (_ : Ω) => τ m) (min (n + j) 2) ω') | 𝒢 n]) x =
    (Finset.range (w + 1)).sup' Finset.nonempty_range_add_one
      (fun j => g (τ (min (n + j) 2))) := by
  rw [Finset.sup'_apply]
  congr 1
  funext j
  rw [condExp_const (𝒢.le n)]

/-- The Snell envelope is `3, 3, 3`. -/
theorem snell_eq (n : ℕ) (hn : n ≤ 2) :
    snellEnvelope 𝒢 μ (fun n (_ : Ω) => g n) 2 n = fun _ => 3 := by
  have h2 : snellEnvelope 𝒢 μ (fun n (_ : Ω) => g n) 2 2 = fun _ => 3 := by
    rw [snellEnvelope_of_le le_rfl]
    rfl
  have h1 : snellEnvelope 𝒢 μ (fun n (_ : Ω) => g n) 2 1 = fun _ => 3 := by
    rw [snellEnvelope_of_lt (by norm_num), h2, condExp_const (𝒢.le 1)]
    funext ω
    norm_num [g]
  interval_cases n
  · rw [snellEnvelope_of_lt (by norm_num), h1, condExp_const (𝒢.le 0)]
    funext ω
    norm_num [g]
  · exact h1
  · exact h2

/-- One round with window `1` from the rule that stops at once. -/
theorem improve_stopNow :
    ∀ n < 2, ∀ ω : Ω, stopFirst n ω = n ↔
      (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one
        (fun j => μ[fun ω' => g (stopNow (min (n + j) 2) ω') | 𝒢 n]) ω ≤ g n := by
  intro n hn ω
  have e := lookahead_det (μ := μ) (𝒢 := 𝒢) (fun m => m) 1 n ω
  simp only [stopNow] at e ⊢
  rw [e, sup'_range_two]
  interval_cases n <;> norm_num [stopFirst, g]

/-- A second round with window `1`. -/
theorem improve_stopFirst :
    ∀ n < 2, ∀ ω : Ω, waitLast n ω = n ↔
      (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one
        (fun j => μ[fun ω' => g (stopFirst (min (n + j) 2) ω') | 𝒢 n]) ω ≤ g n := by
  intro n hn ω
  have e := lookahead_det (μ := μ) (𝒢 := 𝒢) (fun m => if m = 0 then 0 else 2) 1 n ω
  simp only [stopFirst] at e ⊢
  rw [e, sup'_range_two]
  interval_cases n <;> norm_num [waitLast, g]

/-- Later rounds with window `1` keep the rule that waits for `2`. -/
theorem improve_waitLast :
    ∀ n < 2, ∀ ω : Ω, waitLast n ω = n ↔
      (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one
        (fun j => μ[fun ω' => g (waitLast (min (n + j) 2) ω') | 𝒢 n]) ω ≤ g n := by
  intro n hn ω
  have e := lookahead_det (μ := μ) (𝒢 := 𝒢) (fun _ => 2) 1 n ω
  simp only [waitLast] at e ⊢
  rw [e, sup'_range_two]
  interval_cases n <;> norm_num [g]

/-- After one round with window `1`, the improvement theorem applies, and the values are
`1, 3, 3`: optimal from date `1` on, not at date `0`. -/
example :
    (∀ n ≤ 2, μ[fun ω => g (stopNow n ω) | 𝒢 n] ≤ᵐ[μ]
        (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one
          (fun j => μ[fun ω => g (stopNow (min (n + j) 2) ω) | 𝒢 n]) ∧
      (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one
          (fun j => μ[fun ω => g (stopNow (min (n + j) 2) ω) | 𝒢 n]) ≤ᵐ[μ]
        μ[fun ω => g (stopFirst n ω) | 𝒢 n] ∧
      (fun _ => g n) ≤ᵐ[μ] μ[fun ω => g (stopFirst n ω) | 𝒢 n] ∧
      μ[fun ω => g (stopFirst n ω) | 𝒢 n] ≤ᵐ[μ]
        snellEnvelope 𝒢 μ (fun n (_ : Ω) => g n) 2 n) ∧
    μ[fun ω => g (stopFirst 0 ω) | 𝒢 0] = (fun _ => 1) ∧
    μ[fun ω => g (stopFirst 1 ω) | 𝒢 1] = (fun _ => 3) ∧
    snellEnvelope 𝒢 μ (fun n (_ : Ω) => g n) 2 0 = (fun _ => 3) := by
  refine ⟨stoppingRule_improvement (G := fun n (_ : Ω) => g n) hG hint 1 (τ := stopNow)
    (τ' := stopFirst) (fun _ => rfl) (fun n _ ω => Or.inl rfl)
    (fun n _ => measurableSet_det (fun m => m) n) (fun _ => rfl)
    (fun n hn ω => by simp only [stopFirst]; split_ifs <;> simp_all) improve_stopNow, ?_, ?_,
    snell_eq 0 (by norm_num)⟩
  · simp only [stopFirst, ↓reduceIte]
    rw [condExp_const (𝒢.le 0)]
    rfl
  · simp only [stopFirst, one_ne_zero, ↓reduceIte]
    rw [condExp_const (𝒢.le 1)]
    rfl

/-- The rounds with window `1`: the rule that stops at once, then the two improvements, then
the rule that waits for `2` for ever. -/
def rounds : ℕ → ℕ → Ω → ℕ
  | 0 => stopNow
  | 1 => stopFirst
  | _ => waitLast

/-- The iteration theorem applies: after two rounds the expected reward is the optimal value
`3`, and no stopping time does better. -/
example : ∫ ω, g (rounds 2 0 ω) ∂μ = ∫ ω, snellEnvelope 𝒢 μ (fun n (_ : Ω) => g n) 2 0 ω ∂μ ∧
    ∫ ω, g ((rounds : ℕ → ℕ → Ω → ℕ) 2 0 ω) ∂μ = 3 ∧
    ∀ σ : Ω → WithTop ℕ, IsStoppingTime 𝒢 σ → (∀ ω, σ ω ≤ 2) →
      ∫ ω, stoppedValue (fun n (_ : Ω) => g n) σ ω ∂μ ≤ ∫ ω, g (rounds 2 0 ω) ∂μ := by
  have hN : ∀ k (ω : Ω), rounds k 2 ω = 2 := fun k ω => by
    rcases k with _ | _ | k <;> rfl
  have hc : ∀ k, ∀ n < 2, ∀ ω : Ω, rounds k n ω = n ∨ rounds k n ω = rounds k (n + 1) ω := by
    intro k n hn ω
    rcases k with _ | _ | k
    · exact Or.inl rfl
    · interval_cases n <;> simp [rounds, stopFirst]
    · exact Or.inr rfl
  have himp : ∀ k, ∀ n < 2, ∀ ω : Ω, rounds (k + 1) n ω = n ↔
      (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one
        (fun j => μ[fun ω' => g (rounds k (min (n + j) 2) ω') | 𝒢 n]) ω ≤ g n := by
    intro k
    rcases k with _ | _ | k
    · exact improve_stopNow
    · exact improve_stopFirst
    · exact improve_waitLast
  obtain ⟨-, h2, h3⟩ := stoppingRule_iteration (G := fun n (_ : Ω) => g n) (N := 2) hG hint
    (fun _ => 1) (fun _ => le_rfl) hN hc (fun n _ => measurableSet_det (fun m => m) n) himp
  refine ⟨h2, ?_, h3⟩
  simp [rounds, waitLast, g]

/-- With window `2`, one round from the rule that stops at once gives the rule that waits
for `2`, which is optimal. -/
example : ∀ n < 2, ∀ ω : Ω, waitLast n ω = n ↔
    (Finset.range (2 + 1)).sup' Finset.nonempty_range_add_one
      (fun j => μ[fun ω' => g (stopNow (min (n + j) 2) ω') | 𝒢 n]) ω ≤ g n := by
  intro n hn ω
  have e := lookahead_det (μ := μ) (𝒢 := 𝒢) (fun m => m) 2 n ω
  simp only [stopNow] at e ⊢
  rw [e, sup'_range_three]
  interval_cases n <;> norm_num [waitLast, g]

end MathlibExtTest.Probability.OptimalStopping.PolicyIteration
