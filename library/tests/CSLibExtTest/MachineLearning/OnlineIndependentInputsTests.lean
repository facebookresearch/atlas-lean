/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OnlineIndependentInputs
import Mathlib.Tactic

/-!
# Tests for online classification with independent inputs

* A class with one function: the learner's expected number of mistakes is at most that of the
  function plus `R(x)`.
* `K = 0`: the bound on the mean of `R` is `1`.
* The thresholds with rational `c` on the line: with independent inputs the learner of the first
  theorem has regret at most `R(x)`, and as `R` is integrable, Markov's inequality bounds the
  probability that `R(x) ≥ s` by `(1 + (1 + √2) √(2^K K log 2 / 2) + K (K + 3) + K) / s` for
  `s > 0`; against adversarial inputs every learner has regret at least `n/2`.
-/

open MeasureTheory Cslib.MachineLearning.OnlineClassification

namespace CSLibExtTest.MachineLearning.OnlineIndependentInputs

variable {X : Type*}

/-- A class with a single function shatters only the empty set. -/
theorem singleton_vc (h₀ : X → Bool) :
    Cslib.MachineLearning.PACLearning.HasFiniteVCDim ({h₀} : Set (X → Bool)) ∧
      Cslib.MachineLearning.PACLearning.vcDim ({h₀} : Set (X → Bool)) ≤ 0 := by
  have key : ∀ W : Finset X,
      Cslib.MachineLearning.PACLearning.SetShatters ({h₀} : Set (X → Bool)) ↑W → W.card ≤ 0 := by
    intro W hW
    have hW0 : W = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
      obtain ⟨c, hc, h1⟩ := hW ∅ (Set.empty_subset _)
      obtain ⟨c', hc', h2⟩ := hW ↑W le_rfl
      rw [Set.mem_singleton_iff] at hc hc'
      rw [hc] at h1
      rw [hc'] at h2
      have : a ∈ h₀ ⁻¹' {true} ∩ ↑W := by rw [h2]; exact ha
      rw [h1] at this
      exact this
    simp [hW0]
  refine ⟨Cslib.MachineLearning.PACLearning.hasFiniteVCDim_iff.2 ⟨0, key⟩, ?_⟩
  unfold Cslib.MachineLearning.PACLearning.vcDim
  refine csSup_le ⟨0, ∅, Finset.card_empty, fun W' hW' => ⟨h₀, rfl, ?_⟩⟩ ?_
  · have : W' = ∅ := Set.subset_empty_iff.1 (by simpa using hW')
    simp [this]
  · rintro n ⟨W, rfl, hW⟩
    exact key W hW

variable [MeasurableSpace X]

/-- **One function.** For a class with a single measurable function `h₀`, the learner's expected
number of mistakes over the first `n` rounds is at most the number of mistakes of `h₀` plus
`R(x)`. -/
example (h₀ : X → Bool) (hm : Measurable h₀) (K : ℕ) :
    ∃ A : List (X × Bool) → X → unitInterval, ∃ R : (Fin (2 ^ K) → X) → ℝ,
      ∀ (x : Fin (2 ^ K) → X) (y : Fin (2 ^ K) → Bool) (n : ℕ) (hn : n ≤ 2 ^ K),
        expectedMistakes A
            (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) ≤
          mistakes (fun _ => h₀)
            (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) + R x := by
  obtain ⟨A, hA⟩ := exists_learner_regret_le (Set.countable_singleton h₀)
    (Set.singleton_nonempty h₀) (fun h hh => by rw [Set.mem_singleton_iff.1 hh]; exact hm)
    (singleton_vc h₀).1 (singleton_vc h₀).2
  obtain ⟨R, -, -, hR, -⟩ := hA K
  refine ⟨A, R, fun x y n hn => ?_⟩
  have h1 := hR x y n hn
  have h2 := sub_mistakes_le_regret A
    (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t)))
    (Set.mem_singleton h₀)
  linarith

/-- **`K = 0`.** With `2^0 = 1` round, the bound on the mean of `R` is `1`. -/
example (V : ℕ) :
    (1 : ℝ) + (1 + √2) * √(2 ^ 0 * V * (0 : ℕ) * Real.log 2 / 2) + V * (0 : ℕ) * ((0 : ℕ) + 3) +
      (0 : ℕ) = 1 := by
  simp

/-- The thresholds with rational `c` are measurable. -/
theorem measurable_threshold : ∀ h ∈ thresholds, Measurable h := by
  rintro h ⟨c, rfl⟩
  refine measurable_to_bool ?_
  have : (fun x : ℝ => decide ((c : ℝ) ≤ x)) ⁻¹' {true} = Set.Ici (c : ℝ) := by
    ext x
    simp
  rw [this]
  exact measurableSet_Ici

/-- **Thresholds.** With independent inputs, the thresholds with rational `c` on the line are
learned with regret at most `R(x)` at every horizon, for every labeling. Since `R` is integrable
and its mean is at most `B = 1 + (1 + √2) √(2^K K log 2 / 2) + K (K + 3) + K`, Markov's
inequality gives `s P(R ≥ s) ≤ B` for every `s`: for `s > 0`, with probability at least
`1 - B / s` over the inputs, the regret is at most `s` at every horizon and for every labeling.
Against adversarial inputs, every learner has regret at least `n/2` on some sequence of `n`
examples labeled by a threshold. -/
example (K : ℕ) :
    (∃ A : List (ℝ × Bool) → ℝ → unitInterval, ∃ R : (Fin (2 ^ K) → ℝ) → ℝ,
      (∀ (x : Fin (2 ^ K) → ℝ) (y : Fin (2 ^ K) → Bool) (n : ℕ) (hn : n ≤ 2 ^ K),
        regret A thresholds
          (List.ofFn fun t : Fin n => (x (Fin.castLE hn t), y (Fin.castLE hn t))) ≤ R x) ∧
      ∀ (D : Measure ℝ) [IsProbabilityMeasure D] (s : ℝ),
        s * (Measure.pi fun _ : Fin (2 ^ K) => D).real {x | s ≤ R x} ≤
          1 + (1 + √2) * √(2 ^ K * (1 : ℕ) * K * Real.log 2 / 2) + (1 : ℕ) * K * (K + 3) + K) ∧
    ∀ (A : List (ℝ × Bool) → ℝ → unitInterval) (n : ℕ), ∃ S : List (ℝ × Bool),
      S.length = n ∧ (n : ℝ) / 2 ≤ regret A thresholds S := by
  obtain ⟨hfin, hvc, hlow⟩ := thresholds_regret_ge
  refine ⟨?_, fun A n => ?_⟩
  · obtain ⟨A, hA⟩ := exists_learner_regret_le (Set.countable_range _) (Set.range_nonempty _)
      measurable_threshold hfin hvc
    obtain ⟨R, -, hR0, hR, hint⟩ := hA K
    exact ⟨A, R, hR, fun D _ s => (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall hR0) (hint D).1 s).trans (hint D).2⟩
  · obtain ⟨S, hS, -, hreg⟩ := hlow A n
    exact ⟨S, hS, hreg⟩

end CSLibExtTest.MachineLearning.OnlineIndependentInputs
