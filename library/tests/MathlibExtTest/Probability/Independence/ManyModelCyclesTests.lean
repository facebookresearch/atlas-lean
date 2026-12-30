/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Independence.ManyModelCycles
import Mathlib.Tactic

/-!
# Tests for cycles of win rates among many independent models

* Four models with the chain laws: every win rate of the cycle is $2/3$.
* Six models with the chain laws: every win rate of the cycle is $\sqrt 2/2$.
* Two models with the chain laws: both win rates are $1/2$.
* Every chain value is smaller than $3/4$.
* For every $c < 3/4$ some chain value is larger than $c$.
* Two models with independent measurable scores: one of the two win rates is at most $3/4$.

The last example assumes measurable independent scores on a probability space; every other
hypothesis is proved.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.ManyModelCycles Real Filter Topology

example (i : Fin 4) :
    (Measure.pi fun k : Fin 4 ↦ ENNReal.ofReal (chainProb 2 k) • Measure.dirac true +
      ENNReal.ofReal (1 - chainProb 2 k) • Measure.dirac false).real
      {ω | (fun (k : Fin 4) (ω : Fin 4 → Bool) ↦
          if k = 0 then (0 : ℝ) else if ω k then -((k : ℕ) : ℝ) else 2 + 2 - (k : ℕ)) (i + 1) ω <
        (fun (k : Fin 4) (ω : Fin 4 → Bool) ↦
          if k = 0 then (0 : ℝ) else if ω k then -((k : ℕ) : ℝ) else 2 + 2 - (k : ℕ)) i ω} =
      2 / 3 := by
  obtain ⟨-, -, h⟩ := winRate_eq_chainValue 2 _ _ (fun k ↦ rfl) (fun k ω ↦ by push_cast; rfl)
  rw [h i, chainValue_values.2.1]

example (i : Fin 6) :
    (Measure.pi fun k : Fin 6 ↦ ENNReal.ofReal (chainProb 4 k) • Measure.dirac true +
      ENNReal.ofReal (1 - chainProb 4 k) • Measure.dirac false).real
      {ω | (fun (k : Fin 6) (ω : Fin 6 → Bool) ↦
          if k = 0 then (0 : ℝ) else if ω k then -((k : ℕ) : ℝ) else 4 + 2 - (k : ℕ)) (i + 1) ω <
        (fun (k : Fin 6) (ω : Fin 6 → Bool) ↦
          if k = 0 then (0 : ℝ) else if ω k then -((k : ℕ) : ℝ) else 4 + 2 - (k : ℕ)) i ω} =
      √2 / 2 := by
  obtain ⟨-, -, h⟩ := winRate_eq_chainValue 4 _ _ (fun k ↦ rfl) (fun k ω ↦ by push_cast; rfl)
  rw [h i, chainValue_values.2.2]

example (i : Fin 2) :
    (Measure.pi fun k : Fin 2 ↦ ENNReal.ofReal (chainProb 0 k) • Measure.dirac true +
      ENNReal.ofReal (1 - chainProb 0 k) • Measure.dirac false).real
      {ω | (fun (k : Fin 2) (ω : Fin 2 → Bool) ↦
          if k = 0 then (0 : ℝ) else if ω k then -((k : ℕ) : ℝ) else 0 + 2 - (k : ℕ)) (i + 1) ω <
        (fun (k : Fin 2) (ω : Fin 2 → Bool) ↦
          if k = 0 then (0 : ℝ) else if ω k then -((k : ℕ) : ℝ) else 0 + 2 - (k : ℕ)) i ω} =
      1 / 2 := by
  obtain ⟨-, -, h⟩ := winRate_eq_chainValue 0 _ _ (fun k ↦ rfl) (fun k ω ↦ by push_cast; rfl)
  rw [h i, chainValue_values.1]

example (n : ℕ) : chainValue n < 3 / 4 := by
  obtain ⟨hmono, hlim⟩ := chainValue_strictMono_tendsto
  have hle : chainValue (n + 1) ≤ 3 / 4 :=
    hmono.monotone.ge_of_tendsto hlim (n + 1)
  exact lt_of_lt_of_le (hmono (Nat.lt_succ_self n)) hle

example {c : ℝ} (hc : c < 3 / 4) : ∃ n, c < chainValue n :=
  (chainValue_strictMono_tendsto.2.eventually (lt_mem_nhds hc)).exists

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin 2 → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : ∀ i, IndepFun (X i) (X (i + 1)) P) :
    ∃ i, P.real {ω | X (i + 1) ω < X i ω} ≤ 3 / 4 :=
  exists_winRate_le_three_quarters X hX hind
