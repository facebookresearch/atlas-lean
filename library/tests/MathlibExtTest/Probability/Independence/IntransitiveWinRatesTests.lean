/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Independence.IntransitiveWinRates
import Mathlib.Tactic

/-!
# Tests for cycles of win rates

* Two models asked the same random question: one of them beats the other with probability at most
  $1/2$.
* Three equally likely questions with the scores $k - i$ modulo $3$: each of the three win rates of
  the cycle is $2/3$.
* The value $(\sqrt 5 - 1)/2$ is smaller than $2/3$.
* The three two-point laws: the smallest of the three win rates is $(\sqrt 5 - 1)/2$.
* The scores $k$, $k - 1$ and $k - 2$ modulo $3$ of three models on three equally likely questions
  are not independent in pairs.

The first example assumes measurable scores on a probability space; every other hypothesis is
proved.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.IntransitiveWinRates

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin 2 → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    ∃ i, P.real {ω | X (i + 1) ω < X i ω} ≤ 1 / 2 := by
  obtain ⟨i, hi⟩ := exists_winRate_le_of_shared (P := P) (n := 0) X hX
  exact ⟨i, by norm_num at hi; linarith⟩

example (i : Fin 3) :
    (uniformOn (Set.univ : Set (Fin 3))).real
      {k | (((k - (i + 1) : Fin 3) : ℕ) : ℝ) < (((k - i : Fin 3) : ℕ) : ℝ)} = 2 / 3 := by
  rw [winRate_eq_of_latin_square 1 i]
  norm_num

example : (√5 - 1) / 2 < (2 : ℝ) / 3 := by
  have : √5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

example (μ : Measure Bool) (X Y Z : (Fin 3 → Bool) → ℝ)
    (hμ : μ = ENNReal.ofReal ((√5 - 1) / 2) • Measure.dirac true +
      ENNReal.ofReal ((3 - √5) / 2) • Measure.dirac false)
    (hX : X = fun ω ↦ if ω 0 then 1 else -2) (hY : Y = fun _ ↦ 0)
    (hZ : Z = fun ω ↦ if ω 2 then -1 else 2) :
    min ((Measure.pi fun _ : Fin 3 ↦ μ).real {ω | Y ω < X ω})
      (min ((Measure.pi fun _ : Fin 3 ↦ μ).real {ω | Z ω < Y ω})
        ((Measure.pi fun _ : Fin 3 ↦ μ).real {ω | X ω < Z ω})) = (√5 - 1) / 2 := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := winRate_eq_of_two_point_laws μ X Y Z hμ hX hY hZ
  rw [h₁, h₂, h₃, min_self, min_self]

example :
    ¬ (IndepFun (fun k : Fin 3 ↦ (((k - 0 : Fin 3) : ℕ) : ℝ))
        (fun k : Fin 3 ↦ (((k - 1 : Fin 3) : ℕ) : ℝ)) (uniformOn Set.univ) ∧
      IndepFun (fun k : Fin 3 ↦ (((k - 1 : Fin 3) : ℕ) : ℝ))
        (fun k : Fin 3 ↦ (((k - (1 + 1) : Fin 3) : ℕ) : ℝ)) (uniformOn Set.univ) ∧
      IndepFun (fun k : Fin 3 ↦ (((k - 0 : Fin 3) : ℕ) : ℝ))
        (fun k : Fin 3 ↦ (((k - (1 + 1) : Fin 3) : ℕ) : ℝ)) (uniformOn Set.univ)) := by
  rintro ⟨hXY, hYZ, hXZ⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 3))) :=
    isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ
  have h := min_winRate_le_of_indepFun (measurable_of_countable _) (measurable_of_countable _)
    (measurable_of_countable _) hXY hYZ hXZ
  have h₀ := winRate_eq_of_latin_square 1 0
  rw [zero_add] at h₀
  have h₁ := winRate_eq_of_latin_square 1 1
  have h₂ := winRate_eq_of_latin_square 1 (1 + 1)
  have e : ((1 + 1 : Fin (1 + 2)) + 1) = 0 := by decide
  rw [e] at h₂
  rw [h₀, h₁, h₂, min_self, min_self] at h
  have : √5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  norm_num at h
  linarith
