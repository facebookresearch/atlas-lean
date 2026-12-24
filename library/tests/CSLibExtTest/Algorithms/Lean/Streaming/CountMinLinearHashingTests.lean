/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Streaming.CountMinLinearHashing
import Mathlib.Tactic.NormNum

/-!
# Count-Min with binary linear hashing: small cases

One-bit items hashed by $1 \times 1$ matrices over the field with two elements: the zero matrix
sends both items to bucket $0$, and the identity separates them. The examples evaluate the
estimate of a short stream for both seeds, add the counters of two streams, and instantiate the
theorem's count of seeds and its tail bound, with $2 \le 2^m \varepsilon$ and without.
-/

open Cslib.Algorithms.Lean.CountMin MathlibExt.Complexity.AffineHash Matrix

/-- The hash of the module, for one-bit items and one-bit buckets. -/
private def h₁ (A : Matrix (Fin 1) (Fin 1) (ZMod 2)) (x : Bits 1) : Fin (2 ^ 1) :=
  finFunctionFinEquiv (A *ᵥ x)

private def x₀ : Bits 1 := fun _ => 0

private def x₁ : Bits 1 := fun _ => 1

/-- Item `x₁` with weight `3`, then item `x₀` with weight `2`. -/
private def s : List (Bits 1 × ℕ) := [(x₁, 3), (x₀, 2)]

example : weightedFreq s x₀ = 2 ∧ weightedFreq s x₁ = 3 := by decide

/-- The zero matrix collides the two items, so the estimate of `x₀` is the whole weight `5`. -/
example : seededEstimate (by decide : 0 < 1) h₁ (fun _ => 0) (weightedFreq s) x₀ = 5 := by
  decide +kernel

/-- The identity separates the two items, so the estimate of `x₀` is its frequency `2`. -/
example : seededEstimate (by decide : 0 < 1) h₁ (fun _ => 1) (weightedFreq s) x₀ = 2 := by
  decide +kernel

/-- Of the two matrices, exactly one, the zero matrix, collides `x₀` and `x₁`: the collision
probability is `1/2 = 2⁻¹`. -/
example :
    (Finset.univ.filter fun A : Matrix (Fin 1) (Fin 1) (ZMod 2) => h₁ A x₀ = h₁ A x₁).card = 1 ∧
      Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) = 2 := by
  decide +kernel

/-- The counters of a concatenation add, here for the zero matrix at bucket `0`. -/
example : counter (weightedFreq (s ++ [(x₀, 4)])) (fun y => (h₁ 0 y).val) 0 = 5 + 4 := by
  decide +kernel

/-- Two rows of $1 \times 2$ matrices: $2^{1 \cdot 2 \cdot 2} = 16$ seeds. -/
example : Fintype.card (Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2)) = 16 := by
  rw [(countMin_binaryLinearHashing 2 1 2 (by decide)).1]
  norm_num

/-- With $2^2$ buckets per row and $\varepsilon = 1/2$, three rows overestimate by more than half
the total weight on at most an eighth of the seeds. -/
example (t : List (Bits 3 × ℕ)) (x : Bits 3) :
    ((Finset.univ.filter fun seeds : Fin 3 → Matrix (Fin 2) (Fin 3) (ZMod 2) =>
        (weightedFreq t x : ℝ) + 1 / 2 * (∑ y, weightedFreq t y : ℕ) <
          (seededEstimate (by decide : 0 < 3) (fun A y => finFunctionFinEquiv (A *ᵥ y))
            seeds (weightedFreq t) x : ℝ)).card : ℝ) /
        Fintype.card (Fin 3 → Matrix (Fin 2) (Fin 3) (ZMod 2)) ≤ 1 / 2 ^ 3 :=
  ((countMin_binaryLinearHashing 3 2 3 (by decide)).2.2 t x).2.2.1 (1 / 2) (by norm_num)

/-- Below the threshold $2 \le 2^m \varepsilon$: with $2$ buckets per row and
$\varepsilon = 2/3$, so that $2^1 \varepsilon = 4/3$, two rows overestimate by more than two thirds
of the total weight on at most $(3/4)^2 = 9/16$ of the seeds. -/
example (t : List (Bits 2 × ℕ)) (x : Bits 2) :
    ((Finset.univ.filter fun seeds : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2) =>
        (weightedFreq t x : ℝ) + 2 / 3 * (∑ y, weightedFreq t y : ℕ) <
          (seededEstimate (by decide : 0 < 2) (fun A y => finFunctionFinEquiv (A *ᵥ y))
            seeds (weightedFreq t) x : ℝ)).card : ℝ) /
        Fintype.card (Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2)) ≤ 9 / 16 :=
  le_trans (((countMin_binaryLinearHashing 2 1 2 (by decide)).2.2 t x).2.1 (2 / 3) (by norm_num))
    (by norm_num)
