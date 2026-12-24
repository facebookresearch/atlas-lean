/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.BitSampling
import Mathlib.Tactic.NormNum

/-!
# Tests for bit sampling

The collision law is checked on Boolean words of length 3 at Hamming distance 1, and on words
over the infinite alphabet `ℕ`. The sensitivity is applied with `r₁` and `r₂` equal to the
distance of the pair, so that both inclusive thresholds are used at equality.
-/

open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open MeasureTheory ProbabilityTheory

private def u : Fin 3 → Bool := ![true, false, true]
private def v : Fin 3 → Bool := ![true, true, true]

private theorem hammingDist_u_v : hammingDist u v = 1 := by decide

-- Two Boolean words that differ in one of three positions collide with probability `2 / 3`.
example : (uniformOn (Set.univ : Set (Fin 3)) {i | u i = v i}).toReal = 2 / 3 := by
  rw [(isLocalitySensitive_bitSampling (α := Bool) (n := 3)).1 u v, hammingDist_u_v]
  norm_num

-- The collision law needs no finiteness of the alphabet.
example (x y : Fin 5 → ℕ) :
    (uniformOn (Set.univ : Set (Fin 5)) {i | x i = y i}).toReal =
      1 - (hammingDist x y : ℝ) / 5 := by
  exact_mod_cast (isLocalitySensitive_bitSampling (α := ℕ) (n := 5)).1 x y

-- A pair at distance exactly `r₁` meets the lower bound `1 - r₁ / n`.
example : 2 / 3 ≤ (uniformOn (Set.univ : Set (Fin 3)) {i | u i = v i}).toReal := by
  have h := (isLocalitySensitive_iff _ _ _ _ _ _ _).mp
    ((isLocalitySensitive_bitSampling (α := Bool) (n := 3)).2 (r₁ := 1) (r₂ := 2) one_lt_two)
  have := h.2.2.1 u v (by simp [hammingDist_u_v])
  norm_num at this
  exact this

-- A pair at distance exactly `r₂` meets the upper bound `1 - r₂ / n`.
example : (uniformOn (Set.univ : Set (Fin 3)) {i | u i = v i}).toReal ≤ 2 / 3 := by
  have h := (isLocalitySensitive_iff _ _ _ _ _ _ _).mp
    ((isLocalitySensitive_bitSampling (α := Bool) (n := 3)).2 (r₁ := 0) (r₂ := 1) one_pos)
  have := h.2.2.2 u v (by simp [hammingDist_u_v])
  norm_num at this
  exact this
