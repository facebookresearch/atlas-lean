/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring
import MathlibExt.FieldTheory.Finite.LinearTranslatorIterate

/-!
# Tests for iterates of a map moving along a linear translator

The iterates of `x ↦ x + x` on `ℚ` (parameter `b = 1`, through the closed form for `b ≠ 0`), of a
map built from a constant function (parameter `b = 0`, through the closed form for `b = 0`), and
of the map `x ↦ x + Tr(x) • γ` on `GaloisField p n` for a prime `p` and any `n` (the field with
`p ^ n` elements when `n ≠ 0`), where `Tr` is the trace to `ZMod p` and `γ` is any element.
-/

open Finset MathlibExt.FieldTheory

/-- On `ℚ`, with `f = id`, `γ = 1` and parameter `b = 1`, the closed form gives
`(x ↦ x + x)^[k] x = 2 ^ k * x`. -/
example (k : ℕ) (x : ℚ) : (fun y : ℚ => y + y • (1 : ℚ))^[k] x = 2 ^ k * x := by
  obtain ⟨h1, -, h3⟩ := linearTranslator_iterate_eq (K := ℚ) (E := ℚ) id 1 1
    (fun _ _ => by simp) k x
  refine h1.trans ?_
  rw [h3 one_ne_zero]
  simp only [id, smul_eq_mul, mul_one]
  ring

/-- For a constant function `c` the parameter is `b = 0`, so the closed form gives
`T^[k] x = x + (k * c) • γ` for `T x = x + c • γ`. -/
example {K E : Type} [Field K] [Field E] [Algebra K E] (c : K) (γ x : E) (k : ℕ) :
    (fun y : E => y + c • γ)^[k] x = x + ((k : K) * c) • γ := by
  obtain ⟨h1, h2, -⟩ := linearTranslator_iterate_eq (fun _ : E => c) γ 0 (fun _ _ => by simp) k x
  rw [h1, h2 rfl]

/-- For a prime `p`, any `n` and any `γ` in `GaloisField p n` (the field with `p ^ n` elements
when `n ≠ 0`), with `f` the trace `Tr` to `ZMod p` and parameter `Tr γ`, the `k`-th iterate of
`x ↦ x + Tr(x) • γ` is `x ↦ x + ((∑ j < k, (1 + Tr γ) ^ j) * Tr x) • γ`. -/
example (p n : ℕ) [Fact p.Prime] (γ x : GaloisField p n) (k : ℕ) :
    (fun y => y + Algebra.trace (ZMod p) (GaloisField p n) y • γ)^[k] x =
      x + ((∑ j ∈ range k, (1 + Algebra.trace (ZMod p) (GaloisField p n) γ) ^ j) *
        Algebra.trace (ZMod p) (GaloisField p n) x) • γ :=
  (linearTranslator_iterate_eq _ γ _
    (fun _ _ => by simp [map_add, map_smul, smul_eq_mul]) k x).1
