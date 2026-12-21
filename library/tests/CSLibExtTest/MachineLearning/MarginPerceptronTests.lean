/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MarginPerceptron
public meta import CSLibExt.MachineLearning.MarginPerceptron
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the margin perceptron

* With threshold `0` the margin perceptron is the perceptron, and item 1 of
  `marginRun_snd_mul_sq_le` gives Novikoff's bound `mistakes_mul_sq_le`.
* Executed fixture: two examples in `ℚ²`, both positive, separated by `u = (1, 1)` with margin `1`.
  The perceptron stops after `2` updates. The margin perceptron with threshold `1` makes `4`
  updates in two passes and reaches the weights `(2, 2)`, which have margin `2 > 1` on both
  examples; a third pass leaves them unchanged. The bound allows
  `(u ⬝ᵥ u) (R ^ 2 + 2 β) / γ ^ 2 = 6` updates. The check throws otherwise.
* A closed check instantiates the theorem on these examples.
-/

set_option autoImplicit false

namespace Cslib.MachineLearning.Perceptron

open Matrix

-- With threshold `0` the margin perceptron is the perceptron.
example : (marginRun (0 : ℚ) : (Fin 2 → ℚ) → ℕ → List ((Fin 2 → ℚ) × Bool) → (Fin 2 → ℚ) × ℕ) =
    run := rfl

-- With threshold `0`, item 1 is Novikoff's bound `mistakes_mul_sq_le`.
example {ι K : Type*} [Fintype ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {u : ι → K} {γ R : K} (xs : List ((ι → K) × Bool))
    (hsep : ∀ e ∈ xs, γ ≤ sign e.2 * (u ⬝ᵥ e.1)) (hR : ∀ e ∈ xs, e.1 ⬝ᵥ e.1 ≤ R ^ 2)
    (hγ : 0 < γ) : ((run 0 0 xs).2 : K) * γ ^ 2 ≤ (u ⬝ᵥ u) * R ^ 2 := by
  have h := (marginRun_snd_mul_sq_le (β := (0 : K)) xs hsep hR hγ le_rfl).1
  rw [mul_zero, add_zero] at h
  exact h

/-- Two positive examples on the coordinate axes of `ℚ²`. -/
private def axes : List ((Fin 2 → ℚ) × Bool) := [(![1, 0], true), (![0, 1], true)]

-- The fixture: update counts and weights of both perceptrons.
#eval do
  let show2 (w : Fin 2 → ℚ) : String := s!"({w 0}, {w 1})"
  let p := run 0 0 (axes ++ axes)
  unless p.1 0 = 1 ∧ p.1 1 = 1 ∧ p.2 = 2 do
    throw (IO.userError s!"perceptron: {show2 p.1}, {p.2} updates")
  let r := marginRun (1 : ℚ) 0 0 (axes ++ axes)
  unless r.1 0 = 2 ∧ r.1 1 = 2 ∧ r.2 = 4 do
    throw (IO.userError s!"margin perceptron: {show2 r.1}, {r.2} updates")
  unless axes.all fun e => 1 < (sign e.2 : ℚ) * (r.1 ⬝ᵥ e.1) do
    throw (IO.userError "margin perceptron: margin at most 1")
  let r3 := marginRun (1 : ℚ) r.1 0 axes
  unless r3.1 0 = 2 ∧ r3.1 1 = 2 ∧ r3.2 = 0 do
    throw (IO.userError s!"third pass: {show2 r3.1}, {r3.2} updates")
  IO.println s!"perceptron: {show2 p.1} after {p.2} updates; margin perceptron (β = 1): \
    {show2 r.1} after {r.2} updates, unchanged by a third pass; bound 6"

-- The theorem on these examples, with `u = (1, 1)`, `γ = 1`, `R = 1` and `β = 1`.
example : ((marginRun (1 : ℚ) 0 0 axes).2 : ℚ) * 1 ^ 2 ≤
    (![1, 1] ⬝ᵥ ![1, 1]) * (1 ^ 2 + 2 * 1) := by
  refine (marginRun_snd_mul_sq_le (u := ![1, 1]) (γ := 1) (R := 1) axes ?_ ?_ one_pos
    zero_le_one).1 <;>
  · intro e he
    simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num [sign, dotProduct, Fin.sum_univ_two]

end Cslib.MachineLearning.Perceptron
