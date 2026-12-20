/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Monotone.Basic

/-!
# Widening and narrowing in abstract interpretation

`IsWidening` and `IsNarrowing` test binary operations on a partial order, without assuming
that joins or meets exist. The chain conditions take the output sequence by its recursion
equations so that they apply directly to a sequence defined elsewhere.
-/

@[expose] public section

namespace Cslib.AbstractInterpretation

variable {α : Type*} [PartialOrder α]

/-- A widening on a partial order returns a common upper bound for every pair of inputs.
For each nondecreasing sequence `x : ℕ → α`, start with `y 0 = x 0` and set
`y (n + 1) = widen (y n) (x (n + 1))`. The output `y` must fail to be strictly increasing.

Source: [P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing
Approaches to Abstract Interpretation* (PLILP 1992, §4, (6)–(8))][cousot1992comparing]. -/
def IsWidening (widen : α → α → α) : Prop :=
  (∀ a b, a ≤ widen a b ∧ b ≤ widen a b) ∧
    ∀ x : ℕ → α, Monotone x → ∀ y : ℕ → α, y 0 = x 0 →
      (∀ n, y (n + 1) = widen (y n) (x (n + 1))) → ¬ StrictMono y

/-- A narrowing on a partial order returns a value in the interval from `b` to `a` when
`b ≤ a`. For each nonincreasing sequence `x : ℕ → α`, start with `y 0 = x 0` and set
`y (n + 1) = narrow (y n) (x (n + 1))`. The output `y` must fail to be strictly decreasing.

Source: [P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing
Approaches to Abstract Interpretation* (PLILP 1992, §4, (10)–(11))][cousot1992comparing]. -/
def IsNarrowing (narrow : α → α → α) : Prop :=
  (∀ a b, b ≤ a → b ≤ narrow a b ∧ narrow a b ≤ a) ∧
    ∀ x : ℕ → α, Antitone x → ∀ y : ℕ → α, y 0 = x 0 →
      (∀ n, y (n + 1) = narrow (y n) (x (n + 1))) → ¬ StrictAnti y

end Cslib.AbstractInterpretation
