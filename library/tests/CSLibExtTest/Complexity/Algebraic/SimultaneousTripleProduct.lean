/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SimultaneousTripleProduct

/-!
# Tests for the simultaneous triple product property

Families with the property, one of them with two members, a family without it, the bound `3` that
the trivial construction yields, and the barrier for groups of exponent two.
-/

namespace CSLibExtTest.Complexity.Algebraic.SimultaneousTripleProduct

open Finset Cslib.Complexity.Algebraic.SimultaneousTripleProduct
open MathlibExt.Combinatorics.TricoloredSumFree

/-- The nonzero elements of the first, second and third coordinate axis of `(ZMod 3) ^ 3`. -/
private def axis : Fin 3 → Finset (ZMod 3 × ZMod 3 × ZMod 3) :=
  ![{(1, 0, 0), (2, 0, 0)}, {(0, 1, 0), (0, 2, 0)}, {(0, 0, 1), (0, 0, 2)}]

-- Two triples in `(ZMod 3) ^ 3`: the three axes without `0`, and the same axes rotated.
example : SimultaneousTripleProductProperty ![axis 0, axis 1] ![axis 1, axis 2]
    ![axis 2, axis 0] := by
  have key : ∀ i j k : Fin 2, ∀ t ∈ ![axis 0, axis 1] i ×ˢ ![axis 0, axis 1] j ×ˢ
      ![axis 1, axis 2] j ×ˢ ![axis 1, axis 2] k ×ˢ ![axis 2, axis 0] k ×ˢ ![axis 2, axis 0] i,
      t.1 - t.2.1 + (t.2.2.1 - t.2.2.2.1) + (t.2.2.2.2.1 - t.2.2.2.2.2) = 0 →
        i = j ∧ j = k ∧ t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2.1 ∧ t.2.2.2.2.1 = t.2.2.2.2.2 := by
    decide +kernel
  intro i j k a ha a' ha' b hb b' hb' c hc c' hc'
  exact key i j k (a, a', b, b', c, c') (by
    simp only [mem_product]
    exact ⟨ha, ha', hb, hb', hc, hc'⟩)

-- Repeating a triple breaks the property.
example : ¬ SimultaneousTripleProductProperty ![axis 0, axis 0] ![axis 1, axis 1]
    ![axis 2, axis 2] := fun h =>
  absurd (h 0 1 1 (1, 0, 0) (by decide) (1, 0, 0) (by decide) (0, 1, 0) (by decide) (0, 1, 0)
    (by decide) (0, 0, 1) (by decide) (0, 0, 1) (by decide) (by decide)).1 (by decide)

-- The trivial construction `H, {0}, {0}` yields `ω ≤ 3`.
example : YieldsExponentBound (fun _ : Unit => (univ : Finset (ZMod 5))) (fun _ => {0})
    (fun _ => {0}) 3 := by
  intro w _ h
  simp only [card_univ, ZMod.card, card_singleton, mul_one, univ_unique, sum_singleton,
    Nat.card_eq_fintype_card] at h
  by_contra! hw
  have h1 : (5 : ℝ) ^ (1 : ℝ) < (5 : ℝ) ^ (w / 3) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_one] at h1
  push_cast at h
  linarith

-- If the inequality holds for `ω`, a construction that yields `ω ≤ τ` proves `ω ≤ τ`.
example {H ι : Type} [Fintype ι] {A B C : ι → Finset H} {τ ω : ℝ} (hω : 2 ≤ ω)
    (hineq : ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (ω / 3) ≤ Nat.card H)
    (h : YieldsExponentBound A B C τ) : ω ≤ τ :=
  h ω hω hineq

-- In groups of exponent at most two, no construction yields a bound below `2.028`.
example {H ι : Type} [AddCommGroup H] [Finite H] [Fintype ι] (hH : AddMonoid.exponent H ≤ 2)
    {A B C : ι → Finset H} (h : SimultaneousTripleProductProperty A B C) {τ : ℝ}
    (hτ : YieldsExponentBound A B C τ) : 2.028 ≤ τ := by
  have h1 := hτ.two_add_le hH h
  have h2 := sumFreeConstant_mem_Ico.1
  push_cast at h1
  linarith

end CSLibExtTest.Complexity.Algebraic.SimultaneousTripleProduct
