/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.LukasiewiczNetworks
import Mathlib.Tactic.NormNum

/-! # Tests for Łukasiewicz operations on multivalued networks -/

open Domains.Biology.Dynamics.LukasiewiczNetworks

namespace DomainsTest.Biology.Dynamics.LukasiewiczNetworks

open MVChain

-- Boolean levels: `0` is false and `1` is true.
private def bFalse : MVChain 1 := ⟨0⟩
private def bTrue : MVChain 1 := ⟨1⟩

-- For `m = 1` the truncated product is AND and the truncated sum is OR.
example : bTrue * bTrue = bTrue ∧ bTrue * bFalse = bFalse ∧ bFalse * bFalse = bFalse := by
  decide

example : bTrue + bFalse = bTrue ∧ bFalse + bFalse = bFalse ∧ neg bTrue = bFalse := by
  decide

example : toBool (bFalse + bTrue) = true ∧ toBool (bFalse * bTrue) = false := by
  decide

-- Three levels `0, 1/2, 1` (numerators `0, 1, 2`).
private def half : MVChain 2 := ⟨1⟩
private def top2 : MVChain 2 := ⟨2⟩

example : half * half = 0 ∧ half + half = top2 ∧ neg half = half ∧ top2 * half = half := by
  decide

example : toRat half = 1 / 2 := by
  norm_num [toRat, half]

-- The closed form of a product of three levels `1/2, 1, 1/2`: `max 0 (2 - 2) = 0`.
example : toRat (∏ k : Fin 3, ![half, top2, half] k) = 0 := by
  rw [toRat_prod (by norm_num)]
  norm_num [Fin.sum_univ_three, toRat, half, top2]

-- Powers are iterated truncated products, with `x ^ 0 = 1`.
example : half ^ 0 = top2 ∧ half ^ 1 = half ∧ half ^ 2 = 0 := by
  decide

-- Four levels; a ⊙-neg function of two variables, `x₁² ⊙ ¬x₂ ⊙ 2/3`.
private def f₁ : (Fin 2 → MVChain 3) → MVChain 3 := odotNeg ![2, 0] ![0, 1] ⟨2⟩

example : f₁ ![⟨3⟩, ⟨0⟩] = ⟨2⟩ ∧ f₁ ![⟨3⟩, ⟨1⟩] = ⟨1⟩ ∧ f₁ ![⟨2⟩, ⟨0⟩] = 0 := by
  decide

example : IsOdotNeg f₁ := ⟨_, _, _, rfl⟩

-- Exponents above the constant can be capped.
example : odotNeg ![7, 0] ![0, 4] (⟨2⟩ : MVChain 3) = odotNeg ![2, 0] ![0, 2] ⟨2⟩ := by
  rw [← odotNeg_min]
  congr 1 <;> decide

-- A common index in the two index sets gives the zero function.
example : odotNeg ![1] ![1] (⟨3⟩ : MVChain 3) ![⟨2⟩] = 0 := by
  decide

-- Sharpness for `m = 4` and `c = 3`: at `x = 3/4`, the exponents `2` and `3` differ.
example : ((⟨3⟩ : MVChain 4) ^ 2 * ⟨3⟩) = ⟨1⟩ ∧ ((⟨3⟩ : MVChain 4) ^ 3 * ⟨3⟩) = 0 := by
  decide

example : ((((⟨⟨4 - 1, by omega⟩⟩ : MVChain 4) ^ ((3 : ℕ) - 1) * ⟨3⟩).num : ℕ)) = 1 :=
  (pow_mul_const_sharp (⟨3⟩ : MVChain 4) (by decide)).1

-- A wiring diagram on two genes: gene 0 is activated by gene 1 with weight 2, gene 1 is
-- inhibited by gene 0 with weight 1 and has constant label 1/2.
private def D₁ : WiringDiagram 2 2 where
  act := ![![0, 2], ![0, 0]]
  inh := ![![0, 0], ![1, 0]]
  const := ![⟨2⟩, ⟨1⟩]

example : D₁.network ![⟨0⟩, ⟨2⟩] = ![⟨2⟩, ⟨1⟩] ∧ D₁.network ![⟨2⟩, ⟨1⟩] = ![0, 0] := by
  decide

-- An expression on one variable over three levels: the indicator `¬(¬x)² ⊙ ¬(x²)` of `1/2`.
private def ind : MVExpr 1 2 :=
  .odot (.neg (.odot (.neg (.var 0)) (.neg (.var 0)))) (.neg (.odot (.var 0) (.var 0)))

example : ind.eval ![0] = 0 ∧ ind.eval ![half] = top2 ∧ ind.eval ![top2] = 0 := by
  decide

example : ind.depth = 2 := by
  decide

-- Depth counts negated products only: a double negation of a variable has depth zero, and a
-- negated product inside another negated product counts twice.
example : (MVExpr.neg (.neg (.var 0)) : MVExpr 1 2).depth = 0 := by
  decide

example : (MVExpr.neg (.odot (.var 0) (.neg (.odot (.var 0) (.const half)))) :
    MVExpr 1 2).depth = 2 := by
  decide

-- Every function on three levels is an expression, for instance the constant `1/2`.
example : ∃ e : MVExpr 1 2, e.eval = fun _ => half :=
  MVExpr.exists_eval_eq _

-- The network `x ↦ ¬(¬x ⊙ ¬x) = x ⊕ x` on one gene over three levels has depth one, so one
-- auxiliary gene suffices; its fixed points are `0` and `1`.
private def dbl : Fin 1 → MVExpr 1 2 := ![.neg (.odot (.neg (.var 0)) (.neg (.var 0)))]

example : ∃ (k : ℕ) (G : (Fin (1 + k) → MVChain 2) → Fin (1 + k) → MVChain 2)
    (U : (Fin 1 → MVChain 2) → Fin k → MVChain 2), k ≤ 1 ∧ (∀ j, IsOdotNeg fun y => G y j) ∧
      (∀ x i, G (Fin.append x (U x)) (Fin.castAdd k i) = (dbl i).eval x) ∧
      Set.BijOn (fun y i => y (Fin.castAdd k i)) {y | Function.IsFixedPt G y}
        {x | Function.IsFixedPt (fun x i => (dbl i).eval x) x} := by
  obtain ⟨k, G, U, hk, h⟩ := MVExpr.exists_odotNeg_network dbl
  have hd : ∑ i, (dbl i).depth = 1 := by decide
  exact ⟨k, G, U, hd ▸ hk, h⟩

example : (MVExpr.neg (.odot (.neg (.var 0)) (.neg (.var 0))) : MVExpr 1 2).eval ![0] = 0 ∧
    (MVExpr.neg (.odot (.neg (.var 0)) (.neg (.var 0))) : MVExpr 1 2).eval ![half] = top2 ∧
    (MVExpr.neg (.odot (.neg (.var 0)) (.neg (.var 0))) : MVExpr 1 2).eval ![top2] = top2 := by
  decide

end DomainsTest.Biology.Dynamics.LukasiewiczNetworks
