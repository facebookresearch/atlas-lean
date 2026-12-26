/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.GeneratorCompositionBudgets
import Mathlib.Tactic
import Cslib.Foundations.Data.BitString

/-! # Two stretching stages that separately fool every projection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.11(3), pp. 275–276. This explicit failure with an
unaffordable pulled-back test is a finite example supplied here, not one from the exercise.
-/

open GeneratorCompositionBudgets Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

private def dup : Circuit signature 1 2 := Circuit.wiring signature (fun _ => 0)
private def enrich : Circuit signature 2 3 :=
  let p := Program.gate (.empty : Program signature 2 0) ⟨.and, ![.input 0, .input 1]⟩
  let q := p.gate ⟨.or, ![.input 0, .input 1]⟩
  let r := q.gate ⟨.not, fun _ => .gate 1⟩
  ⟨r.gate ⟨.or, ![.gate 0, .gate 2]⟩, ![.gate 3, .input 0, .input 1]⟩
private def C : Chain 1 3 := .link dup 0 0 (.link enrich 0 0 .done)
private def test : Circuit signature 3 1 := Circuit.wiring signature fun _ => 0

private theorem proj_of_free {n : ℕ} (T : Circuit signature n 1) (h : T.size ≤ 0) :
    ∃ i, ∀ x, T.eval interpretation x 0 = x i := by
  cases T with
  | @mk g p o =>
    change g ≤ 0 at h
    obtain rfl : g = 0 := by omega
    cases p
    cases he : o 0 with
    | input i => exact ⟨i, fun x => by simp [Circuit.eval, Program.trace, he]⟩
    | gate j => exact j.elim0

private theorem count_gap {n m : ℕ} (G : Circuit signature n m) (T : Circuit signature m 1) :
    gap G T = (#{x | T.eval interpretation (G.eval interpretation x) 0 = true} : ℝ) / 2 ^ n -
      (#{y | T.eval interpretation y 0 = true} : ℝ) / 2 ^ m := by
  simp [gap, Finset.expect, NNRat.smul_def, div_eq_mul_inv, mul_comm]

-- Every zero-gate Boolean test is an input projection. All individual output wires of both
-- maps are fair on their own independent uniform reference inputs.
example : C.Secure := by
  refine ⟨fun T h => ?_, fun U h => ?_, trivial⟩
  · obtain ⟨i, hi⟩ := proj_of_free T h
    have hd : ∀ i, #{x | dup.eval interpretation x i = true} = 1 := by decide
    have hu : ∀ i : Fin 2, #{x : BitString 2 | x i = true} = 2 := by decide
    norm_num [count_gap, hi, hd, hu]
  · obtain ⟨i, hi⟩ := proj_of_free U h
    have hd : ∀ i, #{x | enrich.eval interpretation x i = true} = 2 := by decide
    have hu : ∀ i : Fin 3, #{x : BitString 3 | x i = true} = 4 := by decide
    norm_num [count_gap, hi, hd, hu]

-- Terminal projection reads equality of the two duplicated bits: always true vs half of
-- uniform three-bit words. The first stage owes a four-gate equality test, not a projection.
example : gap C.net test = 1 / 2 ∧
    ((C.ledger test).map fun e => (e.width, e.demand, e.limit)) = [(2, 4, 0), (3, 0, 0)] := by
  refine ⟨?_, rfl⟩
  have hg : #{x | test.eval interpretation (C.net.eval interpretation x) 0 = true} = 2 := by decide
  have hu : #{x | test.eval interpretation x 0 = true} = 4 := by decide
  norm_num [count_gap, hg, hu]

-- Replacing equality by AND gives exact cancellation: (+1/4) + (-1/4) = 0.
private def conjMap : Circuit signature 2 3 :=
  ⟨.gate .empty ⟨.and, ![.input 0, .input 1]⟩, ![.gate 0, .input 0, .input 1]⟩

example : gap dup (test.comp conjMap) = 1 / 4 ∧ gap conjMap test = -(1 / 4) ∧
    gap (conjMap.comp dup) test = 0 := by
  have h₁ : #{x | (test.comp conjMap).eval interpretation (dup.eval interpretation x) 0 = true} =
      1 := by decide
  have h₂ : #{x | (test.comp conjMap).eval interpretation x 0 = true} = 1 := by decide
  have h₃ : #{x | test.eval interpretation (conjMap.eval interpretation x) 0 = true} = 1 :=
    by decide
  have h₄ : #{x | test.eval interpretation x 0 = true} = 4 := by decide
  have h₅ : #{x | test.eval interpretation ((conjMap.comp dup).eval interpretation x) 0 = true} =
      1 := by decide
  simp only [count_gap, h₁, h₂, h₃, h₄, h₅]; norm_num
