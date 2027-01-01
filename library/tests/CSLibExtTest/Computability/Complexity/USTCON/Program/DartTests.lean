/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Dart
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Dart

/-! Tests for the dart graph as terms. `Tm.eval` of a loop can cost exponentially many steps in its
round count, so on encoded instances the tests check the position-level dart predicates that the
eval lemmas reduce the terms to against the dart graph of the decoded instance. -/

namespace Cslib.Complexity.USTCON.Program.DartTests

open Cslib.Complexity.LogReg

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan Cslib.Complexity.USTCON
open Cslib.Complexity.USTCON.Program Tm

/-- Repeated vertices and an edge with an endpoint out of range. -/
private def E₁ : List (ℕ × ℕ) := [(0, 1), (5, 0), (1, 2), (0, 2)]

private def x₁ : List Bool := bitEncode ((3, E₁, 1, 2) : ℕ × List (ℕ × ℕ) × ℕ × ℕ)

#guard (List.range 10).all fun k => posValid x₁ k == dartValid 3 E₁ k
#guard (List.range 8).all fun k => (List.range 10).all fun j => posSame x₁ k j == sameClass 3 E₁ k j
#guard (List.range 10).all fun k =>
  posValue x₁ (sourceSpan x₁) k == (dartValid 3 E₁ k && dartValue E₁ k == 1) &&
  posValue x₁ (targetSpan x₁) k == (dartValid 3 E₁ k && dartValue E₁ k == 2)
#guard (List.range 8).all fun k =>
  findUp (posSame x₁ k) (k + 1) (edgeCount x₁ + edgeCount x₁ - (k + 1)) == nextDart 3 E₁ k &&
  findDown (posSame x₁ k) k == prevDart 3 E₁ k
#guard findUp (posValue x₁ (sourceSpan x₁)) 0 (2 * edgeCount x₁) == firstDart 3 E₁ 1
#guard nextDart 3 E₁ 0 = some 6
private theorem h3 : 2 ≤ 3 := by decide

#guard (List.finRange 3).all fun a => (List.finRange 3).all fun b =>
  (((finProdFinEquiv (a, b)).val == 0) == decide ((a, b) = (lab0 h3, lab0 h3))) &&
  (((finProdFinEquiv (a, b)).val == 1) == decide ((a, b) = (lab0 h3, lab1 h3))) &&
  (((finProdFinEquiv (a, b)).val == 3) == decide ((a, b) = (lab1 h3, lab0 h3)))

-- Terms without loops of more than a few rounds.
#guard eval partnerT [] ![6, 0] = dartPartner 6
#guard eval partnerT [] ![7, 0] = dartPartner 7
#guard eval (parityT (const 7) : Tm 0) [] ![] = 1

end Cslib.Complexity.USTCON.Program.DartTests

#print axioms Cslib.Complexity.USTCON.Program.eval_firstDartT
#print axioms Cslib.Complexity.USTCON.Program.eval_dartStepT_zero
#print axioms Cslib.Complexity.USTCON.Program.eval_dartStepT_one
#print axioms Cslib.Complexity.USTCON.Program.eval_targetT
#print axioms Cslib.Complexity.USTCON.Program.bounded_firstDartT
#print axioms Cslib.Complexity.USTCON.Program.bounded_dartStepT
#print axioms Cslib.Complexity.USTCON.Program.bounded_targetT
