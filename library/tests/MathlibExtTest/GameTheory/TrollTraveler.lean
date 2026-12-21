/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.TrollTraveler
import Mathlib.Tactic

/-! Test two successive parallel junctions with unequal tolls at each junction. -/

open MathlibExt.GameTheory.TrollTraveler MathlibExt.GameTheory.LemkeHowsonWanted Convexity

namespace MathlibExtTest.GameTheory.TrollTraveler

private def circuit := Network.series
  (.parallel (.edge 2 (by norm_num)) (.edge 5 (by norm_num)))
  (.parallel (.edge 3 (by norm_num)) (.edge 8 (by norm_num)))

private theorem circuit_value : circuit.resistance = 278 / 77 := by
  norm_num [circuit, Network.resistance]

private def ll : circuit.Path := (Sum.inl (), Sum.inl ())
private def lr : circuit.Path := (Sum.inl (), Sum.inr ())
private def rl : circuit.Path := (Sum.inr (), Sum.inl ())
private def rr : circuit.Path := (Sum.inr (), Sum.inr ())

-- Routes may be disjoint, overlap at just the first or second junction, or coincide.
example : circuit.toll ll rr = 0 ∧ circuit.toll ll lr = 2 ∧ circuit.toll ll rl = 3 ∧
    circuit.toll rr rr = 13 := by
  change (0 : ℝ) + 0 = 0 ∧ (2 : ℝ) + 0 = 2 ∧ (0 : ℝ) + 3 = 3 ∧ (5 : ℝ) + 8 = 13
  norm_num

example : circuit.strategy.weights ll = 40 / 77 ∧ circuit.strategy.weights lr = 15 / 77 ∧
    circuit.strategy.weights rl = 16 / 77 ∧ circuit.strategy.weights rr = 6 / 77 := by
  simp only [Network.strategy, StdSimplex.ofWeights_weights]
  dsimp [ll, lr, rl, rr, circuit, Network.mass, Network.resistance]
  norm_num

example (q : StdSimplex ℝ circuit.Path) :
    bilinPayoff circuit.toll circuit.strategy q = 278 / 77 ∧
    bilinPayoff circuit.toll q circuit.strategy = 278 / 77 :=
  circuit_value ▸ circuit.expected_toll_eq_resistance q

-- This deviation makes the same choice at both junctions, equiprobably left-left or right-right.
private noncomputable def diagonalMass : circuit.Path → ℝ
  | (.inl _, .inl _) | (.inr _, .inr _) => 1 / 2
  | _ => 0

private noncomputable def diagonal : StdSimplex ℝ circuit.Path :=
  StdSimplex.ofWeights diagonalMass (by
    rintro ⟨(_ | _), (_ | _)⟩ <;> norm_num [diagonalMass]) (by
    change (∑ p : (Unit ⊕ Unit) × (Unit ⊕ Unit), diagonalMass p) = 1
    norm_num [Fintype.sum_prod_type, Fintype.sum_sum_type, diagonalMass])

example : bilinPayoff circuit.toll circuit.strategy diagonal = 278 / 77 ∧
    bilinPayoff circuit.toll diagonal circuit.strategy = 278 / 77 :=
  circuit_value ▸ circuit.expected_toll_eq_resistance diagonal

#print axioms Network.value_eq_resistance

end MathlibExtTest.GameTheory.TrollTraveler
