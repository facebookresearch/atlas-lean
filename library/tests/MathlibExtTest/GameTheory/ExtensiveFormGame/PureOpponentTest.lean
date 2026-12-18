/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.PureOpponentTest

/-!
**A randomized gate.** One player can stop play or send it to the other player's decision.
With a fair gate the probability of one marked leaf changes from $0$ to $1/2$ when the focal
player changes plans. All payoffs are zero: the comparison is of laws, not of utilities.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.2, Remark 6.2.7, p. 121, for the pure-opponent test;
the gate example and probability checks are proved here. -/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.PureOpponentTest

open MathlibExt.GameTheory ExtensiveFormGame
open scoped ENNReal

private abbrev Act := fun (_ : Bool) (_ : Unit) => Bool

private def gate : ExtensiveFormGame Bool (fun _ => Unit) Act :=
  .decision false () fun b => if b then .decision true () fun _ => .terminal 0 else .terminal 0

private def mark : gate.Leaf := ⟨true, true, PUnit.unit⟩

private theorem pure_mark (π : ∀ j, PureStrategy Act j) :
    gate.pureDistribution π mark = if π false () && π true () then 1 else 0 := by
  rw [pureDistribution_eq, behaviorDistribution_apply]
  cases h : π false () <;> cases h' : π true () <;>
    simp [mark, gate, reach, pureBehavior, PMF.pure_apply, h, h']

private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

private noncomputable def lottery : MixedStrategy Act false :=
  coin.map fun b _ => b

private noncomputable def opponents : ∀ j, MixedStrategy Act j :=
  fun j => if j then PMF.pure (fun _ => false) else lottery

private def base (a : Bool) : ∀ j, PureStrategy Act j := fun j _ => if j then a else false

private theorem gate_mass (a : Bool) :
    gate.mixedDistribution (Function.update opponents true (PMF.pure fun _ => a)) mark =
      if a then 2⁻¹ else 0 := by
  have he : Function.update opponents true (PMF.pure fun _ => a) =
      Function.update (fun j => PMF.pure (base a j)) false lottery := by
    funext j
    cases j
    · simp [opponents]
    · rw [Function.update_self, Function.update_of_ne (by decide : true ≠ false)]
      rfl
  rw [he, mixedDistribution_update_pure, lottery, PMF.bind_map, PMF.bind_apply, tsum_fintype,
    Fintype.sum_bool]
  cases a <;> simp [pure_mark, base, coin]

-- The mixed gate distinguishes the two full laws. Consequently some deterministic opponent
-- also distinguishes them; one cannot conclude equivalence from a single pure opponent.
example : ∃ π : ∀ j, PureStrategy Act j,
    gate.mixedDistribution
        (Function.update (fun j => PMF.pure (π j)) true (PMF.pure fun _ => true)) ≠
      gate.mixedDistribution
        (Function.update (fun j => PMF.pure (π j)) true (PMF.pure fun _ => false)) := by
  by_contra! h
  have eqLaw := (pure_opponent_test_iff gate true _ _).mp h opponents
  have eqMass := congrArg (fun m : PMF gate.Leaf => m mark) eqLaw
  rw [gate_mass, gate_mass] at eqMass
  norm_num at eqMass

end MathlibExtTest.GameTheory.ExtensiveFormGame.PureOpponentTest
