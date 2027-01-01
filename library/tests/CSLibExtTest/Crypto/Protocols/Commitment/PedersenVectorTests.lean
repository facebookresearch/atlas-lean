/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.Commitment.PedersenVector
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the binding of Pedersen vector commitments

In `ZMod 5` written multiplicatively, with generator `g = ofAdd 1`, `q = 5` and `n = 1`:
* with generators `g₁ = g ^ 2` and `h = g ^ 3`, the distinct openings `(3, 0)` and `(0, 2)` have
  the same commitment, and `relation_of_isCollision` turns them into the relation
  `h ^ (0 - 2) * g₁ ^ (3 - 0) = 1`;
* `finder`, which reads the discrete logarithms `α` of `g₁` and `β` of `h` off the key and outputs
  the openings `(β, -α)` and `(0, 0)` (or `(1, 0)` and `(0, 0)` when `α = β = 0`), finds a
  collision for every key, so its binding advantage is `1`, and the concrete bound gives the
  discrete-logarithm algorithm made from it advantage at least `1/2`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.PedersenVectorTests

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey Cslib.Crypto.PublicKey.Assumptions
  Cslib.Crypto.Protocols.Commitment.PedersenVector
open Cslib.Probability.PMF (uniformOfFintype)

/-- The group `ZMod 5`, written multiplicatively. -/
abbrev G5 := Multiplicative (ZMod 5)

/-- The generator `ofAdd 1`. -/
abbrev g : G5 := Multiplicative.ofAdd 1

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem hg : g ^ 5 = 1 := by decide

theorem hg1 : g ≠ 1 := by decide

/-- With generators `g₁ = g ^ 2` and `h = g ^ 3`, the openings `(3, 0)` and `(0, 2)` are a
collision: both commit to `g ^ 6 = g`. -/
theorem isCollision_example :
    IsCollision (fun y : (Fin 1 → ZMod 5) × ZMod 5 =>
        commitValue (fun _ : Fin 1 => g ^ 2) (g ^ 3) y.1 y.2)
      ((fun _ => 3, 0), (fun _ => 0, 2)) := by
  decide

/-- The relation the collision gives: `h ^ (0 - 2) * g₁ ^ (3 - 0) = 1`. -/
theorem relation_example :
    commitValue (fun _ : Fin 1 => g ^ 2) (g ^ 3) ((fun _ => (3 : ZMod 5)) - fun _ => 0)
      ((0 : ZMod 5) - 2) = 1 :=
  (relation_of_isCollision (fun _ => by decide) (by decide) isCollision_example).2

example : commitValue (fun _ : Fin 1 => g ^ 2) (g ^ 3) ((fun _ => (3 : ZMod 5)) - fun _ => 0)
    ((0 : ZMod 5) - 2) = 1 := by
  decide

/-- A binding adversary that reads the discrete logarithms `α` of `g₁` and `β` of `h` off the
key and outputs the openings `(β, -α)` and `(0, 0)`, or `(1, 0)` and `(0, 0)` when
`α = β = 0`. -/
noncomputable def finder :
    CollisionFinder ((Fin 1 → G5) × G5) ((Fin 1 → ZMod 5) × ZMod 5) Unit where
  coins := uniformOfFintype Unit
  find k _ :=
    if Multiplicative.toAdd (k.1 0) = 0 ∧ Multiplicative.toAdd k.2 = 0 then
      ((fun _ => 1, 0), (fun _ => 0, 0))
    else ((fun _ => Multiplicative.toAdd k.2, -Multiplicative.toAdd (k.1 0)), (fun _ => 0, 0))

theorem finder_isCollision (k : (Fin 1 → G5) × G5) (u : Unit) :
    IsCollision ((commitFamily 5 1 g).hash k) (finder.find k u) := by
  revert k u
  decide

/-- `finder` always finds a collision. -/
theorem collAdvantage_finder : collAdvantage (commitFamily 5 1 g) finder = 1 :=
  collAdvantage_eq_one_of_forall _ _ finder_isCollision

/-- Hence the discrete-logarithm algorithm made from `finder` has advantage at least `1/2`. -/
theorem dlogAdvantage_solver_finder : 1 ≤ 2 * dlogAdvantage 5 g (solver g finder) := by
  have h := collAdvantage_le_dlogAdvantage hg hg1 finder rfl
  rw [collAdvantage_finder] at h
  norm_num at h
  linarith

end Cslib.Crypto.Protocols.Commitment.PedersenVectorTests
