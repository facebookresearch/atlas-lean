/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SchnorrSecurityTime
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the running time of the rewinding algorithm of Schnorr identification

In `ZMod 5` written multiplicatively, with generator `g = ofAdd 1` and the two challenges
`C = {1, 2}`, the impersonator `winner` answers `c x` for the logarithm `x` of the public key:
* on the public key `g ^ 3` with the challenges `1` and `2`, `rewindProgram` returns the logarithm
  `3`, as `rewindSolver` does; with the challenges `1` and `1` it returns `0`, which is not the
  logarithm;
* it runs the impersonator twice and makes two subtractions, an inversion and a multiplication;
  with charges that depend on the challenge, its cost adds the charges of the two runs, and it is
  the same when every step is answered by `0`;
* for the constant family of these groups, `secure_against_direct_attacks_with_time` bounds the
  cost of the program by twice a bound on the runs of the impersonator, plus the arithmetic.
-/

@[expose] public section

namespace Cslib.Crypto.SchnorrSecurityTimeTests

open Cslib.Crypto.PublicKey Cslib.Crypto.Identification.Schnorr

/-- `ZMod 5`, written multiplicatively. -/
abbrev G5 := Multiplicative (ZMod 5)

/-- The generator. -/
abbrev g : G5 := Multiplicative.ofAdd 1

theorem g_pow : g ^ 5 = 1 := by decide

instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Two challenges. -/
abbrev C : Finset (ZMod 5) := {1, 2}

instance instNonemptyC : Nonempty C := ⟨⟨1, by decide⟩⟩

/-- The challenge `1`. -/
abbrev c₁ : C := ⟨1, by decide⟩

/-- The challenge `2`. -/
abbrev c₂ : C := ⟨2, by decide⟩

/-- In this group the logarithm of `y` is `Multiplicative.toAdd y`. This impersonator commits to
`1 = g ^ 0` and answers `c x` for the logarithm `x` of the public key. -/
def winner : Impersonator G5 5 Unit where
  commit _ _ := 1
  respond y _ c := c * Multiplicative.toAdd y

/-- Every step answered by `0`. -/
def zeroOracle : {ι : Type} → RewindOp G5 5 Unit ι → ι
  | _, .run _ _ _ => 0
  | _, .sub _ _ => 0
  | _, .inv _ => 0
  | _, .mul _ _ => 0

/-! ### What the program returns -/

/-- With the challenges `1` and `2`, the program returns the logarithm `3` of `g ^ 3`. -/
example : (rewindProgram C (Multiplicative.ofAdd 3) ((), c₁, c₂)).eval
    (RewindOp.answer winner) = 3 := by
  decide +kernel

/-- So does `rewindSolver C winner`. -/
example : rewindSolver C winner (Multiplicative.ofAdd 3) ((), c₁, c₂) = 3 := by
  decide +kernel

/-- With the challenges `1` and `1`, the program returns `0`, which is not the logarithm of
`g ^ 3`. -/
example : (rewindProgram C (Multiplicative.ofAdd 3) ((), c₁, c₁)).eval
    (RewindOp.answer winner) = 0 ∧ gpow g (0 : ZMod 5) ≠ Multiplicative.ofAdd 3 := by
  decide +kernel

/-! ### What the program costs -/

/-- It runs the impersonator twice. -/
example (h : G5) (ω : Unit × C × C) :
    (rewindProgram C h ω).cost (RewindOp.answer winner)
      (RewindOp.weight (fun _ _ _ => 1) 0 0 0) = 2 :=
  cost_rewindProgram C _ _ 0 0 0 h ω

/-- It makes two subtractions, one inversion and one multiplication. -/
example (h : G5) (ω : Unit × C × C) :
    (rewindProgram C h ω).cost (RewindOp.answer winner)
        (RewindOp.weight (fun _ _ _ => 0) 1 0 0) = 2 ∧
      (rewindProgram C h ω).cost (RewindOp.answer winner)
        (RewindOp.weight (fun _ _ _ => 0) 0 1 0) = 1 ∧
      (rewindProgram C h ω).cost (RewindOp.answer winner)
        (RewindOp.weight (fun _ _ _ => 0) 0 0 1) = 1 :=
  ⟨cost_rewindProgram C _ _ 1 0 0 h ω, cost_rewindProgram C _ _ 0 1 0 h ω,
    cost_rewindProgram C _ _ 0 0 1 h ω⟩

/-- With the charge `c.val + 3` for a run on the challenge `c`, the runs on `1` and `2` cost `4`
and `5`, and the arithmetic `2 * 1 + 5 + 2`. -/
example : (rewindProgram C g ((), c₁, c₂)).cost (RewindOp.answer winner)
    (RewindOp.weight (fun _ _ c => c.val + 3) 1 5 2) = 18 := by
  decide +kernel

/-- The cost is the same when every step is answered by `0`. -/
example : (rewindProgram C g ((), c₁, c₂)).cost zeroOracle
    (RewindOp.weight (fun _ _ c => c.val + 3) 1 5 2) = 18 := by
  decide +kernel

/-! ### The theorem for a constant family -/

/-- For the constant family of these groups, an impersonator whose runs cost at most `10` gives a
program that costs at most `2 * 10 + (2 * 1 + 5 + 2) = 29`. -/
example (A : Impersonator G5 5 Unit) (tA : G5 → Unit → ZMod 5 → ℕ)
    (hA : ∀ y s c, tA y s c ≤ 10) (h : G5) (ω : Unit × C × C) :
    (rewindProgram C h ω).cost (RewindOp.answer A) (RewindOp.weight tA 1 5 2) ≤ 29 :=
  ((secure_against_direct_attacks_with_time (G := fun _ => G5) (q := fun _ => 5)
    (g := fun _ => g) (fun _ => g_pow) (fun _ => C) (fun _ => Unit) 0).1 0 A).2.2.1
    tA 10 hA 1 5 2 h ω

end Cslib.Crypto.SchnorrSecurityTimeTests
