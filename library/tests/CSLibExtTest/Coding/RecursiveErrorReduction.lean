/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.RecursiveErrorReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open Cslib.CodingTheory.RecursiveReduction Finset

local notation "Word" => (fun n : ℕ ↦ Fin n → Bool)

-- A concrete noisy reducer for testing the composition (not a shrinking expander code).
-- Store three copies and vote at each coordinate. No promises about the received payload are
-- needed: an incorrect vote requires at least two wrong parity bits at that position.
private abbrev T (n : ℕ) := n + (n + n)
private def copies {n : ℕ} (x : Word n) : Word (T n) := Fin.append x (Fin.append x x)
private def maj (x y z : Bool) := (x && y) || (x && z) || (y && z)
private def vote {n : ℕ} (w : Word (T n)) : Word n := fun i ↦
  maj (w (i.castAdd (n + n))) (w ((i.castAdd n).natAdd n)) (w ((i.natAdd n).natAdd n))
private def rep (n : ℕ) : Reducer n (T n) := ⟨copies, fun _ ↦ vote⟩
private def err (u v : Bool) : ℕ := if u ≠ v then 1 else 0

private theorem count {n : ℕ} (u v : Word n) : hammingDist u v = ∑ i, err (u i) (v i) := by
  simp only [err, sum_boole]; rfl

private theorem vote_bound {n : ℕ} (z : Word (T n)) (x : Word n) :
    2 * hammingDist (vote z) x ≤ hammingDist z (copies x) := by
  have one (a b c d : Bool) : 2 * err (maj a b c) d ≤ err a d + (err b d + err c d) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp only [count, copies, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ one _ _ _ _

private theorem rep_good (n A B : ℕ) : (rep n).Good A B :=
  fun x _ z _ _ ↦ vote_bound z x

-- Base decoder for the example: vote on the systematic bit and its two check copies.
private def child : Codec 3 (3 + 3) := ⟨fun x ↦ Fin.append x x, vote⟩
private theorem child_ok : child.Correct 1 := by
  intro x z hz
  have h := vote_bound z x
  change hammingDist z (copies x) ≤ 1 at hz
  apply hammingDist_eq_zero.mp
  change hammingDist (vote z) x = 0
  omega

-- A positive-radius certificate: both reducers tolerate corruptions in *both* inputs, and
-- the compositional theorem proves correction for every message and all error placements.
private def C := grow child (rep 1) (rep 9)
example : C.Correct 2 := grow_correct child (rep 1) (rep 9) child_ok
  (rep_good 1 2 0) (rep_good 9 2 2) (by decide)

-- Two corrupt bits in the last parity block force a genuinely incorrect first-pass estimate
-- of the middle word. Voting in the recursive child repairs the remaining error.
private def received (i : Fin 37) := decide (i.val = 10 ∨ i.val = 19)
example : let x : Word 1 := fun _ ↦ false
    let middle := (rep 9).reduce (fun _ ↦ false) (fun j ↦ received (j.natAdd 10))
    hammingDist received (C.encode x) = 2 ∧
    hammingDist middle (child.encode ((rep 1).parity x)) = 1 ∧ C.decode received = x := by decide

-- The published shrinking schedule, unlike the repetition test fixture, has rate one quarter.
example : dataLen 3 2 = 12 ∧ checkLen 3 2 = 36 := by decide

-- Exercise both recursive calls on the paper's exact length schedule, with a first-bit
-- check used only as a wiring test. This fixture does not claim an all-pattern radius.
private def first {n : ℕ} (w : Word n) := if h : 0 < n then w ⟨0, h⟩ else false
private def firstBit (k c : ℕ) : Reducer k c where
  parity x := fun _ ↦ first x
  reduce x v := fun i ↦ if i.val = 0 then first v else x i
private def leaf : Codec 1 3 where
  check x := fun _ ↦ x 0
  decode z := fun _ ↦ maj (z 0) (z 1) (z 2)

-- At depth two the four blocks have lengths 4,2,6,4. Corrupt the first payload bit,
-- the first middle bit and the first final parity bit; the outer pass leaves the middle
-- error in place, so the child's decoder is needed to repair it before the last reduction.
example : let D := tower leaf (fun _ ↦ firstBit _ _) (fun _ ↦ firstBit _ _) 2
    let x : Word 4 := ![true, false, true, false]
    let z (i : Fin 16) := if i.val ∈ ([0, 4, 12] : List ℕ) then !(D.encode x i) else D.encode x i
    hammingDist z (D.encode x) = 3 ∧ D.decode z = x := by
  intro D x z
  constructor
  · decide
  · funext i
    change Fin 4 at i
    fin_cases i <;> decide

-- Check the actual minimum-distance base decoder, not only the test fixture's vote.
example : (base (fun x : Word 1 ↦ Fin.append x x)).Correct 1 := by
  apply base_correct
  decide
