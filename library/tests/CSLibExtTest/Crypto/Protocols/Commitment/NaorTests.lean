/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.Commitment.Naor
import CSLibExt.Crypto.Protocols.Commitment.Binding
import Mathlib.Tactic.FinCases

/-! # Tests for Naor's bit commitment -/

namespace Cslib.Crypto.Protocols.Commitment.NaorTests

open Naor
open scoped ENNReal

private def bits (a b c : Bool) : BitString 3 :=
  fun i => if i = 0 then a else if i = 1 then b else c

private def toy : PRG.Generator (BitString 1) (BitString (3 * 1)) :=
  ⟨fun s => if s 0 then bits false false true else bits false true false⟩

private def mask : BitString 3 := bits true true false
private def seed : BitString 1 := fun _ => true

/- There are eight receiver masks. With mask `110` and seed `1`, the expected commitments are
`001` for bit `0` and `111` for bit `1`. Each pair has mass `1/2` (one of the two seeds). -/
example (R : BitString 3) : (protocol toy).1 R = (8 : ℝ≥0∞)⁻¹ := by
  rw [receiver_apply]
  norm_num

example : ((protocol toy).2 mask).commit false (bits false false true, seed) = (2 : ℝ≥0∞)⁻¹ := by
  rw [commit_apply, ite_eq_left (by rfl)]
  simp

example : ((protocol toy).2 mask).commit true (bits true true true, seed) = (2 : ℝ≥0∞)⁻¹ := by
  rw [commit_apply, ite_eq_left (by funext i; fin_cases i <;> rfl)]
  simp

example : ((protocol toy).2 mask).commit true (bits false false true, seed) = 0 := by
  rw [commit_apply, ite_eq_right]
  intro h
  have h0 := congrFun h 0
  contradiction

/- Check verification independently of the sampler's correctness proof. -/
example : ((protocol toy).2 mask).Accepts false (bits false false true) seed := by
  rw [accepts_iff]
  rfl

example : ((protocol toy).2 mask).Accepts true (bits true true true) seed := by
  rw [accepts_iff]
  funext i
  fin_cases i <;> rfl

example : ¬ ((protocol toy).2 mask).Accepts true (bits false false true) seed := by
  rw [accepts_iff]
  intro h
  have h0 := congrFun h 0
  contradiction

example : ¬ ((protocol toy).2 mask).Accepts false (bits false false true) (fun _ => false) := by
  rw [accepts_iff]
  intro h
  have h1 := congrFun h 1
  contradiction

/- A zero mask keeps `001` unchanged for bit `1`. -/
example : ((protocol toy).2 (fun _ => false)).Accepts true (bits false false true) seed := by
  rw [accepts_iff]
  funext i
  fin_cases i <;> rfl

/- At width zero there is one mask and one seed; each mass is `1`, and both bits verify. -/
private def emptyGenerator : PRG.Generator (BitString 0) (BitString (3 * 0)) :=
  ⟨fun _ i => Fin.elim0 i⟩

example : (protocol emptyGenerator).1 (fun i => Fin.elim0 i) = 1 := by
  rw [receiver_apply]
  simp

example (b : Bool) :
    ((protocol emptyGenerator).2 (fun i => Fin.elim0 i)).commit b
      (fun i => Fin.elim0 i, fun i => Fin.elim0 i) = 1 := by
  rw [commit_apply, ite_eq_left (by funext i; exact Fin.elim0 i)]
  simp

example (b : Bool) : ((protocol emptyGenerator).2 (fun i => Fin.elim0 i)).Accepts b
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) := by
  rw [accepts_iff]
  funext i
  exact Fin.elim0 i

/- The public commitment distribution contains `001` when committing to `false`. -/
example : bits false false true ∈ (((protocol toy).2 mask).commitmentDist false).support := by
  rw [Scheme.mem_support_commitmentDist_iff]
  refine ⟨seed, ?_⟩
  rw [PMF.mem_support_iff, commit_apply, ite_eq_left (by rfl)]
  simp

/- Clients use the unmasked distribution law and the existing binding experiment. -/
example : ((protocol toy).2 mask).commitmentDist false = toy.outputDist :=
  commitmentDist_false toy mask

noncomputable example (A : BindingAdversary (BitString 3) Bool (BitString 3) (BitString 1) Unit) :
    PMF Bool :=
  bindingGame (protocol toy).1 (protocol toy).2 A

end Cslib.Crypto.Protocols.Commitment.NaorTests
