/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.BlumShubSmale

/-! # Tests for exact-real Blum-Shub-Smale machine execution -/

namespace BSS

-- Store the second input at the first address beyond the input, then read that address back.
private def indirectCopy : Machine 1 0 where
  code := [.copyIndex 1 0, .copy (.indirect 1) (.direct 1), .decrementIndex 0,
    .copy (.direct 0) (.indirect 1), .halt 0]
  constants := Fin.elim0

example (x y : ℝ) : indirectCopy.Computes [x, y] [y] := ⟨5, rfl⟩

example (x y : ℝ) (output : List ℝ) (h : indirectCopy.Computes [x, y] output) : output = [y] :=
  Machine.computes_unique h ⟨7, rfl⟩

private def haltImmediately : Machine 0 0 := ⟨[.halt 0], Fin.elim0⟩

example : haltImmediately.Computes [] [] := ⟨1, rfl⟩

example (x y : ℝ) : haltImmediately.Computes [x, y] [x, y] := ⟨1, rfl⟩

private def loadAndPad (x : ℝ) : Machine 0 1 where
  code := [.load (.direct 0) 0, .incrementIndex 0, .incrementIndex 0, .halt 0]
  constants := fun _ ↦ x

example (x : ℝ) : (loadAndPad x).Computes [] [x, 0] := ⟨4, rfl⟩

private def negativeAddress : Machine 0 0 :=
  ⟨[.decrementIndex 0, .copy (.direct 0) (.indirect 0), .halt 0], Fin.elim0⟩

example : negativeAddress.runFrom (Configuration.init []) 3 = .stuck := rfl

private def negativeDestination : Machine 0 0 :=
  ⟨[.decrementIndex 0, .copy (.indirect 0) (.direct 0), .halt 0], Fin.elim0⟩

example : negativeDestination.runFrom (Configuration.init []) 3 = .stuck := rfl

private def negativeLength : Machine 0 0 := ⟨[.decrementIndex 0, .halt 0], Fin.elim0⟩

example : negativeLength.runFrom (Configuration.init []) 2 = .stuck := rfl

private def missingTarget : Machine 0 0 := ⟨[.jump 1], Fin.elim0⟩

example : missingTarget.runFrom (Configuration.init []) 2 = .stuck := rfl

private def quotient : Machine 0 0 :=
  ⟨[.arith .div (.direct 0) (.direct 0) (.direct 1), .decrementIndex 0, .halt 0], Fin.elim0⟩

example (x y : ℝ) (hy : y ≠ 0) : quotient.Computes [x, y] [x / y] := by
  classical
  let s := Configuration.init (k := 0) [x, y]
  have hstep : quotient.step s =
      .running { s with pc := 1, tape := fun i ↦ if i = 0 then x / y else s.tape i } := by
    change (if y = 0 then none else some (x / y)).elim (Result.stuck (k := 0)) _ = _
    rw [ite_eq_right hy]; rfl
  refine ⟨3, ?_⟩
  change quotient.runFrom s 3 = _
  rw [Machine.runFrom, hstep]; rfl

example (x : ℝ) : [x, 0] ∉ quotient.haltingDomain := by
  classical
  intro ⟨output, fuel, h⟩
  cases fuel with
  | zero => simp [Machine.runFrom] at h
  | succ n =>
    have hstep : quotient.step (Configuration.init [x, 0]) = .stuck := by
      change (if (0 : ℝ) = 0 then none else some (x / 0)).elim (Result.stuck (k := 0)) _ = _
      rw [ite_eq_left rfl]; rfl
    simp [Machine.runFrom, hstep] at h

private def compare : Machine 0 0 :=
  ⟨[.branch .lt (.direct 0) (.direct 1) 2 1, .jump 3, .halt 0], Fin.elim0⟩

example (x : ℝ) (hx : x < 0) : compare.Computes [x] [x] := by
  classical
  refine ⟨2, ?_⟩
  change compare.runFrom { Configuration.init [x] with pc := if x < 0 then 2 else 1 } 1 = _
  rw [ite_eq_left hx]
  rfl

example (x : ℝ) (hx : 0 ≤ x) : compare.runFrom (Configuration.init [x]) 3 = .stuck := by
  classical
  change compare.runFrom { Configuration.init [x] with pc := if x < 0 then 2 else 1 } 2 = _
  rw [ite_eq_right (not_lt.mpr hx)]
  rfl

private def loop : Machine 0 0 := ⟨[.jump 0], Fin.elim0⟩

example : [] ∉ loop.haltingDomain := by
  intro ⟨output, fuel, h⟩
  have hstep : loop.step (Configuration.init []) = .running (Configuration.init []) := rfl
  induction fuel with
  | zero => simp [Machine.runFrom] at h
  | succ n ih => exact ih (by simpa [Machine.runFrom, hstep] using h)

end BSS
