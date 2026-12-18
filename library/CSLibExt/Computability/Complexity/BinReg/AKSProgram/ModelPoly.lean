/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Ring

/-!
# The packed polynomial arithmetic of the AKS test as iterations

The coefficient reduction `reduceCoeffs` and the repeated squaring `polyPowLoop` of
`Cslib.Algorithms.Lean.AKS.Ref` as iterations of step functions, with the bounds on packed
normal forms that the step counts of the corresponding loops depend on.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.AKSModel

open Cslib.Algorithms.Lean.AKS.Ref Function

/-- **One round of the coefficient reduction.** Split off the lowest coefficient, reduce it and
add it to the accumulator at the current place value. -/
def redStep (n pw : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1 / pw, p.2.1 + p.1 % pw % n * p.2.2, p.2.2 * pw)

/-- **The coefficient reduction as an iteration.** -/
theorem reduceCoeffs_eq_iterate (n pw k s acc sh : ℕ) :
    reduceCoeffs n pw k s acc sh = ((redStep n pw)^[k] (s, acc, sh)).2.1 := by
  induction k generalizing s acc sh with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih _ _ _

/-- **The coefficient reduction only shrinks the source.** -/
theorem redStep_iterate_fst_le (n pw k : ℕ) (p : ℕ × ℕ × ℕ) :
    ((redStep n pw)^[k] p).1 ≤ p.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (Nat.div_le_self _ _).trans ih

/-- **Packed coefficients stay below the place value.** -/
theorem reduceCoeffs_lt {n pw : ℕ} (hpw : 0 < pw) (k : ℕ) {s acc sh : ℕ} (h : acc < sh) :
    reduceCoeffs n pw k s acc sh < sh * pw ^ k := by
  induction k generalizing s acc sh with
  | zero => simpa [reduceCoeffs] using h
  | succ k ih =>
    have hc : s % pw % n < pw := lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hpw)
    have h' : acc + s % pw % n * sh < sh * pw := by
      have : s % pw % n * sh ≤ (pw - 1) * sh := Nat.mul_le_mul_right _ (by omega)
      have : (pw - 1) * sh + sh = sh * pw := by
        rw [mul_comm sh pw]
        have : pw = (pw - 1) + 1 := by omega
        conv_rhs => rw [this]
        ring
      omega
    have := ih (s := s / pw) h'
    rw [reduceCoeffs]
    calc _ < sh * pw * pw ^ k := this
      _ = sh * pw ^ (k + 1) := by ring

/-- **Normal forms are below `pw ^ r`.** -/
theorem normalize_lt {n r pw : ℕ} (hpw : 0 < pw) (s : ℕ) : normalize n r pw s < pw ^ r := by
  unfold Cslib.Algorithms.Lean.AKS.Ref.normalize
  simpa using reduceCoeffs_lt (n := n) (s := s) hpw r (acc := 0) (sh := 1) one_pos

/-- **Products are below `pw ^ r`.** -/
theorem polyMulMod_lt {n r pw : ℕ} (hpw : 0 < pw) (a b : ℕ) : polyMulMod n r pw a b < pw ^ r :=
  normalize_lt hpw _

/-- **One round of repeated squaring.** -/
def powStep (n r pw : ℕ) (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.1 / 2, polyMulMod n r pw p.2.1 p.2.1,
    if p.1 % 2 = 1 then polyMulMod n r pw p.2.2 p.2.1 else p.2.2)

/-- **Repeated squaring as an iteration.** -/
theorem polyPowLoop_eq_iterate (n r pw fuel e base acc : ℕ) :
    polyPowLoop n r pw fuel e base acc = ((powStep n r pw)^[fuel] (e, base, acc)).2.2 := by
  induction fuel generalizing e base acc with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih _ _ _

end Cslib.Complexity.BinReg.AKSModel
