/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PRecursive
import Mathlib.Tactic

/-!
# Tests for P-recursive sequences over a field

The factorials satisfy `(n + 1)! - (n + 1) n! = 0`, so they are P-recursive of order at most `1`,
hence of order at most `3`; changing the first term keeps a recurrence of order at most `1`. The
powers of `2` satisfy `2 ^ (n + 1) - 2 · 2 ^ n = 0` with constant coefficients, and the Fibonacci
numbers solve the linear recurrence `u (n + 2) = u n + u (n + 1)`; both are P-recursive. Over
`ZMod 3` every sequence is P-recursive of order at most `0`.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial Filter MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.PRecursive

theorem factorial_isPRecursiveOfOrder_one :
    IsPRecursiveOfOrder (fun n => (n.factorial : ℚ)) 1 := by
  refine ⟨fun i => if i = 1 then 1 else -(X + 1), ⟨1, le_rfl, by simp⟩, fun n => ?_⟩
  simp [Finset.sum_range_succ, Nat.factorial_succ]
  ring

example : IsPRecursiveOfOrder (fun n => (n.factorial : ℚ)) 3 := by
  obtain ⟨e, he, P, hP, h⟩ :=
    (isPRecursiveOfOrder_iff_exists_le _ 1).1 factorial_isPRecursiveOfOrder_one
  exact (isPRecursiveOfOrder_iff_exists_le _ 3).2 ⟨e, by omega, P, hP, h⟩

example : IsPRecursiveOfOrder (fun n => if n = 0 then (5 : ℚ) else n.factorial) 1 :=
  isPRecursiveOfOrder_of_forall_ge_eq (N := 1) factorial_isPRecursiveOfOrder_one fun n hn => by
    simp [show n ≠ 0 by omega]

example : IsPRecursive (fun n => if n < 4 then (0 : ℚ) else n.factorial) := by
  refine (isPRecursive_congr (b := fun n => (n.factorial : ℚ)) ?_).2
    ⟨1, factorial_isPRecursiveOfOrder_one⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  simp [show ¬n < 4 by omega]

example : IsPRecursiveOfOrder (fun n => (2 : ℚ) ^ n) 1 := by
  refine isPRecursiveOfOrder_of_constant (fun i => if i = 0 then -2 else 1)
    ⟨0, by norm_num, by norm_num⟩ fun n => ?_
  simp [Finset.sum_range_succ, pow_succ]
  ring

example : IsPRecursiveOfOrder (fun n => (Nat.fib n : ℚ)) 2 :=
  isPRecursiveOfOrder_of_isSolution (E := ⟨2, ![1, 1]⟩) fun n => by
    simp [Fin.sum_univ_two, Nat.fib_add_two]

example (a : ℕ → ZMod 3) : IsPRecursiveOfOrder a 0 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  isPRecursiveOfOrder_zero_of_charP 3 a

end MathlibExtTest.Combinatorics.Enumerative.PRecursive
