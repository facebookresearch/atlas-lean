/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.DataStructures.ConvolutionFixedSuffix
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for convolution as a fixed update suffix

Over $\mathbb{F}_5$ with $n = 2$, $D = 2$, $L = 4$ and the primitive fourth root $\omega = 2$
($2^2 = 4 = -1$), the schedule has $82 \le 8 \cdot 4 \cdot 3$ updates. For $u = (1, 2)$ and
$v = (3, 4)$ the linear convolution is $(3, 10, 8) = (3, 0, 3)$ modulo $5$; running the schedule
on the state that holds $u$ and $v$ in the registers $0$–$3$ and zero elsewhere leaves it in the
output registers $32$, $33$, $34$, checked by evaluation; the middle coefficient, in register $33$,
also follows from the theorem.
-/

namespace Cslib.Algorithms.Lean.ConvolutionFixedSuffixTest

open Cslib.Algorithms.Lean.ConvolutionFixedSuffix

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- $2$ is a primitive fourth root of unity modulo $5$. -/
private theorem two_isPrimitiveRoot : IsPrimitiveRoot (2 : ZMod 5) (2 ^ 2) := by
  rw [IsPrimitiveRoot.iff (by norm_num)]
  refine ⟨by decide, fun l hl hl4 => ?_⟩
  interval_cases l <;> decide

example : (convolutionSchedule 2 2 (2 : ZMod 5)).length = 82 := by decide

example : (convolutionSchedule 2 2 (2 : ZMod 5)).length ≤ 8 * 2 ^ 2 * (2 + 1) :=
  length_convolutionSchedule_le (n := 2) (D := 2) (by norm_num) _

example : outputRegister 2 2 0 = 32 := rfl

/-- The inputs $u = (1, 2)$ and $v = (3, 4)$ in the registers $0$–$3$, and zero elsewhere. -/
private def start : ℕ → ZMod 5 := fun r => if r = 0 then 1 else if r = 1 then 2 else
  if r = 2 then 3 else if r = 3 then 4 else 0

private theorem start_u : ∀ i : Fin 2, start i = ![1, 2] i := by decide

private theorem start_v : ∀ i : Fin 2, start (2 + i) = ![3, 4] i := by decide

/-- By the theorem: the middle coefficient $1 \cdot 4 + 2 \cdot 3 = 10 = 0$ modulo $5$. -/
example : runUpdates (convolutionSchedule 2 2 (2 : ZMod 5)) start (outputRegister 2 2 1) = 0 := by
  rw [runUpdates_convolutionSchedule (by norm_num) two_isPrimitiveRoot ![1, 2] ![3, 4] start
    start_u start_v (by norm_num)]
  decide

/-- By evaluation: the three output registers hold $3, 0, 3$. -/
example : runUpdates (convolutionSchedule 2 2 (2 : ZMod 5)) start 32 = 3 ∧
    runUpdates (convolutionSchedule 2 2 (2 : ZMod 5)) start 33 = 0 ∧
    runUpdates (convolutionSchedule 2 2 (2 : ZMod 5)) start 34 = 3 := by
  decide +kernel

/-- The registers named by the schedule are below $8 \cdot 4 + 5 = 37$. -/
example : ∀ u ∈ convolutionSchedule 2 2 (2 : ZMod 5), ∀ r ∈ u.registers, r < 37 :=
  (registers_convolutionSchedule_lt (n := 2) (D := 2) (by norm_num) _).1

end Cslib.Algorithms.Lean.ConvolutionFixedSuffixTest
