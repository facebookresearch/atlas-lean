/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Iteration

/-! Tests for `MathlibExt.Computability.TuringMachine.Iteration`: a concrete run of the iterated
identity machine, its time bound, and the public API. -/

namespace MetaMathlibExt

open Turing TM2Iteration ComplexityTheory

/-! A concrete run: the iterated identity machine on the input `[true]` puts one symbol on its
counter, so it runs the identity machine twice. It halts with output `[true]` after
`3 + 3 + 1 + 1 + 3 + 3 + 1 + 1 = 16` steps: two passes of `2 · 1 + 1` steps over the input, a run
of the identity machine, a counter pop, two copy passes of `3` steps, a second run and the final
counter pop. After 15 steps it is still at the counter pop. -/

/-- The iterated identity machine on `Bool`. -/
noncomputable abbrev iterId : FinTM2 := iterTM (idComputer Bool) id

example : ((flip bind iterId.step)^[16] (some (initList iterId [true]))).map
    (fun c => (c.l, (c.stk iterId.k₁ : List Bool))) = some (none, [true]) :=
  rfl

example : ((flip bind iterId.step)^[15] (some (initList iterId [true]))).map (·.l) =
    some (some (head (idComputer Bool))) :=
  rfl

/-! The identity machine takes one step and does not lengthen its input, so the time bound is
`4n + 2 + (n + 1)(1 + 4n + 3)`: two passes over the input, then `n + 1` runs with their copy
passes. -/

example (n : ℕ) :
    (iterTime (idComputableInPolyTime Computability.encodeBool) 0).eval n =
      4 * n + 2 + (n + 1) * (1 + 4 * n + 3) := by
  simp [iterTime, lenPoly, idComputableInPolyTime]

/-! Public API. -/

example {β : Type} [BitstringEncoding β] {f : β → β} (hf : IsPolyTime f) (c : ℕ)
    (hc : ∀ b, (BitstringEncoding.bitEncode (f b)).length ≤
      (BitstringEncoding.bitEncode b).length + c) :
    IsPolyTime (fun b => f^[(BitstringEncoding.bitEncode b).length + 1] b) :=
  hf.iterate c hc

example {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun b : β => id^[(BitstringEncoding.bitEncode b).length + 1] b) :=
  IsPolyTime.iterate ⟨idComputableInPolyTime _⟩ 0 (fun _ => by simp)

example {β : Type} [BitstringEncoding β] {f : β → β} (hf : IsPolyTime f)
    (h : ∀ b, f (f b) = f b)
    (h₂ : ∀ b, (BitstringEncoding.bitEncode (f b)).length ≤
      (BitstringEncoding.bitEncode b).length ^ 2) :
    IsPolyTime (fun b => f^[(BitstringEncoding.bitEncode b).length + 1] b) := by
  apply hf.iterate_of_length_bound (Polynomial.X + Polynomial.X ^ 2)
  intro b i _
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
  cases i with
  | zero => simp
  | succ i =>
    rw [Function.iterate_succ_apply, Function.iterate_fixed (h b)]
    exact (h₂ b).trans (Nat.le_add_left _ _)

end MetaMathlibExt
