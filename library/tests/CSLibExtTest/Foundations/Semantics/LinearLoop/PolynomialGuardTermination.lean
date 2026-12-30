/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.PolynomialGuardTermination

/-!
# Tests for `CSLibExt.Foundations.Semantics.LinearLoop.PolynomialGuardTermination`

A loop whose only guard is the constant `-1` terminates on every integer input for both
comparisons; a loop whose only guard is the constant `1` does not terminate on every integer input
for either comparison. The number `0` decodes to the data `(0, ([], []))`, which code no loop, so
`0` is in no `T s`. The binary word of `6` is `[false, true, true]`.
-/

namespace CSLibExtTest.Foundations.Semantics.LinearLoop.PolynomialGuardTermination

open Cslib.Semantics.LinearLoop.PolynomialGuards

example (s : Comparison) (L : Loop) (hL : L.guards = [MvPolynomial.C (-1)]) :
    L.TerminatesOnIntegers s := by
  intro x
  refine ⟨0, MvPolynomial.C (-1), hL ▸ List.mem_singleton_self _, ?_⟩
  cases s <;> simp [Comparison.Holds]

example (s : Comparison) (L : Loop) (hL : L.guards = [MvPolynomial.C 1]) :
    ¬ L.TerminatesOnIntegers s := by
  intro h
  obtain ⟨k, P, hP, hfail⟩ := h fun _ => 0
  rw [hL, List.mem_singleton] at hP
  subst hP
  cases s <;> simp [Comparison.Holds] at hfail

/-- The number `0` decodes to the data `(0, ([], []))`. -/
private theorem decode_zero : (Encodable.decode 0 : Option LoopCode) = some (0, ([], [])) := by
  have h : Encodable.encode ((0, ([], [])) : LoopCode) = 0 := rfl
  rw [← h]
  exact Encodable.encodek _

example (s : Comparison) : ¬ T s 0 := by
  rintro ⟨c, hc, hv, -⟩
  have h0 : c = (0, ([], [])) := by
    rw [decode_zero] at hc
    exact (Option.some.inj hc).symm
  subst h0
  exact absurd hv.1 (by decide)

example : Computability.encodeNat 6 = [false, true, true] := by
  decide

end CSLibExtTest.Foundations.Semantics.LinearLoop.PolynomialGuardTermination
