/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.QuadraticCurveCorrection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # Correcting a corrupted target using a genuinely quadratic curve

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.7, p. 273; the seven-element example and the failed degenerate draw are tests of the finite construction here, not examples from the source.
-/

open Finset Coding.QuadraticCorrection
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private abbrev V := Fin 1 → F
private def received (v : V) : F := if v 0 = 0 then 1 else v 0
private def curved : V × V := (fun _ ↦ 1, fun _ ↦ 1)

-- For the message P(X)=X the target 0 is corrupted. Along t+t² only t=−1 hits it
-- among the six nonzero parameters. Other repeated positions are legal.
example : received 0 = 1 ∧ decode 1 received (0 : V) curved = 0 := by
  refine ⟨by decide, ?_⟩
  have H := correct 1 (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) F)
    (by simp) received (0 : V) curved (by
      simp only [MvPolynomial.eval_X]; decide)
  simpa using H

-- The same word and target, but the zero directions read the damaged point six times.
-- It fits the constant polynomial one exactly; this particular draw must fail for P=X.
example : decode 1 received (0 : V) (0, 0) = 1 := by
  have H := correct 1 (MvPolynomial.C (1 : F) : MvPolynomial (Fin 1) F)
    (by simp) received (0 : V) (0, 0) (by simp only [MvPolynomial.eval_C]; decide)
  simpa using H
