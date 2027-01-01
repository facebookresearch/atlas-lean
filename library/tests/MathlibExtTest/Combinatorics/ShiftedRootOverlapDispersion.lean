/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ShiftedRootOverlapDispersion
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
open Polynomial

/-! # Shift dispersion of joint polynomial root hits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, polynomial identity testing and Lemma 2.4, pp. 13–14. Vadhan bounds the roots hit in a polynomial identity test. The translated two-polynomial coupling and discrete dispersion certificate are proved here. -/

open MathlibExt.Combinatorics.ShiftedRootOverlapDispersion
namespace ShiftedRootOverlapDispersionTest
-- For X over two elements the zero shift has one joint root; the other shift has none.
example : hits (Polynomial.X : (ZMod 2)[X]) Polynomial.X 0=1 ∧
    hits (Polynomial.X : (ZMod 2)[X]) Polynomial.X 1=0 := by
  have single : Finset.univ.filter (fun x : ZMod 2 ↦ x=0)={0} := by ext; simp
  simp [hits,single]
end ShiftedRootOverlapDispersionTest
