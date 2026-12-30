/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Derived

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise commutatorElement

example {G : Type*} [CommGroup G] [DecidableEq G] (A : Finset G) (ha : Steps A) (n : ℕ) :
    brackets A n = 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, _, a, _, b, _, rfl⟩ := mem_brackets.mp hx
    simp [commutatorElement_eq_one_iff_commute.mpr (Commute.all a b)]
  · intro hx
    rw [Finset.mem_one] at hx
    exact hx.symm ▸ (ha.brackets n).one
