/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveRootNonresidues

open MathlibExt.NumberTheory

example {p : ℕ} (hp : 2 < p) {x : ZMod p} (hg : orderOf x = p - 1) : ¬ IsSquare x :=
  not_isSquare_of_orderOf_eq_sub_one hp hg

section

variable {p : ℕ} [Fact p.Prime]

example (hp : 2 < p) {x : ZMod p} (hx : x ≠ 0) (hg : orderOf x = p - 1) : ¬ IsSquare x :=
  not_isSquare_of_primitive_order (p := p) (hp := hp) (x := x) (hx := hx) (hg := hg)

end

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

example {x : ZMod 11} (hx : x ≠ 0) : orderOf x = 10 ↔ ¬ IsSquare x ∧ x ≠ -1 :=
  primitive_order_safe_prime_iff (p := 11) (q := 5) (by decide) (by decide) rfl hx

#print axioms primitive_order_safe_prime_iff
#print axioms not_isSquare_of_primitive_order
#print axioms not_isSquare_of_orderOf_eq_sub_one
