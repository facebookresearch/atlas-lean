/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Values of bit lists

Basic facts about `MetaMathlibExt.TM2Recursive.bitsVal`, which reads a bit list as a binary
number, least significant bit first, and about the binary encoding `Computability.encodeNat` of
natural numbers: the values of the empty list and of a list with a leading bit, the bound
$\mathrm{val}(l) < 2^{|l|}$, and the fact that only $0$ is encoded by the empty list.

Source: derived here.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.TM2Recursive

open Computability

/-- **Value of the empty bit list.** The empty bit list, read as a binary number least significant
bit first, has value $0$. -/
theorem bitsVal_nil : bitsVal [] = 0 := rfl

/-- **Value of a bit list with a leading bit.** Write $\mathrm{val}(l)$ for the value of a bit list
$l$ read as a binary number least significant bit first, and $[b]$ for $1$ if the bit $b$ is true
and $0$ otherwise. The list with first entry $b$ followed by $l$ has value
$[b] + 2 \cdot \mathrm{val}(l)$. -/
theorem bitsVal_cons (b : Bool) (l : List Bool) :
    bitsVal (b :: l) = b.toNat + 2 * bitsVal l := by
  cases b <;> simp [bitsVal]; omega

/-- **A bit list of length $n$ has value below $2^n$.** Every bit list $l$, read as a binary number
least significant bit first, has value less than $2^{|l|}$. -/
theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal_nil]
  | cons b l ih =>
    rw [bitsVal_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- **Only zero has the empty binary encoding.** For $n \in \mathbb{N}$, the binary encoding of
$n$ is the empty bit list exactly when $n = 0$. -/
theorem encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := bitsVal_encodeNat n
    rw [h] at this
    exact this.symm
  · rintro rfl
    rfl

end MetaMathlibExt.TM2Recursive
