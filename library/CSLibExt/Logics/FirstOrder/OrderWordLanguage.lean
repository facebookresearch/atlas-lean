/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# First-order vocabulary for words with order
-/
module

public import Mathlib.ModelTheory.Basic

/-!
# First-order vocabulary for words with order

The language has no function symbols. It has a strict-order symbol of arity two and a
letter symbol of arity one for each element of the alphabet. Equality is logical equality,
not another relation symbol. The vocabulary itself does not require the alphabet to be finite.

## References

- Alexander Rabinovich, *A proof of Kamp's theorem*, Logical Methods in Computer Science
  10(1):14 (2014), §2.1, https://doi.org/10.2168/LMCS-10(1:14)2014.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder

/-- **Relation symbols for words with order.** Over alphabet $\Sigma$, there is a single
binary symbol $<$ and one unary symbol $P_a$ for each $a \in \Sigma$, with no other symbols. -/
inductive OrderWordRel (A : Type*) : ℕ → Type _
  /-- **Strict-order symbol.** The binary relation symbol $<$. -/
  | lt : OrderWordRel A 2
  /-- **Letter symbol.** The unary relation symbol $P_a$ indexed by the letter $a$. -/
  | letter (a : A) : OrderWordRel A 1

/-- **First-order language for words with order.** Over alphabet $\Sigma$, the signature has
no function symbols and has exactly the binary relation symbol $<$ and the unary relation
symbols $P_a$ for $a \in \Sigma$. Equality is supplied by first-order syntax. -/
def orderWordLanguage (A : Type*) : Language where
  Functions _ := Empty
  Relations := OrderWordRel A

/-- **Relational word language.** The language for words with order has no function symbols
at any arity, including no constants. -/
instance (A : Type*) : (orderWordLanguage A).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- **Order symbol of the word language.** The binary relation symbol $<$, typed in the
first-order language for words over $\Sigma$. -/
def orderWordLt {A : Type*} : (orderWordLanguage A).Relations 2 := OrderWordRel.lt

/-- **Letter symbol of the word language.** The unary relation symbol $P_a$ for a letter $a$,
typed in the first-order language for words over $\Sigma$. -/
def orderWordLetter {A : Type*} (a : A) : (orderWordLanguage A).Relations 1 := OrderWordRel.letter a

end Cslib.Logic.FOL
