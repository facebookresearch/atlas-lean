/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Data.OmegaSequence.Flatten

/-!
# The coding of infinite words by blocks of zeros

This module defines the alphabet `BlockLetter α`, which adds three new letters `A`, `B` and `0`
to an alphabet `α`, and the coding `blockCoding` of infinite words over `α` by infinite words
over `BlockLetter α`. The coding of `x(1) x(2) x(3) ⋯` is
`A 0 x(1) B 0² x(2) A 0³ x(3) B 0⁴ x(4) ⋯`: each letter `x(n)` comes after a block of
`n` letters `0`, which comes after `A` when `n` is odd and after `B` when `n` is even. Infinite
words are functions on `ℕ` indexed from `0`, so the letter `x n` is the letter `x(n + 1)` of the
source's notation. The source takes the alphabet finite; the definitions do not use finiteness
and take any type `α`.

## Main definitions

* `BlockLetter`: the alphabet `α ∪ {A, B, 0}`.
* `block`: the finite word that the coding writes for one letter of `x`.
* `blockCoding`: the coding, the concatenation of these finite words.

## References

* [O. Finkel and M. Skrzypczak, *On the Expressive Power of Non-deterministic and Unambiguous
  Petri Nets over Infinite Words*][finkel2021expressiveArxiv]
-/

@[expose] public section

namespace Cslib.BlockCodingOfInfiniteWords

/-- **The alphabet of the block coding.** A letter of `BlockLetter α` is a letter of `α` or one
of the three new letters `A`, `B` and `0`.

Source: [O. Finkel and M. Skrzypczak, *On the Expressive Power of Non-deterministic and
Unambiguous Petri Nets over Infinite Words* (§4, p. 252)][finkel2021expressiveArxiv]. -/
inductive BlockLetter (α : Type*) where
  /-- A letter of `α`. -/
  | letter : α → BlockLetter α
  /-- The new letter `A`. -/
  | sepA : BlockLetter α
  /-- The new letter `B`. -/
  | sepB : BlockLetter α
  /-- The new letter `0`. -/
  | zero : BlockLetter α
  deriving DecidableEq

/-- The letter `0` is the default letter of `BlockLetter α`. This default is a Lean choice, not
the source's: Cslib's `ωSequence.flatten`, which `blockCoding` uses, needs an `Inhabited`
instance.

Source: only the letter `0` itself, a letter of the source's alphabet `Σ ∪ {A, B, 0}`, is from
[O. Finkel and M. Skrzypczak, *On the Expressive Power of Non-deterministic and Unambiguous Petri
Nets over Infinite Words* (§4, p. 252)][finkel2021expressiveArxiv]. -/
instance instInhabitedBlockLetter {α : Type*} : Inhabited (BlockLetter α) :=
  ⟨BlockLetter.zero⟩

/-- **The block of one letter.** For an infinite word `x` over `α` and `n : ℕ`, `block x n` is
the finite word made of `A` when `n` is even and `B` when `n` is odd, then `n + 1` letters `0`,
then the letter `x n`.

Source: [O. Finkel and M. Skrzypczak, *On the Expressive Power of Non-deterministic and
Unambiguous Petri Nets over Infinite Words* (§4, p. 252)][finkel2021expressiveArxiv]. -/
def block {α : Type*} (x : ℕ → α) (n : ℕ) : List (BlockLetter α) :=
  (if n % 2 = 0 then BlockLetter.sepA else BlockLetter.sepB) ::
    (List.replicate (n + 1) BlockLetter.zero ++ [BlockLetter.letter (x n)])

/-- **The coding of infinite words by blocks of zeros.** The coding of an infinite word `x` over
`α` is the infinite word over `BlockLetter α` that concatenates the finite words `block x 0`,
`block x 1`, `block x 2`, and so on. In the source's notation, which writes `x(n)` for `x (n - 1)`,
it is `A 0 x(1) B 0² x(2) A 0³ x(3) B 0⁴ x(4) ⋯`. The source's alphabet is finite; the definition
takes any type `α`.

Source: [O. Finkel and M. Skrzypczak, *On the Expressive Power of Non-deterministic and
Unambiguous Petri Nets over Infinite Words* (§4, p. 252)][finkel2021expressiveArxiv]. -/
noncomputable def blockCoding {α : Type*} (x : ℕ → α) : ℕ → BlockLetter α :=
  (ωSequence.flatten (⟨block x⟩ : ωSequence (List (BlockLetter α)))).get

end Cslib.BlockCodingOfInfiniteWords
