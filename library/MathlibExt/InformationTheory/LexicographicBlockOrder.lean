/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.PiLex
public import Mathlib.Order.Fin.Basic

/-!
# Lexicographic order on blocks

For an alphabet `α` with a linear order and a length `n`, a block is a word `x : Fin n → α`.
`BlockLex x y` says that `x` comes before `y` in the lexicographic order, the order in which
arithmetic coding lists the blocks. It is the strict order of Mathlib's lexicographic order on
`Lex (Fin n → α)`, so Mathlib's linear order `Pi.Lex.linearOrder` applies to it.
`blockLex_iff_of_first_ne` compares two blocks at the first index where they differ.

## References

* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
  (§13.1, p. 245)][polyanskiy2024itbook]
* [Y. Polyanskiy and Y. Wu, *Lecture Notes on Information Theory*
  (§9.1, p. 102)][polyanskiy2016notes]
-/

@[expose] public section

namespace MathlibExt.InformationTheory.ArithmeticCoding

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- **Lexicographic order on blocks.** Let $\mathcal{X}$ be an alphabet with a linear order, whose
strict order $<$ is a strict total order, and let $n$ be a natural number, $n = 0$ included. A
block is an element $x = (x_0, \dots, x_{n-1})$ of $\mathcal{X}^n$, indexed by
$0, \dots, n - 1$. A block $x$ is less than a block $y$ in the lexicographic order when there is
an index $i$ with $x_j = y_j$ for every index $j < i$ and $x_i < y_i$. For $n = 0$ there is
no index, so no block is less than another.

Sources: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§13.1,
p. 245)][polyanskiy2024itbook], the authors' prepublication edition of
[Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
Press, 2025][polyanskiy2025itbook] (not read; unverified), and [Y. Polyanskiy and Y. Wu,
*Lecture Notes on Information Theory* (§9.1, p. 102)][polyanskiy2016notes], both of which
extend an ordering of the alphabet lexicographically to $\mathcal{X}^n$: $x < y$ when
$x_i < y_i$ for the first $i$ with $x_i \ne y_i$. The linear order on the alphabet, the
indexing from $0$, the case $n = 0$ and the form with an index $i$ before which the blocks
agree are this definition's convention.

Source claims: both sources give the example $\mathsf{baba} < \mathsf{babb}$ for the alphabet
order $\mathsf{a} < \mathsf{b} < \dots < \mathsf{z}$ (Polyanskiy and Wu's book, §13.1, p. 245;
their lecture notes, §9.1, p. 102). -/
def BlockLex (x y : Fin n → α) : Prop :=
  toLex x < toLex y

/-- **The lexicographic order on blocks compares the first differing letters.** Let
$\mathcal{X}$ be an alphabet with a linear order, whose strict order $<$ is a strict total order,
let $n$ be a natural number, and let $x, y \in \mathcal{X}^n$ be blocks, indexed by
$0, \dots, n - 1$. Let $i$ be the first index at which $x$ and $y$ differ: $x_i \ne y_i$, and
$x_j = y_j$ for every index $j < i$. Then $x$ is less than $y$ in the
lexicographic order on blocks if and only if $x_i < y_i$.

Sources: derived here. [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*
(§13.1, p. 245)][polyanskiy2024itbook] and [Y. Polyanskiy and Y. Wu, *Lecture Notes on
Information Theory* (§9.1, p. 102)][polyanskiy2016notes] define the lexicographic order on
$\mathcal{X}^n$ in this form. -/
theorem blockLex_iff_of_first_ne {x y : Fin n → α} {i : Fin n} (hi : x i ≠ y i)
    (hbefore : ∀ j < i, x j = y j) : BlockLex x y ↔ x i < y i := by
  refine ⟨fun h => lt_of_le_of_ne (Pi.apply_le_of_toLex h.le hbefore) hi, fun h => ?_⟩
  exact ⟨i, hbefore, h⟩

end MathlibExt.InformationTheory.ArithmeticCoding
