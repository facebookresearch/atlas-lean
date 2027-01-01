# Base expansions of natural numbers

For a base $b\in\mathbb N$ and $n\in\mathbb N$, the digit sequence for $n$ starts with the least significant digit. Zero has the empty sequence in every base. If $b\ge2$ and $n>0$, append the remainder $n\bmod b$, replace $n$ by $\lfloor n/b\rfloor$, and repeat until zero. In base $1$ the sequence consists of $n$ ones; in base $0$ a positive $n$ has the single digit $n$.

## Idea

Reading from the units place first makes division by the base a shift: after the remainder is recorded, the quotient contains precisely the still unread part of the numeral.

## Statements

- [Digits from repeated division](digits-from-repeated-division.md) — `Nat.digits`.
- [Recovering a digit list from its value](recovering-a-digit-list-from-its-value.md) — `Nat.digits_ofDigits`.
- [Value of a concatenation of digit lists](value-of-concatenated-digit-lists.md) — `Nat.ofDigits_append`.

## In Mathlib

- [`Nat.length_digits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Digits/Lemmas.lean#L60 "Nat.length_digits") — length of a positive numeral from its integer logarithm.
- [`Nat.three_dvd_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Digits/Div.lean#L44 "Nat.three_dvd_iff") — the decimal digit-sum divisibility test for three.
