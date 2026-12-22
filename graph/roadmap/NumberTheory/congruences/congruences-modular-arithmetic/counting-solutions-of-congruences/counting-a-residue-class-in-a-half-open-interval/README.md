# Counting a residue class in a half-open interval

Let $a,b,v\in\mathbb Z$ and $r$ be a positive integer. The number of integers $x$ with $a\le x<b$ and $x\equiv v\pmod r$ (so $r$ divides $x-v$) is

$$\max\!\left(0,\left\lceil\frac{b-v}{r}\right\rceil-\left\lceil\frac{a-v}{r}\right\rceil\right).$$

## Idea

Write a candidate as $v+rj$. The endpoints now bound the single integer $j$, and taking a ceiling at both ends preserves the half-open convention.

## Statements

- [A difference of ceilings counts integer solutions](a-difference-of-ceilings-counts-integer-solution.md) — `Int.Ico_filter_modEq_card`.

## In Mathlib

- [`Nat.filter_Ico_card_eq_of_periodic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Periodic.lean#L62 "Nat.filter_Ico_card_eq_of_periodic") — counting a periodic predicate over a complete block.
- [`Nat.frequently_modEq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/AtTopBot/ModEq.lean#L34 "Nat.frequently_modEq") — one residue class contains arbitrarily large naturals.
