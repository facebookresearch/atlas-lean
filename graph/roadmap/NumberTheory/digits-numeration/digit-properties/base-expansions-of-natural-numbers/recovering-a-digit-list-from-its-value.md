# Recovering a digit list from its value

Let $b\ge2$ be a natural number and let $L=(d_0,\dots,d_{m-1})$ be a finite list of natural numbers
with $d_i<b$ for every $i$. If $L$ is not empty, suppose also that its last entry $d_{m-1}$ is not
zero. Put $n=\sum_{i=0}^{m-1}d_i\,b^i$, which is $0$ for the empty list. Then the
[base-$b$ digit sequence](digits-from-repeated-division.md) of $n$, with the least significant digit
first, is $L$.

Source: Mathlib, [`Nat.digits_ofDigits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Digits/Defs.lean#L214 "Nat.digits_ofDigits").
