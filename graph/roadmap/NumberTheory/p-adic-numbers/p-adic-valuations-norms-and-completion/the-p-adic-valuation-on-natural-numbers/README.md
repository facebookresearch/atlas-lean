# The p-adic valuation on natural numbers

For natural numbers $p$ and $n$, let $v_p(n)$ be the exponent extracted by repeatedly removing powers of $p$. When $p>1$ and $n>0$, it is the largest natural number $e$ for which $p^e$ divides $n$. The function returns zero if $n=0$, $p=0$ or $p=1$. Its definition does not require $p$ to be prime.

## Idea

At base $2$, removing factors of two from $72$ leaves $9$ after three steps. At base $4$, only one whole factor can be removed. This distinction matters because the definition also accepts composite bases.

## Statements

- [The maximal power dividing a natural number](the-maximal-power-dividing-a-natural-number.md) — `padicValNat`.

## In Mathlib

- [`Nat.divMaxPow_mul_pow_padicValNat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/PadicValNat.lean#L25 "Nat.divMaxPow_mul_pow_padicValNat") — multiplying the remaining factor by the extracted power recovers the original natural number.
