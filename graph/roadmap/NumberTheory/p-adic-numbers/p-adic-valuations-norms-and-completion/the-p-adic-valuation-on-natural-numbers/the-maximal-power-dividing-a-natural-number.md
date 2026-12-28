# The maximal power dividing a natural number

For natural numbers $p$ and $n$, let $v_p(n)$ be the exponent extracted by repeatedly removing powers of $p$. When $p>1$ and $n>0$, it is the largest natural number $e$ for which $p^e$ divides $n$. The function returns zero if $n=0$, $p=0$ or $p=1$. Its definition does not require $p$ to be prime.

Source: Mathlib, [`padicValNat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/PadicValNat.lean#L21 "padicValNat").
