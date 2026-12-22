# Polynomial unary operations on Witt vectors

Fix a natural number $p$ and a universe of coefficient rings. For each commutative ring $R$ in that universe let $f_R$ take Witt vectors with parameter $p$ over $R$ to Witt vectors of the same type. This family is polynomial if and only if for every coordinate index $n$ there is an integer polynomial in variables indexed by the natural numbers whose evaluation at the coordinates of every $x$ equals the $n$th coordinate of $f_R(x)$, uniformly in $R$ and $x$. No primality assumption on $p$ is required.

## Sources

- Mathlib, [`WittVector.IsPoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/IsPoly.lean#L151 "WittVector.IsPoly").
