# Every prime ideal is radical

Let $R$ be a commutative semiring with identity and $P$ a prime ideal of $R$. Then $P$ is radical: for every $x\in R$ and every natural number $n$, if $x^n\in P$ then $x\in P$. For $n=0$ the premise is $1\in P$, which is impossible for a proper ideal.

## Sources

- Mathlib, [`Ideal.IsPrime.isRadical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L850-L851 "Ideal.IsPrime.isRadical").
