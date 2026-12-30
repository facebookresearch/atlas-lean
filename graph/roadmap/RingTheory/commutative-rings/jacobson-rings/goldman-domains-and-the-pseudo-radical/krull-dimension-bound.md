# A Krull dimension bound on the prime spectrum

Let $R$ be a commutative semiring with identity and let $n$ be a nonnegative integer. The prime spectrum of $R$, ordered by inclusion, has Krull dimension at most $n$ (`Ring.KrullDimLE`) if and only if $\dim R \le n$. Here $\dim R$ is the supremum of the lengths of finite chains of prime ideals, counting strict inclusions, with value $-\infty$ if there are no prime ideals and $+\infty$ if the lengths are unbounded.

## Sources

- The Mathlib Community, *mathlib4*, [`Ring.krullDimLE_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Basic.lean#L38-L39).
