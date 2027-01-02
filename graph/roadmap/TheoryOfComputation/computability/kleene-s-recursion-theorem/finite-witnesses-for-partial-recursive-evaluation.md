# Finite witnesses for partial recursive evaluation

Let $c$ be a partial recursive code and $n,x$ natural numbers. Write $E_k(c,n)$ for its [bounded evaluation](bounded-evaluation-of-partial-recursive-codes.md) at bound $k$, with failure distinct from every natural number. In the ordinary partial evaluation $E(c,n)$ there is no bound or input cutoff. Primitive recursion uses the previous value, and search on the pair $(a,m)$ returns the least $j\ge m$ with test value zero at the encoded pair $(a,j)$, requiring defined test values at every index from $m$ through $j$. A required undefined value or an unsuccessful unbounded search leaves the evaluation undefined.

Then

$$
E(c,n)\text{ is defined and equals }x
\quad\Longleftrightarrow\quad
\exists k\in\mathbb N,\ E_k(c,n)=x.
$$

## Sources

- Mathlib, [`Nat.Partrec.Code.evaln_complete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L702), with [the ordinary partial evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L444-L472).
