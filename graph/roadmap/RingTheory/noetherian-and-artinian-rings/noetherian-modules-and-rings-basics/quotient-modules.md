# Quotients of Noetherian modules are Noetherian

Let $R$ be a semiring with identity and $A$ a ring with identity. Let $M$ be an abelian group with left module structures over $R$ and $A$. Suppose there is a scalar operation of $R$ on $A$ compatible with these structures: $(r\cdot a)\cdot m=r\cdot(a\cdot m)$ for all $r\in R$, $a\in A$ and $m\in M$. If $M$ is Noetherian over $R$, then for every $A$-submodule $N$ of $M$, the quotient $M/N$ is Noetherian over $R$ with the induced scalar action.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (16.16)(2), forward direction and first proof, p. 98, for one commutative coefficient ring, so that both scalar structures are the same; the two-scalar result is not stated there.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isNoetherian_quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/Basic.lean#L84 "isNoetherian_quotient").
