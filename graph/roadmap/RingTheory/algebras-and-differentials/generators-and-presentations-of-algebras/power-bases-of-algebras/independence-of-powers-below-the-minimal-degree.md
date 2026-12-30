# Powers below the degree of the minimal polynomial are linearly independent

Let $K$ be a field and let $S$ be a unital $K$-algebra, not necessarily commutative. For $x\in S$, let $m_x$ be a monic polynomial of least degree over $K$ that vanishes at $x$, or the zero polynomial if there is no such monic polynomial. Put $n=\deg m_x$, taking the degree of the zero polynomial to be zero here.

The family $(x^i)_{0\le i<n}$ is linearly independent over $K$. For $n=0$ this is the empty family.

## Sources

- [Mathlib, `linearIndependent_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerBasis.lean#L414-L415).
