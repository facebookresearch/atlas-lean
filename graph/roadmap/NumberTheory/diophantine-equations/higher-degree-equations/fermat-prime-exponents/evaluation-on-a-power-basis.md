# Evaluation on a power basis at a root of the minimal polynomial

Let $R$ be a commutative ring with identity and let $S$ and $T$ be associative
unital $R$-algebras, not necessarily commutative. Suppose $t\in S$ gives a power basis
$(t^i)_{0\le i<d}$ of $S$ over $R$, where $d$ is a nonnegative integer and the
basis is empty if $d=0$. Let $y\in T$ be a root of the minimal polynomial of $t$
over $R$, a monic polynomial of least degree annihilating $t$.

Let $L_y:S\to T$ be the $R$-algebra homomorphism defined on this basis by
$t^i\mapsto y^i$ for $0\le i<d$. For every $P\in R[X]$, with coefficients
mapped into the respective algebras by their structure maps,

$$
L_y(P(t))=P(y).
$$

## Sources

- Mathlib, [the homomorphism on a power basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerBasis.lean#L287 "PowerBasis.lift") and [its value on a polynomial in the generator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerBasis.lean#L301 "PowerBasis.lift_aeval").
