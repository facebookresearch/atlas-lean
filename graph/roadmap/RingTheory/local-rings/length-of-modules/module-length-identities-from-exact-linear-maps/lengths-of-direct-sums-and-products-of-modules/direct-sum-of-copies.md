# Length of a direct sum of copies of a module

Take a ring $R$ with identity, a left $R$-module $M$, and any index set $I$. The direct sum $M^{(I)}$ consists of the functions $I\to M$ that are zero except at finitely many indices, with addition and scalar multiplication performed coordinatewise. Write $c(I)$ for the number of elements of $I$ if it is finite, and for $\infty$ otherwise. Then

$$\ell_R\bigl(M^{(I)}\bigr)=c(I)\,\ell_R(M).$$

Length and the product on the right take values in the extended natural numbers. In particular $0\cdot\infty=\infty\cdot0=0$: the empty index set or the zero module gives length zero. No commutativity of $R$ is required.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (19.1), p. 112, for the convention that a module over a commutative ring without a finite composition series has length infinity. The formula for a direct sum indexed by an arbitrary set is credited to Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.length_finsupp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L227 "Module.length_finsupp").
