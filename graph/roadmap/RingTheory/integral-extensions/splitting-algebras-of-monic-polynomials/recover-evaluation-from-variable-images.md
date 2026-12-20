# A polynomial algebra map is evaluation at the images of the variables

Let $R$ and $B$ be commutative semirings with identity, with $B$ an $R$-algebra, and let $I$ be a set. Every $R$-algebra homomorphism $h:R[X_i\mid i\in I]\to B$ equals the evaluation homomorphism for the family $i\mapsto h(X_i)$, with coefficients mapped by the structure map $R\to B$.

## Sources

- Mathlib, [`MvPolynomial.aeval_unique`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L599-L601).
