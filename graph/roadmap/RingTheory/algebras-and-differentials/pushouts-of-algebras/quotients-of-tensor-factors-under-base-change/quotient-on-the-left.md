# Moving a left-factor ideal to the tensor product

Let $R\to S\to A$ be a tower of commutative rings with identity: the specified $R$-algebra structure on $A$ agrees with the composite. Let $T$ be a commutative $R$-algebra and put $U=A\otimes_R T$. The $S$-action on $U$ comes through $A$. For an ideal $K$ of $A$, let $K_U$ be the ideal generated in $U$ by $k\otimes 1$ for $k\in K$.

There is a canonical $S$-algebra isomorphism

$$\lambda:(A/K)\otimes_R T\;\xrightarrow{\ \sim\ }\;U/K_U.$$

The left quotient inherits its $S$-algebra structure through $S\to A\to A/K$. The ideal is not required to come by extension from an ideal of $R$ or $S$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (8.13), p. 51, for preservation of cokernels by tensoring modules; (8.22), p. 53, identifies the two structural maps of a tensor product of commutative algebras. The full algebra isomorphism is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.quotientTensorEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Quotient.lean#L124 "Algebra.TensorProduct.quotientTensorEquiv").
