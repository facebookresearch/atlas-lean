# The inverse map reduces the left tensor coordinate

Let $R\to S\to A$ be a tower of commutative rings with identity: the specified $R$-algebra structure on $A$ agrees with the composite. Let $T$ be a commutative $R$-algebra and put $U=A\otimes_R T$. The $S$-action on $U$ comes through $A$. For an ideal $K$ of $A$, let $K_U$ be the ideal generated in $U$ by $k\otimes 1$ for $k\in K$. Write $\lambda:(A/K)\otimes_R T\xrightarrow{\sim}U/K_U$ for the canonical $S$-algebra isomorphism. For every $a\in A$ and $t\in T$,

$$\lambda^{-1}\bigl((a\otimes t)+K_U\bigr)=(a+K)\otimes t.$$

The inverse takes the class of the tensor as its argument; its value is a tensor in $(A/K)\otimes_R T$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.TensorProduct.quotientTensorEquiv_symm_apply_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/Quotient.lean#L137 "Algebra.TensorProduct.quotientTensorEquiv_symm_apply_tmul").
