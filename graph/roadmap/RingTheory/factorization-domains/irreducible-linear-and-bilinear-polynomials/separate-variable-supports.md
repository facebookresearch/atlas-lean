# Irreducibility from disjoint variable sets of monomials

Let $R$ be a commutative integral domain and $p\in R[X_i:i\in I]$. Its support consists of the exponent vectors $\alpha$ with nonzero coefficient in $p$. For such a vector, let $V_\alpha=\{i:\alpha_i>0\}$, the finite set of variables in its monomial. Suppose that:

1. At least two distinct exponent vectors occur in the support of $p$.
2. Some supported vector $\alpha$ has $\alpha_i=1$ for some $i\in I$.
3. If $\alpha$ and $\beta$ are distinct supported vectors, then $V_\alpha\cap V_\beta=\varnothing$.
4. Every element of $R$ that divides every coefficient of $p$ is a unit.

Then $p$ is irreducible. The exponent-one requirement concerns one variable in one monomial; it is not a bound on the total degree of that monomial.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.irreducible_of_disjoint_support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/IrreducibleQuadratic.lean#L89 "MvPolynomial.irreducible_of_disjoint_support").
