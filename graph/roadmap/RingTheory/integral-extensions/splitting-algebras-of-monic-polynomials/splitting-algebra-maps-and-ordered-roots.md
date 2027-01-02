# Maps out of the splitting algebra classify complete ordered factorizations

Let $A$ be a commutative ring with identity, $f\in A[T]$ a monic polynomial of degree $n\ge1$, and $S$ its splitting algebra with ordered universal roots $\tau_1,\ldots,\tau_n$. For every commutative $A$-algebra $B$, write $F_f(B)$ for the ordered tuples of $n$ elements of $B$ whose monic linear factors multiply to the coefficientwise image of $f$ in $B[T]$.

The following map is a bijection:

$$
\operatorname{Hom}_{A\text{-alg}}(S,B)\longrightarrow F_f(B),\qquad
u\longmapsto\big(u(\tau_1),\ldots,u(\tau_n)\big).
$$

Uniqueness is for each specified tuple, with its order and multiplicities. No distinctness or coprimality assumption is imposed.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The coefficient presentation of the splitting algebra](presentation.md)
- [A complete ordered factorization over an algebra](complete-ordered-factorization.md)

## Proof depends on

- [The universal roots give a complete factorization](universal-factorization.md)
- [Evaluation kills the coefficient ideal](evaluation-kills-the-coefficient-ideal.md)
- [Evaluation on a variable](evaluation-on-a-variable.md)
- [A polynomial algebra map is evaluation at the images of the variables](recover-evaluation-from-variable-images.md)
- [Quotient ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The induced algebra map on representatives](algebra-lift-through-a-quotient.md)
- [Algebra maps out of a quotient are determined on representatives](algebra-maps-agree-on-representatives.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), *Journal of Algebra and Its Applications* **4** (2005), 59–75, numbering in arXiv:math/0211125v1, §1.2, (1.2.1), p. 3, and §1.3, (1.3.1) and the universal property with its proof, pp. 3–4.
- Mathlib, [`Polynomial.map_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L720-L723), [`Polynomial.map_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L733-L735), [`Polynomial.map_C` and `Polynomial.map_X`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L495-L500), for coefficientwise transport of the product of linear factors.
