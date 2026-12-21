# The norm of a separable power-basis generator from algebra maps

Let $R$ be a commutative ring with identity and $S$ a unital $R$-algebra. Suppose $\alpha\in S$ gives a power basis: the family $(\alpha^j)_{0\le j<d}$ is an $R$-basis of $S$. Write $\alpha^d=\sum_{i<d}c_i\alpha^i$ in this basis. Its minimal polynomial is $m(X)=X^d-\sum_{i<d}c_iX^i$; for a nonzero coefficient ring this is the unique monic degree-$d$ polynomial vanishing at $\alpha$.

Let $F$ be a field equipped with an $R$-algebra structure $\iota:R\to F$. Suppose $m$ splits after applying $\iota$ to its coefficients, and $\alpha$ is separable over $R$ (that is, there are $a,b\in R[X]$ with $a m+b m'=1$, where $m'$ denotes the formal derivative). Then

$$\iota\bigl(N_{S/R}(\alpha)\bigr)=\prod_{\sigma\in\operatorname{Hom}_{R\text{-alg}}(S,F)}\sigma(\alpha).$$

The product runs over all $R$-algebra maps to $F$, once per map. No injectivity condition is imposed on $\sigma$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 5, Remark 5.47, p. 84, for the product indexed by embeddings of a finite separable field extension into an algebraic closure, specialized here to a generator. That field-extension formula is not the assertion for arbitrary power-basis algebras and algebra maps to a splitting target.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.norm_eq_prod_embeddings_gen](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Basic.lean#L175 "Algebra.norm_eq_prod_embeddings_gen").
