# The discriminant of a power basis from differences of conjugates

Let $L/K$ be a finite separable field extension with a power basis $b=(1,u,\ldots,u^{n-1})$. Choose an algebraically closed field $E$ with a specified $K$-embedding $\iota:K\hookrightarrow E$ and number the embeddings $L\hookrightarrow E$ extending $\iota$ as $\sigma_0,\ldots,\sigma_{n-1}$, each appearing once. In $E$ one has

$$\iota\!\left(\operatorname{disc}_{L/K}(b)\right)
 = \prod_{0\leq i<j<n} \big(\sigma_j(u)-\sigma_i(u)\big)^2.$$

The empty product has value $1$.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Proposition 2.34, p. 37, which assumes characteristic zero in this section. The pinned theorem uses separability and allows positive characteristic.
- Reed College, [*Math 361: Discriminants*](https://people.reed.edu/~davidp/361/lectures/03wed.pdf), Wednesday of Week 3, PDF of 8 February 2023, proof of Theorem 1, p. 3, for a number field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.discr_powerBasis_eq_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Discriminant.lean#L151 "Algebra.discr_powerBasis_eq_prod").
