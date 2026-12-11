# The quotient module is isomorphic to the image ideal

Let $R$ be a commutative ring with identity, let $I$ be an ideal, and let $q:R\to R/I^2$ be the projection. Give the image ideal $q(I)$ its $R$-module structure through $q$. There is an $R$-linear isomorphism

$$ I/I^2\;\longrightarrow\;q(I),\qquad x+I^2\longmapsto q(x)\quad(x\in I). $$

On the left the quotient is formed inside the module $I$; on the right the target is an ideal of the ring $R/I^2$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [conormal module for a quotient map](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L41004-L41023), the kernel description of the conormal module for $R\to R/I$.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §(4.6), formula (4.6.1), p. 19, for the linear identification of a quotient by a kernel with the image.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.cotangentEquivIdeal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L145 "Ideal.cotangentEquivIdeal").
