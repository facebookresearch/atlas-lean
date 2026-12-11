# The image of an ideal modulo its square is square-zero

Let $I$ be an ideal in a commutative ring $R$ with identity. In the ring $R/I^2$, let $J$ be the ideal consisting of images of elements of $I$. Then $J^2=(0)$ in $R/I^2$. In particular the product of any two members of $J$ is zero; the assertion is not that $I^2$ is zero in $R$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [square-zero kernel in the universal first order thickening](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L40919-L40931), for the square-zero condition on a thickening kernel; [the quotient case](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L41017-L41023) identifies the thickening map as $R/I^2\to R/I$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.cotangentIdeal_square](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Cotangent.lean#L119 "Ideal.cotangentIdeal_square").
