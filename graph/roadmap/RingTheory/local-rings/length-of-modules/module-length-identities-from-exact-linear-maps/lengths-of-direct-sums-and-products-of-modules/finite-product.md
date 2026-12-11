# Length of a finite product of modules

Let $R$ be a ring with identity, not necessarily commutative. For a finite set $I$, choose a left $R$-module $M_i$ for each $i\in I$. With coordinatewise operations on the product, its length is

$$\ell_R\!\left(\prod_{i\in I} M_i\right)=\sum_{i\in I}\ell_R(M_i).$$

The sum is in $\mathbb N\cup\{\infty\}$: a summand of infinite length makes the sum infinite. When $I$ is empty the product is the zero module and its length is the empty sum, zero. The factors need not be isomorphic or have finite length.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (19.1), p. 112, and Theorem (19.9), p. 114, for the length convention and additivity for a submodule and quotient over a commutative ring. The finite-family formula over an arbitrary ring is the pinned result below.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.length_pi_of_fintype](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L213 "Module.length_pi_of_fintype").
