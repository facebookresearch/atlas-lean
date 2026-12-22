# The kernel of reduction between nested quotient rings

Let $J\subseteq K$ be two-sided ideals of an associative ring $R$ with identity. Write $q_J:R\to R/J$ for the quotient map and $\pi:R/J\to R/K$ for the induced map. Then

$$\ker(\pi)=q_J(K)=\{x+J:x\in K\}.$$

The equality is between ideals of $R/J$. The displayed image is itself an ideal because $q_J$ is surjective.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (4.8), pp. 19–20, diagram (4.8.1), for successive quotients by nested submodules. The two-sided ring-ideal statement is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Ideal.Quotient.factor_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/PowTransition.lean#L44 "Ideal.Quotient.factor_ker").
