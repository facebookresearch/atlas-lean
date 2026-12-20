# Dimension of a finite module from its annihilator

Let $M$ be a finitely generated module over a commutative ring $R$ with identity. Write $\operatorname{Ann}_R(M)$ for the ideal of scalars killing every element of $M$. Then

$$\dim_R M=\dim\bigl(R/\operatorname{Ann}_R(M)\bigr).$$

The left side is the dimension of the support and the right side is the Krull dimension of the quotient ring. No Noetherian hypothesis on $R$ is needed. The formula includes $M=0$, with the dimension of an empty spectrum or support taken to be $-\infty$.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (13.27)(3), p. 80, identifies the support of a finitely generated module with the primes containing its annihilator; (21.1), p. 124, measures dimension by chains **for nonzero modules**. The pinned equality includes the zero module.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.supportDim_eq_ringKrullDim_quotient_annihilator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/KrullDimension/Module.lean#L47 "Module.supportDim_eq_ringKrullDim_quotient_annihilator").
