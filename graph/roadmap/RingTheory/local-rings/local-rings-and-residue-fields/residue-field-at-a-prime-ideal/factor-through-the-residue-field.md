# Factoring a ring map through the residue field at a prime

Let $R$ be a commutative ring with identity and $\mathfrak p$ a prime ideal. Write $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$ for the residue field at that prime. Suppose $f:R\to S$ is a unital homomorphism to a commutative ring $S$. Assume $f(a)=0$ for every $a\in\mathfrak p$ and $f(s)$ is a unit of $S$ for every $s\in R\setminus\mathfrak p$. There is an induced unital ring map $\bar f:\kappa(\mathfrak p)\to S$ through which $f$ factors: on the residue of $a/1$ it has value $f(a)$.

The hypothesis outside the prime requires units in the target, not just elements distinct from zero. The target need not be a field.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, §(1.6), pp. 3–4, and Theorem (11.5), p. 66, for the factorization properties of quotients and localizations; Corollary (12.23), p. 75, for the identification used here. The constructed map for these two hypotheses together is the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.ResidueField.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean#L208 "Ideal.ResidueField.lift").
