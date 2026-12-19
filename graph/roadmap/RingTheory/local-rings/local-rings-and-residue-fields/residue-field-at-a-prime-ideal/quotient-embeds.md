# The quotient by a prime embeds in its residue field

Let $R$ be a commutative ring with identity and $\mathfrak p$ a prime ideal. Write $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$ for the residue field at that prime. The homomorphism $R/\mathfrak p\to\kappa(\mathfrak p)$ that sends the class of $r$ to the residue of $r/1$ is injective. Its source is the quotient domain, not $R$ itself. The prime need not be maximal.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, §(11.3), p. 66, for the inclusion of a domain into its fraction field, and Corollary (12.23), p. 75, identifying the fraction field of the quotient by a prime with its residue field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.injective_algebraMap_quotient_residueField](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean#L100 "Ideal.injective_algebraMap_quotient_residueField").
