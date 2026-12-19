# Maps out of a prime residue field are determined on the original ring

Let $R$ be a commutative ring with identity and $\mathfrak p$ a prime ideal. Write $\kappa(\mathfrak p)=R_{\mathfrak p}/\mathfrak pR_{\mathfrak p}$ for the residue field at that prime. Let $S$ be a commutative ring with identity and $u,v:\kappa(\mathfrak p)\to S$ unital ring maps. Let $\rho:R\to\kappa(\mathfrak p)$ be the canonical map. If $u\circ\rho=v\circ\rho$ as maps from $R$, then $u=v$ on the whole residue field. The test is agreement on the image of $R$; it does not assume that $\rho$ is surjective.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, §(1.6), pp. 3–4, and Theorem (11.5), p. 66, for uniqueness in the separate quotient and localization properties; Corollary (12.23), p. 75, for the fraction-field identification. The equality test for maps out of the residue field is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.ResidueField.ringHom_ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean#L241 "Ideal.ResidueField.ringHom_ext").
