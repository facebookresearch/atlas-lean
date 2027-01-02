# Integral closedness can be tested at the nonzero maximal ideals

Let $R$ be an integral domain with fraction field $K$. Suppose that for every **nonzero** maximal ideal $\mathfrak m$ of $R$, the localization $R_{\mathfrak m}$ is integrally closed in its fraction field. Then $R$ is integrally closed in $K$. The test imposes no further intersection hypothesis and requires neither finite generation nor Noetherianity. If $R$ is a field, there are no nonzero maximal ideals to test.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 6.16(c) ⇒ (a), p. 29, for the implication with **all** maximal ideals. The pinned theorem omits the zero ideal from the tests, including when the domain is a field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegrallyClosed.of_localization_maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L69 "IsIntegrallyClosed.of_localization_maximal").
