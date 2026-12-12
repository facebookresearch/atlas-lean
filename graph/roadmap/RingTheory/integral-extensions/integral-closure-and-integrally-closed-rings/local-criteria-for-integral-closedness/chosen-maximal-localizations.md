# Testing integral closedness with chosen models of the local rings

Let $R$ be an integral domain. For every maximal ideal $\mathfrak m$ of $R$, choose a commutative $R$-algebra $B_{\mathfrak m}$ that is a localization of $R$ at $R\setminus\mathfrak m$: its structure map exhibits $B_{\mathfrak m}$ as $R_{\mathfrak m}$ up to $R$-algebra isomorphism. If each $B_{\mathfrak m}$ is integrally closed, then $R$ is integrally closed. Here a domain is integrally closed when every element of its fraction field satisfying a monic polynomial over it belongs to the domain. This version quantifies over all maximal ideals, and the rings supplied need not be a particular construction of the localizations.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 6.16(c) ⇒ (a), p. 29, for the canonical localizations of a domain at all maximal ideals. The formulation allowing independently chosen algebra models is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegrallyClosed.of_isLocalization_maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L91 "IsIntegrallyClosed.of_isLocalization_maximal").
