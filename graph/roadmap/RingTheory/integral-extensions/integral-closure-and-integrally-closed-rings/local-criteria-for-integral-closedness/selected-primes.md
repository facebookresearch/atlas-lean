# Testing integral closedness at a selected set of primes

Let $R$ be an integral domain with fraction field $K$. Let $E$ be any set of prime ideals of $R$. For $\mathfrak p\in E$, identify $R_{\mathfrak p}$ with the subring of $K$ consisting of fractions whose denominators can be chosen outside $\mathfrak p$. Suppose both that $R_{\mathfrak p}$ is integrally closed for every $\mathfrak p\in E$ and that

$$R=\bigcap_{\mathfrak p\in E}R_{\mathfrak p}\quad\text{inside }K.$$

Then $R$ is integrally closed. The equality of the intersection with $R$ is a hypothesis for a selected set of primes.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegrallyClosed.of_localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/IntegrallyClosed.lean#L58 "IsIntegrallyClosed.of_localization").
