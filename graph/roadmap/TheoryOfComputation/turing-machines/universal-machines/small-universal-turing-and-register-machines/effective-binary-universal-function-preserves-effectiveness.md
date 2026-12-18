# Effective binary universal functions simulate only effective functions

If a set of unary partial functions over a countable effective domain includes a successor function and the identity function and admits an effective binary universal function over any countable effective domain, then every function in the set is effective.

Let $C$ and $D$ be countable effective domains, and let $\Phi$ be a set of unary partial functions over $C$ that contains a successor function $s : C \to C$ (enumerating $C$) and the identity function $i : C \to C$.

**Theorem (Dershowitz–Falkovich).** If there exists an effective binary partial function $\psi : D \times D \rightharpoonup D$ that is universal for $\Phi$ (via some injective representations $\rho, \sigma : C \hookrightarrow D$ and encoding $\# : \Phi \to D$), then every function $\varphi \in \Phi$ is effectively computable.

## Remarks

The source's claims beyond the statement above. Dershowitz and Falkovich (2012, Section 5, p. 6 of authors' copy) note that although an effective non-surjective injection $\rho$ can still attach finitely many computable auxiliary values to each input, any effective injective representation and universal function can be replaced by an effective bijective representation $\rho'$ and a universal function $\psi'$ carrying the full computation.

## Depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Proof depends on

- [Effective simulation of successor and identity forces effective representations](effective-simulation-of-successor-and-identity-forces-effective-representations.md)

## Sources

- N. Dershowitz and E. Falkovich, "Honest universality", *Philosophical Transactions of the Royal Society A* 370(1971):3340–3348, 2012, [doi:10.1098/rsta.2012.0220](https://doi.org/10.1098/rsta.2012.0220); read in the authors' PDF copy ([PDF](https://www.cs.tau.ac.il/~nachumd/papers/HonestUniversality.pdf), pages 1–11): Section 5, Theorem 5 (p. 6).
