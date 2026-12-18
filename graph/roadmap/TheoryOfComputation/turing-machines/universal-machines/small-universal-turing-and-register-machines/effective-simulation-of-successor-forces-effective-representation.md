# Effective simulation of an effective successor forces an effective representation

Whenever an effective successor function enumerating a countable effective domain is effectively simulated over another countable effective domain via a single injective representation $\rho$, both $\rho$ and its partial inverse $\rho^{-1}$ on $\rho(C)$ are necessarily effectively computable.

Let $C$ and $D$ be countable effective domains (each equipped with an effective equality test), let $s : C \to C$ be an effective successor function enumerating $C = \{s^n(e) : n \in \mathbb{N}\}$ from a base element $e \in C$, and let $\rho : C \hookrightarrow D$ be a single injective representation ($\sigma = \rho$).

**Lemma (Boker–Dershowitz; Dershowitz–Falkovich).** If there exists an effective partial function $\widehat{s} : D \rightharpoonup D$ that simulates $s$ via $\rho$ (that is, $\widehat{s} \sqsupseteq_\rho s$, meaning $\rho(s(x)) = \widehat{s}(\rho(x))$ for every $x \in C$), then $\rho$ is effectively computable over $C \cup D$, and its partial inverse $\rho^{-1} : \rho(C) \to C$ is effectively computable on $\rho(C)$.

## Remarks

The source's claims beyond the statement above. Dershowitz and Falkovich (2012, Section 4, p. 5 of authors' copy) note the single-representation case $\sigma = \rho$, citing Boker and Dershowitz (2006, proof of Theorem 4.7) (not read; unverified), and also state a two-representation ($\rho \neq \sigma$) Proposition 3 assuming effective simulations of both successor and identity.

## Depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Proof depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Sources

- N. Dershowitz and E. Falkovich, "Honest universality", *Philosophical Transactions of the Royal Society A* 370(1971):3340–3348, 2012, [doi:10.1098/rsta.2012.0220](https://doi.org/10.1098/rsta.2012.0220); read in the authors' PDF copy ([PDF](https://www.cs.tau.ac.il/~nachumd/papers/HonestUniversality.pdf), pages 1–11): Section 3 (p. 4, effective successor functions and effective inverses of effective injections) and Section 4 (p. 5, paragraph before Proposition 3 for the $\sigma = \rho$ case).
- U. Boker and N. Dershowitz, "Honest Computability and Complexity", in *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Outstanding Contributions to Logic 10, Springer, 2016, pp. 151–173, [doi:10.1007/978-3-319-41842-1_6](https://doi.org/10.1007/978-3-319-41842-1_6); read in the authors' PDF copy ([PDF](https://faculty.runi.ac.il/udiboker/files/Honest.pdf), pages 1–22): Section 6.5, Lemma 8 (p. 11, inductive computability of $\rho$ and $\rho^{-1}$ from a simulated successor on $\mathbb{N}$ and from domain generators).
