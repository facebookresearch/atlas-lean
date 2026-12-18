# Effective simulation of successor and identity forces effective representations

Whenever a successor function and the identity function on a countable effective domain are effectively simulated over another countable effective domain via injective representations $\rho$ and $\sigma$, both $\rho$ and $\sigma$ are necessarily effectively computable.

Let $C$ and $D$ be countable effective domains, let $s : C \to C$ be a successor function enumerating $C = \{s^n(e) : n \in \mathbb{N}\}$ from a base element $e \in C$, and let $i : C \to C$ be the identity function $i(x) = x$. Let $\rho, \sigma : C \hookrightarrow D$ be injective representations.

**Lemma (Dershowitz–Falkovich).** If there exist effective partial functions $\widehat{s}, \widehat{i} : D \rightharpoonup D$ that simulate $s$ and $i$ via $\rho$ and $\sigma$ (that is, $\widehat{s} \sqsupseteq_\rho^\sigma s$ and $\widehat{i} \sqsupseteq_\rho^\sigma i$, meaning $\sigma(s(x)) = \widehat{s}(\rho(x))$ and $\sigma(x) = \widehat{i}(\rho(x))$ for every $x \in C$), then both $\rho$ and $\sigma$ are effectively computable over $C \cup D$.

## Depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Proof depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Sources

- N. Dershowitz and E. Falkovich, "Honest universality", *Philosophical Transactions of the Royal Society A* 370(1971):3340–3348, 2012, [doi:10.1098/rsta.2012.0220](https://doi.org/10.1098/rsta.2012.0220); read in the authors' PDF copy ([PDF](https://www.cs.tau.ac.il/~nachumd/papers/HonestUniversality.pdf), pages 1–11): Section 4, Proposition 3 (p. 5).
