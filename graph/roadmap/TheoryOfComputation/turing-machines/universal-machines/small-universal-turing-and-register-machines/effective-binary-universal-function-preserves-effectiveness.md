# Effective binary universal functions simulate only effective functions

If a set of unary partial functions over a countable effective domain includes an effective successor function and admits an effective binary universal function over any countable effective domain via a common injective representation, then every function in the set is effective.

Let $C$ and $D$ be countable effective domains, and let $\Phi$ be a set of unary partial functions over $C$ that contains an effective successor function $s : C \to C$ enumerating $C$.

**Theorem (Dershowitz–Falkovich, single-representation form).** If there exist an effective binary partial function $\psi : D \times D \rightharpoonup D$, a common injective representation $\rho : C \hookrightarrow D$ ($\sigma = \rho$), and an encoding $\# : \Phi \to D$ such that $\psi(\#\varphi, \rho(x)) = \rho(\varphi(x))$ (Kleene equality) for every $\varphi \in \Phi$ and $x \in C$, then every function $\varphi \in \Phi$ is effectively computable.

## Remarks

The source's claims beyond the statement above. Dershowitz and Falkovich (2012, Section 5, Theorem 5, p. 6 of authors' copy) state this theorem for two possibly distinct representations $\rho, \sigma$ via their Proposition 3. Dershowitz and Falkovich (2012, Section 5, p. 6 of authors' copy) also note (without proof) that although an effective non-surjective injection $\rho$ can attach finitely many computable auxiliary values to each input, when both domains are countably infinite, an effective injective representation and universal function can be replaced by an effective bijective representation $\rho'$ and a universal function $\psi'$.

## Depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Proof depends on

- [Effective simulation of an effective successor forces an effective representation](effective-simulation-of-successor-forces-effective-representation.md)

## Sources

- N. Dershowitz and E. Falkovich, "Honest universality", *Philosophical Transactions of the Royal Society A* 370(1971):3340–3348, 2012, [doi:10.1098/rsta.2012.0220](https://doi.org/10.1098/rsta.2012.0220); read in the authors' PDF copy ([PDF](https://www.cs.tau.ac.il/~nachumd/papers/HonestUniversality.pdf), pages 1–11): Section 4 (p. 5, $\sigma = \rho$ case) and Section 5, Theorem 5 (p. 6, restricted here to $\sigma = \rho$ and an effective source successor $s$).
- U. Boker and N. Dershowitz, "Honest Computability and Complexity", in *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Outstanding Contributions to Logic 10, Springer, 2016, pp. 151–173, [doi:10.1007/978-3-319-41842-1_6](https://doi.org/10.1007/978-3-319-41842-1_6); read in the authors' PDF copy ([PDF](https://faculty.runi.ac.il/udiboker/files/Honest.pdf), pages 1–22): Section 6.5, Lemma 8 (p. 11).
