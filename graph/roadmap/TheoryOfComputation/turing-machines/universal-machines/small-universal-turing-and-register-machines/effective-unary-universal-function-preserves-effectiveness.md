# Effective unary universal functions with effective pairing simulate only effective functions

If a set of unary partial functions over a countable effective domain includes an effective successor function and admits an effective unary universal function over any countable effective domain via an effective injective pairing and a common injective representation, then every function in the set is effective.

Let $C$ and $D$ be countable effective domains, and let $\Phi$ be a set of unary partial functions over $C$ that contains an effective successor function $s : C \to C$ enumerating $C$.

**Theorem (Dershowitz–Falkovich; Boker–Dershowitz).** If there exist an effective unary partial function $\psi : D \rightharpoonup D$, an effective injective pairing function $\langle \cdot, \cdot \rangle : D \times D \hookrightarrow D$, a common injective representation $\rho : C \hookrightarrow D$ ($\sigma = \rho$), and an encoding $\# : \Phi \to D$ such that $\psi(\langle \#\varphi, \rho(x) \rangle) = \rho(\varphi(x))$ (Kleene equality) for every $\varphi \in \Phi$ and $x \in C$, then every function $\varphi \in \Phi$ is effectively computable.

## Remarks

The source's claims beyond the statement above. Dershowitz and Falkovich (2012, Section 6, Theorem 7, p. 8 of authors' copy) deduce the unary theorem from their binary Theorem 5 under possibly distinct $\rho, \sigma$. Boker and Dershowitz (2016, Section 6.7, Definition 14 and Theorem 15, p. 15 of authors' copy) state the single-representation unary version with domain generators and equality in place of an effective successor.

## Depends on

- [Simulation across domains and honest universality](domain-simulation-and-honest-universality.md)

## Proof depends on

- [Effective binary universal functions simulate only effective functions](effective-binary-universal-function-preserves-effectiveness.md)

## Sources

- N. Dershowitz and E. Falkovich, "Honest universality", *Philosophical Transactions of the Royal Society A* 370(1971):3340–3348, 2012, [doi:10.1098/rsta.2012.0220](https://doi.org/10.1098/rsta.2012.0220); read in the authors' PDF copy ([PDF](https://www.cs.tau.ac.il/~nachumd/papers/HonestUniversality.pdf), pages 1–11): Section 6, Theorem 7 (p. 8, restricted here to $\sigma = \rho$ and an effective source successor $s$).
- U. Boker and N. Dershowitz, "Honest Computability and Complexity", in *Martin Davis on Computability, Computational Logic, and Mathematical Foundations*, Outstanding Contributions to Logic 10, Springer, 2016, pp. 151–173, [doi:10.1007/978-3-319-41842-1_6](https://doi.org/10.1007/978-3-319-41842-1_6); read in the authors' PDF copy ([PDF](https://faculty.runi.ac.il/udiboker/files/Honest.pdf), pages 1–22): Section 6.7, Definition 14 and Theorem 15 (p. 15; single-representation variant with generators and equality in place of an effective successor).
