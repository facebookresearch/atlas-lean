# Page's average entanglement entropy

For a uniformly random pure state of a bipartite system of dimensions $m \le n$, the average von Neumann entropy of the smaller subsystem is $\sum_{k=n+1}^{mn} 1/k - (m-1)/(2n)$, which is $\ln m - m/(2n)$ up to a small error. A random state is almost maximally entangled, which underlies the Page curve of black-hole evaporation.

Let $1 \le m \le n$ be integers and $\mathcal{H} = \mathbb{C}^m \otimes \mathbb{C}^n$. Let $\psi$ be a random unit vector distributed according to the unitarily invariant (normalized surface) measure on the unit sphere of $\mathcal{H} \cong \mathbb{C}^{mn}$, let $\rho_A = \operatorname{Tr}_B |\psi\rangle\langle\psi|$ be its [reduced state](density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathbb{C}^m$, and let $S(\rho_A) = -\operatorname{Tr}(\rho_A \ln \rho_A)$ be its [von Neumann entropy](../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md) in nats.

1. $\displaystyle \mathbb{E}\, S(\rho_A) = \sum_{k = n+1}^{mn} \frac{1}{k} - \frac{m - 1}{2n}$.
2. Consequently $0 < \mathbb{E}\, S(\rho_A) - \big(\ln m - \tfrac{m}{2n}\big) \le \tfrac{1}{2n}$, and $\mathbb{E}\, S(\rho_A) \le \ln m$, for all $1 \le m \le n$, with equality in the last bound only for $m = 1$.
3. Boundary cases: for $m = 1$ the sum is empty and $\mathbb{E}\, S = 0$; for $m = n = 2$, $\mathbb{E}\, S = 1/3$.

The von Neumann entropy page of the graph uses $\log_2$; the formulas here are in natural logarithms and differ by the factor $\ln 2$.

## Depends on

- [Density matrices, pure states and reduced states](density-matrices-and-fidelity/density-matrices-and-reduced-states.md): the reduced state $\rho_A$
- [Von Neumann entropy and Holevo information](../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md): the entropy $S$, here in nats

## Proof depends on

- [Bounds for Page's entropy formula](bounds-for-page-s-entropy-formula.md): parts 2 and 3 from part 1
- [Density matrices, pure states and reduced states](density-matrices-and-fidelity/density-matrices-and-reduced-states.md): the spectrum of $\rho_A$ as the squared Schmidt coefficients of $\psi$
- [Von Neumann entropy and Holevo information](../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md): the entropy as the Shannon entropy of the spectrum

## Expansion

This node is to be broken down. The proof needs, as pages: the unitarily invariant probability measure on the unit sphere of $\mathbb{C}^{N}$ and its realization as a normalized complex Gaussian vector; the joint density of the eigenvalues of $\rho_A$, proportional to $\delta(1 - \sum_i \lambda_i)\prod_{i<j}(\lambda_i - \lambda_j)^2 \prod_i \lambda_i^{n-m}$ (the induced measure of Lloyd–Pagels and Życzkowski–Sommers, obtained from the complex Wishart law); the reduction of $\mathbb{E}\sum_i(-\lambda_i\ln\lambda_i)$ to a one-point function of the Laguerre ensemble by removing the trace constraint with a Gamma-distributed normalization; and the evaluation of that one-point integral by orthogonal-polynomial or digamma identities (Foong–Kanno, Sánchez-Ruiz, Sen). Parts 2 and 3 follow from part 1 by the [bounds for Page's formula](bounds-for-page-s-entropy-formula.md). The connection to black holes (Page's argument that the radiation's entanglement entropy follows the smaller of the two subsystem sizes) is physics context, not part of the statement.

## Sources

- D. N. Page, "Average entropy of a subsystem", *Physical Review Letters* 71 (1993), 1291–1294. [doi:10.1103/PhysRevLett.71.1291](https://doi.org/10.1103/PhysRevLett.71.1291)
- S. K. Foong and S. Kanno, "Proof of Page's conjecture on the average entropy of a subsystem", *Physical Review Letters* 72 (1994), 1148–1151. [doi:10.1103/PhysRevLett.72.1148](https://doi.org/10.1103/PhysRevLett.72.1148)
- J. Sánchez-Ruiz, "Simple proof of Page's conjecture on the average entropy of a subsystem", *Physical Review E* 52 (1995), 5653–5655. [doi:10.1103/PhysRevE.52.5653](https://doi.org/10.1103/PhysRevE.52.5653)
- S. Sen, "Average Entropy of a Quantum Subsystem", *Physical Review Letters* 77 (1996), 1–3. [doi:10.1103/PhysRevLett.77.1](https://doi.org/10.1103/PhysRevLett.77.1). Item 1 is Eq. (9) of the arXiv version (titled "Average Entropy of a Subsystem"), $S_{mn} = \sum_{k=n+1}^{mn} 1/k - (m-1)/(2n)$, p. 2: [arXiv:hep-th/9601132](https://arxiv.org/abs/hep-th/9601132)
- S. Lloyd and H. Pagels, "Complexity as thermodynamic depth", *Annals of Physics* 188 (1988), 186–213 (the induced eigenvalue density of a reduced random pure state). [doi:10.1016/0003-4916(88)90094-2](https://doi.org/10.1016/0003-4916%2888%2990094-2)
- K. Życzkowski and H.-J. Sommers, "Induced measures in the space of mixed quantum states", *Journal of Physics A* 34 (2001), 7111–7125. [doi:10.1088/0305-4470/34/35/335](https://doi.org/10.1088/0305-4470/34/35/335)
- L. Susskind and A. Friedman, *Quantum Mechanics: The Theoretical Minimum*, Basic Books, New York, 2014, ISBN 978-0-465-03667-7, Lectures 6 and 7 (entanglement and density matrices). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
