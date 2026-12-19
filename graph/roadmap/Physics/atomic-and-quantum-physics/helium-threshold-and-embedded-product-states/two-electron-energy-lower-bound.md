# Lower bound for the full two-electron energy

Fix $\gamma>0$ and $\eta\ge0$. Write $x_1,x_2\in\mathbb R^3$ for the positions of the two electrons relative to the nucleus at the origin. On $L^2(\mathbb R^6;\mathbb C)$ let $H_\eta$ be the fixed-nucleus two-electron Hamiltonian with attraction $-\gamma/|x_j|$ for each electron, repulsion $\eta/|x_1-x_2|$ and kinetic energy $-\Delta_{x_1}-\Delta_{x_2}$. Then $H_\eta\ge-\gamma^2 I/2$, where $I$ is the identity: for every $\Psi\in H^2(\mathbb R^6;\mathbb C)$,

$$
\langle\Psi,H_\eta\Psi\rangle\ge-\frac{\gamma^2}{2}\|\Psi\|_2^2.
$$

This is a lower bound on the full spatial space. It does not identify the spectral minimum for $\eta>0$ or the essential-spectrum threshold.

## Depends on

- [Fixed-nucleus two-electron Hamiltonian](two-electron-fixed-nucleus-hamiltonian.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^k(\mathbb R^d;\mathbb C)$ means order $k$, exponent two, applied to the real and imaginary parts.
- [Lower bound for a symmetric Hilbert-space operator](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)

## Proof depends on

- [Expectation of the free kinetic energy](expectation-of-the-free-kinetic-energy.md)
- [One-electron bound with the other coordinate retained](one-electron-bound-with-a-spectator.md)
- [Nonnegative energy of the electron pair interaction](nonnegative-electron-pair-energy.md)
- [Relative bound and noncompactness of the pair potential](../free-center-of-mass-and-coulomb-spectrum/relative-bound-and-noncompactness-of-the-pair-potential.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §11.2, (11.21) and the preceding positivity argument, p. 281; §11.1, (11.6)–(11.8), p. 277. The one-electron comparison uses (10.6), p. 258, and Theorem 10.10, (10.64), p. 268.
- Douglas Lundholm, [*Methods of Modern Mathematical Physics: Uncertainty and Exclusion Principles in Quantum Mechanics*](https://arxiv.org/pdf/1805.03063v1), KTH lecture notes, arXiv:1805.03063v1 (2018), §7.1, Theorem 7.1 and the first inequality of its proof, pp. 94–95, for discarding the nonnegative interactions.
