# Typical decompositions satisfy von Neumann's matrix-element condition

This is the probabilistic half of von Neumann's quantum ergodic theorem. When every macroscopic subspace is large compared with the logarithm of the dimension, but small compared with the dimension itself, most orthogonal decompositions with the given dimensions have the small energy-basis matrix elements that [force normality for every initial wave function](normality-from-small-energy-basis-matrix-elements.md).

There is a universal constant $C_1$ with the following property. Let $\varepsilon, \delta, \delta' > 0$, let $\mathcal H$ be a complex Hilbert space of finite dimension $D$, and let $H$ be a self-adjoint operator on $\mathcal H$ without resonances (as in [the time-averaged deviation bound](time-averaged-macroscopic-deviation-without-resonances.md)) with orthonormal eigenbasis $\varphi_1, \dots, \varphi_D$. Let $n$ and $d_1, \dots, d_n$ be natural numbers with $d_1 + \dots + d_n = D$ and, for every $\nu$,

$$
\max\!\left(C_1,\frac{10 n^2}{\varepsilon^2\delta'\delta}\right)\log D < d_\nu < \frac{D}{C_1}.
$$

Then, under the [unitarily invariant distribution of orthogonal decompositions](../../../MeasureTheory/haar-measure/unitarily-invariant-distribution-of-orthogonal-decompositions.md) $\mathcal D = \{\mathcal H_\nu\}$ with $\dim \mathcal H_\nu = d_\nu$ and projections $P_\nu$, the decompositions for which every $\nu$ satisfies

$$
\max_{\alpha \neq \beta} |\langle \varphi_\alpha, P_\nu \varphi_\beta \rangle|^2 + \max_\alpha \Big( \langle \varphi_\alpha, P_\nu \varphi_\alpha \rangle - \frac{d_\nu}{D} \Big)^2 < \varepsilon^2 \, \frac{d_\nu}{nD} \, \frac{\delta'}{n}
$$

have probability at least $1 - \delta$.

The theorem concerns typical decompositions for a fixed Hamiltonian, equivalently typical Hamiltonians with given spectrum for a fixed decomposition. It does not show that a given macroscopic decomposition of a given physical system satisfies the condition above.

## Depends on

- [Time-averaged macroscopic deviation for a Hamiltonian without resonances](time-averaged-macroscopic-deviation-without-resonances.md)
- [Unitarily invariant distribution of orthogonal decompositions](../../../MeasureTheory/haar-measure/unitarily-invariant-distribution-of-orthogonal-decompositions.md)

## Proof depends on

- [Expected maximal matrix elements of a Haar-random projection](von-neumann-quantum-ergodic-theorem-proof/expected-maximal-matrix-elements-of-a-haar-random-projection.md)
- [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

This node is to be broken down further. A good expansion adds a page that combines the per-$\nu$ bounds of [the expected maximal matrix elements](von-neumann-quantum-ergodic-theorem-proof/expected-maximal-matrix-elements-of-a-haar-random-projection.md) and [Markov's inequality](../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md) over all $n$ macro-spaces at once, as the statement requires: the union bound over $\nu$ that assembles them under the dimension condition.

## Remarks

There is a universal constant $C_1$ such that, whenever $d_1 + \dots + d_n = D$ and for every $\nu$ $\max\!\left(C_1,\frac{10 n^2}{\varepsilon^2\delta'\delta}\right)\log D < d_\nu < \frac{D}{C_1}$, the decompositions with these dimensions satisfying the condition of part 1 have probability at least $1 - \delta$ under the unitarily invariant distribution (the image of Haar measure on $U(D)$).

The theorem concerns typical decompositions for a fixed Hamiltonian, equivalently typical Hamiltonians with given spectrum for a fixed decomposition. It does not show that a given macroscopic decomposition of a given physical system satisfies the condition of part 1.

Here part 1 is [normality from small energy-basis matrix elements](normality-from-small-energy-basis-matrix-elements.md).

## Sources

- S. Goldstein, J. L. Lebowitz, R. Tumulka and N. Zanghì, "Long-time behavior of macroscopic quantum systems", *The European Physical Journal H* 35 (2010), 173–200, [Appendix A of arXiv:1003.2129v2](https://arxiv.org/abs/1003.2129v2): the second assertion of Theorem 1, p. 27, with the dimension condition in Eq. (76) and the matrix-element condition in Eq. (75). [doi:10.1140/epjh/e2010-00007-7](https://doi.org/10.1140/epjh/e2010-00007-7)
- S. Goldstein, J. L. Lebowitz, C. Mastrodonato, R. Tumulka and N. Zanghì, "Normal typicality and von Neumann's quantum ergodic theorem", *Proceedings of the Royal Society A* 466 (2010), 3203–3224, read in [arXiv:0907.0108v3](https://arxiv.org/abs/0907.0108v3) (not checked against the published text): Theorem 1 and its proof, p. 13, Eqs. (49)–(50), from Lemma 4, Eqs. (46)–(48), Markov's inequality, and the bound of Lemma 2, Eq. (37), p. 11. [doi:10.1098/rspa.2009.0635](https://doi.org/10.1098/rspa.2009.0635)
- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, §2.4–2.5, Eqs. (86)–(107), and Appendix A.4–A.5 (the translation's numbering). [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- J. von Neumann, "Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik", *Zeitschrift für Physik* 57 (1929), 30–70. [doi:10.1007/BF01339852](https://doi.org/10.1007/BF01339852)
