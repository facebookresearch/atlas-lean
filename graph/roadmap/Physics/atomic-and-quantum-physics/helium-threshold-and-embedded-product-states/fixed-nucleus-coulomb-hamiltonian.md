# Fixed-nucleus Coulomb Hamiltonian for one or two electrons

Fix a nucleus at the origin with attractive coupling $\gamma>0$. For $N\in\{1,2\}$ let $x_j\in\mathbb R^3$ be the position of electron $j$. Use the full spatial Hilbert space $L^2(\mathbb R^{3N};\mathbb C)$ with Lebesgue measure and the operator domain $H^2(\mathbb R^{3N};\mathbb C)$, with weak derivatives through order two in $L^2$.

The fixed-nucleus Hamiltonian on this domain is

$$
H^{(N)}=-\sum_{j=1}^N\Delta_{x_j}-\sum_{j=1}^N\frac{\gamma}{|x_j|}+\sum_{1\le j<k\le N}\frac{\eta}{|x_j-x_k|}.
$$

The potential terms act by multiplication almost everywhere. For one electron the pair sum is empty; write $h_\gamma=H^{(1)}$. For two electrons write $H_\eta=H^{(2)}$, where $\eta\ge0$ is the repulsive coupling. At $\eta=0$ omit the pair term but retain both nuclear attractions.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb R^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use $k=p=2$ on the real and imaginary parts.
- [Weak Laplacian on a set](../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md)
- [Fourier realization of the negative Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sum of two partial semilinear maps](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/operator-sum-on-the-common-domain.md)

## Proof depends on

- [Decaying and square-integrable potential terms](../../../Analysis/operator-theory/compact-and-fredholm/compact-operators/potential-criteria-for-the-free-laplacian/decaying-and-square-integrable-potential-terms.md): one-electron domain.
- [Orthogonal coordinate split for two Coulomb particles](../free-center-of-mass-and-coulomb-spectrum/orthogonal-coordinate-split-for-two-coulomb-particles.md): relative coordinate for the pair potential.
- [Kato's bound for potentials lifted from at most three coordinates](kato-bound-for-lifted-potentials.md): two-electron domain.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=289), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), author's online edition. §10.2, (10.5), p. 258, gives the one-electron operator. §11.1, end of p. 276 and (11.6)–(11.8), p. 277, specifies the fixed nucleus, Coulomb interactions and operator domain; (11.3)–(11.4), pp. 275–276, gives the relative coordinate. Both couplings in (11.7) are positive; [§11.2, (11.20), p. 281](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), explicitly treats the two-electron case with zero repulsion.
- Teschl, same edition, [§7.2, (7.21)–(7.23) and the following paragraph, p. 195](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=207), for the weak-derivative description of the domain; §7.3, (7.28)–(7.32), pp. 197–198, for the spatial Hilbert space and kinetic normalization. See §2.2, (2.15), p. 66, for multiplication operators.
