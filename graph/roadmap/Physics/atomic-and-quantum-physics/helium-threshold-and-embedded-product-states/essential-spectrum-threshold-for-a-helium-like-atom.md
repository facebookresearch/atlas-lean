# Essential spectrum threshold for a helium-like atom

Fix the nucleus at the origin, and let $x_1,x_2\in\mathbb R^3$ be the electron coordinates. Use the full spatial Hilbert space $L^2(\mathbb R^6;\mathbb C)$ and the operator domain $H^2(\mathbb R^6;\mathbb C)$. In the normalization with kinetic term $-\Delta$ per electron, write

$$H_\eta=-\Delta_{x_1}-\Delta_{x_2}-\frac{\gamma}{|x_1|}-\frac{\gamma}{|x_2|}+\frac{\eta}{|x_1-x_2|},\qquad \gamma>0,\quad\eta\ge0.$$

Then $\sigma_{\rm ess}(H_\eta)=[-\gamma^2/4,\infty)$. Here the essential spectrum omits isolated eigenvalues of finite multiplicity. Its lower endpoint is the ground energy of **one** electron bound to the nucleus, not the ground energy of the two-electron operator.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take order two and exponent two, applied componentwise to real and imaginary parts.
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Expansion

Attach the fixed-nucleus HVZ formula (Theorem 11.2, (11.9), p. 278). For the residual one-electron ion, (10.5)–(10.6), p. 258, place the essential spectrum at $[0,\infty)$, and Theorem 10.10, (10.64), p. 268, identifies the lowest eigenvalue as $-\gamma^2/4$. Together they give the bottom of the whole one-electron spectrum required in (11.9). At zero repulsion the same threshold follows from the noninteracting tensor sum.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.2, helium-like example (11.19), p. 281, from Theorem 11.2, (11.9), p. 278, and the one-electron essential spectrum in (10.6), p. 258, and the eigenvalues in (10.64), p. 268; fixed-nucleus model and domain in §11.1, (11.6)–(11.8), pp. 276–277.
