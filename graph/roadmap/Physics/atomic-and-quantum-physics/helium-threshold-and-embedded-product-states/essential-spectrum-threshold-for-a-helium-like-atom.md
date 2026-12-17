# Essential spectrum threshold for a helium-like atom

Fix the nucleus at the origin, and let $x_1,x_2\in\mathbb R^3$ be the electron coordinates. Use the self-adjoint realization on the full spatial Hilbert space $L^2(\mathbb R^6;\mathbb C)$ and the operator domain $H^2(\mathbb R^6;\mathbb C)$. In the normalization with kinetic term $-\Delta$ per electron, write

$$H_\eta=-\Delta_{x_1}-\Delta_{x_2}-\frac{\gamma}{|x_1|}-\frac{\gamma}{|x_2|}+\frac{\eta}{|x_1-x_2|},\qquad \gamma>0,\quad\eta\ge0.$$

Then $\sigma_{\rm ess}(H_\eta)=[-\gamma^2/4,\infty)$. Here the essential spectrum omits isolated eigenvalues of finite multiplicity. Its lower endpoint is the ground energy of **one** electron bound to the nucleus, not the ground energy of the two-electron operator.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take order two and exponent two, applied componentwise to real and imaginary parts.
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Expansion

For positive electron repulsion, attach the fixed-nucleus HVZ formula, Theorem 11.2, (11.9), p. 278. The escaping-electron inclusion needs the translated-product estimate (11.10)–(11.11), p. 279, in addition to the singular-sequence criterion. The reverse inclusion uses the far-electron cutoffs and needs the IMS identity (Lemma 11.3), relative compactness of the localization error (Lemma 11.5 and (11.15)), and the lower bound for the decoupled channels ((11.16)–(11.18)). At zero repulsion, separately derive the essential threshold from the self-adjoint tensor sum of the two one-electron operators. The ordinary-spectrum sum formula (4.55), p. 144, does not by itself distinguish essential spectrum from isolated eigenvalues of finite multiplicity.

## Proof depends on

- [Self-adjointness for coordinate-block potentials](coordinate-block-kato-self-adjointness.md)
- [Spectral minimum of the one-electron Coulomb operator](one-electron-coulomb-spectral-minimum.md)
- [Smooth cutoffs selecting an electron far from the nucleus](far-electron-cutoffs.md)
- [Singular sequences and the essential spectrum of a self-adjoint operator](../../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/singular-sequences.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.2, helium-like example (11.19), p. 281, from Theorem 11.2, (11.9), p. 278, and the one-electron essential spectrum in (10.6), p. 258, and the eigenvalues in (10.64), p. 268; fixed-nucleus model and domain in §11.1, (11.6)–(11.8), pp. 276–277. The interaction assumption in (11.7) is strictly positive; the example immediately after (11.20), p. 281, applies (11.19) at zero electron repulsion.
