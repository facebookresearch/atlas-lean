# Spectrum of the three-dimensional hydrogen operator

For $\gamma>0$ let

$$H=-\Delta-\frac{\gamma}{|x|},\qquad D(H)=H^2(\mathbb R^3),$$

act in [$L^2(\mathbb R^3;\mathbb C)$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with $H^2$ the [Sobolev space](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md) of order two and exponent two, applied componentwise to real and imaginary parts. Then $H$ is [self-adjoint](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md) and [bounded from below](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md), its essential spectrum (the [spectrum](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md) with the isolated eigenvalues of finite multiplicity removed) is $[0,\infty)$, and its [eigenvalues](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md) are exactly

$$E_n=-\frac{\gamma^2}{4(n+1)^2},\qquad n=0,1,2,\ldots .$$

Each eigenvalue is isolated and of finite multiplicity, the $E_n$ increase strictly to $0$, and

$$\sigma(H)=\{E_n:n\ge0\}\cup[0,\infty),\qquad \inf\sigma(H)=E_0=-\frac{\gamma^2}{4}.$$

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Lower bound for a symmetric Hilbert-space operator](../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Self-adjointness of the free Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)
- [Energy balance for a degree-minus-one potential](../dilations-and-the-hydrogen-virial-identity/energy-balance-for-a-degree-minus-one-potential.md)
- [Negative Coulomb trial states by spatial dilation](../dilations-and-the-hydrogen-virial-identity/negative-coulomb-trial-states-by-spatial-dilation.md)
- [Trial-space bound for half-line spectral projections](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/trial-space-bound-for-half-line-spectral-projections.md)
- [Reducing spherical harmonic channels of a radial potential](../angular-channels-and-the-radial-origin-condition/reducing-spherical-harmonic-channels-of-a-radial-potential.md)
- [Reduced radial Coulomb operator](reduced-radial-coulomb-operator.md)
- [Reducing subspace of a partially defined operator](../../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/reducing-subspace-of-a-partially-defined-operator.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Radial Coulomb eigenvalues at fixed orbital index](eigenvalues-at-fixed-orbital-index.md)

## Expansion

- Prove that the Coulomb potential is relatively compact with respect to the [self-adjoint operator $-\Delta$ on $H^2(\mathbb R^3)$](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md), so that $H$ is self-adjoint, bounded from below and $\sigma_{\rm ess}(H)=[0,\infty)$ (Teschl, 2014, §10.1, Theorem 10.2 and its proof, p. 258, applied in (10.5)–(10.7), pp. 258–259).
- Prove that every eigenvalue of $H$ is negative by the [energy balance for a degree-minus-one potential](../dilations-and-the-hydrogen-virial-identity/energy-balance-for-a-degree-minus-one-potential.md), and that the [dilated trial states](../dilations-and-the-hydrogen-virial-identity/negative-coulomb-trial-states-by-spatial-dilation.md) with disjoint supports make the [spectral projection](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md) of $(-\infty,0)$ [infinite-dimensional](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/trial-space-bound-for-half-line-spectral-projections.md), so that $\sigma_p(H)=\sigma_d(H)$ is an increasing sequence of negative numbers accumulating only at $0$ (Teschl, 2014, §10.2, Theorem 10.4 and Corollary 10.5 with its proof, pp. 259–260).
- Prove that the [spherical-harmonic channels](../angular-channels-and-the-radial-origin-condition/reducing-spherical-harmonic-channels-of-a-radial-potential.md) [reduce](../../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/reducing-subspace-of-a-partially-defined-operator.md) $H$, so that $H$ is unitarily equivalent to the orthogonal sum over $\ell\ge0$ and $|m|\le\ell$ of the [reduced radial Coulomb operators](reduced-radial-coulomb-operator.md) $A_\ell$ (stated without proof in Teschl, 2014, §10.4, (10.45)–(10.50), pp. 265–266, with Theorem 10.9, p. 266).
- Prove that the eigenvalues of $A_\ell$ are exactly the numbers $-\gamma^2/(4(j+\ell+1)^2)$, $j\ge0$ ([Radial Coulomb eigenvalues at fixed orbital index](eigenvalues-at-fixed-orbital-index.md)).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=270), 2nd ed., AMS Graduate Studies in Mathematics 157, 2014, author's online edition (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), read: §10.1, Theorem 10.2, p. 258; §10.2, (10.5)–(10.7), Theorem 10.4 and Corollary 10.5, pp. 258–260; §10.4, (10.45)–(10.50), pp. 265–266, Theorem 10.9, p. 266, and Theorem 10.10, (10.64), pp. 268–269; essential spectrum as in §6.4, p. 170. The book assumes all Hilbert spaces separable (§1.4, p. 48). Its errata list one correction in this range, on p. 268 (the degree of $L_j^{(k)}$ is $j$), which does not affect the eigenvalues.
