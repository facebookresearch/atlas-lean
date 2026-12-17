# Euler class as zero-section pullback of the Thom class

Pulling back the de Rham Thom class $\Phi(E) \in H^r_{\mathrm{cv}}(E)$ of an oriented smooth vector bundle $\pi : E \to M$ along the zero section $s_0 : M \to E$ yields the Euler class $e(E) = s_0^* \Phi(E) \in H^r_{\mathrm{dR}}(M)$, which counts zeros of a transverse section and agrees with the Chern–Weil Pfaffian class in even rank.

Let $\pi : E \to M$ be an oriented smooth real vector bundle of rank $r \ge 1$ over a smooth manifold $M$ without boundary admitting a finite good open cover, and let $s_0 : M \to E$ be its zero section.

1. The cohomology class $e(E) = s_0^* \Phi(E) \in H^r_{\mathrm{dR}}(M)$ (viewing $\Phi(E)$ in $H^r_{\mathrm{dR}}(E)$) agrees with $s^* \Phi(E)$ for every smooth section $s : M \to E$, because every smooth section is smoothly homotopic to $s_0$.
2. If $E$ admits a nowhere-vanishing smooth section, then $e(E) = 0$.
3. When $M$ is closed and oriented of dimension $r$ (giving $E$ the base-first product orientation) and $s : M \to E$ is transverse to $s_0(M)$, the zero set $s^{-1}(0)$ is finite and $\int_M e(E)$ equals the signed count of zeros of $s$.
4. When $r$ is odd, reversing the fiber orientation reverses sign while preserving the bundle via $-\operatorname{Id}_E$, forcing $e(E) = 0$ in $H^r_{\mathrm{dR}}(M)$; when $r = 2m$ is even, $s_0^* \Phi(E)$ coincides in $H^{2m}_{\mathrm{dR}}(M)$ with the Chern–Weil Pfaffian Euler class $[\operatorname{Pf}(\frac{1}{2\pi} F_\nabla)]$.

## Depends on

- [Thom class and real de Rham Thom isomorphism](de-rham-thom-class-and-isomorphism.md)
- [Euler class via the Pfaffian in Chern–Weil theory](../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/euler-class-and-pfaffian.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Thom class and real de Rham Thom isomorphism](de-rham-thom-class-and-isomorphism.md)
- [Euler class via the Pfaffian in Chern–Weil theory](../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/euler-class-and-pfaffian.md)
- [Homotopy invariance of de Rham cohomology](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/homotopy-invariance-of-de-rham-cohomology.md)
- [Approximation by maps having zero as a regular value, compact case](../thom-transversality-compact-source-unifo.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §6, pp. 71–75, and Ch. II, §11.
- V. Mathai and D. Quillen, [*Superconnections, Thom classes, and equivariant differential forms*](https://doi.org/10.1016/0040-9383%2886%2990007-8), Topology 25 (1986), 85–110.
