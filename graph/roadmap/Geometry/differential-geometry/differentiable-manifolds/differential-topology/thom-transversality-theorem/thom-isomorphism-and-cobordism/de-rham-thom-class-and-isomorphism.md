# Thom class and real de Rham Thom isomorphism

Over a smooth manifold $M$ admitting a finite good cover, every oriented smooth real vector bundle $\pi : E \to M$ of rank $r$ admits a unique Thom class $\Phi(E) \in H^r_{\mathrm{cv}}(E)$ with compact vertical support whose integral over every fiber equals one, and wedging with $\Phi(E)$ defines the de Rham Thom isomorphism $H^k_{\mathrm{dR}}(M) \xrightarrow{\sim} H^{k+r}_{\mathrm{cv}}(E)$.

Let $\pi : E \to M$ be an oriented smooth real vector bundle of rank $r \ge 1$ over a smooth manifold $M$ without boundary admitting a finite good open cover. Let $\Omega^*_{\mathrm{cv}}(E)$ denote the complex of smooth forms on $E$ whose support intersects $\pi^{-1}(K)$ in a compact set for every compact $K \subseteq M$, with cohomology $H^*_{\mathrm{cv}}(E)$, and let $\pi_* : H^{k+r}_{\mathrm{cv}}(E) \to H^k_{\mathrm{dR}}(M)$ be integration along the oriented fibers of $E$.

Then:

**Thom isomorphism.** Integration along the fiber $\pi_*$ from $H^{k+r}_{\mathrm{cv}}(E)$ to $H^k_{\mathrm{dR}}(M)$ is an isomorphism for every $k \ge 0$ (and $H^j_{\mathrm{cv}}(E) = 0$ for $j < r$).

**Thom class.** There exists a unique class $\Phi(E) \in H^r_{\mathrm{cv}}(E)$ (the **Thom class** of $E$) such that $\pi_* \Phi(E) = 1 \in H^0_{\mathrm{dR}}(M)$ (equivalently, $\int_{E_x} \Phi(E)|_{E_x} = 1$ on every fiber $E_x$), and the inverse of $\pi_*$ is the Thom map

$$\mathcal{T} : H^k_{\mathrm{dR}}(M) \xrightarrow{\;\sim\;} H^{k+r}_{\mathrm{cv}}(E), \qquad \mathcal{T}([\omega]) = [\pi^* \omega \wedge \Phi(E)].$$

## Depends on

- [De Rham complex and de Rham cohomology](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Poincaré lemma for de Rham cohomology of Euclidean space](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/poincare-lemma-euclidean.md)
- [Mayer–Vietoris sequences for de Rham cohomology](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/mayer-vietoris-for-de-rham-cohomology.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Poincaré lemma for de Rham cohomology of Euclidean space](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/poincare-lemma-euclidean.md)
- [Mayer–Vietoris sequences for de Rham cohomology](../../../differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/mayer-vietoris-for-de-rham-cohomology.md)
- [Existence of smooth partitions of unity](../../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §6, Theorem 6.17 and Proposition 6.18, pp. 63–66.
