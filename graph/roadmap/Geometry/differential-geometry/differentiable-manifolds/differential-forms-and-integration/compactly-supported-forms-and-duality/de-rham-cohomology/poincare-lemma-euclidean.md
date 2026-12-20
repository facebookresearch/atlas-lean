# Poincaré lemma for de Rham cohomology of Euclidean space

Every smooth closed $k$-form ($k \ge 1$) on a star-shaped open subset of $\mathbb{R}^n$ is exact, giving $H^k_{\mathrm{dR}}(\mathbb{R}^n) = 0$ for $k \ge 1$ and $H^0_{\mathrm{dR}}(\mathbb{R}^n) \cong \mathbb{R}$; independently, compactly supported cohomology $H^k_{c,\mathrm{dR}}(\mathbb{R}^n)$ is $\mathbb{R}$ for $k = n$ and $0$ otherwise.

Let $n \ge 0$ and let $U \subseteq \mathbb{R}^n$ be a nonempty open subset that is star-shaped with respect to a point $x_0 \in U$ (in particular, $U = \mathbb{R}^n$).

**Ordinary Poincaré lemma.** For every $k \ge 1$ and every $\omega \in \Omega^k(U)$ with $d\omega = 0$, there exists $\eta \in \Omega^{k-1}(U)$ such that $d\eta = \omega$. Thus

$$H^k_{\mathrm{dR}}(U) \cong \begin{cases} \mathbb{R} & \text{if } k = 0, \\ 0 & \text{if } k \ge 1. \end{cases}$$

**Compactly supported Poincaré lemma.** On $\mathbb{R}^n$ ($n \ge 1$), integration defines an isomorphism $H^n_{c,\mathrm{dR}}(\mathbb{R}^n) \xrightarrow{\sim} \mathbb{R}$, and $H^k_{c,\mathrm{dR}}(\mathbb{R}^n) = 0$ for all $k \ne n$.

## Depends on

- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)
- [Integration along a line and the local compact class](../line-integration-and-local-classes.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Radial homotopy on a star-shaped open set](../../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/radial-homotopy-on-a-star-shaped-open.md)
- [Local primitives of closed forms](../../../differential-forms-and-integration/local-primitives-of-closed-forms.md)
- [Integration along a line and the local compact class](../line-integration-and-local-classes.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §4, Corollary 4.1.1 and Corollary 4.7, pp. 33–39.
- J. M. Lee, [*Introduction to Smooth Manifolds*](https://doi.org/10.1007/978-1-4419-9982-5), 2nd ed., Springer GTM 218, 2013, Ch. 17, Theorem 17.14 and Corollary 17.15, pp. 448–449.
