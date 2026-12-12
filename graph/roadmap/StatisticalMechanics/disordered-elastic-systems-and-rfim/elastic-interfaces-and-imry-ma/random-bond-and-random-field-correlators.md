# Random-bond and random-field disorder correlators

Centered Gaussian pinning potentials $V(x, u)$ on elastic manifolds are classified by the asymptotic decay of their potential correlator $R(u - u')$ and force correlator $\Delta(u - u') = -R''(u - u')$ into random-bond and random-field universality classes.

Let $d \ge 1$ and consider a scalar ($N = 1$) elastic manifold on $\Lambda \subset \mathbb{Z}^d$ with a centered Gaussian random potential $V(x, u)$ that is independent across sites $x \in \mathbb{Z}^d$ and translation-invariant in the displacement coordinate $u \in \mathbb{R}$ (statistically shift-invariant disorder):

$$
\mathbb{E}\bigl[V(x, u)\bigr] = 0,
\qquad
\mathbb{E}\bigl[V(x, u)\, V(y, u')\bigr] = \delta_{x, y}\, R(u - u'),
$$

where $R : \mathbb{R} \to \mathbb{R}$ is an even positive-definite (or conditionally positive-definite) function, and the pinning force $F(x, u) = -\partial_u V(x, u)$ (when $V$ is $C^1$ in $u$, or in the distributional sense) has covariance

$$
\mathbb{E}\bigl[F(x, u)\, F(y, u')\bigr] = \delta_{x, y}\, \Delta(u - u'),
\qquad
\Delta(u) := -R''(u).
$$

**Definition.** Under spatial independence across $x \in \mathbb{Z}^d$ and correlation length $r_f > 0$:

1. *Random-bond (RB) disorder* has a short-ranged, bounded, integrable potential correlator $R(u) \ge 0$ decaying rapidly for $|u| \gg r_f$ (for example, $R(u) = \sigma_0^2 \exp(-u^2 / (2 r_f^2))$). Consequently, the force correlator $\Delta(u) = -R''(u)$ has zero integral:

$$
\int_{-\infty}^{\infty} \Delta(u)\, du = -\bigl[R'(u)\bigr]_{-\infty}^{\infty} = 0.
$$

2. *Random-field (RF) disorder* has a short-ranged force correlator $\Delta(u) \ge 0$ with strictly positive integral $\int_{-\infty}^{\infty} \Delta(u)\, du = 2 \sigma_{\mathrm{RF}} > 0$. Equivalently, the potential $V(x, u)$ has stationary increments with variance growing linearly at large separation:

$$
\mathbb{E}\bigl[\bigl(V(x, u) - V(x, u')\bigr)^2\bigr] = 2\bigl(R(0) - R(u - u')\bigr) \sim 2 \sigma_{\mathrm{RF}}\, |u - u'| \qquad \text{as } |u - u'| \to \infty,
$$

modeling the integrated bulk energy of a domain wall sweeping across independent random site fields.

3. *Periodic (charge-density-wave) disorder* has $R(u + a) = R(u)$ periodic of period $a > 0$, so $\int_0^a \Delta(u)\, du = 0$.

## Depends on

- [Disordered elastic manifold Hamiltonian](disordered-elastic-manifold-hamiltonian.md): quenched pinning potential $V(x, u)$ of the disordered elastic manifold

## Proof depends on

None.

## Sources

- P. Chauve, T. Giamarchi, and P. Le Doussal, "Creep and depinning in disordered media", *Physical Review B* 62 (2000), 6241–6267, §II.A, [doi:10.1103/PhysRevB.62.6241](https://doi.org/10.1103/PhysRevB.62.6241).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §2.2, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
