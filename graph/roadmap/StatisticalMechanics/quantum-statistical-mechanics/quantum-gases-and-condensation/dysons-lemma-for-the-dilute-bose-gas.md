# Dyson's lemma: trading kinetic energy for a soft potential

A short-range, nonnegative pair potential together with part of the kinetic energy bounds from below a soft potential of longer range, weighted by the scattering length.

Work in units with $\hbar^2/(2m) = 1$. Let $v : [0, \infty) \to [0, \infty)$ be a measurable function of finite range $R_0 > 0$, that is, $v(r) = 0$ for $r > R_0$, and let $a$ be the [scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md) of the radial potential $x \mapsto v(|x|)$ on $\mathbb{R}^3$. Let $U : [0, \infty) \to [0, \infty)$ be a measurable function with

$$
\int_0^\infty U(r)\, r^2 \, dr \le 1 \qquad\text{and}\qquad U(r) = 0 \text{ for } r < R_0 .
$$

Let $B \subseteq \mathbb{R}^3$ be star-shaped with respect to $0$: for every $x \in B$ the segment from $0$ to $x$ lies in $B$ (for example, $B$ convex with $0 \in B$).

**Lemma (Dyson, 1957; Lieb–Yngvason, 1998).** For every differentiable function $\psi$ on $B$, writing $v$ and $U$ also for the radial functions $x \mapsto v(|x|)$ and $x \mapsto U(|x|)$,

$$
\int_B \Big( |\nabla \psi(x)|^2 + \tfrac{1}{2}\, v(x)\, |\psi(x)|^2 \Big)\, dx \;\ge\; a \int_B U(x)\, |\psi(x)|^2 \, dx .
$$

In the source's units, with $\mu = \hbar^2/(2m)$, the kinetic term is $\mu |\nabla \psi|^2$ and the right side is $\mu a \int_B U |\psi|^2$. The source proves the inequality with $|\nabla \psi|^2$ replaced by the smaller radial part $|\partial \psi / \partial r|^2$, along each ray from $0$. Lieb and Yngvason state it as a generalization of Lemma 1 of Dyson (1957).

## Depends on

- [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md): the scattering length $a$ of $v$

## Proof depends on

- [Variational characterization of the scattering length](variational-characterization-of-the-scattering-length.md): the zero-energy scattering solution minimizes the energy on a ball with fixed boundary value

## Sources

- E. H. Lieb, R. Seiringer, J. P. Solovej and J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars 34, Birkhäuser, 2005, Chapter 2, §2.2, Lemma 2.5 (numbering as in arXiv:cond-mat/0610117v1), [doi:10.1007/b137508](https://doi.org/10.1007/b137508).
- E. H. Lieb and J. Yngvason, "Ground state energy of the low density Bose gas", *Physical Review Letters* 80 (1998), 2504–2507, Lemma 1, [doi:10.1103/PhysRevLett.80.2504](https://doi.org/10.1103/PhysRevLett.80.2504).
- F. J. Dyson, "Ground-state energy of a hard-sphere gas", *Physical Review* 106 (1957), 20–26, [doi:10.1103/PhysRev.106.20](https://doi.org/10.1103/PhysRev.106.20).
