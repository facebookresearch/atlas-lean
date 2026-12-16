# Dyson's upper bound for the ground-state energy of a dilute Bose gas

A variational bound: the ground-state energy per particle of $N$ bosons with a nonnegative pair potential in a periodic box is at most $4\pi \rho_1 a$, up to a relative error of order $a/b$.

Work in units with $\hbar^2/(2m) = 1$. Let $v : [0, \infty) \to [0, \infty)$ be a measurable function with $\int_R^\infty v(r)\, r^2\, dr < \infty$ for some $R > 0$, and let $a$ be the scattering length of the radial potential $x \mapsto v(|x|)$ on $\mathbb{R}^3$: the [scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md) when $v$ has finite range, and otherwise the limit $a = \lim_{R_0 \to \infty} a(R_0)$ of the scattering lengths of its cut-offs, as on [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md), which is how the source defines it (for finite range the two agree, since $a(R_0)$ is the scattering length of $v$ once $R_0$ exceeds the range). For an integer $N \ge 2$ and $L > 0$, let $\Lambda$ be the cube of side $L$ in $\mathbb{R}^3$, and let $E_0(N, L)$ be the ground-state energy, the bottom of the spectrum, of

$$
H_N = -\sum_{i=1}^{N} \Delta_{x_i} + \sum_{1 \le i < j \le N} v(|x_i - x_j|)
$$

acting on the [permutation-symmetric](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md) functions in $L^2(\Lambda^N)$. Here $\Delta_{x_i}$ is the Laplacian in the variable $x_i \in \Lambda$, and both $\Delta_{x_i}$ and the distances $|x_i - x_j|$ are taken with periodic boundary conditions. Put

$$
\rho_1 = \frac{N - 1}{L^3}, \qquad b = \Big(\frac{4\pi \rho_1}{3}\Big)^{-1/3}.
$$

**Theorem (Dyson, 1957; Lieb–Seiringer–Yngvason, 2000; Seiringer, 1999).** For every $c < 1$ there is a constant $C$, independent of $N$ and $L$, such that whenever $a/b \le c$,

$$
\frac{E_0(N, L)}{N} \;\le\; 4\pi \rho_1 a \Big(1 + C\, \frac{a}{b}\Big).
$$

Consequently, if $a > 0$, then in the thermodynamic limit and for every boundary condition the ground-state energy per particle $e_0(\rho) = \lim_{L \to \infty} E_0(\rho L^3, L)/(\rho L^3)$ at density $\rho$ satisfies, with $Y = 4\pi \rho a^3/3$ and, for every $c < 1$, a constant $C'$,

$$
\frac{e_0(\rho)}{4\pi \rho a} \;\le\; 1 + C'\, Y^{1/3} \qquad\text{whenever } Y \le c .
$$

The source states both bounds with one constant, for all $b > a$ and all $Y < 1$; its proof gives a constant that is uniform only while $a/b$ stays away from $1$, as stated here (in the limit, $Y^{1/3}$ is the limit of $a/b$). The source writes the energies with $\mu = \hbar^2/(2m)$, so the bounds read $4\pi\mu\rho_1 a(\dots)$ and $e_0(\rho)/(4\pi\mu\rho a)$. Dyson proved the bound for hard spheres with the trial function $\prod_{i} f(t_i)$, where $t_i$ is the distance from $x_i$ to the nearest of $x_1, \dots, x_{i-1}$ and $f$ comes from the zero-energy scattering solution. The source states this theorem as the generalization of Dyson's bound to nonnegative potentials, attributing it to Lieb, Seiringer and Yngvason and to Seiringer.

## Depends on

- [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md): the scattering length $a$ of $v$
- [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md): the scattering length $a$ when $v$ has infinite range
- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): the bosonic, permutation-symmetric wave functions

## Proof depends on

- [Variational characterization of the scattering length](variational-characterization-of-the-scattering-length.md): the minimizer $f_0$ defines the factor $f$ of the trial function, and the bound $f_0 \ge (1 - a/r)/(1 - a/R)$ controls its norm
- [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md): passing from potentials of finite range to the limit that defines $a$ when $v$ has infinite range

## Sources

- E. H. Lieb, R. Seiringer, J. P. Solovej and J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars 34, Birkhäuser, 2005, Chapter 2, §2.1, Theorem 2.2 (numbering as in arXiv:cond-mat/0610117v1), [doi:10.1007/b137508](https://doi.org/10.1007/b137508).
- F. J. Dyson, "Ground-state energy of a hard-sphere gas", *Physical Review* 106 (1957), 20–26, [doi:10.1103/PhysRev.106.20](https://doi.org/10.1103/PhysRev.106.20).
