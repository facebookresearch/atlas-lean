# Lieb–Yngvason ground-state energy asymptotics of a dilute 3D Bose gas

For a three-dimensional gas of bosons interacting through a nonnegative radial pair potential of scattering length $a > 0$, the ground-state energy per particle in the dilute limit $\rho a^3 \to 0$ is asymptotically $4\pi a \rho$.

Work in units with $\hbar^2/(2m) = 1$. Let $v : [0, \infty) \to [0, \infty)$ be a measurable function with $\int_R^\infty v(r)\, r^2 \, dr < \infty$ for some $R > 0$ (for example, any such potential of finite range), let $a$ be the scattering length of the radial potential $x \mapsto v(|x|)$ on $\mathbb{R}^3$: the [scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md) when $v$ has finite range, and otherwise the limit $a = \lim_{R_0 \to \infty} a(R_0)$ of the scattering lengths of its cut-offs, as on [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md), which is how the source defines it (for finite range the two agree, since $a(R_0)$ is the scattering length of $v$ once $R_0$ exceeds the range), and suppose that $a > 0$. For an integer $N \ge 1$ and $L > 0$, let $\Lambda$ be the cube of side $L$ in $\mathbb{R}^3$, and let $E_0(N, L)$ be the ground-state energy, the bottom of the spectrum, of

$$
H_N = -\sum_{i=1}^{N} \Delta_{x_i} + \sum_{1 \le i < j \le N} v(|x_i - x_j|)
$$

acting on the [permutation-symmetric](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md) functions in $L^2(\Lambda^N)$, where $\Delta_{x_i}$ is the Laplacian in the variable $x_i \in \Lambda$, with Dirichlet or Neumann boundary conditions. The theorem below holds for each of these two boundary conditions. For a density $\rho > 0$, the ground-state energy per particle in the thermodynamic limit is

$$
e_0(\rho) = \lim_{L \to \infty} \frac{E_0(\rho L^3, L)}{\rho L^3} .
$$

**Theorem (Dyson, 1957; Lieb–Yngvason, 1998).**

$$
\lim_{\rho a^3 \to 0} \frac{e_0(\rho)}{4\pi \rho a} = 1 .
$$

For fixed $v$, the limit $\rho a^3 \to 0$ is the limit $\rho \to 0$. The source defines $e_0(\rho)$ as the limit above and states that the formula is independent of the boundary conditions used to define it. It uses Dirichlet conditions for the upper bound and Neumann conditions for the lower bound, which give the highest and the lowest energies respectively. It writes the energies with $\mu = \hbar^2/(2m)$, so the theorem reads $e_0(\rho)/(4\pi\mu\rho a) \to 1$.

The upper bound is Dyson's variational bound, $e_0(\rho) \le 4\pi\rho a(1 + O((\rho a^3)^{1/3}))$, proved for hard spheres by Dyson (1957). The lower bound is Lieb and Yngvason's: $e_0(\rho) \ge 4\pi\rho a(1 - C(\rho a^3)^{1/17})$ for potentials of finite range, and $e_0(\rho) \ge 4\pi\rho a(1 - o(1))$ in general. (The second-order Lee–Huang–Yang correction $\frac{128}{15\sqrt{\pi}}(\rho a^3)^{1/2}$ was later established in Yau–Yin 2009 and Fournais–Solovej 2020.)

## Depends on

- [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md): the scattering length $a$ of $v$
- [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md): the scattering length $a$ when $v$ has infinite range
- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): the bosonic, permutation-symmetric wave functions

## Proof depends on

- [Dyson's upper bound for the ground-state energy of a dilute Bose gas](dyson-upper-bound-for-the-dilute-bose-gas.md): $e_0(\rho) \le 4\pi\rho a(1 + C' (\rho a^3)^{1/3})$
- [Lieb–Yngvason lower bound for the ground-state energy of a dilute Bose gas](lieb-yngvason-lower-bound-for-the-dilute-bose-gas.md): $e_0(\rho) \ge 4\pi\rho a(1 - o(1))$ as $\rho a^3 \to 0$

## Background

- [Finite-size scaling, condensed pressure, and dimensional threshold of ideal BEC](bose-einstein-condensation-in-three-dimensions.md): ideal 3D Bose gas baseline
- [Lee–Huang–Yang lower bound for dilute Bose gases](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/theorem-1-2.md): second-order Lee–Huang–Yang lower bound of Fournais–Solovej
- [Ground-state condensation for the dilute hard-sphere gas](../../gibbs-states-and-phase-transitions/dilute-hard-sphere-ground-state-condensation.md): dilute hard-sphere ground-state condensation criterion

## Sources

- E. H. Lieb, R. Seiringer, J. P. Solovej and J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars 34, Birkhäuser, 2005, Chapter 2, Theorem 2.1 (numbering as in arXiv:cond-mat/0610117v1), [doi:10.1007/b137508](https://doi.org/10.1007/b137508).
- E. H. Lieb and J. Yngvason, "Ground state energy of the low density Bose gas", *Physical Review Letters* 80 (1998), 2504–2507, [doi:10.1103/PhysRevLett.80.2504](https://doi.org/10.1103/PhysRevLett.80.2504).
- F. J. Dyson, "Ground-state energy of a hard-sphere gas", *Physical Review* 106 (1957), 20–26, [doi:10.1103/PhysRev.106.20](https://doi.org/10.1103/PhysRev.106.20).
- H.-T. Yau and J. Yin, "The second order upper bound for the ground energy of a Bose gas", *Journal of Statistical Physics* 136 (2009), 453–503, [doi:10.1007/s10955-009-9792-3](https://doi.org/10.1007/s10955-009-9792-3).
- S. Fournais and J. P. Solovej, "The energy of dilute Bose gases", *Annals of Mathematics* 192 (2020), 893–976, [doi:10.4007/annals.2020.192.3.5](https://doi.org/10.4007/annals.2020.192.3.5).
