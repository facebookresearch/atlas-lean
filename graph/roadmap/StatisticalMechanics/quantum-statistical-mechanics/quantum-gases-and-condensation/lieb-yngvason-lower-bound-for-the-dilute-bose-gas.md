# Lieb–Yngvason lower bound for the ground-state energy of a dilute Bose gas

At low density, the ground-state energy per particle of a Bose gas with a nonnegative pair potential is at least $4\pi \rho a$, up to a relative error of order $(\rho a^3)^{1/17}$ for potentials of finite range.

Work in units with $\hbar^2/(2m) = 1$. Let $v : [0, \infty) \to [0, \infty)$ be a measurable function, let $a$ be the scattering length of the radial potential $x \mapsto v(|x|)$ on $\mathbb{R}^3$: the [scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md) when $v$ has finite range, and otherwise, when $\int_R^\infty v(r)\, r^2\, dr < \infty$ for some $R > 0$, the limit $a = \lim_{R_0 \to \infty} a(R_0)$ of the scattering lengths of its cut-offs, as on [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md), which is how the source defines it (for finite range the two agree, since $a(R_0)$ is the scattering length of $v$ once $R_0$ exceeds the range), and suppose that $a > 0$. For an integer $N \ge 1$ and $L > 0$, let $\Lambda$ be the cube of side $L$ in $\mathbb{R}^3$, and let $E_0(N, L)$ be the ground-state energy, the bottom of the spectrum, of

$$
H_N = -\sum_{i=1}^{N} \Delta_{x_i} + \sum_{1 \le i < j \le N} v(|x_i - x_j|)
$$

acting on the [permutation-symmetric](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md) functions in $L^2(\Lambda^N)$, where $\Delta_{x_i}$ is the Laplacian in the variable $x_i \in \Lambda$, with Dirichlet or Neumann boundary conditions. The theorem below holds for each of these two boundary conditions. For a density $\rho > 0$, let $e_0(\rho) = \lim_{L \to \infty} E_0(\rho L^3, L)/(\rho L^3)$ be the ground-state energy per particle in the thermodynamic limit, and put $Y = 4\pi \rho a^3 / 3$.

**Theorem (Lieb–Yngvason, 1998).**

1. If $v$ has finite range, that is, $v(r) = 0$ for all large $r$, there are constants $C > 0$ and $\delta > 0$ such that

    $$
    \frac{e_0(\rho)}{4\pi \rho a} \;\ge\; 1 - C\, Y^{1/17} \qquad\text{whenever } Y < \delta .
    $$

2. If instead $\int_R^\infty v(r)\, r^2 \, dr < \infty$ for some $R > 0$, the same holds with $C Y^{1/17}$ replaced by a function of $Y$ that tends to $0$ as $Y \to 0$.

The source writes the energies with $\mu = \hbar^2/(2m)$, so the bound reads $e_0(\rho)/(4\pi\mu\rho a) \ge 1 - C Y^{1/17}$. It derives the bound from one for $E_0(N, L)/N$ in a finite box with Neumann boundary conditions, for $Y$ small and $L/a$ at least a constant times $Y^{-6/17}$ (its Theorem 2.4); Neumann conditions give the lowest energy, so the bound holds with Dirichlet conditions too. The proof divides the box into cells of side $\ell$ with $\rho^{-1/3} \ll \ell \ll (\rho a)^{-1/2}$. In each cell, Dyson's lemma, in its nearest-neighbour form for $N$ particles (the source's Corollary 2.6), replaces $v$ by a soft potential of longer range at the cost of part of the kinetic energy, and Temple's inequality, with the gap above the lowest Neumann eigenvalue of a cube, bounds the ground-state energy of each cell from below. Cells holding many particles are controlled by superadditivity, $E_0(n + n', \ell) \ge E_0(n, \ell) + E_0(n', \ell)$ for the Neumann energies of a cell, which follows from $v \ge 0$ (the source's (2.58) and (2.59)). The exponent $1/17$ comes from the choice of the powers of $Y$ that fix the cell size, the range of the soft potential and the error terms. Potentials of infinite range are handled by cutting them off at a finite range and controlling the change in the scattering length.

## Depends on

- [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md): the scattering length $a$ of $v$
- [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md): the scattering length $a$ when $v$ has infinite range
- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): the bosonic, permutation-symmetric wave functions

## Proof depends on

- [Dyson's lemma: trading kinetic energy for a soft potential](dysons-lemma-for-the-dilute-bose-gas.md): replacing $v$ by a soft potential in each cell
- [Scattering length of an infinite-range potential](scattering-length-of-an-infinite-range-potential.md): cutting off a potential of infinite range, in part 2
- [Temple’s inequality for an isolated eigenvalue](../../../Analysis/operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/temple-inequality-for-an-isolated-eigenvalue.md): the lower bound for the ground-state energy of each cell

## Sources

- E. H. Lieb, R. Seiringer, J. P. Solovej and J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars 34, Birkhäuser, 2005, Chapter 2, §2.2, Theorems 2.3 and 2.4 (numbering as in arXiv:cond-mat/0610117v1), [doi:10.1007/b137508](https://doi.org/10.1007/b137508).
- E. H. Lieb and J. Yngvason, "Ground state energy of the low density Bose gas", *Physical Review Letters* 80 (1998), 2504–2507, [doi:10.1103/PhysRevLett.80.2504](https://doi.org/10.1103/PhysRevLett.80.2504).
