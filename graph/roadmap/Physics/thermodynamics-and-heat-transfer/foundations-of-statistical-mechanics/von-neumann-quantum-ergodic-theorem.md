# Von Neumann's quantum ergodic theorem

For a Hamiltonian without resonances on a finite-dimensional energy shell, and for most decompositions of the shell into large macroscopic subspaces, every initial wave function spends most of the long run with macroscopic probabilities close to their microcanonical values. Goldstein, Lebowitz, Tumulka and Zanghì call this normal typicality.

Let $\mathcal H$ be a complex Hilbert space of finite dimension $D$, $H$ a self-adjoint operator on $\mathcal H$ without resonances (as in [the time-averaged deviation bound](time-averaged-macroscopic-deviation-without-resonances.md)) with eigenbasis $\varphi_\alpha$, and $\mathcal D = \{\mathcal H_\nu\}_{\nu = 1}^{n}$ an orthogonal decomposition of $\mathcal H$ into subspaces of dimensions $d_\nu \ge 1$ with projections $P_\nu$. Let $\rho_{mc} = I/D$ and $\psi_t = e^{-itH}\psi_0$. For $\varepsilon, \delta' > 0$ the system is $\varepsilon$-$\delta'$-normal if the set of $t \ge 0$ at which

$$
\big| \langle \psi_t, A \psi_t \rangle - \operatorname{tr}(\rho_{mc} A) \big| < \varepsilon \sqrt{\operatorname{tr}(\rho_{mc} A^2)} \quad \text{for every nonzero } A = \textstyle\sum_\nu a_\nu P_\nu,\ a_\nu \in \mathbb{R},
$$

fails has upper density at most $\delta'$ in $[0, \infty)$. This is the interpretation here of “for $(1-\delta')$-most $t$” in Definition 1. Goldstein, Lebowitz, Tumulka and Zanghì state Eq. (73) for **every** real-linear combination $A$, including $A=0$. This page excludes $A=0$: both sides would vanish, giving the false strict inequality $0<0$. For $A \neq 0$, $\operatorname{tr}(\rho_{mc} A^2) = \sum_\nu a_\nu^2 d_\nu / D > 0$. Let $\varepsilon, \delta, \delta' > 0$.

1. If for every $\nu$

    $$
    \max_{\alpha \neq \beta} |\langle \varphi_\alpha, P_\nu \varphi_\beta \rangle|^2 + \max_\alpha \Big( \langle \varphi_\alpha, P_\nu \varphi_\alpha \rangle - \frac{d_\nu}{D} \Big)^2 < \varepsilon^2 \, \frac{d_\nu}{nD} \, \frac{\delta'}{n},
    $$

    then for every unit vector $\psi_0$ the system is $\varepsilon$-$\delta'$-normal.

2. There is a universal constant $C_1$ such that, whenever $d_1 + \dots + d_n = D$ and for every $\nu$

    $$
    \max\!\left(C_1,\frac{10 n^2}{\varepsilon^2\delta'\delta}\right)\log D < d_\nu < \frac{D}{C_1},
    $$

    the decompositions with these dimensions satisfying the condition of part 1 have probability at least $1 - \delta$ under the unitarily invariant distribution (the image of Haar measure on $U(D)$).

The theorem concerns typical decompositions for a fixed Hamiltonian, equivalently typical Hamiltonians with given spectrum for a fixed decomposition. It does not show that a given macroscopic decomposition of a given physical system satisfies the condition of part 1. Von Neumann's companion quantum H-theorem is a much weaker statement than Boltzmann's.

## Depends on

- [Time-averaged macroscopic deviation for a Hamiltonian without resonances](time-averaged-macroscopic-deviation-without-resonances.md)

## Proof depends on

- [Time-averaged macroscopic deviation for a Hamiltonian without resonances](time-averaged-macroscopic-deviation-without-resonances.md)

## Expansion

This node is to be broken down. Part 1 is close to ready: for $A = \sum_\nu a_\nu P_\nu$, Cauchy–Schwarz with weights $d_\nu / D$ gives, for every nonzero $A$, $|\langle \psi_t, A\psi_t \rangle - \operatorname{tr}(\rho_{mc} A)|^2 \le \operatorname{tr}(\rho_{mc} A^2) \sum_\nu (D/d_\nu) x_\nu(t)^2$ with $x_\nu(t) = \|P_\nu\psi_t\|^2 - d_\nu/D$. By [the time-averaged deviation bound](time-averaged-macroscopic-deviation-without-resonances.md) and the hypothesis, the long-time average of $\sum_\nu (D/d_\nu) x_\nu^2$ is below $\varepsilon^2 \delta'/n$, and Markov's inequality for the time average gives the density bound. A good expansion states part 1 as its own page and then adds pages for: the unitarily invariant probability measure on decompositions with given dimensions; the distribution of $\langle \varphi, P\varphi' \rangle$ for a Haar-random projection $P$ of rank $d$ (mean $d/D$ on the diagonal, $0$ off it, with variances of order $d/D^2$); a concentration inequality on the unitary group or the unit sphere strong enough to bound all $D^2$ matrix elements at once, which is where $\log D$ enters through a union bound; and the constant $C_1$, which is universal but not explicit in the source.

## Sources

- J. von Neumann, "Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik", *Zeitschrift für Physik* 57 (1929), 30–70. [doi:10.1007/BF01339852](https://doi.org/10.1007/BF01339852)
- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2. [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- S. Goldstein, J. L. Lebowitz, R. Tumulka and N. Zanghì, "Long-time behavior of macroscopic quantum systems", *The European Physical Journal H* 35 (2010), 173–200, [Appendix A of arXiv:1003.2129v2](https://arxiv.org/abs/1003.2129v2): Definition 1, p. 26, prints Eq. (73) for every real-linear combination $A$, with no exception for zero; the definition above restricts it to nonzero $A$. Theorem 1, p. 27 of that version, gives the hypotheses in Eqs. (75)–(76). [doi:10.1140/epjh/e2010-00007-7](https://doi.org/10.1140/epjh/e2010-00007-7)
