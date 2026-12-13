# Chiral winding number and Zak phase of the SSH chain

For the gapped SSH chain with $t_1, t_2 > 0$ and $t_1 \ne t_2$, the chiral winding number of the off-diagonal Bloch coupling equals $0$ when $t_1 > t_2$ and $1$ when $t_1 < t_2$, and the lower-band Zak phase satisfies $\gamma_Z \equiv \pi\nu \pmod{2\pi}$.

**Theorem.** Let $a_{\mathrm{cell}} = 2a > 0$, $t_1 > 0$, $t_2 > 0$, and $t_1 \ne t_2$ in the Su–Schrieffer–Heeger Bloch Hamiltonian $h(k) = \varepsilon_0 I_2 + d_x(k)\sigma_x + d_y(k)\sigma_y$. Define the nonvanishing complex loop $w$ on $[-\pi/a_{\mathrm{cell}}, \pi/a_{\mathrm{cell}}]$ by

$$
w(k) = -(d_x(k) + i d_y(k)) = t_1 + t_2 e^{ika_{\mathrm{cell}}} \in \mathbb{C} \setminus \{0\}.
$$

**1. Quantized chiral winding number.** The winding number of $w$ around the origin is

$$
\nu = \frac{1}{2\pi i}\int_{-\pi/a_{\mathrm{cell}}}^{\pi/a_{\mathrm{cell}}} \frac{w'(k)}{w(k)}\,dk = \begin{cases} 0 & \text{if } t_1 > t_2, \\ 1 & \text{if } t_1 < t_2. \end{cases}
$$

**2. Zak phase.** Writing $w(k)/|w(k)| = e^{i\phi(k)}$, the periodic cell-gauge lower-band eigenstate of $h(k)$ is

$$
|u_-(k)\rangle = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 \\ e^{i\phi(k)} \end{pmatrix}.
$$

(Since $h(k) - \varepsilon_0 I_2$ has off-diagonal entries $-\overline{w(k)}$ and $-w(k)$, $|u_-(k)\rangle$ satisfies $(h(k) - \varepsilon_0 I_2)|u_-(k)\rangle = -|w(k)||u_-(k)\rangle$.) Its Berry (Zak) phase across the Brillouin zone is

$$
\gamma_Z = i\int_{-\pi/a_{\mathrm{cell}}}^{\pi/a_{\mathrm{cell}}} \langle u_-(k) | \partial_k u_-(k) \rangle\,dk = -\frac{1}{2}\int_{-\pi/a_{\mathrm{cell}}}^{\pi/a_{\mathrm{cell}}} \phi'(k)\,dk = -\pi\nu \equiv \pi\nu \pmod{2\pi}.
$$

Because $\nu$ is integer-valued and locally constant on the space of gapped chiral two-band Hamiltonians ($h_0(k) = d_x(k)\sigma_x + d_y(k)\sigma_y$ with $|w(k)| > 0$), no continuous chiral-symmetry-preserving deformation can connect the trivial phase ($t_1 > t_2$, $\nu = 0$) to the topological phase ($t_1 < t_2$, $\nu = 1$) without closing the bulk band gap ($w(k) = 0$ for some $k$; within the two-parameter $(t_1, t_2)$ SSH family, this closure occurs along $t_1 = t_2$).

## Context

Graduate topological band-theory result distinguishing the two dimerization phases of the SSH chain despite their identical bulk spectra under exchanging $t_1$ and $t_2$. Note that $\nu$ depends on the unit-cell convention; shifting the unit cell by $a$ swaps $t_1$ and $t_2$.

## Depends on

- [Su–Schrieffer–Heeger dimerized tight-binding chain model](su-schrieffer-heeger-chain-model.md)
- [SSH band dispersion and symmetry-breaking dimerization gap](ssh-band-dispersion-and-dimerization-gap.md)

## Proof depends on

- [SSH band dispersion and symmetry-breaking dimerization gap](ssh-band-dispersion-and-dimerization-gap.md)

## Expansion

Set $z = e^{ika_{\mathrm{cell}}}$ traversing the unit circle $S^1$ once counterclockwise; then $\nu = \frac{1}{2\pi i}\oint_{|z|=1} \frac{t_2\,dz}{t_1 + t_2 z}$, whose integrand has a single simple pole at $z_0 = -t_1/t_2$. By the residue theorem, $\nu = 1$ if $|z_0| < 1$ ($t_1 < t_2$) and $\nu = 0$ if $|z_0| > 1$ ($t_1 > t_2$). Computing $\langle u_-(k)|\partial_k u_-(k)\rangle = \frac{i}{2}\phi'(k)$ yields $\gamma_Z = -\frac{1}{2}\Delta\phi = -\pi\nu$.

## Sources

- J. Zak, "Berry's phase for energy bands in solids", *Physical Review Letters* 62, 2747–2750 (1989), [doi.org](https://doi.org/10.1103/PhysRevLett.62.2747).
- J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Lecture Notes in Physics 919, Springer, 2016), Sections 1.4.3 and 3.1, [doi.org](https://doi.org/10.1007/978-3-319-25607-8).
