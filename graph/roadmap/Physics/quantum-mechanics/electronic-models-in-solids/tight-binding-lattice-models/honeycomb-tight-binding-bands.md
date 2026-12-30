# Honeycomb tight-binding bands

The nearest-neighbour honeycomb model has the two bands $E_\pm(k) = \pm t\sqrt{3 + f(k)}$, the eigenvalues of its $2\times2$ Bloch matrix.

For the honeycomb model with hopping $t > 0$ and nearest-neighbour distance $a > 0$, let
$g_{\mathrm{per}}(k) = 1 + e^{ik\cdot a_1} + e^{ik\cdot a_2}$, which is periodic under the reciprocal lattice $\Lambda^\ast$, and

$$
h(k) = \begin{pmatrix} 0 & -t\,g_{\mathrm{per}}(k) \\ -t\,\overline{g_{\mathrm{per}}(k)} & 0 \end{pmatrix}, \qquad
f(k) = 2\cos\!\left(\sqrt{3}k_ya\right) + 4\cos\!\left(\tfrac{\sqrt{3}}{2}k_ya\right)\cos\!\left(\tfrac{3}{2}k_xa\right).
$$

Per spin, writing $\psi$ through its values $\psi_A(R)$ at $R$ and $\psi_B(R)$ at $R + \delta_3$ for $R \in \Lambda$, the
Fourier transform over $\Lambda$ makes the model unitarily equivalent to multiplication by $h(k)$ on
$L^2(\mathbb{R}^2/\Lambda^\ast;\mathbb{C}^2)$, and the eigenvalues of $h(k)$ are

$$
E_\pm(k) = \pm t\,|g_{\mathrm{per}}(k)| = \pm t\sqrt{3 + f(k)},
$$

the two energy bands, symmetric about zero and equal (to $0$) exactly where $g_{\mathrm{per}}(k) = 0$. The source's symbol
$g(k) = \sum_j e^{ik\cdot\delta_j} = e^{ik\cdot\delta_3}g_{\mathrm{per}}(k)$ differs by a pointwise phase (a position gauge)
and gives the same bands, but is not periodic on the torus. These are bands of the infinite periodic operator (or, on a
periodic finite torus, its values at the allowed momenta), not eigenvalues of an open finite piece of the lattice.

## Context

Graduate level. The two-band, electron–hole-symmetric spectrum is the reference against which computed band structures of honeycomb conductive MOFs are compared.

## Depends on

- [Honeycomb Bravais](honeycomb-bravais.md)
- [Honeycomb Sites](honeycomb-sites.md)
- [Honeycomb nearest-neighbour tight-binding model](honeycomb-nearest-neighbour-tight-binding-model.md)

## Proof depends on

- [Honeycomb nearest-neighbour dispersion relation](honeycomb-nearest-neighbour-dispersion-relation.md)
- [Fourier norm identity on the honeycomb reciprocal torus](honeycomb-cell-fourier-norm.md)

## Expansion


- Prove that a unitary Fourier transform over $\Lambda$ conjugates the infinite periodic hopping operator to multiplication by $h(k)$ on $L^2(\mathbb{R}^2/\Lambda^\ast;\mathbb{C}^2)$ (Castro Neto et al., Eq. (16); not covered for the operator in Fefferman–Lee-Thorp–Weinstein, Section 1.2).
  - The [Fourier norm identity](honeycomb-cell-fourier-norm.md) gives the isometry on finitely supported cell amplitudes. What remains is to prove surjectivity using density of trigonometric polynomials and to compute the conjugation of the hopping shifts to obtain $h(k)$.
- Prove that with $v_j = -a_j$ ($j = 1, 2$) and $t = -t_{\mathrm m}$ the Bloch matrix of the [dispersion relation](honeycomb-nearest-neighbour-dispersion-relation.md) equals $h(k)$ (not covered in either source).
- Prove $|g_{\mathrm{per}}(k)|^2 = 3 + f(k)$ for the function $f$ stated above (stated without proof in Castro Neto et al., Eq. (6)).

## Sources

- A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, "The electronic properties of graphene", *Reviews of Modern Physics* 81, 109–162 (2009), [doi.org](https://doi.org/10.1103/RevModPhys.81.109); equation numbers from arXiv:0709.1163v2, Eq. (6) with $t' = 0$ and Eq. (16) (Fourier convention).
- C. L. Fefferman, J. P. Lee-Thorp and M. I. Weinstein, "Honeycomb Schrödinger operators in the strong binding regime", *Communications on Pure and Applied Mathematics* 71, 1178–1270 (2018), [doi.org](https://doi.org/10.1002/cpa.21735); numbers from arXiv:1610.04930v2, Section 1.2, (1.1)–(1.4): the discrete nearest-neighbour equations on $\ell^2(\mathbb{Z}^2) \times \ell^2(\mathbb{Z}^2)$, their Fourier representation by the $2\times2$ Bloch matrix, and the bands $E_\pm(k) = \pm|t|\,|1 + e^{ik\cdot v_1} + e^{ik\cdot v_2}|$.
