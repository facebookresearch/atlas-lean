# Low-temperature Néel order in the Heisenberg antiferromagnet

The nearest-neighbor quantum Heisenberg antiferromagnet has staggered long-range order at sufficiently low temperature for every spin $S\ge1$ in dimension $d\ge3$, and for spin $S=\tfrac12$ in sufficiently high dimension.

Let $d\ge1$, let $S\in\tfrac12\mathbb{N}_{\ge1}$, and, for every even $L$, let $\Lambda_L=\mathbb{T}_L^d$ and

$$
H_L
=
\sum_{x\in\Lambda_L}\sum_{j=1}^d
\mathbf S_x\cdot\mathbf S_{x+e_j}
$$

be the unit-coupling Heisenberg antiferromagnet in the Dyson–Lieb–Simon oriented-bond convention. Let $\pi_d=(\pi,\ldots,\pi)$ and set

$$
\widehat S_L^3(k)
=
|\Lambda_L|^{-1/2}\sum_{x\in\Lambda_L}e^{-ik\cdot x}S_x^3,
\qquad
\langle X\rangle_{\beta,H_L}
=
\frac{\operatorname{tr}(Xe^{-\beta H_L})}{\operatorname{tr}(e^{-\beta H_L})}.
$$

**Theorem (Dyson–Lieb–Simon, 1978).** If either

- $d\ge3$ and $S\in\{1,\tfrac32,2,\tfrac52,\ldots\}$, or
- $S=\tfrac12$ and $d$ is sufficiently large,

then there is a finite $\beta_0$ such that for every $\beta>\beta_0$,

$$
\liminf_{L\to\infty}
\frac{1}{|\Lambda_L|}
\left\langle
\widehat S_L^3(\pi_d)^*\widehat S_L^3(\pi_d)
\right\rangle_{\beta,H_L}
>0.
$$

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): spin-$S$ operators and nearest-neighbor interactions
- [Finite-dimensional KMS states coincide with Gibbs states](finite-dimensional-kms-equals-gibbs.md): finite-volume Gibbs expectation

## Proof depends on

- [Momentum-sum criterion for Néel order in the Heisenberg antiferromagnet](heisenberg-antiferromagnet-neel-order-criterion.md): integral criterion for positive staggered order
- **Ground-state energy bound:** $\rho_d\le S(S+(2d)^{-1})$ (Dyson–Lieb–Simon eq. (64) and Theorem C.2)
- **Brillouin-zone estimates:** with

    $$
    G_d(0)=(2\pi)^{-d}\int_{[-\pi,\pi]^d}E(k)^{-1}\,d^dk,
    $$

    one has $K_d\le\sqrt{dG_d(0)}$, monotone decrease $dG_d(0)\downarrow1$, and Watson's value $G_3(0)\approx0.505$ (Dyson–Lieb–Simon eqs. (11) and (65), Theorem 7.1, and Lemma 7.1)

## Background

- [Spontaneous magnetization of the quantum Heisenberg ferromagnet](../../gibbs-states-and-phase-transitions/low-temperature-heisenberg-ferromagnet.md): spontaneous magnetization of the quantum Heisenberg ferromagnet

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, §6, eqs. (62)–(66) and Theorem 6.2, §7, Theorem 7.1 and Lemma 7.1, and Appendix C, Theorem C.2, pp. 367–369 and 376–377, [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
