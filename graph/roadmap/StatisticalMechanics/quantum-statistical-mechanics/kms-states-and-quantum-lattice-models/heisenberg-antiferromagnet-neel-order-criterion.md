# Momentum-sum criterion for Néel order in the Heisenberg antiferromagnet

An infrared bound, a double-commutator estimate, and the momentum sum rule imply positive staggered order once an explicit Brillouin-zone integral is smaller than the on-site spin sum rule.

Let $d\ge3$, let $S\in\tfrac12\mathbb{N}_{\ge1}$, and, for every even $L$, let $\Lambda_L=\mathbb{T}_L^d$ and

$$
H_L
=
\sum_{x\in\Lambda_L}\sum_{j=1}^d
\mathbf S_x\cdot\mathbf S_{x+e_j}
$$

be the unit-coupling Heisenberg antiferromagnet in the Dyson–Lieb–Simon oriented-bond convention. Let

$$
\Lambda_L^*=\frac{2\pi}{L}\{0,1,\ldots,L-1\}^d,
\qquad
\pi_d=(\pi,\ldots,\pi).
$$

For $k\in\Lambda_L^*$, set

$$
\widehat S_L^3(k)
=
|\Lambda_L|^{-1/2}\sum_{x\in\Lambda_L}e^{-ik\cdot x}S_x^3,
$$

write $\langle\cdot\rangle_{\beta,H_L}=\operatorname{tr}(\,\cdot\,e^{-\beta H_L})/\operatorname{tr}(e^{-\beta H_L})$, and define

$$
E(k)=\sum_{j=1}^d(1-\cos k_j),
\qquad
E'(k)=\sum_{j=1}^d(1+\cos k_j),
$$

and the normalized ground-state energy density

$$
\rho_d
=
-\lim_{\substack{L\to\infty\\L\ \mathrm{even}}}\frac{1}{d|\Lambda_L|}\inf\operatorname{spec}(H_L).
$$

Let

$$
K_d
=
(2\pi)^{-d}\int_{[-\pi,\pi]^d}
\left(\frac{E(k)}{E'(k)}\right)^{1/2}
\,d^dk.
$$

(The quantity $K_d$ here is the quantity denoted $dK_d$ in Dyson–Lieb–Simon eq. (65).)

**Theorem (Dyson–Lieb–Simon, 1978).** If

$$
S(S+1)>\sqrt{\frac32}\,\rho_d^{1/2}K_d
$$

then there is a finite $\beta_c>0$ such that every $\beta>\beta_c$ has positive staggered long-range order:

$$
\liminf_{L\to\infty}
\frac{1}{|\Lambda_L|}
\left\langle
\widehat S_L^3(\pi_d)^*\widehat S_L^3(\pi_d)
\right\rangle_{\beta,H_L}
>0.
$$

One admissible threshold $\beta_c$ is the unique solution of

$$
S(S+1)
=
(2\pi)^{-d}
\int_{[-\pi,\pi]^d}
\left(\frac{E(k)}{E'(k)}\right)^{1/2}
\left(\frac{3\rho_d}{2}\right)^{1/2}
\coth\!\left(
\beta_c\left(\frac{2\rho_dE(k)E'(k)}{3}\right)^{1/2}
\right)
\,d^dk.
$$

## Depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): nearest-neighbor spin-$S$ Heisenberg antiferromagnet and Fourier spin modes
- [Finite-dimensional KMS states coincide with Gibbs states](finite-dimensional-kms-equals-gibbs.md): finite-volume Gibbs expectation

## Proof depends on

- [Quantum Heisenberg and Fermi–Hubbard lattice Hamiltonians](quantum-spin-and-hubbard-lattice-hamiltonians.md): spin commutation relations and the on-site momentum sum rule
- [Duhamel infrared bound for the Heisenberg antiferromagnet](heisenberg-antiferromagnet-duhamel-infrared-bound.md): bound $B(k)=3/(2E'(k))$ for the summed Duhamel correlations
- [Thermal correlation bound from the Falk–Bruch inequality](falk-bruch-duhamel-thermal-correlation-bound.md): conversion from Duhamel to equal-time correlations

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, Theorem 5.1, eqs. (49)–(52), and §6, eqs. (62)–(63), pp. 357–367, [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
