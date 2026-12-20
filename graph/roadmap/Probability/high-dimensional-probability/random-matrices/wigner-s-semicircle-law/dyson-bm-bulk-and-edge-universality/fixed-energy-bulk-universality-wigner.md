# Fixed-energy bulk universality for generalized Wigner matrices

Bourgade, Erdős, Yau and Yin's fixed-energy claim (not read; unverified) compares a
generalized Wigner matrix with a Gaussian matrix of the same symmetry class, without
averaging the energy.

For $N\ge 2$ let $H_N=(h_{ij})$ be real symmetric ($\beta=1$) or complex Hermitian
($\beta=2$) with independent centered upper-triangular entries. Assume Definition 2.1
and (2.1) (not read; unverified): the variance profile $v_{ij}=\mathbb E|h_{ij}|^2$
is doubly stochastic, $c_1/N\le v_{ij}\le C_1/N$ and
$\mathbb E|\sqrt N h_{ij}|^p\le C_p$ up to sufficiently large order, with positive
constants uniform in $N,i,j$. For $\beta=2$, each off-diagonal entry has comparable
real and imaginary variances and either independent real and imaginary parts or an
isotropic law.

Let $G_N$ be the matching GOE ($\beta=1$) or GUE ($\beta=2$) matrix, with off-diagonal
variance $1/N$ and diagonal variance $2/(\beta N)$. Fix an integer $k\ge 1$, a continuous compactly
supported $O:\mathbb R^k\to\mathbb R$ and $\kappa>0$. In terms of the
[fixed-energy correlation test](fixed-energy-correlation-test.md) at spacing
$1/(N\rho_{\mathrm{sc}}(E))$, the claim is that for $0<\kappa\le 2$,

$$
\lim_{N\to\infty}\sup_{|E|\le 2-\kappa}
\bigl|T_N(H_N,E;O)-T_N(G_N,E;O)\bigr|=0.
$$

Only $N\ge k$ enters the limit. For $\kappa>2$ there are no energies to test.

## Depends on

- [Fixed-energy tests of eigenvalue correlation measures](fixed-energy-correlation-test.md)
- [Semicircle density](../semicircle-pdfreal.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)

## Proof depends on

- [Reverse moment matching with a Gaussian component for generalized Wigner matrices](reverse-flow-moment-matching.md)
- [Fixed-energy bulk tests after a short Gaussian flow](gaussian-divisible-fixed-energy.md)
- [Green function comparison for fixed-energy correlation tests](fixed-energy-correlation-comparison.md)

## Expansion

The two comparisons need a common Gaussian-divisible family, with one choice of
noise fraction for the entire bulk interval. The finite moment order, the admissible
flow times and the tolerance in the fourth moments must be compatible for the given
$k$ and test function.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, [*Fixed energy universality for generalized Wigner matrices*](https://doi.org/10.1002/cpa.21624), Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, §2, Definition 2.1, (2.1) and Theorem 2.2 (not read; unverified).
