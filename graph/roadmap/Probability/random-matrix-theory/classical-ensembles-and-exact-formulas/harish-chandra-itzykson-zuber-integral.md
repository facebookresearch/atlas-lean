# Harish-Chandra-Itzykson-Zuber integral formula

The Harish-Chandra-Itzykson-Zuber formula evaluates the integral over the unitary group of exp(t tr(A U B U*)) in closed form as a determinant divided by Vandermonde determinants.

**Theorem (Harish-Chandra; Itzykson and Zuber).** Let $A$ and $B$ be $n\times n$ Hermitian matrices with eigenvalues $a_1,\dots,a_n$ and $b_1,\dots,b_n$, assumed pairwise distinct within each matrix, and let $dU$ be the Haar probability measure on $U(n)$. Then for every $t\in\mathbb{C}\setminus\{0\}$,

$$
\int_{U(n)}\exp\big(t\operatorname{tr}(AUBU^*)\big)\,dU=\Big(\prod_{p=1}^{n-1}p!\Big)\frac{\det\big[e^{ta_ib_j}\big]_{i,j=1}^n}{t^{n(n-1)/2}\,\Delta(a)\,\Delta(b)},
$$

where $\Delta(a)=\prod_{1\le i<j\le n}(a_j-a_i)$ is the Vandermonde determinant. The formula extends by continuity to coinciding eigenvalues.

## Expansion

Itzykson and Zuber's proof uses the heat equation: the integral $u(t,B)=\int\exp(t\operatorname{tr}(AUBU^*))\,dU$, viewed as a function of $B$, solves a Laplace equation on Hermitian matrices that reduces, for unitarily invariant functions, to an equation for $\Delta(b)u$ on the eigenvalues, whose solution with the right initial data is the determinant. Harish-Chandra's proof uses the invariant differential operators on a semisimple Lie algebra. Pages needed: the radial part of the Laplacian on Hermitian matrices and the uniqueness argument for the reduced heat equation.

## Depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Asymptotic freeness of Haar-unitary matrices and spectral sums](../../high-dimensional-probability/free-probability/free-convolution-and-asymptotic-freeness/asymptotic-freeness-haar-unitary-matrices.md)

## Sources

- Harish-Chandra, Differential operators on a semisimple Lie algebra, American Journal of Mathematics 79(1) (1957), 87-120, main theorem, <https://doi.org/10.2307/2372387>
- C. Itzykson and J.-B. Zuber, The planar approximation. II, Journal of Mathematical Physics 21(3) (1980), 411-421, unitary integral formula, <https://doi.org/10.1063/1.524438>
