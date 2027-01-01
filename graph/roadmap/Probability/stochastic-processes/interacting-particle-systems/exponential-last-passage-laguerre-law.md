# The Laguerre law for exponential last-passage percolation

Let $M\ge N\ge 1$ be integers and $\alpha=M-N$. Use the same path set $\Pi_{M,N}$ as for [geometric last-passage percolation](geometric-last-passage-meixner-law.md): paths from $(1,1)$ to $(M,N)$ in unit coordinate steps. Assign independent rate-one exponential weights $u(i,j)$ to the vertices of the rectangle, with $\mathbb P(u(i,j)>t)=e^{-t}$ for $t\ge 0$. Let $H(M,N)$ be the maximum of the path sums of $u(i,j)$ over this finite nonempty path set, counting each visited vertex once. Each path sum and hence the maximum is measurable.

For $x=(x_1,\ldots,x_N)\in[0,\infty)^N$ put $\Delta(x)=\prod_{1\le i<j\le N}(x_j-x_i)$, and define the positive finite normalizing constant

$$
Z'_{M,N}=\int_{[0,\infty)^N}\Delta(x)^2\prod_{j=1}^N x_j^\alpha e^{-x_j}\,d^N x,
$$

where $d^N x$ denotes product Lebesgue measure and $x^0=1$ even at $x=0$. The empty Vandermonde product for $N=1$ is $1$. For every real $t\ge 0$,

$$
\mathbb P(H(M,N)\le t)=\frac{1}{Z'_{M,N}}\int_{[0,t]^N}\Delta(x)^2\prod_{j=1}^N x_j^\alpha e^{-x_j}\,d^N x.
$$

Both sides are zero at $t=0$, and the probability is zero for $t<0$.

## Depends on

- [The Meixner law for geometric last-passage percolation](geometric-last-passage-meixner-law.md) — path set and vertex-sum convention.

## Proof depends on

- [The Meixner law for geometric last-passage percolation](geometric-last-passage-meixner-law.md) — finite discrete distribution.

## Proof outline

For integers $L\ge 2$ take $q=1-1/L$. Each geometric weight divided by $L$ converges in law to a rate-one exponential. Independence gives convergence of the finite weight array, and the maximum of finitely many linear path sums is continuous in that array. The limit has no atoms, since any event that the maximum equals a given real number requires at least one of the finitely many atomless path sums to equal that number.

In the discrete distribution use $x_j=h_j/L$. The cutoff becomes $\max_j x_j\le (\lfloor Lt\rfloor+N-1)/L$. The rescaled binomial factor $L^{-\alpha}\binom{h_j+\alpha}{h_j}$ is $\prod_{r=1}^{\alpha}(x_j+r/L)/\alpha!$, with the empty product equal to $1$. It tends to $x_j^\alpha/\alpha!$, and $q^{h_j}$ tends to $e^{-x_j}$ on the rescaled grid. After removing the same powers of $L$ from numerator and denominator, the discrete sums are Riemann sums on mesh $1/L$. For the normalizing sum, the rescaled integrand is bounded by a constant times a product of polynomials in the $x_j$ times $e^{-\sum_j x_j}$, using $(1-1/L)^{h_j}\le e^{-x_j}$. This controls the tails of the Riemann sums. The factors $1/\alpha!$ cancel in the ratio.

## Remarks

The integral is the distribution function of the largest point of the Laguerre ensemble with density $\Delta(x)^2\prod_j x_j^\alpha e^{-x_j}/Z'_{M,N}$ on $[0,\infty)^N$. In the complex Wishart realization the points are the eigenvalues of $AA^*$, where $A$ is an $N\times M$ matrix whose real and imaginary parts are all independent real Gaussians of mean zero and variance $1/2$, and $A^*$ is the conjugate transpose. This convention gives the weight $e^{-x}$, not $e^{-2x}$.

## Sources

- Kurt Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, [published article](https://doi.org/10.1007/s002200050027), [arXiv version](https://arxiv.org/pdf/math/9903134): §1, (1.17), Proposition 1.4 and its proof, (1.18), and Remark 1.5.
