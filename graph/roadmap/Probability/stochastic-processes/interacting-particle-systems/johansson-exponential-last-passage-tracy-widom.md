# Johansson's theorem: Tracy–Widom fluctuations of exponential last-passage percolation

Let $(u(i,j))_{i,j\ge 1}$ be independent rate-one exponential random variables on a common probability space, so $\mathbb P(u(i,j)>t)=e^{-t}$ for every $t\ge 0$. For positive integers $M,N$, let $\Pi_{M,N}$ be the set of lattice paths from $(1,1)$ to $(M,N)$ with increments $(1,0)$ or $(0,1)$. This set is finite and nonempty, including the single-vertex path when $M=N=1$. Define

$$
H(M,N)=\max_{\pi\in\Pi_{M,N}}\sum_{(i,j)\in\pi}u(i,j),
$$

where each sum includes both endpoints, counted once each if distinct and just once if they coincide. The finite maximum of these measurable sums is a real random variable.

For every $s\in\mathbb R$, as $N$ tends to infinity through positive integers,

$$
\lim_{N\to\infty}\mathbb P\!\left(\frac{H(N,N)-4N}{2^{4/3}N^{1/3}}\le s\right)=F_2(s),
$$

where $F_2$ is the GUE Tracy–Widom distribution function. Equivalently,

$$
F_2(s)=\exp\!\left(-\int_s^\infty (x-s)q(x)^2\,dx\right),
$$

where $q$ is the real Hastings–McLeod solution of Painlevé II, characterized by $q''(x)=xq(x)+2q(x)^3$ on $\mathbb R$ and $q(x)/\operatorname{Ai}(x)\to 1$ as $x\to+\infty$. Here $\operatorname{Ai}$ is the Airy function.

## Depends on

- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)

## Proof depends on

- [Fredholm expansion for the largest square Laguerre point](square-laguerre-fredholm-gap-formula.md)
- [Airy limit of the square Laguerre gap determinant](square-laguerre-airy-gap-limit.md)

## Proof outline

Set $b_N=2^{4/3}N^{1/3}$. For fixed $s$, the threshold $4N+b_Ns$ is nonnegative for all sufficiently large $N$. The finite Fredholm formula at this threshold gives the probability on the left. Changing each integration variable to $x_i=4N+b_N\xi_i$ moves the integration domain to $[s,\infty)^k$ in the term of order $k$ and multiplies each kernel entry by $b_N$. The Airy gap limit gives $F_2(s)$. This is the fluctuation clause of Johansson's Theorem 1.6 with $\gamma=1$ and $a_N=d_N=0$.

## Sources

- Kurt Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, [published article](https://doi.org/10.1007/s002200050027), [arXiv version](https://arxiv.org/pdf/math/9903134): (1.17), Theorem 1.6 and its proof, specifically (1.22)–(1.24); (1.7)–(1.9) for the two representations of $F_2$.
