# Airy limit of the square Laguerre gap determinant

For integers $N\ge 1$, let $K_N$ be the [square Laguerre projection kernel](square-laguerre-fredholm-gap-formula.md) for the weight $e^{-x}\,dx$ on $[0,\infty)$. Set $b_N=2^{4/3}N^{1/3}$ and $x_N(\xi)=4N+b_N\xi$ for $\xi\in\mathbb R$. Fix $s\in\mathbb R$. For all sufficiently large $N$ one has $x_N(s)\ge 0$; for these $N$ define, for $\xi,\eta\in[s,\infty)$,

$$
\widehat K_N(\xi,\eta)=b_N K_N(x_N(\xi),x_N(\eta)).
$$

Then

$$
\lim_{N\to\infty}\sum_{k=0}^N\frac{(-1)^k}{k!}\int_{[s,\infty)^k}\det\!\bigl[\widehat K_N(\xi_i,\xi_j)\bigr]_{i,j=1}^k\,d^k\xi=F_2(s),
$$

where $d^k\xi$ is product Lebesgue measure, the $k=0$ term is $1$, and $F_2(s)$ is the Fredholm determinant of the Airy kernel on $L^2([s,\infty))$ with respect to Lebesgue measure.

## Depends on

- [Fredholm expansion for the largest square Laguerre point](square-laguerre-fredholm-gap-formula.md) — definition of $K_N$.
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)

## Proof depends on

- [Fredholm expansion for the largest square Laguerre point](square-laguerre-fredholm-gap-formula.md) — Gram representation of the finite kernel.
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md) — limiting kernel and Fredholm series.

## Proof outline

Use the Laguerre contour representation in the proof of Theorem 1.6 for the two polynomials in the Christoffel–Darboux formula. In the square case the phase at the centering $4N$ is $-4z+\log z-\log(z-1)$, with local logarithms near the double critical point $z=1/2$. Its cubic Taylor coefficient there is $16/3$. Substituting $z=1/2+v/b_N$, with $v$ the local contour variable, gives the cubic term $v^3/3$ and the linear perturbation $-\xi v$ from $x_N(\xi)$ after removing terms independent of $v$. The kernel limit uses the factor $b_N$ in $\widehat K_N$, as required by the change of variables in (1.23).

The analytic estimates needed for the continuous version of the argument in Lemma 3.1 are uniform convergence of $\widehat K_N$ to the Airy kernel on compact rectangles, a uniform bound on $\int_s^\infty\widehat K_N(\xi,\xi)\,d\xi$ for sufficiently large $N$, and vanishing diagonal tails in the sense that $\lim_{R\to\infty}\limsup_{N\to\infty}\int_R^\infty\widehat K_N(\xi,\xi)\,d\xi=0$. Johansson outlines the Laguerre asymptotics and refers to the analogous estimates for the discrete kernel; compact convergence alone does not justify the determinant limit.

Given these estimates, let $C>0$ bound the diagonal integrals of the rescaled kernels and the Airy kernel on $[s,\infty)$. Gram positivity and Hadamard's inequality bound the absolute value of the order-$k$ term by $C^k/k!$. For $k\ge 1$, the part of that integral with some $\xi_i>R\ge s$ is bounded, before division by $k!$, by $kC^{k-1}$ times the corresponding diagonal tail. The Airy kernel has the Gram representation $A(x,y)=\int_0^\infty\operatorname{Ai}(x+r)\operatorname{Ai}(y+r)\,dr$ and an integrable diagonal by Airy decay. One may therefore truncate the series and the integration domains, apply compact kernel convergence, and remove both truncations to obtain the Airy Fredholm series.

## Sources

- Kurt Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, [published article](https://doi.org/10.1007/s002200050027), [arXiv version](https://arxiv.org/pdf/math/9903134): proof of Theorem 1.6, (1.23)–(1.24) and the Laguerre contour representation; §3, Lemma 3.1 and its proof for the Fredholm truncation argument; (1.7)–(1.8) for the limiting determinant.
