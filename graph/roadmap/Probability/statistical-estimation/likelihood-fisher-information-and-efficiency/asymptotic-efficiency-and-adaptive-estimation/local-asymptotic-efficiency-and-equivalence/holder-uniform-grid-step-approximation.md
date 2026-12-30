# Hölder sampling error for uniform step approximations

Fix $\beta>0$, $L>0$, and $M>0$, and put $k=\lceil\beta\rceil-1$ and $\alpha=\min(\beta,1)$. Let $\Sigma(\beta,L,M)$ consist of the functions $f\in C^k([0,1])$ with $\sup_{t\in[0,1]}|f(t)|\le M$ and

$$
|f^{(k)}(s)-f^{(k)}(t)|\le L|s-t|^{\beta-k},\qquad s,t\in[0,1].
$$

Here $f^{(0)}=f$, and derivatives at the endpoints are one-sided. For each integer $n\ge1$ choose any $x_{n,i}\in[(i-1)/n,i/n]$ for $1\le i\le n$. Let $f_n$ equal $f(x_{n,i})$ on $[(i-1)/n,i/n)$ and take $f_n(1)=f(x_{n,n})$. There exists a finite $C$ depending only on $\beta,L,M$ such that, for every $n$ and every such choice of sample points,

$$
\sup_{f\in\Sigma(\beta,L,M)}n\int_0^1 |f(t)-f_n(t)|^2\,dt\le C^2 n^{1-2\alpha}.
$$

In particular, the left-hand side tends to zero when $\beta>1/2$.

## Proof sketch

For $k=0$, the Hölder inequality gives $|f(t)-f_n(t)|\le L n^{-\alpha}$ in each cell. For $k\ge1$, let $p$ be the degree-at-most-$k$ Taylor polynomial of $f$ at zero. Taylor's integral formula with the bound on $f^{(k)}(t)-f^{(k)}(0)$ gives $\|f-p\|_\infty\le L/k!$ and $\|f'-p'\|_\infty\le L/(k-1)!$. For $k=1$ the latter is just the Hölder inequality for $f'$. The polynomial values at the fixed distinct points $j/k$ for $0\le j\le k$ are bounded by $M+L/k!$. Lagrange interpolation on these fixed points bounds $\|p'\|_\infty$ by a constant depending only on $k,L,M$. Thus $\|f'\|_\infty$ is bounded uniformly over the ball. The mean-value theorem gives $|f(t)-f_n(t)|\le C/n$ in each cell. Squaring the cellwise bound and integrating over the interval of length one proves the estimate in both cases.

## Proof depends on

- Taylor's formula with integral remainder, Lagrange polynomial interpolation, and the mean-value theorem.

## Sources

- L. D. Brown and M. G. Low, [Asymptotic equivalence of nonparametric regression and white noise](https://doi.org/10.1214/aos/1032181159), *Annals of Statistics* 24 (1996), 2384–2398. Example 1.1 and equation (1.4), p. 2386, give the smoothness classes; equations (4.4)–(4.5) and Remark 4.1, pp. 2389–2390, give the sampled step approximation and its uniform error criterion. The bound above spells out the estimate for the stated derivative-Hölder convention and arbitrary sample points within the cells.
