# Second moments of the Galton–Watson martingale

Take a Galton–Watson process starting from one root with offspring count $L$,
mean $m>1$, and finite variance $\sigma^2=\operatorname{Var}(L)$. Let $Z_n$ be
the size of generation $n$, and let $W_n=Z_n/m^n$ and $W$ be its
[normalized martingale and almost-sure limit](normalized-galton-watson-martingale.md).
The process starts with $W_0=1$. For every $n\ge1$,

$$\operatorname{Var}(W_n)=\frac{\sigma^2(1-m^{-n})}{m(m-1)}.$$

Moreover, $W_n\to W$ in $L^2$, $\mathbb E W=1$, and
$\operatorname{Var}(W)=\sigma^2/[m(m-1)]$.

## Depends on

- [Normalized Galton–Watson martingale](normalized-galton-watson-martingale.md)

## Proof depends on

- [The Lp martingale convergence theorem](../../../martingales/martingale-convergence-theorems/tendsto-e-lp-norm-limit-process-of-e-lp.md)

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1, equation (5.1), Proposition 5.5 and the finite-second-moment remark after the Kesten–Stigum statement (pp. 134–137), and Exercise 5.27 on bounded second moments and $L^2$ convergence. The source does not state the variance formulas.
- University of Münster, *The simple Galton–Watson process: Classical approach*, archived winter 2010/11 lecture notes, [Chapter 1](https://www.uni-muenster.de/Stochastik/lehre/WS1011/SpezielleStochastischeProzesse/Ch_1.pdf), Proposition 1.4 and Theorem 1.26, p. 20, equations (1.27)–(1.28) and the finite-generation variance formula in its proof.
- R. Durrett, *Probability: Theory and Examples*, version 5 (11 January 2019), author's copy, <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>, Example 4.4.9: for offspring mean $\mu>1$ and variance $\sigma^2<\infty$, $\mathbb E[(Z_n/\mu^n)^2]=1+\sigma^2\sum_{k=2}^{n+1}\mu^{-k}$, $Z_n/\mu^n$ converges in $L^2$, and its limit has mean $1$. Here $Z_n$ is the size of generation $n$ of a Galton–Watson process with $Z_0=1$ (notation of Section 4.3.4). The source gives the second moments as this sum, not in closed form.
