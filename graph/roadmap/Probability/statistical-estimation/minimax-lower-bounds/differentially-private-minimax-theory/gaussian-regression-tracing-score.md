# Tracing-score bounds for Gaussian linear regression

Let $d,n\ge 1$ be integers, let $\sigma>0$, and write $\Theta=\{\beta\in\mathbb R^d:\|\beta\|_2\le 1\}$. Fix a design law for $X\in\mathbb R^d$ that does not depend on $\beta$, with $\max_{1\le j\le d}|X_j|\le 1$ almost surely and diagonal second-moment matrix $\Sigma_x=\mathbb E[XX^\top]$ whose eigenvalues lie in $[L^{-1},L]$ for some $L\ge 1$. At each $\beta\in\Theta$, let $D=((Y_i,X_i))_{i=1}^n$ consist of independent copies of $(X^\top\beta+\xi,X)$, where $\xi$ is independent of $X$ and has law $\mathcal N(0,\sigma^2)$. Let $M$ be any measurable estimator with values in $\Theta$, allowing internal randomization independent of the data. For a record $(y,x)$ and estimate $m$, put $A_\beta((y,x),m)=(m-\beta)^\top x(y-x^\top\beta)$. For each $1\le i\le n$, let $D_i'$ replace record $i$ by an independent draw at the same $\beta$. With $\|h\|_{\Sigma_x}^2=h^\top\Sigma_x h$ and $\mathbb E_\beta$ denoting expectation at fixed $\beta$, including any replacement and estimator randomness, the replacement scores satisfy

$$
\mathbb E_\beta A_\beta((Y_i,X_i),M(D_i'))=0,\qquad
\mathbb E_\beta\bigl|A_\beta((Y_i,X_i),M(D_i'))\bigr|\le \sigma\sqrt{\mathbb E_\beta\|M(D)-\beta\|_{\Sigma_x}^2}.
$$

In contrast, draw $\beta$ from the product prior $\nu$ whose independent coordinates have density $\sqrt d\cos^2(\pi\sqrt d\,s/2)$ for $|s|\le d^{-1/2}$ and zero elsewhere. This prior is supported on $\Theta$, and the scores on the actual sample satisfy

$$
\mathbb E_{\beta\sim\nu}\mathbb E_\beta\sum_{i=1}^n A_\beta((Y_i,X_i),M(D))
\ge \sigma^2d\left(1-\pi\sqrt{\mathbb E_{\beta\sim\nu}\mathbb E_\beta\|M(D)-\beta\|_2^2}\right).
$$

Here $\|\cdot\|_2$ is the Euclidean norm.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Rates of convergence for parameter estimation with differential privacy*, arXiv:1902.04495v6 (2026), Section 4.1, Lemma 4.1 and equations (4.2)–(4.3), and Appendix B.4, pp. 53–56; revision of *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, doi:10.1214/21-AOS2058.
