# Joint state evolution for symmetric AMP

For a symmetric approximate-message-passing recursion, every fixed finite history of iterates has a joint empirical Gaussian limit whose covariance is determined recursively by the denoisers.

For $r\geq2$, call $\psi:\mathbb R^d\to\mathbb R$ *pseudo-Lipschitz of order $r$* if

$$
|\psi(x)-\psi(y)|\leq L\|x-y\|_2(1+\|x\|_2^{r-1}+\|y\|_2^{r-1})
$$

for some $L<\infty$. A sequence $Y_n$ converges completely to $y$ if $\sum_n\mathbb P(d(Y_n,y)>\varepsilon)<\infty$ for every $\varepsilon>0$; write $Y_n=O_c(1)$ when every sequence with the same one-dimensional laws as $(Y_n)$ is almost surely bounded.

For each $n$, let $W_n\sim\operatorname{GOE}(n)$ be independent of $m_n^0,\gamma_n\in\mathbb R^n$. Given Lipschitz functions $f_k:\mathbb R^2\to\mathbb R$ and bounded Borel functions $f_k'$ that agree with their first partial derivatives wherever these exist, set $m^{-1}=0$ and

$$
m^k=f_k(h^k,\gamma),
\qquad
b_k=\frac1n\sum_{i=1}^nf_k'(h_i^k,\gamma_i),
\qquad
h^{k+1}=W_nm^k-b_km^{k-1}.
$$

Assume that the empirical law of $\gamma_n$ converges completely in $r$-Wasserstein distance to a law $\pi$; that $\|m_n^0\|_2/\sqrt n\to\tau_1>0$ completely and $\|m_n^0\|_r/n^{1/r}=O_c(1)$; and that there is a Lipschitz $F_0$ with $\mathbb E[F_0(\Gamma)^2]\leq\tau_1^2$ such that

$$
\frac1n\langle m_n^0,\varphi(\gamma_n)\rangle
\longrightarrow
\mathbb E[F_0(\Gamma)\varphi(\Gamma)]
$$

completely for every Lipschitz $\varphi$, where $\Gamma\sim\pi$. Assume for every $k$ the non-degeneracy condition $\pi\{y:x\mapsto f_k(x,y)\text{ is nonconstant}\}>0$. Also assume that the discontinuity set of $f_k'$ has $(\lambda\otimes\pi)$-measure zero for every $k$, where $\lambda$ denotes Lebesgue measure on $\mathbb R$.

Define symmetric covariance matrices $\overline T[k]$ recursively by $\overline T_{1,1}=\tau_1^2$ and, for $k\geq2$,

$$
\overline T_{k,1}=\mathbb E[F_0(\Gamma)f_{k-1}(G_{k-1},\Gamma)],
\qquad
\overline T_{k,\ell}=\mathbb E[f_{\ell-1}(G_{\ell-1},\Gamma)f_{k-1}(G_{k-1},\Gamma)]
$$

for $2\leq\ell\leq k$, where $(G_1,\ldots,G_{k-1})\sim\mathcal N_{k-1}(0,\overline T[k-1])$ is independent of $\Gamma$.

**Theorem (non-degenerate form of Feng–Venkataramanan–Rush–Samworth, 2022, Theorem 2.3; numbering as in arXiv:2105.02180v1).** For every fixed $k\geq1$, the joint empirical law of $(h_i^1,\ldots,h_i^k,\gamma_i)_{i=1}^n$ converges completely in $r$-Wasserstein distance to

$$
\mathcal N_k(0,\overline T[k])\otimes\pi.
$$

Equivalently, uniformly over order-$r$ pseudo-Lipschitz functions with constant at most one,

$$
\frac1n\sum_{i=1}^n\psi(h_i^1,\ldots,h_i^k,\gamma_i)
\longrightarrow
\mathbb E[\psi(G_1,\ldots,G_k,\Gamma)]
$$

completely, where $(G_1,\ldots,G_k)\sim\mathcal N_k(0,\overline T[k])$ is independent of $\Gamma$.

## Depends on

- [Approximate Message Passing (AMP) and the Onsager reaction term](approximate-message-passing-and-onsager-term.md): AMP and Onsager-correction terminology

## Proof depends on

- [Inductive empirical-convergence package for symmetric AMP](symmetric-amp-inductive-empirical-convergence.md): simultaneous control of the Gaussian innovation, empirical laws, inner products, Onsager coefficient, and Gram projections

## Sources

- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, "A Unifying Tutorial on Approximate Message Passing", *Foundations and Trends in Machine Learning* 15 (2022), 335–536, Theorem 2.3 (numbering as in arXiv:2105.02180v1), [doi:10.1561/2200000092](https://doi.org/10.1561/2200000092).
- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, Theorem 4 (numbering as in arXiv:1001.3448v4), [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
