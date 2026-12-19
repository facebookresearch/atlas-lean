# State evolution for compressed-sensing AMP

For Gaussian sensing matrices, the empirical distribution of every fixed compressed-sensing AMP iterate is the scalar denoiser applied to the signal plus state-evolution Gaussian noise.

Fix $k\geq2$. A function $\psi:\mathbb R^d\to\mathbb R$ is *pseudo-Lipschitz of order $k$* if

$$
|\psi(x)-\psi(y)|\leq L\|x-y\|_2(1+\|x\|_2^{k-1}+\|y\|_2^{k-1})
$$

for some $L<\infty$. Let $A\in\mathbb R^{n\times N}$ have independent $\mathcal N(0,1/n)$ entries with $n/N\to\delta\in(0,\infty)$, let $x_0=x_0(N)$ be deterministic, let $w\in\mathbb R^n$ be independent of $A$, set $y=Ax_0+w$, and, starting from $x^0=0$ and $z^{-1}=0$, run

$$
x^{t+1}=\eta_t(A^\top z^t+x^t),
\qquad
z^t=y-Ax^t+\frac1\delta z^{t-1}\frac1N\sum_{i=1}^N\eta_{t-1}'((A^\top z^{t-1}+x^{t-1})_i).
$$

Assume that the empirical laws of the signals $x_0=x_0(N)$ converge weakly to $P_{X_0}$ with convergence of their $(2k-2)$-moments, that $\mathbb E[X_0^2]>0$, that the entries of $w$ are independent and identically distributed with mean zero, variance $\sigma^2$, and finite $(2k-2)$-moment, and that every denoiser $\eta_t:\mathbb R\to\mathbb R$ is Lipschitz and nonconstant. Define

$$
\tau_0^2=\sigma^2+\frac1\delta\mathbb E[X_0^2],
\qquad
\tau_{t+1}^2=\sigma^2+\frac1\delta\mathbb E[(\eta_t(X_0+\tau_tZ)-X_0)^2],
$$

where $X_0\sim P_{X_0}$ and $Z\sim\mathcal N(0,1)$ are independent.

**Theorem (non-degenerate form of Bayati–Montanari, 2011, Theorem 1, numbering as in arXiv:1001.3448v4).** For every fixed $t\geq0$ and every order-$k$ pseudo-Lipschitz function $\psi:\mathbb R^2\to\mathbb R$, almost surely

$$
\frac1N\sum_{i=1}^N\psi(x_i^{t+1},x_{0,i})
\longrightarrow
\mathbb E\bigl[\psi(\eta_t(X_0+\tau_tZ),X_0)\bigr].
$$

## Depends on

- [Approximate Message Passing (AMP) and the Onsager reaction term](approximate-message-passing-and-onsager-term.md): compressed-sensing AMP iteration

## Proof depends on

- [State evolution for the general rectangular AMP recursion](general-rectangular-amp-state-evolution.md): the general theorem after the compressed-sensing change of variables

## Sources

- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, Theorem 1 (numbering as in arXiv:1001.3448v4), [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
