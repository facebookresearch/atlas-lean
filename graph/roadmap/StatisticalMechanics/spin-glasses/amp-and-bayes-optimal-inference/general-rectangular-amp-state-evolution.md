# State evolution for the general rectangular AMP recursion

The two alternating sides of a rectangular Gaussian AMP recursion converge empirically to scalar Gaussian channels whose variances obey a deterministic state-evolution recursion.

Fix $k>1$. A function $\psi:\mathbb R^d\to\mathbb R$ is *pseudo-Lipschitz of order $k$* if

$$
|\psi(x)-\psi(y)|\leq L\|x-y\|_2(1+\|x\|_2^{k-1}+\|y\|_2^{k-1})
$$

for some $L<\infty$. Let $A\in\mathbb R^{n\times N}$ have independent $\mathcal N(0,1/n)$ entries, with $n/N\to\delta\in(0,\infty)$. For coordinatewise Lipschitz functions $f_t,g_t:\mathbb R^2\to\mathbb R$, deterministic data $x_0\in\mathbb R^N$ and $w\in\mathbb R^n$, and a deterministic initial vector $q^0\in\mathbb R^N$, set $m^{-1}=0$ and

$$
\begin{aligned}
h^{t+1}&=A^\top m^t-\xi_tq^t,
& m^t&=g_t(b^t,w),
& \xi_t&=\frac1n\sum_{i=1}^n\partial_1g_t(b_i^t,w_i),\\
b^t&=Aq^t-\lambda_tm^{t-1},
& q^t&=f_t(h^t,x_0),
& \lambda_t&=\frac1\delta\frac1N\sum_{i=1}^N\partial_1f_t(h_i^t,x_{0,i}).
\end{aligned}
$$

Assume that the empirical laws of $x_0$ and $w$ converge weakly to $P_{X_0}$ and $P_W$ with convergence of their $(2k-2)$-moments, that the empirical $(2k-2)$-moment of $q^0$ has a finite limit, and that

$$
\sigma_0^2=\lim_{N\to\infty}\frac{\|q^0\|_2^2}{N\delta}
$$

exists and is positive and finite. Assume moreover that, for every $t$,

$$
P_{X_0}\{u:x\mapsto f_t(x,u)\text{ is nonconstant}\}>0,
\qquad
P_W\{u:x\mapsto g_t(x,u)\text{ is nonconstant}\}>0.
$$

With $Z\sim\mathcal N(0,1)$ independent of $X_0\sim P_{X_0}$ and $W\sim P_W$, define

$$
\tau_t^2=\mathbb E[g_t(\sigma_tZ,W)^2],
\qquad
\sigma_t^2=\frac1\delta\mathbb E[f_t(\tau_{t-1}Z,X_0)^2]\quad(t\geq1).
$$

**Theorem (non-degenerate form of Bayati–Montanari, 2011, Theorem 2, numbering as in arXiv:1001.3448v4).** For every fixed $t\geq0$ and every order-$k$ pseudo-Lipschitz $\psi:\mathbb R^2\to\mathbb R$, almost surely

$$
\frac1N\sum_{i=1}^N\psi(h_i^{t+1},x_{0,i})
\longrightarrow
\mathbb E[\psi(\tau_tZ,X_0)]
$$

and

$$
\frac1n\sum_{i=1}^n\psi(b_i^t,w_i)
\longrightarrow
\mathbb E[\psi(\sigma_tZ,W)].
$$

## Depends on

- [Approximate Message Passing (AMP) and the Onsager reaction term](approximate-message-passing-and-onsager-term.md): AMP and Onsager-correction terminology

## Proof depends on

- [Inductive state-evolution package for rectangular AMP](rectangular-amp-inductive-state-evolution.md): conditional innovations, joint empirical laws, Stein identities, moments, and non-degeneracy

## Sources

- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, Theorem 2 (numbering as in arXiv:1001.3448v4), [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
