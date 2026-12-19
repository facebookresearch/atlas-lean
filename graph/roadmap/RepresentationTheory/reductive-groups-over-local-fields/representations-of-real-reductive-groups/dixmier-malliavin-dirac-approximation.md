# The Dixmier–Malliavin approximation of the Dirac distribution

**Lemma (Dixmier–Malliavin, Lemme 2.5, as stated in Francis, Theorem 6).** For every sequence $(c_k)_{k\ge 1}$ of positive real numbers and every $\varepsilon>0$, there are $f,g\in C_c^\infty(\mathbb{R})$ supported in $(-\varepsilon,\varepsilon)$ and scalars $(a_k)_{k\ge 1}$ with $|a_k|\le c_k$ such that

$$
h_n=g+\sum_{k=1}^n a_k f^{(k)}\longrightarrow\delta_0
$$

in the sense of compactly supported distributions. Here $f^{(k)}$ is the $k$th derivative and $\delta_0$ is evaluation at $0$: the supports of all $h_n$ lie in one compact set and $\int_{\mathbb{R}} h_n(t)u(t)\,dt\to u(0)$ for every $u\in C_c^\infty(\mathbb{R})$.

**Support rescaling.** In the rescaling following Theorem 6, choose $0<s\le 1$ small enough to put the dilated supports inside $(-\varepsilon,\varepsilon)$. Set $f_s(t)=s^{-1}f(t/s)$ and $g_s(t)=s^{-1}g(t/s)$. The rescaled partial sums are $s^{-1}h_n(t/s)=g_s(t)+\sum_{k=1}^n s^k a_k f_s^{(k)}(t)$. Their pairings with $u$ are the original pairings with $t\mapsto u(st)$, which still tend to $u(0)$. Since $s^k\le 1$, the original coefficient bounds still hold.

## Depends on

- [Vector-valued integrals and distributions on Lie groups](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md), for compactly supported distributions and weak convergence

## Sources

- M. Francis, *A Dixmier-Malliavin theorem for Lie groupoids*, [arXiv:2009.13760v1](https://arxiv.org/pdf/2009.13760v1), Theorem 6 (citing Dixmier–Malliavin, Lemme 2.5), the rescaling remark immediately after it, and footnote 2 (p. 5).
