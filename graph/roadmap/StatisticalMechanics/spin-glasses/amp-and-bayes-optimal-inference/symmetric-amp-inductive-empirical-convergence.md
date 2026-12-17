# Inductive empirical-convergence package for symmetric AMP

The symmetric-AMP state-evolution induction simultaneously controls the joint empirical law, the inner products that determine the Onsager correction, the history Gram matrix, and the fresh Gaussian innovation.

For $r\geq2$, call $\psi:\mathbb R^d\to\mathbb R$ *pseudo-Lipschitz of order $r$* if

$$
|\psi(x)-\psi(y)|\leq L\|x-y\|_2(1+\|x\|_2^{r-1}+\|y\|_2^{r-1})
$$

for some $L<\infty$. A sequence $Y_n$ converges completely to $y$ if $\sum_n\mathbb P(d(Y_n,y)>\varepsilon)<\infty$ for every $\varepsilon>0$; write $Y_n=O_c(1)$ when every sequence with the same one-dimensional laws as $(Y_n)$ is almost surely bounded.

For each $n$, let $W_n\sim\operatorname{GOE}(n)$ be independent of $m_n^0,\gamma_n\in\mathbb R^n$, and define

$$
m^k=f_k(h^k,\gamma),
\qquad
b_k=\frac1n\sum_{i=1}^n f_k'(h_i^k,\gamma_i),
\qquad
h^{k+1}=W_nm^k-b_km^{k-1},
$$

where $m^{-1}=0$, each $f_k$ is Lipschitz, and $f_k'$ is a bounded Borel function agreeing with the first partial derivative wherever it exists. Assume that the empirical law of $\gamma_n$ converges completely in $r$-Wasserstein distance to $\pi$; that $\|m_n^0\|_2/\sqrt n\to\tau_1>0$ completely and $\|m_n^0\|_r/n^{1/r}=O_c(1)$; and that a Lipschitz $F_0$ satisfies $\mathbb E[F_0(\Gamma)^2]\leq\tau_1^2$ and

$$
\frac1n\langle m_n^0,\varphi(\gamma_n)\rangle
\longrightarrow
\mathbb E[F_0(\Gamma)\varphi(\Gamma)]
$$

completely for every Lipschitz $\varphi$, where $\Gamma\sim\pi$. Assume for every $k$ that $\pi\{y:x\mapsto f_k(x,y)\text{ is nonconstant}\}>0$, and that the discontinuity set of $f_k'$ has $(\lambda\otimes\pi)$-measure zero, where $\lambda$ denotes Lebesgue measure on $\mathbb R$.

Define $\overline T_{1,1}=\tau_1^2$ and, recursively for $k\geq2$,

$$
\overline T_{k,1}=\mathbb E[F_0(\Gamma)f_{k-1}(\overline G_{k-1},\Gamma)],
\qquad
\overline T_{k,\ell}=\mathbb E[f_{\ell-1}(\overline G_{\ell-1},\Gamma)f_{k-1}(\overline G_{k-1},\Gamma)]
$$

for $2\leq\ell\leq k$, where $(\overline G_1,\ldots,\overline G_{k-1})\sim\mathcal N_{k-1}(0,\overline T[k-1])$ is independent of $\Gamma$. Non-degeneracy makes every $\overline T[k]$ positive definite. Write $\langle x,y\rangle_n=n^{-1}x^\top y$, $M_k=[m^0|\cdots|m^{k-1}]$, let $M_k^+$ denote the Moore–Penrose pseudoinverse of $M_k$, set $P_k=M_kM_k^+$, $m_\perp^k=(I-P_k)m^k$, $\alpha^k=M_k^+m^k$, $H_k=[h^1|\cdots|h^k]$, and

$$
v^{k,\ell}=H_k^\top m^\ell-b_\ell M_k^\top m^{\ell-1}\qquad(0\leq\ell\leq k).
$$

Set $\overline b_k=\mathbb E[f_k'(\overline G_k,\Gamma)]$, let $\overline T_{1:k,k+1}=(\overline T_{1,k+1},\ldots,\overline T_{k,k+1})^\top$, set $\overline\alpha^k=\overline T[k]^{-1}\overline T_{1:k,k+1}$, and define

$$
s_{k+1}^2=\operatorname{Var}(\overline G_{k+1}\mid\overline G_1,\ldots,\overline G_k).
$$

**Proposition (non-degenerate form of Feng–Venkataramanan–Rush–Samworth, 2022, Propositions 6.11 and 6.16; numbering as in arXiv:2105.02180v1).** For every fixed $k$, all of the following hold completely as $n\to\infty$:

1. The conditional Gaussian representation can be written

    $$
    h^{k+1}\mid\mathcal S_k\ \stackrel d=
    \sum_{\ell=1}^k\overline\alpha_\ell^kh^\ell+s_{k+1}\widetilde Z^{k+1}+\Delta^{k+1},
    $$

    where $\mathcal S_k=\sigma(\gamma,m^0,h^1,\ldots,h^k)$, $\widetilde Z^{k+1}\sim\mathcal N(0,I_n)$ is independent of $\mathcal S_k$, and $\|\Delta^{k+1}\|_r/n^{1/r}\to0$.

2. For every order-$r$ pseudo-Lipschitz $\psi$,

    $$
    \frac1n\sum_{i=1}^n\psi(h_i^1,\ldots,h_i^k,\gamma_i)
    \longrightarrow
    \mathbb E[\psi(\overline G_1,\ldots,\overline G_k,\Gamma)].
    $$

3. For $1\leq j,\ell\leq k+1$,

    $$
    \langle m^{j-1},m^{\ell-1}\rangle_n\longrightarrow\overline T_{j,\ell},
    $$

    and for $1\leq j,\ell\leq k$ Stein's identity gives

    $$
    \langle h^j,m^\ell\rangle_n
    \longrightarrow
    \mathbb E[\overline G_jf_\ell(\overline G_\ell,\Gamma)]
    =\overline b_\ell\overline T_{j,\ell}.
    $$

4. The empirical Onsager coefficient satisfies $b_k\to\overline b_k$, and

    $$
    \frac1n v^{k,\ell}\longrightarrow0\qquad(0\leq\ell\leq k).
    $$

5. The history projections remain non-degenerate:

    $$
    \alpha^k\longrightarrow\overline\alpha^k,
    \qquad
    \frac{\|m_\perp^k\|_2}{\sqrt n}\longrightarrow s_{k+1}>0.
    $$

## Depends on

- [Approximate Message Passing (AMP) and the Onsager reaction term](approximate-message-passing-and-onsager-term.md): AMP and Onsager-correction terminology

## Proof depends on

- [Bolthausen's iterative Gaussian conditioning lemma](bolthausen-iterative-gaussian-conditioning.md): conditional decomposition of the GOE matrix into its history projection and an independent orthogonal complement
- [Stein's lemma](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md): limiting identity that produces the Onsager cancellation
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): empirical convergence for the fresh Gaussian innovation

## Sources

- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, "A Unifying Tutorial on Approximate Message Passing", *Foundations and Trends in Machine Learning* 15 (2022), 335–536, Proposition 6.11, Proposition 6.16, and §6.4–§6.5 (numbering as in arXiv:2105.02180v1), [doi:10.1561/2200000092](https://doi.org/10.1561/2200000092).
- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, Lemma 15 (numbering as in arXiv:1001.3448v4), [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
