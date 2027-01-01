# Two-term factorization along a complete flow

**Theorem (Francis, Theorem 3).** Let $X$ be a complete smooth vector field on a smooth manifold $M$, with flow $\Phi_t$. For $f\in C_c^\infty(\mathbb{R})$ and $\psi\in C_c^\infty(M)$ define

$$
(\pi(f)\psi)(m)=\int_{\mathbb{R}} f(-t)\psi(\Phi_t(m))\,dt.
$$

For every $\varphi\in C_c^\infty(M)$ and every $\varepsilon>0$, there exist $f_0,f_1\in C_c^\infty(\mathbb{R})$ supported in $(-\varepsilon,\varepsilon)$ and $\psi_0,\psi_1\in C_c^\infty(M)$ supported in $\operatorname{supp}\varphi$ such that $\varphi=\pi(f_0)\psi_0+\pi(f_1)\psi_1$.

**Proof.** Put $K=\operatorname{supp}\varphi$ and let $(p_j)_{j\ge 1}$ be defining seminorms for the space of smooth functions supported in $K$, including the uniform norm. Every repeated derivative $X^k\varphi$ is supported in $K$. The diagonal choice in the proof of Theorem 3 can be made by taking

$$
c_k=\frac{2^{-k}}{1+\max_{1\le j\le k}p_j(X^k\varphi)}.
$$

If $|a_k|\le c_k$, each fixed seminorm $p_j$ bounds the $k$th summand by $2^{-k}$ once $k\ge j$. Completeness of the fixed-support space gives a smooth limit $\psi=\sum_{k\ge 1}a_k X^k\varphi$ supported in $K$.

Apply the Dirac approximation with these bounds, obtaining $f$, $g$, and $h_n=g+\sum_{k=1}^n a_k f^{(k)}$. At a fixed $m\in M$, test the convergence of $h_n$ against $t\mapsto\varphi(\Phi_{-t}(m))$, multiplied by a compactly supported smooth cutoff equal to one on $[-\varepsilon,\varepsilon]$. This gives $\pi(h_n)\varphi(m)\to\varphi(m)$. Integration by parts with the sign convention $f(-t)$ gives $\pi(f')\eta=\pi(f)X\eta$ for any $\eta\in C_c^\infty(M)$. Repeating it gives

$$
\pi(h_n)\varphi=\pi(g)\varphi+\pi(f)\left(\sum_{k=1}^n a_k X^k\varphi\right).
$$

Uniform convergence of the sum allows passage to the limit in the integral against $f$, giving $\varphi=\pi(g)\varphi+\pi(f)\psi$ with the required supports.

## Depends on

- [The flow of a complete vector field](flow-of-a-complete-vector-field.md)

## Proof depends on

- [The Dixmier–Malliavin approximation of the Dirac distribution](dixmier-malliavin-dirac-approximation.md)

## Sources

- M. Francis, *A Dixmier-Malliavin theorem for Lie groupoids*, [arXiv:2009.13760v1](https://arxiv.org/pdf/2009.13760v1), §2, equation (1) and Theorem 3 (p. 3), the integration-by-parts identity in the proof of Corollary 5 (p. 4), and the proof of Theorem 3 (p. 5).
