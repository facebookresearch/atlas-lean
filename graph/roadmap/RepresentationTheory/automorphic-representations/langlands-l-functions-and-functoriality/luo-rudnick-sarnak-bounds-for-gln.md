# Luo–Rudnick–Sarnak bounds toward the Ramanujan–Petersson conjecture for GLₙ

For any unitary cuspidal automorphic representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_K)$ ($n \ge 2$) over a number field $K$, the Luo–Rudnick–Sarnak theorem sharpens the Jacquet–Shalika bound $1/2$ to $\lvert \alpha_{v,i} \rvert \le q_v^{1/2 - 1/(n^2 + 1)}$ at every unramified finite place $v$.

Let $K$ be a number field, let $n \ge 2$ be an integer, and let $\pi = \bigotimes'_v \pi_v$ be a unitary cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$. At every finite place $v$ where $\pi_v$ is unramified, let $A_{\pi_v} = \mathrm{diag}(\alpha_{v,1}, \dots, \alpha_{v,n})$ in $\mathrm{GL}_n(\mathbb{C})$ be its Satake parameter; at an archimedean place $v$ where $\pi_v$ is unramified, let $\mu_{v,1}, \dots, \mu_{v,n} \in \mathbb{C}$ be its Langlands archimedean parameters.

**Theorem (Luo–Rudnick–Sarnak bound for $\mathrm{GL}_n$).**

1. **Non-archimedean bound.** At every finite place $v$ of $K$ where $\pi_v$ is unramified,

    $$q_v^{-\left(\frac{1}{2} - \frac{1}{n^2 + 1}\right)} \le \lvert \alpha_{v,i} \rvert \le q_v^{\frac{1}{2} - \frac{1}{n^2 + 1}} \qquad \text{for all } 1 \le i \le n.$$

2. **Archimedean bound.** At every archimedean place $v$ of $K$ where $\pi_v$ is unramified,

    $$\lvert \mathrm{Re}(\mu_{v,i}) \rvert \le \frac{1}{2} - \frac{1}{n^2 + 1} \qquad \text{for all } 1 \le i \le n.$$

Proof mechanism: using the Rankin–Selberg $L$-function $L(s, \pi \times \tilde{\pi} \otimes \chi)$ twisted by a family of primitive Dirichlet / idele class characters $\chi$ with prescribed local behavior at a chosen place $v_0$, one combines the non-negativity of Dirichlet coefficients of $-L'/L(s, \pi \times \tilde{\pi})$, the convexity / Phragmén–Lindelöf bound, and the functional equation to rule out any Satake parameter exceeding $q_{v_0}^{1/2 - 1/(n^2+1)}$. The theorem provides nontrivial bounds toward the generalized Ramanujan–Petersson conjecture uniformly for all $n \ge 2$. In the $n = 2$ case, applying Luo–Rudnick–Sarnak for $\mathrm{GL}_5$ to Kim's $\mathrm{Sym}^4(\pi)$ yields the exponent $(1/2 - 1/26)/4 = 3/26$, which Kim–Sarnak (Appendix 2 to Kim 2003, over $\mathbb{Q}$) and Blomer–Brumley (2011, over general $K$) refine to $7/64$.

## Depends on

- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for the analytic continuation, simple pole at $s = 1$, and functional equation of $L(s, \pi \times \tilde{\pi} \otimes \chi)$
- [Generalized Ramanujan–Petersson conjecture for GLₙ](ramanujan-petersson-conjecture-for-gln.md), for the target bound $\lvert \alpha_{v,i} \rvert = 1$
- [Jacquet–Shalika bounds on Satake parameters](../automorphic-representations-of-gl-n/jacquet-shalika-bounds.md), for the baseline Jacquet–Shalika bound $\lvert \alpha_{v,i} \rvert < q_v^{1/2}$

## Proof depends on

- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for functional equations and convexity estimates on twisted Rankin–Selberg $L$-functions
- [Jacquet–Shalika bounds on Satake parameters](../automorphic-representations-of-gl-n/jacquet-shalika-bounds.md), for non-negativity of Dirichlet series coefficients of $L(s, \pi \times \tilde{\pi})$

## Sources

- W. Luo, Z. Rudnick, and P. Sarnak, "On the generalized Ramanujan conjecture for GL(n)", in *Automorphic Forms, Automorphic Representations, and Arithmetic*, Proc. Sympos. Pure Math. 66, Part 2, AMS, 1999, pp. 301–310, Theorem 1 and Theorem 2 ([AMS](https://www.ams.org/books/pspum/066.2/)).
- W. Luo, Z. Rudnick, and P. Sarnak, "On Selberg's eigenvalue conjecture", Geom. Funct. Anal. 5 (1995), 387–401 ([DOI](https://doi.org/10.1007/BF01895672)).
