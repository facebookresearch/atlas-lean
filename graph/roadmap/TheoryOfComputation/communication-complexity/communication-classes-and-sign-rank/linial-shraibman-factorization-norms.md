# Linial–Shraibman: factorization-norm lower bounds for communication

Linial and Shraibman bounded randomized communication complexity from below by the logarithm of an approximate factorization norm and showed that this norm determines discrepancy up to a factor of eight.

**Theorem (Linial–Shraibman, 2009).** For a real matrix $A$ let $\gamma_2(A) = \min_{A = XY} r(X)\, c(Y)$, where $r(X)$ is the largest Euclidean norm of a row of $X$ and $c(Y)$ the largest Euclidean norm of a column of $Y$. For a sign matrix $M \in \{-1, 1\}^{\mathcal{X} \times \mathcal{Y}}$ and $\alpha \ge 1$ let $\gamma_2^{\alpha}(M) = \min\{\gamma_2(B) : 1 \le M_{xy} B_{xy} \le \alpha \text{ for all } x, y\}$, and $\gamma_2^{\infty}(M) = \min\{\gamma_2(B) : M_{xy} B_{xy} \ge 1 \text{ for all } x, y\}$. Let $\mathrm{disc}(M) = \min_{\mu} \max_{S \subseteq \mathcal{X}, T \subseteq \mathcal{Y}} \bigl|\sum_{x \in S, y \in T} \mu(x, y) M_{xy}\bigr|$, the minimum over probability distributions $\mu$. Then:

1. for every $0 \le \varepsilon < 1/2$ and $\alpha = 1/(1 - 2\varepsilon)$, the public-coin randomized communication complexity with error $\varepsilon$ on every input satisfies $R_\varepsilon(M) \ge 2 \log_2 \gamma_2^{\alpha}(M) - 2 \log_2 \alpha$;
2. $\mathrm{disc}(M) \le 1/\gamma_2^{\infty}(M) \le 8\, \mathrm{disc}(M)$.

## Expansion

For part 1, use the standard convention that each leaf of a protocol tree is labelled with the output, so the output is a function of the transcript. A deterministic protocol of cost $c$ has at most $2^c$ leaves and partitions $\mathcal{X} \times \mathcal{Y}$ into at most $2^c$ rectangles on each of which the output is constant, so its $\pm 1$ output matrix $B$ is a sum of at most $2^c$ rank-one matrices and $\operatorname{rank} B \le 2^c$. The general inequality $\gamma_2(B) \le \sqrt{\operatorname{rank} B}\, \|B\|_\infty$ (from a factorization through an orthonormal basis of the row space) gives $\gamma_2(B) \le 2^{c/2}$. A public-coin protocol with error $\varepsilon$ on every input is a distribution over deterministic protocols of cost at most $c$, and averaging their output matrices gives a matrix $E$ with $1 - 2\varepsilon \le M_{xy}E_{xy} \le 1$ and, by convexity of the norm, $\gamma_2(E) \le 2^{c/2}$; rescaling by $\alpha = 1/(1 - 2\varepsilon)$ gives $\gamma_2^\alpha(M) \le \alpha\, 2^{c/2}$. For part 2, norm duality gives $1/\gamma_2^{\infty}(M) = \min_\mu \gamma_2^*(\mu \circ M)$; comparing $\gamma_2^*$ with the cut norm costs a factor less than $2$ by Grothendieck's inequality, and passing between signed cut norms and rectangle sums costs a factor $4$.

Key unstated prerequisites needed before this node is ready for formalization:

- The factorization norm $\gamma_2$, the inequality $\gamma_2(B) \le \sqrt{\operatorname{rank} B}\,\|B\|_\infty$, its dual norm and duality for $\gamma_2^{\infty}$.
- Grothendieck's inequality relating $\gamma_2^*$ to the cut norm.
- Rectangle partitions induced by deterministic protocols with outputs at the leaves.

## Depends on

- [Approximate rank and the log-approximate-rank conjecture](../randomized-and-dag-like-lifting/approximate-rank.md)

## Proof depends on

- [Approximate rank and the log-approximate-rank conjecture](../randomized-and-dag-like-lifting/approximate-rank.md)
- [Grothendieck's inequality (real case)](../../../Analysis/banach-spaces/geometry-of-banach-spaces/grothendieck-inequality-real.md)

## Sources

- N. Linial and A. Shraibman, "Lower bounds in communication complexity based on factorization norms", Random Structures & Algorithms 34(3) (2009), 368–394, [doi:10.1002/rsa.20232](https://doi.org/10.1002/rsa.20232) (the randomized lower bound via $\gamma_2^\alpha$ and the comparison of $\gamma_2^\infty$ with discrepancy, stated in the introduction and proved in the sections on factorization norms and discrepancy).
