# XOR lemma for statistical distance

Let $X$ be a finite set in which every singleton is measurable, let $p_0, p_1$ be probability distributions on $X$, and let $k \ge 1$. For $c \in \{0, 1\}$, let $\mathrm{XOR}_k(p_0, p_1; c)$ be the [XOR construction](xor-construction.md): the distribution on $X^k$ obtained by drawing a selector $b \in \{0,1\}^k$ uniformly among those with $b_1 \oplus \dots \oplus b_k = c$ and then each $x_i$ from $p_{b_i}$ independently. With $X^k$ carrying the product σ-algebra,

$$
\delta\big(\mathrm{XOR}_k(p_0, p_1; 0),\ \mathrm{XOR}_k(p_0, p_1; 1)\big) = \delta(p_0, p_1)^k ,
$$

where $\delta(\mu, \nu) = \sup_B |\mu(B) - \nu(B)|$ is the [total variation distance](../../convergence-of-measures/total-variation-distance/total-variation-dist.md), the supremum over the measurable sets $B$.

## Sources

- A. Sahai and S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", Journal of the ACM 50(2), 2003.
