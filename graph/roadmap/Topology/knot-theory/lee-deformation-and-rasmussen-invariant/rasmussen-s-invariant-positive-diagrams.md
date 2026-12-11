# Rasmussen's s-invariant for positive knot diagrams

If an oriented knot $K$ admits a positive diagram $D$ ($n_-(D) = 0$) with $c(D)$ crossings and $O(D)$ Seifert circles in its oriented resolution, then $s(K) = c(D) - O(D) + 1$.

**Theorem (Rasmussen 2010, Section 5.2).** Let $D$ be a *positive diagram* of an oriented knot $K$, meaning every crossing of $D$ is positive ($n_-(D) = 0$, $n_+(D) = c(D) \ge 0$). Let $O(D) = k(\mathbf{0}) \ge 1$ be the number of Seifert circles in the all-$0$ (oriented) smoothing state of $D$. Then:

$$
s_{\min}(K) = c(D) - O(D), \qquad s_{\max}(K) = c(D) - O(D) + 2, \qquad s(K) = c(D) - O(D) + 1.
$$

Because $n_-(D) = 0$, the Lee complex $C_{\mathrm{Lee}}^i(D)$ vanishes for all $i < 0$, so there are no coboundaries in $C_{\mathrm{Lee}}^0(D)$ ($H_{\mathrm{Lee}}^0(D) = \ker d_{\mathrm{Lee}}^0$). The canonical generator $\mathfrak{s}_o \in V_{\mathbf{0}}(D; \mathbb{Q})$ is a product of $O(D)$ factors $X \pm 1$, whose lowest quantum-degree term is $X^{\otimes O(D)}$ with quantum degree $-O(D) + 0 + c(D) - 0 = c(D) - O(D)$. Since $C_{\mathrm{Lee}}^{-1}(D) = 0$, no coboundary can raise the filtration degree of $\mathfrak{s}_o$, forcing $s_{\min}(K) = s([\mathfrak{s}_o]) = c(D) - O(D)$ and therefore $s(K) = s_{\min}(K) + 1 = c(D) - O(D) + 1$.

## Depends on

- [Oriented link diagram, crossing sign, and writhe](../combinatorial-link-polynomials/oriented-link-diagram-and-crossing-sign.md)
- [Kauffman smoothing states of a link diagram](../combinatorial-link-polynomials/kauffman-smoothing-states.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)

## Proof depends on

- [Lee canonical orientation generators](lee-canonical-orientation-generators.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](rasmussen-s-max-equals-s-min-plus-two.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 5.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
