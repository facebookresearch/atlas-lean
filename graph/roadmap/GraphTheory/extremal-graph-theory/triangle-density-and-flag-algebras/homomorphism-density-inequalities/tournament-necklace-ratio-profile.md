# Extremal ratios of tournament necklace densities

For each positive integer $s$, take the [symmetrized necklaces](symmetrized-necklace-digraphs.md) built for $s$. For a nonempty finite tournament $T$, let $a_{i,\ell}(T)=t(D_{\ell,F_i^\dagger},T)$ be the probability that a uniformly chosen vertex map preserves every arc. Only use tournaments with $a_{i,4}(T)>0$ for **every** $i=1,\ldots,s$. Set

$$
x_i(T)=\frac{a_{i,8}(T)}{a_{i,4}(T)^2},\qquad
y_i(T)=\frac{a_{i,12}(T)}{a_{i,4}(T)^3}.
$$

Let $\mathcal D_{\le s}$ be the closure in $\mathbb R^{2s}$ of the tuples $(x_1(T),y_1(T),\ldots,x_s(T),y_s(T))$ from these tournaments. Write $P_r=(1/r,1/r^2)$ and let $\mathcal R$ be the [closed convex hull of the reciprocal points](reciprocal-parabola-region.md). Then

$$
\{P_r:r=1,2,\ldots\}^{s}\ \subseteq\ \mathcal D_{\le s}\ \subseteq\ \mathcal R^{s}.
$$

The first inclusion is simultaneous: for any positive $r_1,\ldots,r_s$ a **single sequence** of tournaments approximates all $s$ pairs, including when some $r_i$ coincide. It does not assert that one finite tournament attains the limiting tuple, or that every point of $\mathcal R^s$ is a limit.

## Proof sketch

For the upper inclusion fix $i$ and let $\lambda_j$ be the real numbers in the necklace power-sum formula. The weights $w_j=\lambda_j^4/\sum_h\lambda_h^4$ are nonnegative and sum to one. The two ratios become $\sum_jw_j^2$ and $\sum_jw_j^3$; the power-sum bound of Appendix A puts this pair in $\mathcal R$. Closedness preserves the inclusion in the limit.

For the other inclusion, take one of [Alon's triangle-free regular graphs](alon-triangle-free-spectral-graphs.md) and apply the [host-matrix realization](tournament-host-matrix-realization.md) to all the prescribed multiplicities $r_i$. In a single copy of Alon's graph, the leading adjacency eigenvalue dominates the fourth, eighth and twelfth power sums along the sequence. For coordinate $i$, the matrix contains $r_i$ copies of that adjacency matrix up to a common scalar and zero rows and columns. Each power sum acquires a factor $r_i$; the scalar cancels in the ratios, leaving limits $1/r_i$ and $1/r_i^2$.

## Depends on

- [Symmetrized necklace digraphs](symmetrized-necklace-digraphs.md)
- [The region bounded by reciprocal points on the parabola](reciprocal-parabola-region.md)
- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)

## Proof depends on

- [Necklace densities as real power sums](necklace-density-power-sums.md)
- [A tournament realizing disjoint-copy adjacency matrices](tournament-host-matrix-realization.md)
- [Alon's triangle-free regular graphs with small nontrivial eigenvalues](alon-triangle-free-spectral-graphs.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), Definition 3.2 and Lemma 3.3, §§4.2–4.3 (simultaneous approximation) and Appendix A (the outer bound).
