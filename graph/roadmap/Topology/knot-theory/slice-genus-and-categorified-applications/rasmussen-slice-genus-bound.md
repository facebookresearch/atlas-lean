# Rasmussen's slice-genus bound

For every smooth knot $K \subset S^3$, half the absolute value of Rasmussen's $s$-invariant gives a purely combinatorial lower bound on the smooth four-ball slice genus: $|s(K)| \le 2 g_4(K)$.

**Theorem (Rasmussen 2010, Theorem 1).** For every smooth oriented knot $K \subset S^3$,

$$
|s(K)| \le 2 g_4(K).
$$

**Corollary (Smooth sliceness obstruction).** If $K$ is smoothly slice ($g_4(K) = 0$), then $s(K) = 0$. Equivalently, $s(K) \ne 0$ implies $g_4(K) \ge |s(K)| / 2 \ge 1$, so $K$ is not smoothly slice.

The proof is immediate from the cobordism inequality: let $\Sigma \subset B^4$ be a smooth properly embedded oriented surface of genus $g = g_4(K)$ with $\partial \Sigma = K$. Puncturing $B^4$ at a small $4$-ball meeting $\Sigma$ in an unknotted disk produces a smooth connected genus-$g$ cobordism $\Sigma' : U \to K$ in $S^3 \times [0, 1]$ from the unknot $U$ to $K$. Applying the cobordism inequality with $s(U) = 0$ gives $|s(K)| = |s(K) - s(U)| \le 2 g = 2 g_4(K)$.

## Depends on

- [Smooth four-ball slice genus of a knot](smooth-four-ball-slice-genus.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](../lee-deformation-and-rasmussen-invariant/rasmussen-s-max-equals-s-min-plus-two.md)

## Proof depends on

- [Smooth four-ball slice genus of a knot](smooth-four-ball-slice-genus.md)
- [Cobordism inequality for Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-cobordism-inequality.md)
- [Structure theorem: s_max(K) = s_min(K) + 2 and integrality of s(K)](../lee-deformation-and-rasmussen-invariant/rasmussen-s-max-equals-s-min-plus-two.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Theorem 1, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
