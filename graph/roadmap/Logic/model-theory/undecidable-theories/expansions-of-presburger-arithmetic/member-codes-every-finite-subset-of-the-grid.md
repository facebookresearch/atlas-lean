# Member codes every finite subset of the grid

Let $\mathbb{N}$ be the natural numbers and let [Member](member-relation.md) be the $6$-ary relation on $\mathbb{N}$ defined there. Let $S \subseteq \mathbb{N}^2$ be finite. Then there are $X_1, X_2, X_3, X_4 \in \mathbb{N}$ such that for all $s, t \in \mathbb{N}$,

$$(s, t) \in S \iff \mathrm{Member}(X_1, X_2, X_3, X_4, s, t).$$

The empty set is included: $S$ is any finite subset of $\mathbb{N}^2$, possibly empty.

## Depends on

- [Admissible and Member relations](member-relation.md)

## Proof depends on

None.

## Expansion

- Prove that for every finite set $S \subseteq \mathbb{N}^2$ there exist sequences $(k_i)$, $(\ell_i)$, $(m_j)$ and $(W_i)$ satisfying conditions (1)-(8) (Lemma 3.18).

## Sources

- E. Blanchard and P. Hieronymi, "Decidability bounds for Presburger arithmetic extended by sine", *Annals of Pure and Applied Logic* 175(10), 2024, article 103487, doi:[10.1016/j.apal.2024.103487](https://doi.org/10.1016/j.apal.2024.103487); read as arXiv:2204.00099v2 ([arXiv](https://arxiv.org/abs/2204.00099v2)), whose numbering is used: Theorem 3.19.
