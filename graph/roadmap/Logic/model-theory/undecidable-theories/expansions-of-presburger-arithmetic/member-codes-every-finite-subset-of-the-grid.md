# Member codes every finite subset of the grid

Let $\mathbb{N}$ be the natural numbers and let [Member](member-relation.md) be the $6$-ary relation on $\mathbb{N}$ defined there. Let $S \subseteq \mathbb{N}^2$ be finite. Then there are $X_1, X_2, X_3, X_4 \in \mathbb{N}$ such that for all $s, t \in \mathbb{N}$,

$$(s, t) \in S \iff \mathrm{Member}(X_1, X_2, X_3, X_4, s, t).$$

## Depends on

- [Admissible and Member relations](member-relation.md)

## Proof depends on

- [Best approximates via sine](best-approximate.md)

## Expansion

- Define the relation $\mathbf{Best}$ on $\mathbb{N} \times \mathbb{N} \times \mathbb{N}^2 \times \mathbb{N}$ (Blanchard and Hieronymi, Definition 3.9).
- Prove that the set $\{\sin n : n \in \mathbb{N}\}$ is dense in $[-1, 1]$ (used without proof in Blanchard and Hieronymi, proofs of Lemmas 3.13 and 3.15).
- Prove that if $S \subseteq \mathbb{N}^2$ is finite and $c_1, \dots, c_{2n} \in \mathbb{N}$ satisfy $S = \{(c_1, c_2), \dots, (c_{2n-1}, c_{2n})\}$, then there are strictly increasing sequences $(k_i)_{i=0}^{2n}$, $(\ell_i)_{i=0}^{2n}$ and $(m_j)_{j=0}^{n}$ of pairwise nonconsecutive natural numbers and a sequence $(W_i)_{i=0}^{2n}$ of natural numbers such that, for $i = 0, \dots, 2n$, writing $X|_d$ for the [best approximate](best-approximate.md) of $X$ up to $d$: (1) $W_i|_{k_j} = W_j$ for all $j \le i$; (2) $k_i > \max\{c_1, \dots, c_{2n}\}$; and, if $i \ge 1$: (3) $k_{i-1} < \ell_i < k_i$; (4) $k_i > W_i$, and $\mathbf{Best}(k_{i-1}, \ell_i, W_{i-1}, Z, c_i)$ holds for every $Z \in \mathbb{N}$ with $Z|_{k_i} = W_i$; (5) $k_{i-1} < k_i$ are consecutive best approximates of some natural number; (6) $\ell_{i-1} < \ell_i$ are consecutive best approximates of some natural number; and, if $i$ is odd: (7) $k_{i-1} \le m_{(i-1)/2} < k_i$; (8) for $i > 1$, $m_{(i-1)/2-1} < m_{(i-1)/2}$ are consecutive best approximates of some natural number (Blanchard and Hieronymi, Lemma 3.18).

## Sources

- E. Blanchard and P. Hieronymi, "Decidability bounds for Presburger arithmetic extended by sine", *Annals of Pure and Applied Logic* 175(10), 2024, article 103487, doi:[10.1016/j.apal.2024.103487](https://doi.org/10.1016/j.apal.2024.103487); read as arXiv:2204.00099v2 ([arXiv](https://arxiv.org/abs/2204.00099v2)), whose numbering is used: Theorem 3.19.
