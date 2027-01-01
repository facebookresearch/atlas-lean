# The skeleton subshift of a finitely generated group

The skeleton subshift of a finitely generated group collects the bi-infinite words over its generators that trace a self-avoiding path in its Cayley graph.

Let $G$ be a group with a finite generating set $S$, and write $\overline{w}\in G$ for the evaluation of a word $w$ over the alphabet $S\cup S^{-1}$. The *word problem language* of $(G,S)$ is $\mathrm{WP}(G,S)=\{w\in (S\cup S^{-1})^{*}\mid \overline{w}=1_G\}$. On the full shift $(S\cup S^{-1})^{\mathbb Z}$, with the shift $\sigma(x)_i=x_{i+1}$, a word $w$ of length $n\ge1$ is a *factor* of a configuration $x$, written $w\sqsubseteq x$, when $w=x_k x_{k+1}\cdots x_{k+n-1}$ for some $k\in\mathbb Z$. The *skeleton subshift* of $(G,S)$ is

$$
X_{G,S}=\{x\in (S\cup S^{-1})^{\mathbb Z}\mid \overline{w}\neq 1_G \text{ for every factor } w\sqsubseteq x\}.
$$

Factors are nonempty here: the empty word evaluates to $1_G$, so reading the source's condition over all words, the empty one included, would leave the set empty. Being the set of configurations avoiding the patterns $\mathrm{WP}(G,S)\setminus\{\varepsilon\}$, $X_{G,S}$ is a subshift of the full shift, that is, a closed $\sigma$-invariant subset.

The set $X_{G,S}$ is exactly the set of skeletons of bi-infinite paths in $G$: for an injective map $\omega:\mathbb Z\to G$ with $\omega(i)^{-1}\omega(i+1)\in S\cup S^{-1}$ for all $i$, in particular for the skeleton of a bi-infinite [snake](domino-snake-problems-on-groups.md), the configuration $d\omega$ with $d\omega_i=\omega(i)^{-1}\omega(i+1)$ lies in $X_{G,S}$; conversely, for $x\in X_{G,S}$ the map $\omega$ with $\omega(0)=1_G$ and $\omega(i)^{-1}\omega(i+1)=x_i$ is injective, because for $i<j$ the element $\omega(i)^{-1}\omega(j)$ is the value of the nonempty factor $x_i\cdots x_{j-1}$ of $x$ and for $i>j$ it is the inverse of the value of the nonempty factor $x_j\cdots x_{i-1}$, so it is not $1_G$ either way, and $d\omega=x$.

## Depends on

- [Group](../../../../GroupTheory/group-basics/group.md)
- [Cayley digraph](../../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Full shift space](../../../../Dynamics/topological-symbolic-dynamics/full-shift-and-cellular-automata/full-shift-space.md)
- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)

## Proof depends on

None.

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Section 2.1 (full shift, factors, subshifts), Section 2.2 ($\mathrm{WP}(G,S)$) and Section 4 (the skeleton subshift and its description as the set of all skeletons).
