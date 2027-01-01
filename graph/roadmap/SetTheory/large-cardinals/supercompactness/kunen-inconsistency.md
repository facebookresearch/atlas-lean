# Kunen inconsistency

In von Neumann–Gödel–Bernays class theory with choice for **sets**, no nonidentity elementary class embedding $j\colon V\to V$ exists. Here $V$ is the universe of sets and membership is the language of elementarity. Global choice is not required. This is a statement quantifying over classes, not a single first-order ZFC sentence quantifying over all maps on the universe. Elementarity of the class $j$ is expressed, as for an [elementary embedding of transitive classes](../measures-and-ultrapowers/elementary-embedding-of-transitive-classes.md), by $\Delta_0$-elementarity and cofinality: every set belongs to some $j(x)$.

The proof of Hamkins, Kirmayer and Perlmutter takes the [critical point](../measures-and-ultrapowers/critical-point-of-a-nontrivial-embedding.md) $\kappa$ of $j$ and an ordinal $\lambda>\kappa$ of countable cofinality with $j(\lambda)=\lambda$, so that $j$ fixes $\lambda^+$ and $\lambda^{++}$. It splits the stationary set of ordinals below $\lambda^{++}$ of cofinality $\lambda^+$ into $\kappa$ disjoint stationary pieces $S_\alpha$, $\alpha<\kappa$. The piece of index $\kappa$ of $j(\langle S_\alpha:\alpha<\kappa\rangle)$ is stationary, so it contains an ordinal $\beta$ with $j[\beta]\subseteq\beta$; such a $\beta$ of cofinality $\lambda^+$ has $j(\beta)=\beta$. But $\beta$ lies in some $S_\alpha$ with $\alpha<\kappa$, so $\beta=j(\beta)$ also lies in the piece of index $\alpha$ of the image sequence, which is disjoint from the piece of index $\kappa$.

## Depends on

- [Elementary embedding of transitive classes](../measures-and-ultrapowers/elementary-embedding-of-transitive-classes.md)

## Proof depends on

- [Critical point of a nontrivial elementary embedding](../measures-and-ultrapowers/critical-point-of-a-nontrivial-embedding.md)
- [Gaifman's elementarity lemma](../../axiomatic-set-theory/transitive-models-and-absoluteness/gaifman-elementarity-lemma.md), for full elementarity of $j$
- [Stationary sets of ordinals of a fixed cofinality](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/stationary-sets-of-fixed-cofinality.md)
- [Ulam's splitting of stationary subsets of a successor cardinal](../../infinitary-combinatorics/clubs-and-stationary-sets-in-well-orders/ulam-splitting-of-stationary-sets.md): in the stationary-partition proof, the index of a piece is moved while a suitably chosen point in that piece is fixed.

## Remarks

A $\Delta_0$-elementary cofinal embedding $j\colon V\to V$ preserves every formula of set theory, by [Gaifman's elementarity lemma](../../axiomatic-set-theory/transitive-models-and-absoluteness/gaifman-elementarity-lemma.md), so the class-theoretic statement above rules out every nonidentity fully elementary class embedding $V\to V$. The [rank-segment theorem](kunen-inconsistency-at-rank-plus-two.md) is a separate first-order statement. No choiceless version is asserted here.

## Sources

- J. D. Hamkins, G. Kirmayer and N. L. Perlmutter, [*Generalizations of the Kunen inconsistency*](https://doi.org/10.1016/j.apal.2012.06.001), Annals of Pure and Applied Logic 163 (2012), 1872–1890; [author version](https://arxiv.org/abs/1106.1951v2), Theorem 1 and §1 (class theories, Lemmas 2 and 4); §2, the stationary-partition argument for Theorem 7 specialized to trivial forcing.
