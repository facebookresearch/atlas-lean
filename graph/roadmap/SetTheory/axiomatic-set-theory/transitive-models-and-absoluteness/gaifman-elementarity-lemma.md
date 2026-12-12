# Gaifman's elementarity lemma

Let $M$ and $N$ be transitive classes and let $j\colon M\to N$ be a class function that is $\Delta_0$-elementary and cofinal, in the sense of an [elementary embedding of transitive classes](../../large-cardinals/measures-and-ultrapowers/elementary-embedding-of-transitive-classes.md). If $M$ satisfies ZF, then $j$ is fully elementary: for every formula $\varphi(x_1,\dots,x_n)$ of set theory and all $x_1,\dots,x_n\in M$, $\varphi^M(x_1,\dots,x_n)\leftrightarrow\varphi^N(j(x_1),\dots,j(x_n))$, with $\varphi^M$ and $\varphi^N$ the [relativizations](relativization-and-transitive-models.md) of $\varphi$ to $M$ and $N$.

The conclusion is a scheme, one statement for each formula $\varphi$.

## Depends on

- [Relativization and transitive models of set theory](relativization-and-transitive-models.md)
- [Elementary embedding of transitive classes](../../large-cardinals/measures-and-ultrapowers/elementary-embedding-of-transitive-classes.md)

## Proof depends on

- [Relativization and transitive models of set theory](relativization-and-transitive-models.md)

## Remarks

Hamkins, Kirmayer and Perlmutter attribute the lemma to Gaifman and sketch its proof by induction on the complexity of formulas, one level $\Sigma_n$ at a time: atomic formulas, Boolean combinations and the forward direction of an existential quantifier are immediate, and cofinality turns an unbounded existential quantifier over $N$ into one bounded by some $j(x)$, to which the induction hypothesis applies. They point to Gitman, Hamkins and Johnstone for full details in ZFC without the power set axiom, and to Kanamori, *The Higher Infinite*, p. 45, for further details.

## Sources

- J. D. Hamkins, G. Kirmayer and N. L. Perlmutter, *Generalizations of the Kunen inconsistency*, Annals of Pure and Applied Logic 163 (2012), no. 12, 1872–1890, [doi:10.1016/j.apal.2012.06.001](https://doi.org/10.1016/j.apal.2012.06.001); [author version](https://arxiv.org/abs/1106.1951v2), §1: Lemma 2 (Gaifman) and the proof sketch after it, as cited there.
