# The least rigid pseudogroup containing a set of partial bijections

Let $X$ be a finite set. A *pseudogroup* on $X$ is a set $H$ of bijections between subsets of $X$, the empty map included, that contains the identity map of $X$ and is closed under inverses, under restrictions to subsets of the domain, and under composition, where $h'h$ is defined at the points $x$ for which $h'(h(x))$ is defined. It is *rigid* if $f\cup g\in H$ whenever $f,g\in H$ and $f(x)=g(x)$ for some $x\in X$. It has a *finite development* if there are a finite set $Y\supseteq X$ and a free [action](../group-actions/group-action.md) of a finite group $\Gamma$ on $Y$ such that every element of $H$ agrees on its domain with the action of some element of $\Gamma$.

Let $S$ be a set of bijections between subsets of $X$.

1. If some rigid pseudogroup on $X$ contains $S$, then there is a least one, $\langle S\rangle_{\mathrm{rig}}$, contained in all others.
2. There is an algorithm, a [multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), that, given $X=\{1,\dots,n\}$ and $S$ as finite lists, each element written as its list of pairs $(x,s(x))$, decides whether a rigid pseudogroup on $X$ contains $S$, and lists the elements of $\langle S\rangle_{\mathrm{rig}}$ if there is one.
3. A rigid pseudogroup on $X$ with a finite development contains $S$ if and only if $\langle S\rangle_{\mathrm{rig}}$ exists and has a finite development.

The least pseudogroup that contains $S$ need not be rigid, and no rigid pseudogroup need contain $S$.

## Depends on

- [Action of a monoid or a group on a set](../group-actions/group-action.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recursive functions are Turing-computable](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md), for the passage from the closure procedure on finite lists to a multi-stack machine

## Expansion

Compare the definitions with those for pseudogroups on finite sets in the cited article.

## Sources

- M. R. Bridson and H. Wilton, "Undecidability and the developability of permutoids and rigid pseudogroups" (with an appendix by B. Steinberg), *Forum of Mathematics, Sigma* 5 (2017), article e10, doi:[10.1017/fms.2017.6](https://doi.org/10.1017/fms.2017.6), Section 5 in the numbering of arXiv:1405.4368v2 (not read; unverified): background.

The statement and its proof are derived here.
