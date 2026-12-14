# A missing pattern on each tile forces an entropy gap

Let $G$ be a countable group with a right Følner sequence $\mathcal F=(F_n)$, let $A$ be a finite alphabet with $|A|\ge2$, and let $\varnothing\ne X\subseteq A^G$. Suppose $E\subseteq G$ is finite and nonempty and $T$ is an [$E$-tiling](../../../../../Geometry/geometric-group-theory/amenable-groups/group-tilings/separated-covering-sets.md) such that

$$
X_{tE}\subsetneq A^{tE}\quad\text{for every }t\in T.
$$

Then $h_{\mathcal F}(X)<\log|A|$. No shift invariance of $X$ is assumed.

## Proof sketch

Put $T_n=\{t\in T:tE\subseteq F_n\}$. Each of these disjoint interior tiles admits at most $|A|^{|E|}-1$ patterns. All other coordinates admit at most $|A|$ choices each, whence

$$
|X_{F_n}|\le |A|^{|F_n|-|T_n||E|}
 (|A|^{|E|}-1)^{|T_n|}.
$$

Let $c=-\log(1-|A|^{-|E|})>0$. After normalization, the logarithm is at most $\log|A|-c|T_n|/|F_n|$. By positive density of interior tiles, choose $\alpha>0$ such that $|T_n|/|F_n|\ge\alpha$ for all sufficiently large $n$. The entropy is therefore at most $\log|A|-c\alpha<\log|A|$.

## Depends on

- [Pattern entropy along a Følner sequence](pattern-entropy.md)
- [$E$-tilings of groups](../../../../../Geometry/geometric-group-theory/amenable-groups/group-tilings/separated-covering-sets.md)

## Proof depends on

- [Interior tiles have positive density along a right Følner sequence](../../../../../Geometry/geometric-group-theory/amenable-groups/group-tilings/positive-density-of-tiles.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Proposition 5.16 and equation (5.18).
