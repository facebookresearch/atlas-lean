# Generic images contain Følner sets

Let $\Gamma$ be an [amenable](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md) [group](../../group-basics/group.md) with a finite generating set $X$, let $\pi_\Gamma\colon F_X\to\Gamma$ be the canonical map from the [free group](../../free-groups/free-group.md) on $X$, and let $S\subseteq F_X$ be [generic](generic-subsets-of-free-group.md). Write $\mathfrak{Føl}_{\Gamma,X}(n)$ for the family of $n$-Følner sets with respect to $X$.

For every $n\in\mathbb N$, there exists $\Omega_n\in\mathfrak{Føl}_{\Gamma,X}(n)$ such that

$$
\Omega_n\subseteq\pi_\Gamma(S).
$$

## Depends on

- [Free group](../../free-groups/free-group.md)
- [Amenable group](../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md)
- [Group](../../group-basics/group.md)
- [Generic subsets of a finitely generated free group](generic-subsets-of-free-group.md)

## Proof depends on

- [Generic subsets contain translates of every finite set](generic-subsets-contain-finite-translates.md)

## Expansion

- Define the family $\mathfrak{Føl}_{\Gamma,X}(n)$ of $n$-Følner sets of $\Gamma$ with respect to $X$ (Cavaleri, arXiv:1703.04133v2, Section 1, display (1)).
- Prove that if $\Omega\in\mathfrak{Føl}_{\Gamma,X}(n)$ and $g\in\Gamma$, then $\Omega g\in\mathfrak{Føl}_{\Gamma,X}(n)$ (used without proof in Cavaleri, arXiv:1703.04133v2, Section 2, Remark 2.2).

## Sources

- M. Cavaleri, "Følner functions and the generic word problem for finitely generated amenable groups", Journal of Algebra 511 (2018), 388–404, https://doi.org/10.1016/j.jalgebra.2018.06.017; arXiv:1703.04133v2, Section 5, Lemma 5.5 and its proof.
