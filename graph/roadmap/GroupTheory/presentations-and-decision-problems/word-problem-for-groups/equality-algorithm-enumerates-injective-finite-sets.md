# Equality algorithms enumerate injective finite sets

Let $\Gamma$ be a [group](../../group-basics/group.md) with a finite generating set $X$, let $\pi_\Gamma\colon F_X\to\Gamma$ be the canonical map from the [free group](../../free-groups/free-group.md) on $X$, and let $S\subseteq F_X$.

Suppose there is a partial [algorithm](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) with input $(\omega_1,\omega_2)\in F_X\times F_X$ which halts on every pair in $S\times S$ and, on every pair on which it halts, correctly decides whether $\pi_\Gamma(\omega_1)=\pi_\Gamma(\omega_2)$.

Then there is a recursively enumerable family $\mathcal A$ of finite subsets of $F_X$ such that:

1. For every $A\in\mathcal A$, the restriction $\pi_\Gamma|_A$ is injective.
2. For every finite subset $S'\subseteq S$, including $S'=\varnothing$, there is $A\in\mathcal A$ such that $\pi_\Gamma(A)=\pi_\Gamma(S')$.

## Depends on

- [Free group](../../free-groups/free-group.md)
- [Group](../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

- Define recursively enumerable families of finite subsets of a free group (Cavaleri, arXiv:1703.04133v2, Section 5, Lemma 5.2).

## Sources

- M. Cavaleri, "Følner functions and the generic word problem for finitely generated amenable groups", Journal of Algebra 511 (2018), 388–404, https://doi.org/10.1016/j.jalgebra.2018.06.017; arXiv:1703.04133v2, Section 5, Lemma 5.2 and its proof.
