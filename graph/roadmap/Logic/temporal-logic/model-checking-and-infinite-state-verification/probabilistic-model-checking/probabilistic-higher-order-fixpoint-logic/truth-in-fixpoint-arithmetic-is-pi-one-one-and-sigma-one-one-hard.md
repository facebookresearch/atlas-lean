# Truth in fixpoint arithmetic is Π¹₁-hard and Σ¹₁-hard

The set of codes of true formulas without free variables of [positive fixpoint arithmetic](positive-fixpoint-arithmetic.md) is [$\Pi^1_1$-hard](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md) and [$\Sigma^1_1$-hard](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-hard.md) under injective reductions.

In more detail, let $T\subseteq\mathbb N^2$ be a computable set such that for every $x$ the numbers $\sigma$ with $(x,\sigma)\in T$ code a tree $T_x$ of finite sequences of natural numbers, closed under initial segments. Then there are computable maps $x\mapsto\varphi_x$ and $x\mapsto\psi_x$ into formulas without free variables such that

- $\varphi_x$ is true if and only if $T_x$ has no infinite branch;
- $\psi_x$ is true if and only if $T_x$ has an infinite branch.

## Depends on

- [Positive fixpoint arithmetic](positive-fixpoint-arithmetic.md)
- [$\Pi^1_n$-hardness under injective reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)
- [$\Sigma^1_n$-hardness under injective reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/is-analytical-sigma-hard.md)

## Proof depends on

- [Kleene's normal form for lightface $\Pi^1_1$ sets](../../../../../TheoryOfComputation/computability/kleene-hyperarithmetical-sets/kleene-pi-one-one-normal-form.md)
- [Counter machines compute exactly the computable predicates](../../../../../TheoryOfComputation/equivalence-of-models/counter-decidable-iff-computable-pred.md)

## Expansion

A good expansion defines by a least fixpoint the set of configurations from which a given counter machine reaches a given halting state, and then the well-founded and the non-well-founded part of a tree by a least and a greatest fixpoint over this relation.

## Sources

- Y. Mitani, N. Kobayashi and T. Tsukada, "A Probabilistic Higher-order Fixpoint Logic", *Logical Methods in Computer Science* 17(4), 2021, paper 15, pp. 15:1–15:36, <https://doi.org/10.46298/lmcs-17(4:15)2021>, in the numbering of arXiv:2011.14303v4, Theorem 4.5 (not read; unverified), for the two hardness statements. The statement about trees and its proof are derived here.
