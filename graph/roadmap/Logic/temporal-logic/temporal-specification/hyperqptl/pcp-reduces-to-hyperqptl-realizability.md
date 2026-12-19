# The Post correspondence problem reduces to realizability of ∀∃ propositional HyperQPTL

Every instance of the Post correspondence problem can be encoded into a HyperQPTL formula with universal, then existential propositional quantifiers before a single universal trace quantifier, realizable exactly when the instance has a solution.

**Lemma (Finkbeiner, Hahn, Hofmann and Tentrup).** For every instance of the [Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md), two equally long lists $\alpha$ and $\beta$ of words over a finite alphabet $\Sigma$, one can construct a [HyperQPTL](hyperqptl.md) formula of the form

$$
\forall q_i.\, \forall \vec q.\, \exists p_i.\, \exists \vec p.\, \forall \pi.\; \psi,
$$

with the single input proposition $i$ and output propositions built from $\Sigma$, a marked copy of $\Sigma$ and a separator $\#$, that is [realizable](realizability-of-hyperqptl-formulas.md) if and only if the instance has a solution, an index sequence $i_1, \ldots, i_K$ with $K \ge 1$ and $\alpha_{i_1} \cdots \alpha_{i_K} = \beta_{i_1} \cdots \beta_{i_K}$.

## Depends on

- [HyperQPTL](hyperqptl.md)
- [Realizability of HyperQPTL formulas](realizability-of-hyperqptl-formulas.md)
- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Proof depends on

None.

## Proof sketch

The universally quantified propositions $q_i, \vec{q}$ and the existentially quantified $p_i, \vec{p}$ simulate a universally and an existentially quantified trace of the strategy tree, and the body, following Finkbeiner and Hahn's $\forall\exists$ construction for HyperLTL, forces the strategy to write a sequence of dominoes on the relevant branches, each existential copy extending the universal one by one domino, so that the formula is realizable iff the instance has a solution.

## Sources

- B. Finkbeiner, C. Hahn, J. Hofmann and L. Tentrup, "Realizing ω-regular hyperproperties", in *Computer Aided Verification (CAV 2020)*, Lecture Notes in Computer Science 12225, Springer, 2020, pp. 40–63, doi:10.1007/978-3-030-53291-8_4; read as arXiv:2101.07161v1, <https://arxiv.org/abs/2101.07161v1>: the proof of Theorem 4 of arXiv:2101.07161v1 (the PCP reduction, Fig. 6).
