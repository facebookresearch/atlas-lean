# Equality of planar homomorphism counts is undecidable

There is no algorithm that halts on every pair of finite simple graphs $G,H$ and decides whether $\hom(K,G)=\hom(K,H)$ for every finite simple planar graph $K$. Equivalently, it is undecidable whether there exists a finite simple planar graph $K$ for which the counts differ.

## Proof sketch

Keep the input pair $G,H$ unchanged. By the equivalence of quantum commuting and planar isomorphism, a decider for equality of all the planar counts would decide whether the $(G,H)$-isomorphism game has a perfect commuting-operator strategy. Atserias and coauthors prove that no such decider exists for finite simple graphs. Mančinska and Roberson state the corollary in terms of the existence of a distinguishing planar graph: a decider for that question would decide equality by reversing its yes and no answers.

## Depends on

- [Planar isomorphism of graphs](planar-isomorphism.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quantum commuting isomorphism is equivalent to planar isomorphism](quantum-commuting-iff-planar-isomorphism.md)
- [Quantum commuting isomorphism of graphs is undecidable](../../../QuantumInformation/quantum-foundations/undecidable-problems-for-nonlocal-games/nonlocal-games-on-graphs/quantum-commuting-isomorphism-is-undecidable.md)

## Sources

- L. Mančinska and D. E. Roberson, “Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs,” [FOCS 2020, pp. 661–672](https://doi.org/10.1109/FOCS46700.2020.00067). See [arXiv:1910.06958v2](https://arxiv.org/abs/1910.06958v2), Corollary 7.17 after Theorem 7.16; §2.1 and Remark 2.20 for the graph conventions.
- A. Atserias, L. Mančinska, D. E. Roberson, R. Šámal, S. Severini and A. Varvitsiotis, “Quantum and non-signalling graph isomorphisms,” [*Journal of Combinatorial Theory, Series B* 136 (2019), 289–328](https://doi.org/10.1016/j.jctb.2018.11.002). See [arXiv:1611.09837v3](https://arxiv.org/abs/1611.09837v3), §6.3, Corollary 6.9, deduced from Theorem 6.5 (the graph reduction) and Theorem 6.7 (undecidability of perfect quantum commuting play for linear binary constraint systems).
