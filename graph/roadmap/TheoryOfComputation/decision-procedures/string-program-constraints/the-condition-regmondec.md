# The condition RegMonDec

Let $\Sigma$ be a finite alphabet and $\mathcal G$ a class of string relations $g \subseteq (\Sigma^*)^r$ (of any arities $r \ge 1$), each given by a finite description. $\mathcal G$ satisfies *RegMonDec* (regular monadic decomposition) if every $g \in \mathcal G$ is a [recognisable relation](recognisable-relations.md) and a representation of $g$, a finite family of tuples of nondeterministic finite automata, is computable from the description of $g$.

## Depends on

- [Recognisable relations](recognisable-relations.md)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 3, the condition RegMonDec (stated for the assertions of a symbolic execution) and Definition 3.1.
