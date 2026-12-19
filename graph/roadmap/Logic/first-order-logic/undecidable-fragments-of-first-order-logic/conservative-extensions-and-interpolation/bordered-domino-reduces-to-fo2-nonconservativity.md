# Bordered domino tiling reduces to FO² non-conservativity

From a bordered domino system one computes two two-variable sentences $\varphi_1,\varphi_2$ such that the system has a solution exactly when $\varphi_1\wedge\varphi_2$ is not a two-variable conservative extension of $\varphi_1$.

There is a [computable mapping](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) from [bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) $D$ to pairs of [$\mathrm{FO}^2$](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)-sentences $(\varphi_1, \varphi_2)$, where $\varphi_2$ uses, besides symbols of $\Sigma = \mathrm{sig}(\varphi_1)$, two unary predicates $Q$ and $P$, such that:

1. if $D$ has a solution, then $\varphi_1 \wedge \varphi_2$ is not an $\mathrm{FO}^2$-[conservative extension](conservative-extensions-and-sigma-entailment.md) of $\varphi_1$;
2. if some $\Sigma$-structure that satisfies $\varphi_1$ cannot be expanded, by interpretations of $Q$ and $P$, to a model of $\varphi_2$, then $D$ has a solution.

If $D$ has no solution, item 2 says every model of $\varphi_1$ expands to a model of $\varphi_1\wedge\varphi_2$ without changing its $\Sigma$-reduct. Hence the conjunction is conservative for all first-order sentences in $\Sigma$. Together with item 1, this gives the reduction for two-variable logic and for every larger fragment.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, "Conservative extensions in guarded and two-variable fragments", in *44th International Colloquium on Automata, Languages, and Programming (ICALP 2017)*, LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). Locators follow arXiv:1705.10115v1, appendix: Definition 18 (the tiling system, with the matching and border conditions of bordered domino systems), the construction of $\varphi_1$ and $\varphi_2$ that follows it, and Lemmas 20 and 21.
