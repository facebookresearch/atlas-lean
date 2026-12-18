# Derivability in CommACT is recursively enumerable

The set of sequents derivable in the finitary calculus $\mathbf{CommACT}$ is recursively enumerable.

Fix a coding of the sequents of [$\mathbf{CommACT}$](commutative-action-logic-calculus.md) by natural numbers, computable in both directions. Then the predicate "the sequent coded by $n$ is derivable in $\mathbf{CommACT}$" is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md).

The page assumes the coding: a bijection between sequents and $\mathbb{N}$ computable in both directions, with the variables $\mathrm{Var}$ indexed by $\mathbb{N}$.

## Depends on

- [The calculus CommACT](commutative-action-logic-calculus.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source calls this $\Sigma^0_1$ upper bound trivial, since every logic given by a calculus whose derivations are finite is recursively enumerable (Section 2.2, p. 6). The source fixes no coding of sequents; the page adds the assumption above.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 2.2, p. 6.
