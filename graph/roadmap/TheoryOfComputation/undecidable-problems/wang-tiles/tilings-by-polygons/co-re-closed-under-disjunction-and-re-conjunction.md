# Co-RE is closed under finite disjunction and recursively enumerable conjunction

Combining finitely many co-RE decision problems by "or", or an algorithmically listed sequence of them by "and", gives a co-RE problem again.

A decision problem is *in co-RE* when its set of yes-instances is [co-recognizable](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md), that is, some algorithm halts exactly on its no-instances, as on [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md).

1. If $P_1,\dots,P_n$ are co-RE problems on the same instances, then so is their disjunction, whose yes-instances are the instances that are yes-instances of some $P_i$.
2. If $P_1,P_2,\dots$ are co-RE problems on the same instances and some algorithm lists, one after another, algorithms that halt exactly on the no-instances of $P_1,P_2,\dots$, then their conjunction, whose yes-instances are the instances that are yes-instances of every $P_i$, is co-RE.

## Depends on

- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md), for co-RE
- [Polygon tilings and computable polygons](polygon-tilings-and-computable-polygons.md), for co-RE

## Proof depends on

- [Multi-stack co-recognizable predicates are exactly the co-r.e. predicates](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable-iff-re-pred-not.md), to pass to the sets of no-instances
- [Recursively enumerable predicates are closed under conjunction](../../../computability/decidable-and-recognizable-predicates/and-2.md), for finite disjunctions
- [Existential projection preserves recursive enumerability](../../../computability/decidable-and-recognizable-predicates/exists.md), for recursively enumerable conjunctions
- [Program evaluation is partial recursive](../../../../Logic/proof-theory/heyting-arithmetic/program-evaluation-is-partial-recursive.md), to run the listed algorithms

## Sources

- E. D. Demaine and S. Langerman, "Tiling with three polygons is undecidable", in *41st International Symposium on Computational Geometry (SoCG 2025)*, LIPIcs 332, paper 39, 2025, doi:[10.4230/LIPIcs.SoCG.2025.39](https://doi.org/10.4230/LIPIcs.SoCG.2025.39) (CC BY 4.0, read first-hand): Lemma 4.4 (Section 4.2, p. 39:12); its proof read in the full version, arXiv:2409.11582v1, Lemma 4.3.
