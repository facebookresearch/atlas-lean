# Periodic quadrant tiling is undecidable

There is no algorithm deciding, given a [quadrant tiling instance](quadrant-tiling-problem.md), whether it admits a [periodic tiling](periodic-quadrant-tiling.md) of $\mathbb N \times \mathbb N$: the set of codes of the instances that do is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that tile types are natural numbers, so that an instance is a triple $(T, H, V)$ with $T$ a finite set of natural numbers and $H, V \subseteq T \times T$, and that instances are coded by natural numbers through a coding computable in both directions: the code of an instance is computable from the instance, and from a number one can compute whether it codes an instance and, if it does, the instance.

## Remarks

Kazakov states the same for domino systems (§3.4, p. 77). The source fixes no supply of tile types and no coding of instances; the page adds both.

The source's claims beyond the statement above. Kazakov also states the [recursive inseparability of the instances with a periodic tiling from those with no tiling](periodic-and-untileable-instances-are-inseparable.md) (§3.4, p. 77).

## Depends on

- [The quadrant tiling problem](quadrant-tiling-problem.md)
- [Periodic tilings of the quadrant](periodic-quadrant-tiling.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling instances with a periodic solution and those with no solution are recursively inseparable](periodic-and-untileable-instances-are-inseparable.md)

## Sources

- Y. Kazakov, *Saturation-based decision procedures for extensions of the guarded fragment*, doctoral thesis, Universität des Saarlandes, 2006; read in the [author's copy](https://www.cs.ox.ac.uk/people/yevgeny.kazakov/publications/theses/Kazakov06Phd.pdf): Section 3.4 (p. 77).
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): Section 3.1.1, Theorem 3.1.7 (p. 90).
