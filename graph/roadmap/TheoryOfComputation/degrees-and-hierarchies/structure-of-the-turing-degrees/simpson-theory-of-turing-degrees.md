# Simpson's theorem on the first-order theory of the Turing degrees

The first-order theory of the Turing degrees as a partial order is as complicated as true second-order arithmetic: the two theories are computably isomorphic.

**Theorem (Simpson, 1977).** Let $\mathcal{D} = (D, \le)$ be the partial order of all Turing degrees, $\mathrm{Th}(\mathcal{D})$ the set of (Gödel numbers of) first-order sentences in the language $\{\le\}$ true in $\mathcal{D}$, and $\mathrm{Th}^2(\mathbb{N})$ the set of sentences of second-order arithmetic true in the standard model. Then $\mathrm{Th}(\mathcal{D})$ and $\mathrm{Th}^2(\mathbb{N})$ are recursively isomorphic (each is many-one, indeed one-one, reducible to the other).

## Expansion

The reduction of $\mathrm{Th}(\mathcal{D})$ to second-order arithmetic is immediate since degrees are definable from sets. For the converse one interprets second-order arithmetic in $\mathcal{D}$ with parameters: countable sets of degrees are coded by parameters using exact-pair and initial-segment embedding theorems, the standard model of arithmetic is defined from a coded copy of $\omega$, and quantification over sets of numbers becomes quantification over degree parameters satisfying a first-order definable correctness condition. Eliminating the parameters by quantifying over them yields the reduction.

Key unstated prerequisites needed before this node is ready for formalization:

- Coding countable sets of degrees by finitely many degree parameters
- Initial segment embeddings into the Turing degrees
- Interpretations of second-order arithmetic

## Depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [Rigidity of the full Turing-degree order](../turing-degrees-and-the-turing-jump/rigidity-of-the-turing-degrees.md)

## Proof depends on

- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Analytical hierarchy](../analytical-hierarchy/analytical-hierarchy.md)
- [Rigidity of the full Turing-degree order](../turing-degrees-and-the-turing-jump/rigidity-of-the-turing-degrees.md)

## Sources

- S. G. Simpson, "First-order theory of the degrees of recursive unsolvability", *Annals of Mathematics* (2) 105 (1977), 121–139, [https://doi.org/10.2307/1971028](https://doi.org/10.2307/1971028) (main theorem).
