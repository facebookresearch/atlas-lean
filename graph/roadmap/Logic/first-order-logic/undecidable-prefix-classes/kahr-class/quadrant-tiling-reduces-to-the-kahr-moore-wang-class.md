# Quadrant tiling reduces to satisfiability in the Kahr–Moore–Wang class

The reduction sentence of a quadrant tiling instance is computable from the instance and is satisfiable exactly when the instance tiles $\mathbb N \times \mathbb N$.

Let $P = (T, H, V)$ range over the [quadrant tiling instances](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) and let $\psi_P$ be the [∀∃∀ reduction sentence](reduction-sentence-of-a-tiling-instance.md) of $P$, a sentence of the [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall\exists\forall, (0, \omega), (0)]$. Then the map $P \mapsto \psi_P$ is a many-one reduction of the quadrant tiling problem to satisfiability of sentences of that class: it is computed on codes by a multi-stack machine, as in [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), and $\psi_P$ is satisfiable if and only if $P$ has a solution, that is, a map $\tau : \mathbb N \times \mathbb N \to T$ with $(\tau(i, j), \tau(i + 1, j)) \in H$ and $(\tau(i, j), \tau(i, j + 1)) \in V$ for all $i, j \in \mathbb N$.

The page assumes that tile types are natural numbers, so that an instance is a triple $(T, H, V)$ with $T$ a finite set of natural numbers and $H, V \subseteq T \times T$, and that instances and sentences are coded by natural numbers through codings computable in both directions: the code of an instance or sentence is computable from it, and from a number one can compute whether it is a code and, if it is, of what.

## Remarks

Börger, Grädel and Gurevich construct $\psi_{\mathcal D}$ effectively for each domino system $\mathcal D$ and show that it is unsatisfiable when $\mathcal D$ does not tile $\mathbb N \times \mathbb N$: a model may be taken to be a Skolem model, which has universe $\mathbb N$ since $\psi_{\mathcal D}$ is a $\forall\exists\forall$ formula, and its relations $P_d$ define a correct tiling (proof of Theorem 3.1.9, pp. 91–92). Conversely they note that a tiling $\tau$ of $\mathbb N \times \mathbb N$ by $\mathcal D$ gives a model of $\psi_{\mathcal D}$ with universe $\mathbb N$ in which $P_d$ is the set of pairs $(i, j)$ with $\tau(i, j) = d$ (p. 91). They write the domino system as $\mathcal D = (D, H, V)$ and the binary predicate symbols as $P_d$. The page reads the source's effective construction as computation on codes by a multi-stack machine, and adds the codings of instances and sentences.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The ∀∃∀ reduction sentence of a quadrant tiling instance](reduction-sentence-of-a-tiling-instance.md)
- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A ∀∃∀ sentence is satisfiable exactly when its Skolem form holds over the natural numbers](skolem-form-over-the-natural-numbers.md)

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf), whose printed page numbers are used: Section 3.1.1, Definition 3.1.2 (p. 89), and Section 3.1.2, the proof of Theorem 3.1.9, property (i) and the intended models (pp. 91–92).
