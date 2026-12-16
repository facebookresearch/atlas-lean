# Satisfiability of $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ knowledge bases is undecidable

There is no algorithm that [decides](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given a [knowledge base](temporal-dl-lite-knowledge-bases.md) $\mathcal{K}$ in [$T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporalised-roles-with-next-time.md), whether $\mathcal{K}$ is satisfiable.

## Remarks

Theorem 5 of the source (p. 247): no algorithm decides satisfiability of $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ KBs. The proof (p. 247) reduces the $\mathbb{N} \times \mathbb{N}$-tiling problem (the source refers, e.g., to Börger, Grädel and Gurevich 1997), which asks, for a finite set $T$ of tile types $t = (\mathit{up}(t), \mathit{down}(t), \mathit{left}(t), \mathit{right}(t))$, whether $T$ tiles the $\mathbb{N} \times \mathbb{N}$-grid; from $T$ it builds a $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ KB $\mathcal{K}_T$ that is satisfiable exactly when $T$ tiles that grid.

## Depends on

- [The temporal description logic $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ with temporalised roles](temporalised-roles-with-next-time.md)
- [Knowledge bases of temporal DL-Lite and their satisfiability](temporal-dl-lite-knowledge-bases.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, "Past and future of DL-Lite", *Proceedings of the Twenty-Fourth AAAI Conference on Artificial Intelligence (AAAI 2010)*, AAAI Press, pp. 243–248, 2010, doi:[10.1609/aaai.v24i1.7580](https://doi.org/10.1609/aaai.v24i1.7580); page numbers are those of the published version, and the open-access [author copy](http://titan.dcs.bbk.ac.uk/~roman/papers/aaai10-final.pdf) has the same wording in every passage cited here: the section "Logics with Temporalised Roles", Theorem 5 and its proof, pp. 247–248. The source cites the undecidability of the $\mathbb{N} \times \mathbb{N}$-tiling problem from E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997.
