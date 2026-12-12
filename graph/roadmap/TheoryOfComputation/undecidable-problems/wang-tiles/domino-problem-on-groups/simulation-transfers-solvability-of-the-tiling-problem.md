# Simulation transfers solvability of the tiling problem

Use the notions of [simulations of labelled graphs](simulations-of-labelled-graphs.md). For a fixed graph $\mathcal A$ and an $\mathcal A$-labelled graph $\mathcal G$, the *tiling problem* for $\mathcal G$ is the decision problem: given a finite $\mathcal A$-labelled graph $\mathcal F$, decide whether there is a morphism of $\mathcal A$-labelled graphs $\mathcal G \to \mathcal F$. It is *solvable* if some algorithm decides it.

**Theorem (Bartholdi and Salo).** Let $\mathcal G$ be an $\mathcal A$-labelled graph and $\mathcal H$ a $\mathcal B$-labelled graph, where $\mathcal A$ and $\mathcal B$ are graphs. Suppose that $\mathcal G$ simulates $\mathcal H$ and that $\mathcal H$ is weakly étale. If the tiling problem for $\mathcal G$ is solvable, then the tiling problem for $\mathcal H$ is solvable.

Equivalently, if $\mathcal G$ simulates a weakly étale graph whose tiling problem is unsolvable, then the tiling problem for $\mathcal G$ is unsolvable.

## Depends on

- [Simulations of labelled graphs](simulations-of-labelled-graphs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof sketch

Let $\mathcal S$ be a finite simulator with $\mathcal H \cong \mathcal G \rtimes \mathcal S$. To an instance $\mathcal F$ for $\mathcal H$ the proof associates a finite $\mathcal A$-labelled graph $\mathcal F^{\mathcal S}$, computable from $\mathcal F$ and $\mathcal S$, whose edges with label $c$ are the label-preserving maps from the part of $\mathcal S$ above $c$ and its endpoints to $\mathcal F^\sharp$, the path subdivision $\mathcal F^*$ with added sink vertices for walks that never finish; it shows (Lemma 2.16 of the source, from an adjunction between pullback and this construction) that, as $\mathcal G \rtimes \mathcal S$ is weakly étale, $\mathcal G$ maps to $\mathcal F^{\mathcal S}$ exactly when $\mathcal H$ maps to $\mathcal F$. Deciding the first question decides the second.

## Sources

- L. Bartholdi and V. Salo, "Simulations and the lamplighter group", *Groups, Geometry, and Dynamics* 16(4):1461–1514, 2022, doi:[10.4171/GGD/692](https://doi.org/10.4171/GGD/692); read as arXiv:2010.14299v2, whose numbering is used here: Definition 3.3 (the tiling problem) and Theorem 3.4, with Lemmas 2.8, 2.11 and 2.16.
