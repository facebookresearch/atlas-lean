# A domino criterion for conservative reduction classes

Let $X$ be a decidable class of first-order sentences. Models are nonempty. Use natural-number codes with computable encoding and decoding and decidable validity for the syntax and for finite [grid tiling systems](grid-tiling-system.md) given by their two adjacency tables.

**Theorem (Grädel).** Suppose a computable map sends each system $\mathcal C$ to a sentence $\psi_{\mathcal C}\in X$ with both of the following properties:

- If $\mathcal C$ has a [periodic tiling](periodic-natural-number-grid-tiling.md) of $\mathbb N^2$, then $\psi_{\mathcal C}$ has a finite model.
- If $\mathcal C$ has [no tiling](natural-number-grid-tiling.md) of $\mathbb N^2$, then $\psi_{\mathcal C}$ has no model.

There is no condition on the image of a system that tiles only nonperiodically. Then $X$ is a **conservative reduction class**: there is a computable translation $T$ of arbitrary first-order sentences into $X$ such that for each sentence $\theta$,

$$
\begin{aligned}
\theta\text{ has a model} &\iff T(\theta)\text{ has a model},\\
\theta\text{ has a finite model} &\iff T(\theta)\text{ has a finite model}.
\end{aligned}
$$

Both satisfiability and finite satisfiability on $X$ are undecidable.

## Depends on

- [Grid tiling system](grid-tiling-system.md)
- [Tiling of the natural-number grid](natural-number-grid-tiling.md)
- [Periodic tiling of the natural-number grid](periodic-natural-number-grid-tiling.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Periodic tiling and failure to tile are recursively inseparable](periodic-tiling-and-failure-to-tile-are-inseparable.md), for the two undecidability conclusions
- [Computable maps preserving both sides of an inseparable pair](../../../model-theory/undecidable-theories/map.md)
- [Inseparability of a set from its complement and undecidability](../../../model-theory/undecidable-theories/inseparable-compl-iff.md)

## Expansion

The conservative reduction conclusion needs two further results: an effective assignment of a tiling system to each first-order sentence, with a periodic tiling for finitely satisfiable sentences and no tiling for unsatisfiable ones, and Gurevich's theorem that a computable map from first-order logic into a decidable fragment preserving finite satisfiability and unsatisfiability in the forward direction suffices for a conservative reduction.

## Sources

- E. Grädel, *On the restraining power of guards*, Journal of Symbolic Logic 64(4):1719–1742, 1999, doi:10.2307/2586808; author's July 1998 revision, §5.1, Definition 5.3 and the paragraph following it, Definitions 5.4–5.5 and Theorem 5.6 with the preceding paragraph, pp. 20–21. This page takes the sentence case and fixes the coding conventions.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, doi:10.1007/978-3-642-59207-2; authors' copy, Definitions 2.1.35 and 2.1.38, Theorem 2.1.39, pp. 37–38, and Corollary 3.1.8, p. 91.
