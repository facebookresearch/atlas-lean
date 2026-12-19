# The Σ₂ theory of finite undirected graphs is hereditarily undecidable

Let $\mathrm{F\text{-}SymGraphs}$ be the class of all finite nonempty [undirected graphs](first-order-theory-of-graphs.md), taken in the language $L_{\mathrm{graph}} = \{E\}$ without equality. Then $\Sigma_2\text{-}\mathrm{Th}(\mathrm{F\text{-}SymGraphs})$, the set of $\Sigma_2$ sentences (as on [hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)) true in every finite nonempty undirected graph, is [hereditarily undecidable](../../hereditarily-undecidable.md) in Nies's sense: every set $X$ of equality-free $L_{\mathrm{graph}}$-sentences with

$$
L_{\mathrm{graph}}\text{-Valid} \cap \Sigma_2\text{-}\mathrm{Th}(\mathrm{F\text{-}SymGraphs}) \subseteq X \subseteq \Sigma_2\text{-}\mathrm{Th}(\mathrm{F\text{-}SymGraphs})
$$

is undecidable (with respect to a fixed finite-alphabet sentence coding).

## Remarks

The source's claims beyond the statement above. Nies notes that this theorem apparently follows from B. A. Trakhtenbrot, *Recursive separability*, *Dokl. Akad. Nauk* 88:953–956, 1953 (not read; unverified), that a similar theorem for directed graphs with equality was proved in M. Lerman, *Degrees of Unsolvability*, Springer, 1983 (not read; unverified), and that definability in directed graphs without equality was studied in P. Pazdyka, *Definability of models by means of existential formulas without identity*, *Journal of Symbolic Logic* 58(2):424–434, 1993 (not read; unverified) (p. 18).

## Depends on

- [The first-order theory of graphs](first-order-theory-of-graphs.md)
- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Hereditarily Undecidable](../../hereditarily-undecidable.md)

## Proof depends on

- [A finite relational language with hereditarily undecidable Σ₂ finite theory](sigma-2-theory-of-finite-relational-structures.md)
- [Finite relational structures are Σ₁-elementarily definable in finite undirected graphs](finite-relational-structures-definable-in-finite-graphs.md)
- [Transfer lemma for Σ_k-elementary definability](transfer-lemma-for-sigma-k-definability.md)

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the published PDF posted by the author at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 4, Theorem 4.2 and its proof, pp. 18–20.
