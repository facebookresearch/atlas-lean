# The ∃∀-theory of finite bipartite graphs is hereditarily undecidable

The set of $\Sigma_2$ sentences, of the form $\exists\forall$, true in all finite bipartite graphs is hereditarily undecidable.

**Bipartite graphs.** A bipartite graph is a structure in the language with unary predicates $\mathrm{Le}$, $\mathrm{Ri}$ and a binary predicate $E$ satisfying $\forall x\,(\mathrm{Le}\,x \leftrightarrow \neg\mathrm{Ri}\,x)$ and $\forall x\,\forall y\,(E\,xy \to \mathrm{Le}\,x \wedge \mathrm{Ri}\,y)$; F-BiGraphs is the class of finite bipartite graphs.

**Theorem (Nies).** In the sense of [hereditarily undecidable theories](interpretability-and-hereditary-undecidability.md), $\Sigma_2\text{-}\mathrm{Th}(\text{F-BiGraphs})$ is hereditarily undecidable (Corollary 4.5).

## Depends on

- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of finite structures in a finite relational language is hereditarily undecidable](theory-of-all-finite-graphs/sigma-2-theory-of-finite-relational-structures.md)
- [Transfer of hereditary undecidability along Σₖ-elementary definability](theory-of-all-finite-graphs/nies-transfer-lemma.md)

## Expansion

Nies's Theorem 2.1 and Transfer Lemma 3.1 are stated on the linked prerequisite pages; Corollary 4.5 follows by building Nies's $\Sigma_1$-coding graph (which uses only even cycles) as a finite oriented bipartite graph $(\mathrm{Le}, \mathrm{Ri}, E)$ in F-BiGraphs, distinct from the equality-free symmetric simple-graph case of Theorem 4.2. A good expansion states the $\Sigma_1$-elementary definability of finite $L$-structures in F-BiGraphs.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: the definition of bipartite graphs and Corollary 4.5 in Section 4.
