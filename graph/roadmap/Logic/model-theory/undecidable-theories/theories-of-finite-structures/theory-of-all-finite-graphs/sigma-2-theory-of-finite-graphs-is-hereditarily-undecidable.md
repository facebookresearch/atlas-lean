# The ∃∀-theory of finite graphs is hereditarily undecidable

Let $\mathcal{G}_{\mathrm{fin}}$ be the class of all finite nonempty undirected [simple graphs](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md) $(V, E)$ (where $E$ is symmetric and irreflexive), viewed in the first-order language $L_G = \{E\}$ without equality. Under a Gödel numbering of $L_G$-sentences computable in both directions, the $\Sigma_2$-theory $\Sigma_2\text{-}\mathrm{Th}(\mathcal{G}_{\mathrm{fin}})$ is [hereditarily undecidable](../../hereditarily-undecidable.md) in Nies's sense ([hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)): every set $X$ of $L_G$-sentences satisfying

$$
L_G\text{-Valid} \cap \Sigma_2\text{-}\mathrm{Th}(\mathcal{G}_{\mathrm{fin}}) \subseteq X \subseteq \Sigma_2\text{-}\mathrm{Th}(\mathcal{G}_{\mathrm{fin}})
$$

is undecidable, that is, the set of codes of members of $X$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) (ignoring non-codes).

## Remarks

The source's claims beyond the statement above. This is Nies's Theorem 4.2 (p. 18), where $\mathcal{G}_{\mathrm{fin}}$ is written $\text{F-SymGraphs}$ (Conventions, p. 11). Nies remarks on p. 18 that the theorem apparently follows from Trakhtenbrot (1953) (not read; unverified), that a similar theorem for directed graphs with equality was proved in M. Lerman, *Degrees of Unsolvability*, Springer, 1983 (not read; unverified), and that definability in directed graphs without equality was studied in P. Pazdyka, *Definability of models by means of existential formulas without identity*, *Journal of Symbolic Logic* 58(2):424–434, 1993 (not read; unverified). The source leaves the Gödel numbering implicit; the page adds it and reads decidability through multi-stack machines.

## Depends on

- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Hereditarily Undecidable](../../hereditarily-undecidable.md)
- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ∃∀-theory of finite structures in a finite relational language is hereditarily undecidable](sigma-2-theory-of-finite-relational-structures.md)
- [Finite relational structures are Σ₁-elementarily definable in finite simple graphs](finite-relational-structures-definable-in-finite-graphs.md)
- [Transfer of hereditary undecidability along Σₖ-elementary definability](nies-transfer-lemma.md)

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 1, pp. 10–11; Conventions, p. 11; Section 4, Theorem 4.2 and its proof, pp. 18–20.
- B. A. Trakhtenbrot, "Recursive separability" (Russian), *Dokl. Akad. Nauk SSSR* 88:953–956, 1953 (not read; unverified).
