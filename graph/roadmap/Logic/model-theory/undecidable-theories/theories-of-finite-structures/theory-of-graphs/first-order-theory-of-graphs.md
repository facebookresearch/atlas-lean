# The first-order theory of graphs

Let $L_{\mathrm{graph}} = \{E\}$ be the first-order relational language consisting of a single binary relation symbol $E$, taken with equality unless otherwise stated. A *graph* (or *undirected graph*) is a nonempty $L_{\mathrm{graph}}$-structure $(V, E)$ satisfying the two graph axioms

$$
\forall x\, \neg E(x, x) \qquad \text{and} \qquad \forall x\,\forall y\, (E(x, y) \to E(y, x)),
$$

that is, $E$ is an irreflexive symmetric binary relation on the nonempty vertex set $V$.

Write $\mathcal{G}$ (or $\mathrm{SymGraphs}$) for the class of all graphs, and $\mathcal{G}_{\mathrm{fin}}$ (or $\mathrm{F\text{-}SymGraphs}$) for the class of all finite graphs. The *first-order theory of graphs*, denoted $\mathrm{Th}(\mathcal{G})$, is the set of all first-order sentences in $L_{\mathrm{graph}}$ (with equality) that hold in every member of $\mathcal{G}$; it is the set of logical consequences of the two axioms above. When graphs are considered in the language $L_{\mathrm{graph}}$ without equality, $\mathrm{Th}(\mathrm{SymGraphs})$ and $\mathrm{Th}(\mathrm{F\text{-}SymGraphs})$ denote the sets of equality-free $L_{\mathrm{graph}}$-sentences holding in all graphs and in all finite graphs, respectively.

## Remarks

The source's claims beyond the statement above. Nies writes $\mathrm{SymGraphs}$ for the class of structures $(V, E)$ with $E$ symmetric and irreflexive on $V$, and $\mathrm{F\text{-}SymGraphs}$ for its finite members (p. 11), and in Section 4 considers undirected graphs in the language without equality (p. 18). Tyrrell calls graphs with a nonempty vertex set *nontrivial graphs* and notes that their theory is finitely axiomatized (2023, p. 112; 2023 preprint, p. 4). Willard writes $\mathcal{G}$ for the class of all graphs and notes that $\mathrm{Th}(\mathcal{G})$ is finitely axiomatizable (Section 1, p. 2).

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the published PDF posted by the author at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 1, Conventions, p. 11, and Section 4, p. 18.
- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023; read at <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A.2, p. 112.
- B. Tyrrell, "Finite Undecidability in Fields II: PAC, PRC & PpC Fields", [arXiv:2212.12918v2](https://arxiv.org/abs/2212.12918v2) (9 June 2023): Section 2, Corollary 2.8 and its proof, p. 4; published as *Finite undecidability in PAC and PRC fields*, *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465 (not read; unverified).
- R. Willard, "Hereditary undecidability of some theories of finite structures", author's open-access copy (13 pp.) at <https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf>: Section 1, pp. 1–2; published in *Journal of Symbolic Logic* 59(4):1254–1262, 1994, doi:10.2307/2275703 (not read; unverified).
