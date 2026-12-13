# A quadrant tiling instance has a solution iff its SSCC TBox is consistent

Let $P = (T, H, V)$ be a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) and $\mathcal T_P$ its [SSCC TBox](sscc-tbox-of-a-quadrant-tiling-instance.md). Then $P$ has a solution, a map $\tau : \mathbb N \times \mathbb N \to T$ with $(\tau(i, j), \tau(i + 1, j)) \in H$ and $(\tau(i, j), \tau(i, j + 1)) \in V$ for all $i, j \in \mathbb N$, if and only if $\mathcal T_P$ is consistent, that is, has a model: a finitely branching interpretation, as in [ALCSCC](the-description-logic-alcscc.md), that satisfies the concept inclusions of $\mathcal T_P$ and interprets each role $r_{ij}$ with $\mathrm{trans}(r_{ij}) \in \mathcal T_P$ as a transitive relation.

The numerical constraints of $\mathcal T_P$ are $|h| = 1$, $|v| = 1$ and $|h^c \cap v^c| = 1$, in which no transitive role $r_{ij}$ occurs and every number is $0$ or $1$.

## Remarks

The source states: "Lemma 9.25. The tiling problem $P$ has a solution iff $\mathcal T_P$ is consistent." (p. 130), and calls $\mathcal T_P$ "a restricted $\mathcal{SSCC}$ TBox" after "we require that numerical constraints contain no transitive roles and no constants other than 0 or 1" (p. 128).

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [The SSCC TBox of a quadrant tiling instance](sscc-tbox-of-a-quadrant-tiling-instance.md)
- [The description logic ALCSCC](the-description-logic-alcscc.md)

## Proof depends on

- [In every model of the SSCC tiling TBox, h∘v and v∘h coincide and are functional](tiling-tbox-composed-successors-coincide.md)

## Sources

- F. De Bortoli, *Complexity and Expressive Power of Description Logics with Numerical Constraints*, doctoral thesis, Technische Universität Dresden, 2025 (submitted 8 May 2025, defended 11 August 2025), <https://nbn-resolving.org/urn:nbn:de:bsz:14-qucosa2-989517>, read in the PDF published on Qucosa under CC BY 4.0, with its printed page numbers: §9.4, Lemma 9.25 and its proof, p. 130; the restrictions on numerical constraints and $\mathcal T_P$, pp. 128–129; §7.3, Definition 7.19, p. 93 (tiling problems and their solutions, as on the linked page).
- F. Baader, S. Borgwardt, F. De Bortoli and P. Koopmann, "Concrete Domains Meet Expressive Cardinality Restrictions in Description Logics (extended version)", arXiv:2505.21103v1, <https://arxiv.org/abs/2505.21103v1>, an unrefereed preprint: Appendix C.2, Definition 7, p. 28, and Lemma 13, p. 30, the same statement.
