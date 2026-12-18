# Conservative extensions and uniform interpolants in Q¹S5 and Q¹K are undecidable

For the one-variable first-order modal logics $\mathsf{Q^1S5}$ and $\mathsf{Q^1K}$ with constant domains, deciding whether one formula is a (strong) conservative extension of another, and whether a formula has a uniform interpolant in a given signature, is undecidable, whereas the existence of ordinary interpolants is decidable.

**Theorem (Kurucz, Wolter and Zakharyaschev).** For the logics of the page on [one-variable first-order modal logics](../one-variable-first-order-modal-logics-q1k-and.md):

1. the conservative extension problem and the strong conservative extension problem in $\mathsf{Q^1S5}$ are undecidable, and the uniform interpolant existence problem in $\mathsf{Q^1S5}$ is undecidable (Theorem 5.1);
2. the same three problems are undecidable in $\mathsf{Q^1K}$ (Theorem 7.5).

The inputs are the two formulas (for the (S)CEP) or a formula and a finite signature (for the UIEP). The conservative extension and uniform interpolant existence problems are also undecidable in the modal description logic $\mathsf{S5}_{\mathcal{ALC}^u}$ (Theorem 1.4 and Section 6). In contrast, interpolant and definition existence are decidable in coN2EXPTIME in $\mathsf{Q^1S5}$ (Theorem 1.2) and in non-elementary time in $\mathsf{Q^1K}$ (Theorem 1.5).

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Model conservative extensions in Q¹S5 and Q¹K](model-conservative-extension.md)
- [A model conservative extension is a strong conservative extension](model-conservative-extensions-are-strong.md)
- [A Q¹S5 formula with no uniform interpolant in the signature of a, p₁ and p₂](q1s5-formula-without-uniform-interpolant.md)
- [A Q¹K formula with no uniform interpolant in the signature of a, p₁ and p₂](q1k-formula-without-uniform-interpolant.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)

## Expansion

The proof reduces a finite-rectangle tiling problem (Sections 5 and 7 of the source), adapting the reduction behind [Conservative extensions are undecidable in fragments containing two-variable logic](../../../first-order-logic/undecidable-fragments-of-first-order-logic/conservative-extensions-and-interpolation/conservative-extensions-in-two-variable-logic.md). A tiling system $(T, H, V, o, z_\uparrow, z_\rightarrow)$ has a finite set $T$ of tiles with $o, z_\uparrow, z_\rightarrow \in T$ and horizontal and vertical matching relations $H, V \subseteq T \times T$; a solution is a tiling $\tau$ of an $n \times m$ rectangle, $0 < n, m < \omega$, respecting $H$ and $V$, with the origin and border tiles placed as in conditions (t1)–(t4) of Section 5. For each tiling system the source builds in polynomial time formulas $\varphi$ and $\psi$ such that $\varphi \wedge \psi$ fails to be a (strong) conservative extension of $\varphi$ exactly when the system has a solution (Lemmas 5.2 and 5.3 for $\mathsf{Q^1S5}$, Lemmas 7.6 and 7.7 for $\mathsf{Q^1K}$), using [A model conservative extension is a strong conservative extension](model-conservative-extensions-are-strong.md), and combines them with [A Q¹S5 formula with no uniform interpolant in the signature of a, p₁ and p₂](q1s5-formula-without-uniform-interpolant.md) and [A Q¹K formula with no uniform interpolant in the signature of a, p₁ and p₂](q1k-formula-without-uniform-interpolant.md) for uniform interpolant existence (Lemmas 5.5 and 5.6, and p. 6:42).

The missing step is the undecidability of the tiling problem. Read literally, condition (t4) requires the tile on the cell $(n-1, m-1)$ to equal both $z_\rightarrow$ and $z_\uparrow$, so a tiling system has a solution if and only if $o = z_\uparrow = z_\rightarrow$, and the printed problem is decidable; the gap issue "Conservative extensions and uniform interpolants in Q¹S5 and Q¹K: readings, gaps and clauses left out" gives the argument, a witness and a repair with sets of last-column and last-row tiles. The halting problem enters the proof only through this step, which the source leaves to the reader as a reduction from the halting problem for Turing machines (p. 6:25), and its link moves to that step's page once the page exists. A good expansion adds a page for an undecidable form of the tiling problem that the reduction expresses, from a source that proves it, and pages for Lemmas 5.2, 5.3, 5.5, 5.6, 7.6 and 7.7 and the equivalence (c1) $\Leftrightarrow$ (c2) of Sections 5 and 7 stated for that form. Leads are [The finite tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-finite-tiling-problem-is-undecidable.md), for finite tilings of the plane by Wang tiles with a blank tile; [bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md), whose undecidability is the node [The bordered finite-rectangle domino problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-problem-is-undecidable.md); and the tiling of $S \times S$ squares with a fixed boundary colouring in Section 5 of the preprint of P. van Emde Boas, "The convenience of tilings" (1996, p. 23), the source's reference for the step.

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as arXiv:2303.04598v4, <https://arxiv.org/abs/2303.04598v4>: Theorems 1.2, 1.4, 1.5, 5.1 and 7.5, and Sections 5, 6 and 7 of arXiv:2303.04598v4.
