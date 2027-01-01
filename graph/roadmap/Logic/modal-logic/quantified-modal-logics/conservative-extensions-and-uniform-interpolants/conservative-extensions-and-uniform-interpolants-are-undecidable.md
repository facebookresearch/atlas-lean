# Conservative extensions and uniform interpolants in Q¹S5 and Q¹K are undecidable

For the one-variable first-order modal logics $\mathsf{Q^1S5}$ and $\mathsf{Q^1K}$ with constant domains, deciding whether one formula is a (strong) conservative extension of another, and whether a formula has a uniform interpolant in a given signature, is undecidable, whereas the existence of ordinary interpolants is decidable.

**Theorem (Kurucz, Wolter and Zakharyaschev).** For the logics of the page on [one-variable first-order modal logics](../one-variable-first-order-modal-logics-q1k-and.md):

1. the conservative extension problem and the strong conservative extension problem in $\mathsf{Q^1S5}$ are undecidable, and the uniform interpolant existence problem in $\mathsf{Q^1S5}$ is undecidable (Theorem 5.1);
2. the same three problems are undecidable in $\mathsf{Q^1K}$ (Theorem 7.5).

The inputs are the two formulas (for the (S)CEP) or a formula and a finite signature (for the UIEP). The conservative extension and uniform interpolant existence problems are also undecidable in the modal description logic $\mathsf{S5}_{\mathcal{ALC}^u}$ (Theorem 1.4 and Section 6). In contrast, interpolant and definition existence are decidable in coN2EXPTIME in $\mathsf{Q^1S5}$ (Theorem 1.2) and in non-elementary time in $\mathsf{Q^1K}$ (Theorem 1.5).

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Model conservative extensions in Q¹S5 and Q¹K](model-conservative-extension.md)
- [A model conservative extension is a strong conservative extension](model-conservative-extensions-are-strong.md)
- [A Q¹S5 formula with no uniform interpolant in the signature of a, p₁ and p₂](q1s5-formula-without-uniform-interpolant.md)
- [A Q¹K formula with no uniform interpolant in the signature of a, p₁ and p₂](q1k-formula-without-uniform-interpolant.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [The Q¹S5 grid test detects infinite paths or failures of confluence](q1s5-grid-test.md)
- [Coordinate formulas distinguish points of the Q¹S5 tiling model](q1s5-tiling-model-coordinate-formulas.md)

## Expansion

Sections 5 and 7 use a finite-rectangle tiling reduction, adapting the reduction behind [Conservative extensions are undecidable in fragments containing two-variable logic](../../../first-order-logic/undecidable-fragments-of-first-order-logic/conservative-extensions-and-interpolation/conservative-extensions-undecidable-beyond-fo2.md). The intended reduction constructs formulas $\varphi$ and $\psi$ in polynomial time so that $\varphi\land\psi$ fails to be a (strong) conservative extension of $\varphi$ exactly when the tiling instance has a solution. It uses [A model conservative extension is a strong conservative extension](model-conservative-extensions-are-strong.md) for conservative extensions and the [Q¹S5](q1s5-formula-without-uniform-interpolant.md) and [Q¹K](q1k-formula-without-uniform-interpolant.md) examples without uniform interpolants for uniform interpolant existence (Lemmas 5.5 and 5.6, and p. 6:42).

Three parts of Section 5 are independent of the boundary repair: the [grid relations](q1s5-tiling-grid-relations.md) define horizontal and vertical steps using unary markers, the [grid test](q1s5-grid-test.md) states (c1) $\Leftrightarrow$ (c2) without assuming the tile constraints, and the [coordinate formulas](q1s5-tiling-model-coordinate-formulas.md) distinguish the points used to build the separating formula in Lemma 5.2.

The printed condition (t4) requires the top-right tile to be both $z_{\rightarrow}$ and $z_{\uparrow}$. If those tiles coincide, the last column and last row must be the same set of cells, so the rectangle is $1\times 1$ and (t3) requires its sole tile to be $o$. Thus the printed problem is decidable: a solution exists exactly when $o=z_{\rightarrow}=z_{\uparrow}$. An undecidable variant needs a source that proves its undecidability; the Section 5 grid formula, Lemmas 5.2, 5.3, 5.5, 5.6, 7.6, and 7.7, and the Section 7 counterpart of (c1) $\Leftrightarrow$ (c2) still need to be stated for that variant. The halting problem enters only at the tiling undecidability step (p. 6:25). Leads include [finite Wang tilings with a blank tile](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-finite-tiling-problem-is-undecidable.md), the [bordered finite-rectangle domino problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-problem-is-undecidable.md), and the fixed-boundary square tilings in Section 5 of P. van Emde Boas, "The convenience of tilings" (1996 preprint, p. 23).

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; read as arXiv:2303.04598v4, <https://arxiv.org/abs/2303.04598v4>: Theorems 1.2, 1.4, 1.5, 5.1 and 7.5, and Sections 5, 6 and 7 of arXiv:2303.04598v4.
