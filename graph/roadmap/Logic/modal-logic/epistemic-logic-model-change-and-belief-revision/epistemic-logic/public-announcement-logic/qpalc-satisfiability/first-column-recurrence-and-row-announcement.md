# A tiling with the designated tile infinitely often and only in the first column exists exactly when an APALC formula is satisfiable

Let $T$ be a finite set of tiles over a finite set $C$ of colours, with a designated tile $\tau^* \in T$, and let $\Psi_T$ be their [grid formula](grid-formula.md), a formula of [APALC](../apalc.md) over the agents $h$, $v$ and $s$ in which $p^*$ is the variable of $\tau^*$ and $\blacksquare_G$ is common knowledge in the group $G$. Then the following are equivalent:

1. there is a function $f : \mathbb N \times \mathbb N \to T$ such that $f(i, j)(\mathsf{north}) = f(i, j + 1)(\mathsf{south})$ and $f(i, j)(\mathsf{east}) = f(i + 1, j)(\mathsf{west})$ for all $(i, j) \in \mathbb N \times \mathbb N$, $f(0, j) = \tau^*$ for infinitely many $j \in \mathbb N$, and $f(i, j) = \tau^*$ only when $i = 0$;
2. the APALC formula

    $$
    \Psi_T \wedge \blacksquare_{\{v,s\}}[\blacksquare_{\{h,s\}}\neg p^*]\neg\Psi_T
    $$

    is satisfiable: under the semantics of the page on [quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), it is true at some state of some model $(S, \sim, V)$ for the agents $h$, $v$ and $s$ in which $\sim_h$, $\sim_v$ and $\sim_s$ are equivalence relations.

The page assumes, as the source does throughout its Section 3, that the designated tile occurs only in the first column of the tilings considered; this is the last condition of item 1.

## Remarks

The source's claims beyond the statement above. The source says that the construction of $\Psi_{\mathrm T}$ and the proofs of Lemmas 1 and 2, which use the APALC quantifier $[!]$, give the corresponding results for the GALC and CALC quantifiers once $[!]$ is replaced by $[\{h, v, s\}]$ and by $[\langle\{h, v, s\}\rangle]$ respectively, and PALC by $\mathrm{PALC}^{\{h,v,s\}}$ (Section 3.2, p. 269).

The grid formula here keeps the conjunction in $\mathit{state\_col}$ specified on the linked page; the displayed formula in §3.1 of the source has a disjunction there.

## Depends on

- [The grid formula of a set of tiles with a designated tile](grid-formula.md)
- [Wang tiles and valid tilings](../../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md)
- [APALC](../apalc.md)

## Proof depends on

- [A tiling of the quadrant in which the designated tile stays in the first column gives a model of the grid formula](tiling-gives-model-of-grid-formula.md)
- [A model of the grid formula gives a tiling of the quadrant](model-of-grid-formula-gives-tiling.md)
- [Grid points and their coordinate labels](labels-of-grid-points.md), for the initial labelling from a satisfying state.
- [PALC indistinguishability of grid points](palc-indistinguishability-of-grid-points.md), for the comparison used in extending the labels.
- [North paths of equal length from one grid point have PALC-indistinguishable endpoints](north-paths-from-one-grid-point.md), for the vertical part of Claim 1.

## Expansion

- Complete the comparison of points with the same label, including right steps and the interchange of a north step with a right step. For the extended labelling in §3.2, pass a label between classes if two states with the same position atom are related by $\sim_h$ or $\sim_v$. Justify the extension using $\mathit{no\_change}$, the choice of origin relative to $\mathit{init}$ and coverage of the reachable classes. Do not assume coordinates are unique.
- For finitely many designated rows, find a witness reachable through $v,s$ in the original model that survives the announcement of $\blacksquare_{\{h,s\}}\neg p^*$. Treat the case of no designated rows separately. If there is a last designated row, check the witness above it, not in it. Prove that the surviving tail satisfies the full grid formula, including its $[!]$ clauses, rather than only the matching of edge colours.
- In the recurring case, check on the constructed model that deleting the designated rows prevents the grid formula at each surviving state required by the common knowledge clause.

## Sources

- R. Galimullin and L. B. Kuijer, [*Satisfiability of Arbitrary Public Announcement Logic with Common Knowledge is Σ¹₁-hard*](https://arxiv.org/pdf/2307.05060v1), TARK 2023, *Electronic Proceedings in Theoretical Computer Science* **379** (2023), 260–271, arXiv:2307.05060v1, the published typeset version with the proceedings' page numbers: §3, Definitions 3.1–3.2 and the first-column convention; §3.1, the grid formula and the proof of Lemma 2; §3.2, Theorem 1, its proof and the following paragraph.
