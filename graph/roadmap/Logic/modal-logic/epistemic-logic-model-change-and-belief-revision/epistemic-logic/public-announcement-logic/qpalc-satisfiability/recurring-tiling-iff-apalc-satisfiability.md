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

The statement is Theorem 1 of the source (Section 3.2, p. 268), for the recurring tiling problem of its Definition 3.2: given finitely many tiles and a designated one among them, $\tau^*$, whether some solution of the tiling problem places $\tau^*$ infinitely often in the first column (p. 263). Right after that definition the source assumes, and says that it loses no generality in doing so, that $\tau^*$ occurs in the first column only (p. 263). The page adds that assumption to the statement of the theorem.

The source's claims beyond the statement above. The source says that the construction of $\Psi_{\mathrm T}$ and the proofs of Lemmas 1 and 2, which use the APALC quantifier $[!]$, give the corresponding results for the GALC and CALC quantifiers once $[!]$ is replaced by $[\{h, v, s\}]$ and by $[\langle\{h, v, s\}\rangle]$ respectively, and PALC by $\mathrm{PALC}^{\{h,v,s\}}$ (Section 3.2, p. 269).

## Depends on

- [The grid formula of a set of tiles with a designated tile](grid-formula.md)
- [Wang tiles and valid tilings](../../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md)
- [APALC](../apalc.md)

## Proof depends on

- [A tiling of the quadrant in which the designated tile stays in the first column gives a model of the grid formula](tiling-gives-model-of-grid-formula.md)
- [A model of the grid formula gives a tiling of the quadrant](model-of-grid-formula-gives-tiling.md)

## Expansion

The source proves the theorem from Lemmas 1 and 2 and two steps that no page states:

- The structure of a model of $\Psi_T$: the labelling of grid points from the proof of Lemma 2 (p. 267), under which grid points with the same label are indistinguishable by formulas of PALC (Claims 1 and 2, pp. 267–268), extended by $\mathit{no\_change}$ so that the grid points reachable through $h$, $v$ and $s$ are labelled by the points of $\mathbb N \times \mathbb N$ (proof of Theorem 1, pp. 268–269).
- In the half where $\tau^*$ occurs only finitely often in the first column: after the announcement of $\blacksquare_{\{h,s\}}\neg p^*$, the grid points above the last row that contains $p^*$ still form a tiled copy of $\mathbb N \times \mathbb N$ at which $\Psi_T$ holds. The source asserts this without checking the conjuncts of $\Psi_T$ that contain $[!]$ (p. 269).

## Sources

- R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with common knowledge is Σ¹₁-hard", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2023)*, Electronic Proceedings in Theoretical Computer Science 379, 2023, pp. 260–271, <https://doi.org/10.4204/EPTCS.379.21>; read as arXiv:2307.05060v1, <https://arxiv.org/abs/2307.05060v1>, the published typeset version with the proceedings' page numbers: Definitions 3.1 and 3.2, p. 263, and Section 3.2, Theorem 1 with its proof and the paragraph after it, pp. 268–269.
