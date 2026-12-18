# A tiling of the quadrant in which the designated tile stays in the first column gives a model of the grid formula

Let $T$ be a finite set of tiles over a finite set $C$ of colours, with a designated tile $\tau^* \in T$, and let $\Psi_T$ be their [grid formula](grid-formula.md), a formula of [APALC](../apalc.md) over the agents $h$, $v$ and $s$. Suppose there is a function $f : \mathbb N \times \mathbb N \to T$ such that, for all $(i, j) \in \mathbb N \times \mathbb N$,

$$
f(i, j)(\mathsf{north}) = f(i, j + 1)(\mathsf{south}) \quad\text{and}\quad f(i, j)(\mathsf{east}) = f(i + 1, j)(\mathsf{west}),
$$

and such that $f(i, j) = \tau^*$ only when $i = 0$. Then $\Psi_T$ is satisfiable: under the semantics of the page on [quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), it is true at some state of some model $(S, \sim, V)$ for the agents $h$, $v$ and $s$ in which $\sim_h$, $\sim_v$ and $\sim_s$ are equivalence relations.

The page assumes, as the source does throughout its Section 3, that the designated tile occurs only in the first column of the tiling.

## Remarks

The source states: "**Lemma 1.** Let T be an instance of the recurring tiling problem. If T can tile $\mathbb N \times \mathbb N$, then $\Psi_{\mathrm T}$ is satisfiable." (Section 3.1, p. 266). Its notion of a tiling is: "A solution to an instance of the tiling problem is a function $f : \mathbb N \times \mathbb N \to \mathrm T$ such that for all $(i, j) \in \mathbb N \times \mathbb N$, $f(i, j)(\mathit{north}) = f(i, j + 1)(\mathit{south})$ and $f(i, j)(\mathit{east}) = f(i + 1, j)(\mathit{west})$." (Definition 3.1, p. 263), with the convention "Throughout the paper we assume that $0 \in \mathbb N$." (footnote 2, p. 263). After Definition 3.2 it states: "We assume without loss of generality that the designated tile $\tau^*$ occurs only in the first column." (p. 263). The page adds that assumption to the statement of the lemma.

## Depends on

- [The grid formula of a set of tiles with a designated tile](grid-formula.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md)
- [APALC](../apalc.md)

## Proof depends on

None.

## Sources

- R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with common knowledge is Σ¹₁-hard", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2023)*, Electronic Proceedings in Theoretical Computer Science 379, 2023, pp. 260–271, <https://doi.org/10.4204/EPTCS.379.21>; read as arXiv:2307.05060v1, <https://arxiv.org/abs/2307.05060v1>, the published typeset version with the proceedings' page numbers: Definitions 3.1 and 3.2, p. 263, and Lemma 1 with its proof, Section 3.1, p. 266.
