# A model of the grid formula gives a tiling of the quadrant

Let $T$ be a finite set of tiles over a finite set $C$ of colours, with a designated tile $\tau^* \in T$, and let $\Psi_T$ be their [grid formula](grid-formula.md), a formula of [APALC](../apalc.md) over the agents $h$, $v$ and $s$. Suppose $\Psi_T$ is satisfiable: under the semantics of the page on [quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), it is true at some state of some model $(S, \sim, V)$ for the agents $h$, $v$ and $s$ in which $\sim_h$, $\sim_v$ and $\sim_s$ are equivalence relations. Then $T$ tiles $\mathbb N \times \mathbb N$: there is a function $f : \mathbb N \times \mathbb N \to T$ such that, for all $(i, j) \in \mathbb N \times \mathbb N$,

$$
f(i, j)(\mathsf{north}) = f(i, j + 1)(\mathsf{south}) \quad\text{and}\quad f(i, j)(\mathsf{east}) = f(i + 1, j)(\mathsf{west}).
$$

## Remarks

The source states: "**Lemma 2.** Let T be an instance of the recurring tiling problem. If $\Psi_{\mathrm T}$ is satisfiable, then T can tile $\mathbb N \times \mathbb N$." (Section 3.1, p. 267), with tilings as in its Definition 3.1 (p. 263) and $0 \in \mathbb N$ (footnote 2, p. 263).

## Depends on

- [The grid formula of a set of tiles with a designated tile](grid-formula.md)
- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md)
- [APALC](../apalc.md)

## Proof depends on

None.

## Sources

- R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with common knowledge is Σ¹₁-hard", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2023)*, Electronic Proceedings in Theoretical Computer Science 379, 2023, pp. 260–271, <https://doi.org/10.4204/EPTCS.379.21>; read as arXiv:2307.05060v1, <https://arxiv.org/abs/2307.05060v1>, the published typeset version with the proceedings' page numbers: Definition 3.1, p. 263, and Lemma 2 with its proof (Claims 1 and 2), Section 3.1, pp. 267–268.
