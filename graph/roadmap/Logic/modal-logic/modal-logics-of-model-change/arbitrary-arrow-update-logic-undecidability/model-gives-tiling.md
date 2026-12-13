# A satisfiable tiling formula gives a tiling of the plane

Let the agents $a, b, \mathit{up}, \mathit{down}, \mathit{left}, \mathit{right}$, the set $C$ of colors, the finite set $\mathit{types}$ of tile types and the propositional variables be as for the [tiling formula](tiling-formula.md) $\chi_{\mathit{types}}$, in [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md). If $\chi_{\mathit{types}}$ is satisfiable, true at some state of some model, then $\mathit{types}$ can tile $\mathbb Z \times \mathbb Z$: there is a map $\mathit{tiling} : \mathbb Z \times \mathbb Z \to \mathit{types}$ such that, for every $(z_1, z_2) \in \mathbb Z \times \mathbb Z$,

$$
\mathit{tiling}(z_1, z_2)(\mathit{north}) = \mathit{tiling}(z_1, z_2 + 1)(\mathit{south}), \qquad \mathit{tiling}(z_1, z_2)(\mathit{east}) = \mathit{tiling}(z_1 + 1, z_2)(\mathit{west}).
$$

## Remarks

The source states: "**Lemma 5.** If $\chi_{\mathit{types}}$ is satisfiable, then $\mathit{types}$ can tile $\mathbb Z \times \mathbb Z$." (Section 3.2, accepted manuscript p. 14), with tilings as in its Definition 4 (Section 3.1, accepted manuscript p. 6). Its proof begins "Let $\mathcal M, s_0$ be any pointed model such that $\mathcal M, s_0 \models \chi_{\mathit{types}}$. Then, in particular, $\mathcal M, s_0 \models \psi_{\mathit{grid}} \wedge [U_{\mathit{grid}}]\psi_{\mathit{grid}}$ and therefore all elements of $[s_0]_{\mathcal M}$ satisfy $\psi_{\mathit{grid}}$ and are modally indistinguishable from each other." (accepted manuscript p. 14).

## Depends on

- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

- [States reached by double b-steps from a state satisfying the grid formula are indistinguishable from it](b-b-closure-indistinguishable.md)
- [States reached by double b-steps from a model of the grid conditions satisfy the grid formula](b-b-closure-satisfies-grid-formula.md)

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 3.1, Definition 4, p. 6; Section 3.2, Lemma 5 and its proof, pp. 14–18.
