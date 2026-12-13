# A tiling of the plane makes the tiling formula satisfiable

Let the agents $a, b, \mathit{up}, \mathit{down}, \mathit{left}, \mathit{right}$, the set $C$ of colors, the finite set $\mathit{types}$ of tile types and the propositional variables be as for the [tiling formula](tiling-formula.md) $\chi_{\mathit{types}}$, in [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md) over an infinite set $P$ of propositional variables. Suppose that $\mathit{types}$ can tile $\mathbb Z \times \mathbb Z$: there is a map $\mathit{tiling} : \mathbb Z \times \mathbb Z \to \mathit{types}$ such that, for every $(z_1, z_2) \in \mathbb Z \times \mathbb Z$,

$$
\mathit{tiling}(z_1, z_2)(\mathit{north}) = \mathit{tiling}(z_1, z_2 + 1)(\mathit{south}), \qquad \mathit{tiling}(z_1, z_2)(\mathit{east}) = \mathit{tiling}(z_1 + 1, z_2)(\mathit{west}).
$$

Then $\chi_{\mathit{types}}$ is satisfiable: it is true at some state of some model.

The page assumes that $P$ is infinite.

## Remarks

The source states: "**Lemma 1.** Suppose $\mathit{types}$ can tile $\mathbb Z \times \mathbb Z$. Then $\chi_{\mathit{types}}$ is satisfiable." (Section 3.2, accepted manuscript p. 8), with tilings as in Definition 4: "A solution to an instance of the tiling problem is a function $\mathit{tiling} : \mathbb Z \times \mathbb Z \to \mathit{types}$ such that, for every $(z_1, z_2) \in \mathbb Z \times \mathbb Z$, $\mathit{tiling}(z_1, z_2)(\mathit{north}) = \mathit{tiling}(z_1, z_2 + 1)(\mathit{south})$ $\mathit{tiling}(z_1, z_2)(\mathit{east}) = \mathit{tiling}(z_1 + 1, z_2)(\mathit{west})$." (Section 3.1, accepted manuscript p. 6). The source takes "$P$ a countable set of propositional variables" (Section 2, accepted manuscript p. 4), and its proof begins "Let $\mathit{tiling}$ be the tiling, let $p_{n,m} \in P$ for every $n, m \in \mathbb Z$" (accepted manuscript p. 8), which needs infinitely many variables besides those of $\chi_{\mathit{types}}$; the page adds that $P$ is infinite.

## Depends on

- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 3.1, Definition 4, p. 6; Section 3.2, Lemma 1 and its proof, pp. 8–12.
