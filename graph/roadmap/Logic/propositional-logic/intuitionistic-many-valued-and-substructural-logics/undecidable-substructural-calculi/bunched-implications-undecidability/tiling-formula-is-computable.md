# The tiling formula of a finite set of Wang tiles is computable

The tiling formula of a nonempty finite set of Wang tiles is computed from a list of the tiles.

Let finite lists of [Wang tiles](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), each a $4$-tuple $t = (t_1, t_2, t_3, t_4) \in \mathbb N^4$, be coded by natural numbers through a coding $\ell \mapsto \langle \ell \rangle$ computable in both directions, and let the formulas of the language $\{\wedge, \vee, \neg, \backslash, /\}$ over the letters $p_0, p_1, \dots$ be coded by natural numbers through a coding $\varphi \mapsto \ulcorner \varphi \urcorner$ computable in both directions: the code of a list or formula is computable from it, and from a number one can compute whether it is a code and, if it is, of what. Then there is a computable function $F : \mathbb N \to \mathbb N$ such that, for every nonempty list $\ell = (t_1, \dots, t_k)$ of tiles,

$$
F(\langle \ell \rangle) = \ulcorner \varphi_{\mathcal W} \urcorner, \qquad \mathcal W = \{t_1, \dots, t_k\},
$$

where $\varphi_{\mathcal W}$ is the [tiling formula](tiling-formula.md) of $\mathcal W$.

The page assumes the two codings.

## Remarks

The statement is the computability claim in the overview of the source, which computably attaches a formula $\phi_{\mathcal W}$ to every finite tile set $\mathcal W$ and proves that $\mathsf{BI} \nvDash \phi_{\mathcal W}$ holds exactly when $\mathcal W$ tiles $\mathbb N^2$ (p. 46:6). The source fixes no coding of tile sets or of formulas; the page adds both codings. The page states the lemma for nonempty $\mathcal W$, for which the source's tiling formula is defined.

## Depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The tiling formula of a finite set of Wang tiles](tiling-formula.md)

## Proof depends on

None.

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 2, the paragraph after Theorem 7 (p. 46:6); Section 3, Definition 20 with display (2) (pp. 46:9–46:10).
