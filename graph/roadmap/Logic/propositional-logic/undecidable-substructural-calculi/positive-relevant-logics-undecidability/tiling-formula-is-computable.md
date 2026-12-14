# The positive tiling formula of a finite set of Wang tiles is computable

The tiling formula of a finite set of Wang tiles is computed from a list of its tiles.

Let finite lists of [Wang tiles](wang-tilings-of-regions.md) $t \in \mathbb N^4$ be coded by natural numbers through a coding $\ell \mapsto \langle \ell \rangle$ computable in both directions, and let the formulas of the language $\mathcal L$ of [positive relevant logic](../positive-relevant-logics-and-routley-meyer-frames.md) over the letters $p_0, p_1, \dots$ be coded by natural numbers through a coding $\varphi \mapsto \ulcorner \varphi \urcorner$ computable in both directions: the code of a list or formula is computable from it, and from a number one can compute whether it is a code and, if it is, of what. Then there is a computable function $F : \mathbb N \to \mathbb N$ such that, for every finite list $\ell = (t_1, \dots, t_k)$ of tiles,

$$
F(\langle \ell \rangle) = \ulcorner \psi_{\mathcal W} \urcorner, \qquad \mathcal W = \{t_1, \dots, t_k\},
$$

where $\psi_{\mathcal W}$ is the [tiling formula](tiling-formula.md) of $\mathcal W$.

The page assumes the two codings.

## Remarks

The source states: "To encode the tiling problem, given a finite tile set $\mathcal W$, we effectively associate a formula $\psi_{\mathcal W} \in \mathcal L$" (p. 9) and "Since the construction of $\psi_{\mathcal W}$ from $\mathcal W$ is computable, the undecidability proof comes down to the two tiling lemmas" (p. 15). The source fixes no coding of tile sets or of formulas; the page adds both codings.

## Depends on

- [Tilings of a region of the plane by a finite set of Wang tiles](wang-tilings-of-regions.md)
- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)
- [The positive tiling formula of a finite set of Wang tiles](tiling-formula.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.3, the paragraph after Lemma 2.13, p. 9; Section 4, Definition 4.1, p. 13; Section 5, its opening paragraph, p. 15. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
