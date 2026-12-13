# The tiling formula of a finite set of Wang tiles is computable from its listing

Let finite lists of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), each a $4$-tuple $t = (t_u, t_d, t_l, t_r)$ of natural numbers, be coded by natural numbers through a coding $\ell \mapsto \langle \ell \rangle$ computable in both directions: the code of a list is computable from the list, and from a number one can compute whether it codes a list and, if it does, the list. Then there is a computable function $F : \mathbb N \to \mathbb N$ such that, for every list $\ell = (t_1, \dots, t_k)$ of pairwise distinct tiles,

$$
F(\langle \ell \rangle) = \ulcorner \varphi_{\mathcal W} \urcorner,
$$

where $\varphi_{\mathcal W}$ is the [tiling formula](tiling-formula-of-a-set-of-wang-tiles.md) of $\mathcal W = \{t_1, \dots, t_k\}$ with the listing $\ell$, and $\ulcorner \varphi \urcorner$ is the [structural code](../algebraic-semantics-of-associative-modal-logics/formula-code.md) of a formula $\varphi$.

The page assumes the coding of lists of tiles.

## Remarks

The source states: "Clearly, the construction of the tiling formula $\phi_{\mathcal W}$ from a finite set of tiles $\mathcal W$ is computable. It therefore only remains to prove the tiling lemmas, Lemmas 3.3 and 3.4, which we now proceed to do." (p. 16), after announcing "We reduce the tiling problem to our setting by computably constructing, for each $\mathcal W$, a formula $\phi_{\mathcal W} \in \mathcal L$ such that $\phi_{\mathcal W}$ is valid if and only if $\mathcal W$ fails to tile the quadrant." (p. 7). The source fixes no coding of tile sets or of formulas; the page adds the coding of lists of tiles and the structural coding of formulas of the linked page, and states the computability from the listing, on which the tiling formula of the linked page depends.

## Depends on

- [The tiling formula of a finite set of Wang tiles](tiling-formula-of-a-set-of-wang-tiles.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Formula codes](../algebraic-semantics-of-associative-modal-logics/formula-code.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 3, p. 7 (the announced reduction), and Section 4, p. 16 (the computability of the tiling formulas, after Definition 4.3).
