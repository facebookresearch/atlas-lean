# The tiling problem reduces to satisfiability of arbitrary arrow update logic

Let $A$ be a finite set of agents containing six distinct agents $a$, $b$, $\mathit{up}$, $\mathit{down}$, $\mathit{left}$ and $\mathit{right}$, and let $P = \{p_0, p_1, \dots\}$ be a countably infinite set of propositional variables. An instance of the tiling problem is a finite set $C \subseteq \mathbb N$ of colors together with a finite set $\mathit{types}$ of tile types over $C$, the [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) given as maps $i : \{\mathit{north}, \mathit{south}, \mathit{east}, \mathit{west}\} \to C$. The map sending each instance to its [tiling formula](tiling-formula.md) $\chi_{\mathit{types}}$, a formula of [arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md) AAUL over $P$ and $A$, is computable, and for every instance, $\chi_{\mathit{types}}$ is satisfiable, true at some state of some model, if and only if $\mathit{types}$ can tile $\mathbb Z \times \mathbb Z$: there is a map $\mathit{tiling} : \mathbb Z \times \mathbb Z \to \mathit{types}$ such that, for every $(z_1, z_2) \in \mathbb Z \times \mathbb Z$,

$$
\mathit{tiling}(z_1, z_2)(\mathit{north}) = \mathit{tiling}(z_1, z_2 + 1)(\mathit{south}), \qquad \mathit{tiling}(z_1, z_2)(\mathit{east}) = \mathit{tiling}(z_1 + 1, z_2)(\mathit{west}).
$$

So the tiling problem many-one reduces to the set of satisfiable formulas of AAUL.

The page assumes that instances and the formulas of AAUL over $P$ and $A$ are encoded as natural numbers by primitive recursive encodings with primitive recursive decodings, that the colors are natural numbers, and that the propositional variables $p$, $p_i$, $\mathit{north}_c$, $\mathit{south}_c$, $\mathit{east}_c$ and $\mathit{west}_c$ of $\chi_{\mathit{types}}$ are taken from $P$ by a fixed computable injection on these labels.

## Remarks

The source's proof of its Theorem 1 begins: "Given an instance $\mathit{types}$ of the tiling problem, the formula $\chi_{\mathit{types}}$ is computable. Furthermore, Lemmas 1 and 5 show that $\chi_{\mathit{types}}$ is satisfiable if and only if $\mathit{types}$ can tile the plane." (Section 3.2, accepted manuscript pp. 18–19). It defines "Let $C$ be a finite set of colors. A tile type is a function $i : \{\mathit{north}, \mathit{south}, \mathit{east}, \mathit{west}\} \to C$. An instance of the tiling problem is a finite set $\mathit{types}$ of tile types." (Definition 4, accepted manuscript p. 6), and takes "$P$ a countable set of propositional variables" (Section 2, accepted manuscript p. 4). It fixes no encoding of instances or formulas and no choice of the variables of $\chi_{\mathit{types}}$, and the proof of its Lemma 1 uses infinitely many further variables; the page adds the encodings, the colors as natural numbers, the computable choice of variables and that $P$ is infinite.

## Depends on

- [The arbitrary arrow update formula of a tiling instance](tiling-formula.md)
- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A tiling of the plane makes the tiling formula satisfiable](tiling-gives-model.md)
- [A satisfiable tiling formula gives a tiling of the plane](model-gives-tiling.md)

## Sources

- H. van Ditmarsch, W. van der Hoek and L. B. Kuijer, "The undecidability of arbitrary arrow update logic", *Theoretical Computer Science* 693:1–12, 2017, <https://doi.org/10.1016/j.tcs.2017.07.018>; read in the publisher's open-archive full text, which carries no page numbers, and in the authors' accepted manuscript ([University of Liverpool repository](https://livrepository.liverpool.ac.uk/3008920/)), whose page numbers are given: Section 2, p. 4; Section 3.1, Definition 4, p. 6; Section 3.2, the proof of Theorem 1, pp. 18–19.
