# Associative normal modal logics contained in the logic of the powerset-union frame are undecidable

Consider an [associative normal modal logic](../associative-normal-modal-logic.md) $\mathbf L$, that is, a normal modal logic in the language $\mathcal L$ with the binary diamond $\circ$, over the propositional variables $p_0, p_1, \dots$, that contains the associativity axiom $(p_0 \circ p_1) \circ p_2 \leftrightarrow p_0 \circ (p_1 \circ p_2)$. Suppose that $\mathbf L \subseteq \mathrm{Log}(\mathcal P(\mathbb N), \cup)$, the [logic of the powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-logic.md), that is, the set of formulas true at every point of every model on the frame whose points are the subsets of $\mathbb N$ and whose ternary relation $R$ is given by $RXYZ$ if and only if $X = Y \cup Z$. Then $\mathbf L$ is not [decidable](../algebraic-semantics-of-associative-modal-logics/logic-decidable.md): there is no computable function $d : \mathbb N \to \{\mathrm{true}, \mathrm{false}\}$ such that, for every formula $\varphi$, $d(\ulcorner\varphi\urcorner) = \mathrm{true}$ if and only if $\varphi \in \mathbf L$, where $\ulcorner\varphi\urcorner$ is the [structural code](../algebraic-semantics-of-associative-modal-logics/formula-code.md) of $\varphi$.

## Remarks

The source's claims beyond the statement above. Theorem 3.5 (p. 8) also has an algebraic form: a variety of associative BAOs that contains $(\mathcal P(\mathbb N), \cup)^+$ has an undecidable equational theory. Its proof treats the algebraic form and obtains the logical one through Proposition 2.3, remarking that a direct proof would be just as easy (p. 8). The proof shows that the equation $\phi_{\mathcal W} \approx \top$ holds in such a variety $\mathsf V$ exactly when $\mathcal W$ does not tile the quadrant, Lemma 3.4 giving one direction and Lemma 3.3 the other, and concludes from the undecidability of the tiling problem (p. 8). Proposition 2.3 (p. 4) explains decidability of $\mathbf L$ as decidability of the question whether a given $\varphi \in \mathcal L$ belongs to $\mathbf L$. The reduction starts from Theorem 3.2 (p. 7), which the source credits to its reference [7], R. Berger, *The Undecidability of the Domino Problem*, Memoirs of the American Mathematical Society 66, 1966 (p. 25): no Turing machine decides, from the specification of a finite set $\mathcal W$ of Wang tiles, whether $\mathcal W$ tiles $\mathbb N^2$. The page states the logical form. The source fixes no coding of formulas; the page reads the undecidability of $\mathbf L$ through the structural coding of the linked page.

## Depends on

- [Associative normal modal logic](../associative-normal-modal-logic.md)
- [The logic of the powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-logic.md)
- [The powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-frame.md)
- [Decidable logic](../algebraic-semantics-of-associative-modal-logics/logic-decidable.md)
- [Formula codes](../algebraic-semantics-of-associative-modal-logics/formula-code.md)

## Proof depends on

- [The tiling formula of a finite set of Wang tiles](tiling-formula-of-a-set-of-wang-tiles.md)
- [The tiling formula of a finite set of Wang tiles is computable from its listing](tiling-formula-is-computable.md)
- [If a finite set of Wang tiles does not tile ℕ × ℕ, its tiling formula is valid in every associative frame](tiling-formula-valid-on-associative-frames.md)
- [If the tiling formula of a finite set of Wang tiles is valid on the powerset-union frame, the set does not tile ℕ × ℕ](tilings-refute-the-tiling-formula-on-the-union-frame.md)
- [`AK₂` is the least associative normal modal logic](../algebraic-semantics-of-associative-modal-logics/ak2-is-least.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.1, p. 3, and Proposition 2.3, p. 4; Section 3, Theorem 3.2, p. 7, and Theorem 3.5 with its proof, p. 8; the references, p. 25.
