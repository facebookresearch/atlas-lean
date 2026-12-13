# Associative normal modal logics contained in the logic of the powerset-union frame are undecidable

Let $\mathbf L$ be an [associative normal modal logic](../associative-normal-modal-logic.md): a normal modal logic in the language $\mathcal L$ with the binary diamond $\circ$, over the propositional variables $p_0, p_1, \dots$, that contains the associativity axiom $(p_0 \circ p_1) \circ p_2 \leftrightarrow p_0 \circ (p_1 \circ p_2)$. Suppose that $\mathbf L \subseteq \mathrm{Log}(\mathcal P(\mathbb N), \cup)$, the [logic of the powerset-union frame](../algebraic-semantics-of-associative-modal-logics/powerset-union-logic.md), that is, the set of formulas true at every point of every model on the frame whose points are the subsets of $\mathbb N$ and whose ternary relation $R$ is given by $RXYZ$ if and only if $X = Y \cup Z$. Then $\mathbf L$ is not [decidable](../algebraic-semantics-of-associative-modal-logics/logic-decidable.md): there is no computable function $d : \mathbb N \to \{\mathrm{true}, \mathrm{false}\}$ such that, for every formula $\varphi$, $d(\ulcorner\varphi\urcorner) = \mathrm{true}$ if and only if $\varphi \in \mathbf L$, where $\ulcorner\varphi\urcorner$ is the [structural code](../algebraic-semantics-of-associative-modal-logics/formula-code.md) of $\varphi$.

## Remarks

The source states: "Theorem 3.5. Let $\mathsf V$ be a variety of associative BAOs. If $\mathsf V$ contains $(\mathcal P(\mathbb N), \cup)^+$, then its equational theory is undecidable. Equivalently, let $\mathbf L$ be an associative normal modal logic. If $\mathbf L \subseteq \mathrm{Log}(\mathcal P(\mathbb N), \cup)$, then $\mathbf L$ is undecidable." (p. 8). Its proof reads: "We prove the algebraic version; the logical version then follows by Proposition 2.3, although a direct proof is equally simple." and "We claim that $\phi_{\mathcal W} \approx \top$ is valid in $\mathsf V$ iff $\mathcal W$ does not tile the quadrant. Indeed, the left-to-right direction follows from the latter tiling lemma, and right-to-left from the former. Consequently, the undecidability of the tiling problem implies the undecidability of the equational theory of $\mathsf V$." (p. 8). The source writes "$\mathbf L$ is decidable (i.e., the problem of determining whether $\varphi \in \mathbf L$ for $\varphi \in \mathcal L$ is decidable)" (Proposition 2.3, p. 4), and reduces from "Theorem 3.2 [7]. There is no Turing machine that, given the specifications of an arbitrary finite set of Wang tiles $\mathcal W$, decides whether $\mathcal W$ tiles $\mathbb N^2$." (p. 7), where "[7] R. Berger, *The Undecidability of the Domino Problem*, Memoirs of the American Mathematical Society, 66, American Mathematical Society, Providence, RI, 1966." (p. 25). The page states the logical version. The source fixes no coding of formulas; the page adds the reading of "$\mathbf L$ is undecidable" through the structural coding of the linked page.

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
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. B. Knudstorp, "Diamonds and dominoes: impossibility results for associative modal logics", *The Journal of Symbolic Logic*, First View, pp. 1–26, published online 15 October 2026, <https://doi.org/10.1017/jsl.2026.10256>; read in the published open-access version, whose page numbers are used: Section 2, Definition 2.1, p. 3, and Proposition 2.3, p. 4; Section 3, Theorem 3.2, p. 7, and Theorem 3.5 with its proof, p. 8; the references, p. 25.
