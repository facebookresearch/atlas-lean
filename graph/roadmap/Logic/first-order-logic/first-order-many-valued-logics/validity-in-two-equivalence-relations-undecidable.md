# Validity in the classical equality-free theory of two equivalence relations is undecidable

Let $\mathbf{CE}$ be the [classical first-order theory of two equivalence relations](classical-theory-of-two-equivalence-relations.md) without equality, constant symbols, or function symbols (the theory $\mathbf{T}_2$ of Janiczak, with binary predicate symbols $R_0, R_1$ and the reflexivity, symmetry, and transitivity axioms (1)-(6) for each relation). Fix a coding of the formulas of $\mathbf{CE}$ by natural numbers that is computable in both directions (encoding a formula is computable, and from a natural number one can decide whether it codes a $\mathbf{CE}$-formula and decode it). Then the set of codes of formulas valid in $\mathbf{CE}$ (equivalently, provable in $\mathbf{T}_2$) is not [decidable by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page fixes a computable coding of formulas to state undecidability in terms of decidability by multi-stack machines.

## Remarks

The source's claims beyond the statement above. Janiczak first proves that the first-order theory $\mathbf{T}_1$ with identity of two equivalence relations whose intersection is identity (axioms (1)-(7)) is undecidable by showing that the undecidable theory $\mathbf{T}_0$ of non-densely ordered rings (Mostowski and Tarski) is consistently interpretable in $\mathbf{T}_1$ (Section 1, Theorem 1, pp. 131-134). He then defines the equality-free theory $\mathbf{T}_2$ by axioms (1)-(6) alone, defines identity in $\mathbf{T}_2$ via axiom (7), observes that the defined symbol can be eliminated so $\mathbf{T}_1$ and $\mathbf{T}_2$ share the same provable sentences in the language without identity, and concludes that $\mathbf{T}_2$ is undecidable (Section 2, Theorem 2, p. 134). By Gödel's completeness theorem (cited by Janiczak on p. 135, footnote 9), provability in $\mathbf{T}_2$ coincides with validity in all interpretations of $\mathbf{CE}$. Baaz, Ciabattoni and Fermüller invoke the undecidability of $\mathbf{CE}$ in the proof of their Theorem 2, citing H. Rogers ([14], Section 4, p. 7).

## Depends on

- [Classical first-order theory of two equivalence relations](classical-theory-of-two-equivalence-relations.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Soundness and completeness of first-order natural deduction](../g-del-s-completeness-theorem/provable-iff-models.md), relating provability in $\mathbf{T}_2$ to semantic validity in all interpretations of $\mathbf{CE}$.
- Undecidability of $\mathbf{T}_1$ and elimination of defined identity to $\mathbf{T}_2$ (see the Expansion).

## Expansion

Janiczak proves Theorem 2 (p. 134) in two steps: first, Theorem 1 (pp. 131-134) proves undecidability of $\mathbf{T}_1$ (two equivalence relations with identity and axiom $(x_1 x_2)(x_1 \doteq x_2 \leftrightarrow x_1 R_0 x_2 \land x_1 R_1 x_2)$) by consistently interpreting the undecidable theory $\mathbf{T}_0$ of non-densely ordered rings via an explicit model on $\mathbb{Z} \times \mathbb{N}$; second, Section 2 (p. 134) drops identity to obtain $\mathbf{T}_2$ and observes that defining identity by $x_1 R_0 x_2 \land x_1 R_1 x_2$ yields the same provable formulas in the equality-free language. A complete expansion adds settled pages for undecidability of $\mathbf{T}_0$ (or another undecidable theory interpreted in $\mathbf{T}_1$), the consistent interpretation of $\mathbf{T}_0$ in $\mathbf{T}_1$ (Theorem 1), and the conservativity of adding the defined equality symbol from $\mathbf{T}_2$ to $\mathbf{T}_1$ (Theorem 2), and links them above.

## Sources

- A. Janiczak, "Undecidability of some simple formalized theories", *Fundamenta Mathematicae* 40:131-139, 1953, <https://doi.org/10.4064/fm-40-1-131-139>, read in the open archive copy at <https://www.impan.pl/shop/publication/transaction/download/product/93904?download.pdf>: Section 1, axioms (1)-(7) and Theorem 1, pp. 131-134; Section 2, Theorem 2, p. 134; p. 135, footnote 9.
- M. Baaz, A. Ciabattoni and C. G. Fermüller, "Monadic Fragments of Gödel Logics: Decidability and Undecidability Results", in *Logic for Programming, Artificial Intelligence, and Reasoning (LPAR 2007)*, Lecture Notes in Computer Science 4790, Springer, 2007, pp. 77-91, doi:10.1007/978-3-540-75560-9_8 (not read; unverified); read in the authors' 15-page copy at <https://www.logic.at/staff/agata/lpar07.pdf>, whose page numbers are cited: Section 4, proof of Theorem 2, p. 7.
