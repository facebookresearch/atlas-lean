# Logics between QK and QKTB are undecidable with two variables and one monadic letter

Let $L$ be a set of formulas of the [quantified modal language](../quantified-modal-logic-ql.md) that is closed under predicate substitution, modus ponens, generalization and necessitation, and such that $\mathbf{QK} \subseteq L \subseteq \mathbf{QKTB}$. Here $\mathbf{QK}$ and $\mathbf{QKTB}$ are the [quantified modal logics](../quantified-modal-logic-ql.md) of the propositional normal modal logics [K](../../normal-modal-logics/k.md) and KTB, the extension of K by the instances of [axiom T](../../normal-modal-logics/t.md) and of [axiom B](../../kripke-semantics/axiom-b.md). Then $L$ is undecidable in the [two-variable language with a single monadic predicate letter](two-variable-language-with-one-monadic-letter.md).

## Remarks

The source states: "Theorem 2.11. Let $L$ be a logic such that $\mathbf{QK} \subseteq L \subseteq \mathbf{QKTB}$. Then, $L$ is undecidable in the language with two individual variables and a single monadic predicate letter." (p. 11), and proves it "using an argument analogous to the one used in the proof of Theorem 2.6" (p. 11). It defines quantified logics by closure under these rules: "Given a propositional normal modal logic $L$, let $\mathbf{Q}L$ be $\mathbf{QCl} \oplus L$ where $\oplus$ is the operation of closure under (predicate) substitution, modus ponens, generalization, and necessitation." (p. 4). The page reads a logic as a set of formulas closed under the same rules.

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](../quantified-modal-logic-ql.md)
- [Extra axioms of the modal logic K](../../normal-modal-logics/k.md)
- [Extra axioms of T](../../normal-modal-logics/t.md)
- [Axiom B](../../kripke-semantics/axiom-b.md)
- [The two-variable language with a single monadic predicate letter](two-variable-language-with-one-monadic-letter.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Two-variable quantified modal logics with expanding domains are undecidable](../two-variable-quantified-modal-logics-with.md)

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:[10.1007/s11225-018-9815-7](https://doi.org/10.1007/s11225-018-9815-7); read as [arXiv:1706.05060v5](https://arxiv.org/abs/1706.05060v5), a corrected version of the published paper, whose page numbers are used: Section 2.1, p. 4 ($\mathbf{Q}L$ and $\mathbf{QKTB}$), and Section 2.3, pp. 9–11 (the formulas $\alpha_k$ and $\beta_k$ for symmetric frames, Lemmas 2.9 and 2.10, and Theorem 2.11), whose proof of Lemma 2.10 refers to the proof of Lemma 3.9 of M. Rybakov and D. Shkatov, "Complexity of finite-variable fragments of propositional modal logics of symmetric frames", *Logic Journal of the IGPL*, doi:10.1093/jigpal/jzy018, as cited by the source. Correction: *Studia Logica* 110(2):597–598, 2022, doi:[10.1007/s11225-021-09977-8](https://doi.org/10.1007/s11225-021-09977-8), which corrects the proof of Theorem 2.6 and the formulas of Section 2.3 and points to the arXiv text for the corrected paper.
