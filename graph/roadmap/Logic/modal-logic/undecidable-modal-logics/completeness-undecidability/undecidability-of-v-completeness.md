# Completeness for completely additive algebras is undecidable

There is no algorithm that decides, given a finite set $\Sigma$ of modal axioms in a language with at least three unary modal operators, whether the normal modal logic axiomatized by $\Sigma$ is $\mathcal V$-complete. This is a decision problem on finite axiomatizations, not on individual theorems of a logic.

## Depends on

- [Normal polymodal logic](normal-polymodal-logic.md)
- [Completeness with respect to a class of modal algebras](bao-completeness.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Consistency of finitely axiomatized polymodal logics is undecidable](consistency-of-finitely-axiomatized-logics.md)
- [A consistent logic adds no theorems in an independent signature](conservative-extension-by-fusion.md)
- [Complete additivity is preserved by modal reducts](v-bao-modal-reduct.md)
- [Complete-additivity completeness is finitely nontrivial](v-completeness-finitely-nontrivial.md)

## Expansion

Spell out the [fusion](fusion-of-normal-modal-logics.md) reduction for $\mathcal V$-completeness. Start from Holliday and Litak’s Theorem 6.4 and Corollaries 6.5–6.6 (p. 27), Kracht and Wolter’s discussion after Corollary 60 (p. 44), and Thomason’s proof of Theorem (b) (p. 344). Track the signatures of the factors, handle the consistent and inconsistent cases separately, and identify the step that passes from validity in the fusion’s algebras to validity in their modal reducts.

## Sources

- [W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness"](https://doi.org/10.1017/S1755020317000259), *The Review of Symbolic Logic* 12(3), 487–535 (2019). Locators are to the [authors’ copy dated June 15, 2019](https://arxiv.org/abs/1809.07542v2), Definition 3.1, p. 11; Remark 3.4, p. 13; and Theorem 6.4 and Corollaries 6.5–6.6 with their proofs, p. 27.
- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, 341–345 (1982), <https://doi.org/10.4064/-9-1-341-345>, p. 344, proof of Theorem (b), for the reduction used for Kripke completeness.
- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. The paragraph after Corollary 60 in the [authors’ copy dated January 22, 1997](https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf), §12, p. 44, discusses the fusion method.
