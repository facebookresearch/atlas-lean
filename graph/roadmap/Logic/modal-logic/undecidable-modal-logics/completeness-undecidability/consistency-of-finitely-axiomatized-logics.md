# Consistency of finitely axiomatized polymodal logics is undecidable

Fix an integer $m\ge 2$ and the modal signature $I=\{1,\ldots,m\}$. No algorithm decides, given one formula $\beta$ in this signature, whether the normal logic $\mathbf K_I\oplus\{\beta\}$ is consistent (does not contain $\bot$).

## Depends on

- [Normal polymodal logic](normal-polymodal-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Adding unused modalities is conservative](adding-unused-modalities-is-conservative.md)

## Expansion

The proof reduces the complement of an arbitrary recursively enumerable set to consistency for two modalities, using a uniform coding lemma for connected, refined general frames, and transfers the result to larger signatures by conservative extension. Link the coding lemma on pp. 343–344 and the general-frame completeness it uses.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, 341–345 (1982), <https://doi.org/10.4064/-9-1-341-345>, p. 341 (syntax and single-axiom extension), Theorem (a), p. 343, and its proof, pp. 343–344.
- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, Theorem 6.4 and its proof, p. 27 (the undecidability premise).
