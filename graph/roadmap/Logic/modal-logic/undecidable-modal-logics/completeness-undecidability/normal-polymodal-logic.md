# Normal polymodal logic

In a finite signature $I$ of unary modalities, modal formulas are generated from the propositional variables $p_0,p_1,\ldots$ by negation, disjunction and the boxes $\Box_i$ for $i\in I$. The other Boolean connectives have their usual definitions, and $\Diamond_i\varphi$ abbreviates $\neg\Box_i\neg\varphi$.

A *normal modal logic* in this signature is a set of formulas containing all classical propositional tautologies and, for each $i\in I$, the axiom $\Box_i(p_0\to p_1)\to(\Box_i p_0\to\Box_i p_1)$. It is closed under modus ponens (from $\varphi$ and $\varphi\to\psi$, infer $\psi$), uniform substitution of formulas for propositional variables, and necessitation for each $i$ (from $\varphi$, infer $\Box_i\varphi$). Write $\mathbf K_I$ for the least such logic, and $\mathbf K_I\oplus\Sigma$ for the least such logic containing a set $\Sigma$ of extra axioms. A logic is finitely axiomatizable if it has this form with $\Sigma$ finite. The inconsistent logic is the set of all formulas of the signature.

## Depends on

None.

## Proof depends on

None.

## Remarks

This uses Thomason’s primitives. Holliday and Litak list implication, conjunction, disjunction, falsity, the box and the diamond in their notation. The [unimodal Hilbert calculus](../../normal-modal-logics/derivable.md) instead takes the extra axioms as written and has no substitution rule; the closure under uniform substitution here applies to the extra axioms as well.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, 341–345 (1982), <https://doi.org/10.4064/-9-1-341-345>, p. 341 (signature, axioms, and rules), and p. 344 (use of the inconsistent logic).
- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, §2, pp. 6–7 (propositional variables, normality in each modality and closing a set of axioms).
