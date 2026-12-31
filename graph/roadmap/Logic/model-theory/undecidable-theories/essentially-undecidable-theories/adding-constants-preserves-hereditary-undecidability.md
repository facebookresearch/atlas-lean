# Naming finitely many elements preserves hereditary undecidability of the reduct

Let $\mathcal L$ be a finite first-order language, let $\mathcal L'$ be $\mathcal L$ together with finitely many new constant symbols, and let $M'$ be an $\mathcal L'$-structure with reduct $M$ to $\mathcal L$.
A theory in a language, that is, a set of its sentences, is *hereditarily undecidable* if every theory in the same language that is contained in it is
[undecidable](essentially-undecidable-theory.md): the set of its theorems is not decidable.

**Theorem.** If the [complete theory](../../../first-order-logic/theory-of-structure.md) of $M'$ is hereditarily undecidable, then so is the complete theory of $M$.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Essentially undecidable theory](essentially-undecidable-theory.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Provability with new constants](provability-with-new-constants.md): $T\vdash_{\mathcal L'}\chi(c_1,\dots,c_r)$ exactly when $T\vdash_{\mathcal L}\forall\vec x\,\chi$.
- Every $\mathcal L'$-sentence is $\chi(c_1,\dots,c_r)$ for an $\mathcal L$-formula $\chi$ obtained by replacing each $c_i$ with a variable $x_i$ not occurring in it. On codes, a computable map $g$ does the following: it decodes the input; if it is the code of an $\mathcal L'$-sentence, it finds variables $x_1,\dots,x_r$ not occurring in the sentence, replaces each $c_i$ by $x_i$, prefixes $\forall x_1\cdots\forall x_r$ and encodes the result, and otherwise it returns a fixed code, say that of the sentence it would produce from $\bot$. Recognizing codes of $\mathcal L'$-sentences, and so rejecting malformed codes, is decidable, and each step is a computable operation on codes of formulas; a code is a theorem of $T$ in $\mathcal L'$ exactly when it is the code of an $\mathcal L'$-sentence and $g$ of it is a theorem of $T$ in $\mathcal L$, the conjunction of two decidable predicates (plain text, as on the page on [interpreting an essentially undecidable model](interpreting-an-essentially-undecidable-model-gives-hereditary-undecidability.md)).
- [Computable predicates are closed under computable precomposition](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pred-comp.md): with $g$, a decision procedure for the theorems of $T$ in $\mathcal L$ gives one for the theorems of $T$ in $\mathcal L'$.
- [Computable predicates are closed under conjunction](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/and.md): the theorems of $T$ in $\mathcal L'$ are the codes that are sentence codes and whose image under $g$ is a theorem of $T$ in $\mathcal L$, a conjunction of two decidable predicates.
- An $\mathcal L$-sentence is true in $M'$ exactly when it is true in its reduct $M$ (Mathlib, `FirstOrder.Language.LHom.realize_onSentence`).
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md): decidability by multi-stack machines, as in the definition of undecidability, is computability of the predicate, so the precomposition above applies.

## Expansion

- Formalize the statement, derived here.

## Sources

The theorem is derived here. Earlier statements:

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73, arXiv:2210.12729v4, Lemma 1.7, used without proof (not read; unverified).
- J. R. Shoenfield, *Recursion theory*, Lecture Notes in Logic 1, Springer, 1993, Proposition 11.2 (not read; unverified).
