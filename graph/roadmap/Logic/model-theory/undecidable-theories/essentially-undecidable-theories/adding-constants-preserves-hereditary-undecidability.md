# Naming finitely many elements preserves hereditary undecidability of the reduct

Let $\mathcal L$ be a finite first-order language, let $\mathcal L'$ be $\mathcal L$ together with finitely many new constant symbols, and let $M'$ be an $\mathcal L'$-structure with reduct $M$ to $\mathcal L$.
A theory in a language, that is, a set of its sentences, is *hereditarily undecidable* if every theory in the same language that is contained in it is
[undecidable](essentially-undecidable-theory.md): the set of its theorems is not decidable.

**Theorem.** If the [complete theory](../../../first-order-logic/theory-of-structure.md) of $M'$ is hereditarily undecidable, then so is the complete theory of $M$.

## Expansion

A good expansion states:

- for an $\mathcal L$-theory $T$, an $\mathcal L$-formula $\chi(x_1, \dots, x_r)$ and distinct new constants $c_1, \dots, c_r$, $T$ proves $\chi(c_1, \dots, c_r)$ in $\mathcal L'$
  exactly when it proves $\forall x_1 \cdots \forall x_r\, \chi$ in $\mathcal L$;
- so an $\mathcal L$-theory that is decidable in $\mathcal L$ is also decidable as an $\mathcal L'$-theory.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Essentially undecidable theory](essentially-undecidable-theory.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Soundness and completeness of first-order natural deduction](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

The theorem is derived here. Earlier statements:

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73, arXiv:2210.12729v4, Lemma 1.7, used without proof (not read; unverified).
- J. R. Shoenfield, *Recursion theory*, Lecture Notes in Logic 1, Springer, 1993, Proposition 11.2 (not read; unverified).
