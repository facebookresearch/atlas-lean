# Reverse mathematics and the Big Five

Which sets must exist for a theorem to hold? Reverse mathematics asks this question in
second-order arithmetic. Start with the weak theory $\mathsf{RCA}_0$. Prove the theorem
using a stronger system, then take the theorem as an extra axiom over the base and try to
recover the stronger system. Both directions matter: the first gives sufficient axioms,
the second explains why they are needed. Examples come from analysis, algebra,
infinitary combinatorics, logic and topology.

## Language and axioms

- [The two sorts of second-order arithmetic](language.md)
- [Structures and satisfaction in second-order arithmetic](models.md)
- [Axioms of second-order arithmetic and provability](theories.md)
- [Soundness for subsystems of second-order arithmetic](soundness.md)
- [Formula classes for induction and comprehension](formula-classes.md)
- [Recursive comprehension: RCA₀](rca.md)

## Coding in the base theory

- [Pairs, functions and finite sequences](sequence-codes.md)
- [Real numbers as fast rational sequences](real-codes.md)
- [Trees on the natural numbers and their paths](trees.md)
- [Countable well-orderings](well-orders.md)

## Four stronger systems

- [Weak König’s lemma: WKL₀](wkl.md)
- [Arithmetical comprehension: ACA₀](aca.md)
- [Arithmetical transfinite recursion: ATR₀](atr.md)
- [Comprehension for universal set quantifiers: Π¹₁-CA₀](pi11-ca.md)

## Reversals over RCA₀

In the first example, the ability to pass from an infinite tree of bit strings to a path
has exactly the strength of extracting a finite cover of the unit interval. Allowing
arbitrary natural numbers as labels, even with only finitely many choices at each node,
changes the strength of the path principle.

- [Heine–Borel covering and weak König’s lemma](heine-borel.md)
- [Ranges of functions and arithmetical comprehension](ranges.md)
- [König’s lemma and arithmetical comprehension](konig.md)
- [Comparability of well-orderings and transfinite recursion](comparability.md)
- [Largest perfect subtrees and Π¹₁ comprehension](perfect-subtree.md)

## Separating the systems

The five systems form a strict hierarchy of provability. Each separation can already be
seen by keeping the ordinary natural numbers and varying which sets are available.

- [The computable sets separate RCA₀ from WKL₀](computable-model.md)
- [An ω-model of WKL₀ without arithmetical comprehension](wkl-model.md)
- [The arithmetical sets separate ACA₀ from ATR₀](arithmetical-model.md)
- [An ω-model of ATR₀ without Π¹₁ comprehension](atr-model.md)
- [Strictness of the Big Five hierarchy](strictness.md)

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, §§I.1, I.9–I.12 and
  §I.13, Table 3. [Simpson’s book page](https://sgslogic.net/t20/sosoa/) records acceptance
  by the Association for Symbolic Logic on 9 August 2005. The chapter references throughout
  this topic use the numbering of the author’s text.
- J. M. Barrett, [*The reverse mathematics of Cousin’s lemma*](https://arxiv.org/abs/2011.13060v1),
  honours thesis, Victoria University of Wellington, 2020, §§1, 4.1 and 6.4.
- B. Eastaugh, [*Reverse mathematics*](https://plato.stanford.edu/entries/reverse-mathematics/),
  Stanford Encyclopedia of Philosophy, first published 2 February 2024, introduction,
  §§2, 3 and 4.1 (not read; unverified).
