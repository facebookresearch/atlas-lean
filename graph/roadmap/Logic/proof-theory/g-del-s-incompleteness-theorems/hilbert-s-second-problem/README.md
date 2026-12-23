# Hilbert's second problem: the consistency of arithmetic

Primitive recursive arithmetic, extended by transfinite induction up to the ordinal $\varepsilon_0$ for primitive recursive predicates, proves that Peano arithmetic is consistent. This is Gentzen's theorem (1936).

Hilbert asked for a proof that the axioms of arithmetic are not contradictory, that is, that a finite number of logical steps based on them can never lead to contradictory results. He meant the axioms of the real numbers, the rules of calculation together with the Archimedean axiom and an axiom of completeness, and he wanted a direct proof, not one that reduces the question to the consistency of another theory (Problem 2, pp. 447–449). The standard modern reading replaces these axioms by a formal system, first of all first-order Peano arithmetic, and asks for a consistency proof by methods more secure than the system itself.

In that reading the answer has two parts. By Gödel's second incompleteness theorem (1931), a consistent, recursively axiomatized theory that contains enough arithmetic does not prove its own consistency, so no proof can be carried out by means that Peano arithmetic itself formalizes; see the [abstract form of the theorem](../hilbert-bernays-lob-second-incompletenes.md). Gentzen's theorem shows what suffices beyond finitary reasoning: induction along one well-ordering of the natural numbers, of order type $\varepsilon_0$.

## Idea

A proof of consistency must use something that the theory cannot prove. Gentzen isolated a single such principle. Assign to every derivation in Peano arithmetic an ordinal below $\varepsilon_0 = \sup\{\omega, \omega^\omega, \omega^{\omega^\omega}, \dots\}$, written as a finite expression in Cantor normal form. If a derivation ended in a contradiction, it could be rewritten into another derivation of a contradiction with a smaller ordinal, and so on without end. Since there is no infinite descending sequence of such expressions, no derivation of a contradiction exists. Everything in the argument is a finite manipulation of finite objects except the last step, which is transfinite induction up to $\varepsilon_0$.

The ordinal is exact: Peano arithmetic proves transfinite induction up to each ordinal below $\varepsilon_0$, and by Gödel's theorem it cannot prove it up to $\varepsilon_0$ itself. For the theory of the real numbers, which is what Hilbert named, consistency proofs of this kind are known for subsystems of second-order arithmetic.

## Statements

- [Gentzen's consistency theorem for Peano arithmetic](gentzen-consistency-theorem.md)

## In Mathlib

- [The ordinals $\varepsilon_o$, with $\varepsilon_0$ the least fixed point of $\alpha \mapsto \omega^\alpha$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Veblen.lean#L530 "Ordinal.epsilon")
- [Ordinal notations below $\varepsilon_0$ in Cantor normal form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Notation.lean#L1130 "NONote")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 2, pp. 447–449. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*, Monatsh. Math. Phys. 38 (1931), 173–198.
- G. Gentzen, *Die Widerspruchsfreiheit der reinen Zahlentheorie*, Math. Ann. 112 (1936), 493–565.
- G. Kreisel, *What have we learnt from Hilbert's second problem?*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 93–130.
- M. Rathjen and W. Sieg, *Proof Theory*, Stanford Encyclopedia of Philosophy, first published 13 August 2018, substantive revision 21 February 2024, <https://plato.stanford.edu/entries/proof-theory/>, Sections 1.1, 3.1, 3.2 and 5.
