# Satisfiability of the product modal logic S5ⁿ over finite models is undecidable for n ≥ 3

Let $n \ge 3$. The [satisfiability problem for $\mathrm{S5}^n$ over finite models](universal-product-s5n-models.md) is undecidable: under a fixed computable Gödel numbering of $n$-modal formulas over the countably infinite variable set $\{p_0, p_1, \dots\}$ (with computable connectives and modalities and a decidable set of codes), the set of codes of $n$-modal formulas satisfiable in some finite universal product $\mathrm{S5}^n$-model is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Troquard and Walther state this as Theorem 1 (ii) (Section 4.1, p. 10), alongside Theorem 1 (i) that finite satisfiability of $\mathrm{S5}^2$ is NExpTime-complete, citing Mortimer (1975) (not read; unverified) and Marx (1999) (not read; unverified). In the paragraph following Theorem 1 (p. 10, thanking Agi Kurucz in footnote 1), they note that although [$\mathrm{S5}^n$ lacks the finite model property for $n \ge 3$](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/logics-between-s5-commutator-and-s5n-lack-fmp.md), Maddux's semigroup reduction (Maddux 1980 (not read; unverified)) combined with the undecidability of the word problem for finite semigroups (Gurevich and Lewis 1984 (not read; unverified)) establishes undecidability over finite models. They also mention a second proof for $n = 3$ via Trakhtenbrot's theorem for three-variable first-order logic with binary predicates and the Halmos–Johnson translation into $\mathrm{S5}^3$, citing Börger, Grädel and Gurevich (1997, Section 2.1.2) (not read; unverified), Halmos (1957) (not read; unverified), Johnson (1969) (not read; unverified), and Gabbay, Kurucz, Wolter and Zakharyaschev (2003, Section 8.1) (not read; unverified). Laroussinie and Markey recall the undecidability of $\mathrm{S5}^n$ satisfiability over both finite and infinite models for $n > 2$ (Section 5.1, p. 24). The sources fix no coding of formulas; the page adds the coding.

## Depends on

- [Universal product S5ⁿ models and finite satisfiability](universal-product-s5n-models.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Semigroup quasi-identities valid in all semigroups and those refuted in some finite semigroup are recursively inseparable](recursively-inseparable-semigroup-quasi-identities.md)
- [Derivability using the associative law is truth in all semigroups](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivability-is-truth-in-all-semigroups.md)
- [Maddux’s equation of a finite set of semigroup equations](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/maddux-equation-of-semigroup-relations.md)
- [If a semigroup equation is derivable from finitely many others, Maddux’s equation holds in every diagonal-free cylindric algebra](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivable-equations-give-df-identities.md)
- [If an assignment into a semigroup satisfies finitely many semigroup equations but not another, Maddux’s equation fails in a full set algebra](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/underivable-equations-fail-in-set-algebras.md)
- [A formula is valid in an n-frame exactly when it is valid in the algebra of all subsets of the frame](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/validity-in-a-frame-and-its-complex-algebra.md)
- [Representable diagonal-free cylindric algebras](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/representable-diagonal-free-cylindric-algebras.md)
- [Diagonal-free cylindric algebras](../../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/diagonal-free-cylindric-algebras.md)
- [Map](../../../model-theory/undecidable-theories/map.md)
- [Inseparable compl iff](../../../model-theory/undecidable-theories/inseparable-compl-iff.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- N. Troquard and D. Walther, "On satisfiability in ATL with strategy contexts", in *Logics in Artificial Intelligence (JELIA 2012)*, Lecture Notes in Computer Science 7519, Springer, 2012, pp. 398–410, <https://doi.org/10.1007/978-3-642-33353-8_31> (not read; unverified); read in the [authors' copy](https://www.inf.unibz.it/~ntroquard/PAPERS/TrWa12jelia.pdf), 13 pp., whose page numbers are used: Section 4.1, Theorem 1 (ii) and the following paragraph with footnote 1, p. 10.
- F. Laroussinie and N. Markey, "Augmenting ATL with strategy contexts", *Information and Computation* 245, 2015, pp. 98–123, <https://doi.org/10.1016/j.ic.2014.12.020> (not read; unverified); read in the [authors' copy](https://nicolas.markey.fr/cnrs/PDF/MyPapers/icomp245()-LM.pdf), 51 pp., whose page numbers are used: Section 5.1, p. 24.
- R. Willard, "Hereditary undecidability of some theories of finite structures", *Journal of Symbolic Logic* 59(4), 1994, pp. 1254–1262, <https://doi.org/10.2307/2275703> (not read; unverified); read in the [author's copy](https://math.uwaterloo.ca/~rdwillar/documents/Publications/graphs.pdf), 13 pp., whose page numbers are used: Section 2, Lemma 2.2 (2), pp. 8–9.
