# Classical and intuitionistic provability under the Gödel–Gentzen translation

Fix a first-order signature $L$. For every $L$-formula $A$ (closed or with free variables),

$$\vdash_c A \quad \text{if and only if} \quad \vdash_i g(A),$$

where $\vdash_c$ denotes derivability from the empty context in [natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md), $\vdash_i$ denotes derivability from the empty context in [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md), and $g$ is the [Gödel–Gentzen negative translation](goedel-gentzen-translation.md).

## Remarks

The source's claims beyond the statement above. Taking $A = \bot$ (or $B \wedge \neg B$) shows that classical and intuitionistic first-order predicate logic are equiconsistent (Moschovakis, §4.1; Buss, §3.1.4, p. 68; Gaspar, §2.5, Theorem 2.17(2), p. 57). By contrast with Glivenko's theorem for propositional logic, under which a propositional formula $A$ is classically provable if and only if $\neg\neg A$ is intuitionistically provable, a single outer double negation does not suffice for first-order predicate logic without the double-negation shift schema $\forall x\, \neg\neg B(x) \to \neg\neg \forall x\, B(x)$ (Moschovakis, §4.1; Gaspar, §2.2, paragraph 2.4, p. 50).

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)
- [Natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md)
- [Gödel–Gentzen negative translation of first-order formulas](goedel-gentzen-translation.md)

## Proof depends on

- [Gödel–Gentzen translation preserves derivability from contexts](goedel-gentzen-translation-preserves-derivability.md)
- [Classical equivalence of a formula and its Gödel–Gentzen translation](classical-equivalence-of-goedel-gentzen-translation.md)

## Sources

- J. Moschovakis, *Intuitionistic Logic*, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision 16 December 2022), §4.1 (provability equivalence $\vdash_c A$ iff $\vdash_i g(A)$, equiconsistency of classical and intuitionistic predicate logic, and Glivenko's theorem versus double-negation shift, using $\neg$ primitive with no $\bot$ and $g(\neg A) = \neg g(A)$).
- S. R. Buss, "An Introduction to Proof Theory", Chapter I in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 1–78, author's copy at <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf>, §3.1.4, Theorem, pp. 67–68 ($LK \vdash A$ iff $LJ \vdash A^-$, with the converse from classical equivalence of $A$ and $A^-$, and equiconsistency; using $(\neg B)^- = \neg(B^-)$ and no separate clause for $\bot$).
- J. Avigad, *Classical and constructive logic*, lecture notes, Carnegie Mellon University, 19 September 2000 (revised 2 November 2001), <https://www.andrew.cmu.edu/user/avigad/Teaching/classical.pdf>, §7, Theorem 7.1 and the following paragraphs, p. 19.
- N. Bezhanishvili and D. de Jongh, *Intuitionistic Logic*, lecture notes, ILLC Prepublication Series PP-2006-25, Institute for Logic, Language and Computation, Universiteit van Amsterdam, 2006, <https://eprints.illc.uva.nl/id/eprint/200/1/PP-2006-25.text.pdf>, §2, p. 7 (first-order translation with $\neg(\neg\varphi \wedge \neg\psi)$ and $\neg\forall x\, \neg\varphi$), and §3.5, Definition 29 and Theorem 30, pp. 22–23 (propositional translation $\varphi^n$ writing $\neg\neg(\varphi^n \vee \psi^n)$ for disjunction, noted to extend to the predicate calculus and arithmetic).
- G. Ferreira and P. Oliva, "On Various Negative Translations", in S. van Bakel, S. Berardi and U. Berger (eds.), *Classical Logic and Computation 2010 (CL&C'10)*, Electronic Proceedings in Theoretical Computer Science 47, 2011, pp. 21–33, <https://doi.org/10.4204/EPTCS.47.4>, <https://arxiv.org/pdf/1101.5442v1>, §1, p. 22 ($\mathrm{CL} \vdash A$ iff $\mathrm{IL} \vdash A^{\mathrm{GG}}$; their translation writes $\neg\neg(A^{\mathrm{GG}} \vee B^{\mathrm{GG}})$ and $\neg\neg\exists x\, A^{\mathrm{GG}}$ with no separate $\bot$ clause, intuitionistically equivalent to $g$ by §2, p. 24, and §6.2, pp. 30–31).
- J. Gaspar, *Proof interpretations: theoretical and practical aspects*, PhD dissertation, Technische Universität Darmstadt, December 2011, <https://www2.mathematik.tu-darmstadt.de/~kohlenbach/Gaspar-Thesis.pdf>, §2.2, paragraph 2.4, p. 50, §2.5, Theorem 2.17(2), p. 57, and §14.1, paragraph 14.2, p. 187.
