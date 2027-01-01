# Gödel–Gentzen translation preserves derivability from contexts

Fix a first-order signature $L$. For every set $\Gamma$ of $L$-formulas (empty, finite or infinite) and every $L$-formula $A$ (closed or with free variables), if

$$\Gamma \vdash_c A$$

in [natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md), then

$$g(\Gamma) \vdash_i g(A)$$

in [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md), where $g$ is the [Gödel–Gentzen negative translation](goedel-gentzen-translation.md) and $g(\Gamma) = \{g(B) : B \in \Gamma\}$.

## Remarks

The source's claims beyond the statement above. Buss (§3.1.4, Lemma, p. 67) states and proves the sequent-calculus analogue: if $LK$ proves $\Gamma \to \Delta$, then $LJ$ proves $\Gamma^-, \neg\Delta^- \to$. Schwichtenberg (§1.1.9, Theorem (a), p. 18) and Ferreira and Oliva (§6.3, p. 31) note that classical derivations translate already into minimal logic, without ex falso quodlibet.

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)
- [Natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md)
- [Gödel–Gentzen negative translation of first-order formulas](goedel-gentzen-translation.md)

## Proof depends on

- [Intuitionistic double-negation stability of Gödel–Gentzen translations](double-negation-stability-of-goedel-gentzen-translation.md)

## Sources

- J. Gaspar, *Proof interpretations: theoretical and practical aspects*, PhD dissertation, Technische Universität Darmstadt, December 2011, <https://www2.mathematik.tu-darmstadt.de/~kohlenbach/Gaspar-Thesis.pdf>, §2.3, Theorem 2.9, p. 54 (if $\mathsf{CL} + \Gamma \vdash A$, then $\mathsf{IL} + \Gamma^{\mathrm{GG}} \vdash A^{\mathrm{GG}}$).
- J. Avigad and S. Feferman, "Gödel's functional ('Dialectica') interpretation", Chapter VI in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998 (not read; unverified), authors' draft of 20 July 1999 at <https://www.andrew.cmu.edu/user/avigad/Papers/dialect.pdf>, §2.1, Theorem 2.1.1, p. 6 (if a set of axioms $S$ proves $\varphi$ classically, then $S^N$ proves $\varphi^N$ intuitionistically; treating $\bot$ as an atomic formula, so $\bot^N = \neg\neg\bot$).
- J. Avigad, *Classical and constructive logic*, lecture notes, Carnegie Mellon University, 19 September 2000 (revised 2 November 2001), <https://www.andrew.cmu.edu/user/avigad/Teaching/classical.pdf>, §7, p. 19 (strengthening of Theorem 7.1(2) to a set of hypotheses $S$, and extension to first-order logic).
- J. Avigad, *Logic and Computation*, lecture notes, Carnegie Mellon University, January 2002, <https://www.andrew.cmu.edu/user/avigad/Teaching/landc_notes.pdf>, §8.5, Theorem 8.5.4, p. 111 (if $\Gamma$ proves $\varphi$ classically, then $\Gamma^N$ proves $\varphi^N$ intuitionistically; his translation on p. 110 writes $\neg\neg(\varphi^N \vee \psi^N)$ for disjunction and $\neg\neg\exists x\, \varphi^N$ for existential quantification).
- S. R. Buss, "An Introduction to Proof Theory", Chapter I in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 1–78, author's copy at <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf>, §3.1.4, Lemma, p. 67 ($LK \vdash \Gamma \to \Delta$ implies $LJ \vdash \Gamma^-, \neg\Delta^- \to$, with $(\neg B)^- = \neg(B^-)$ and no separate clause for $\bot$).
- H. Schwichtenberg, *Mathematical Logic*, lecture notes, Mathematisches Institut der LMU München, Wintersemester 2025, <https://www.mathematik.uni-muenchen.de/~schwicht/lectures/logic/ws25/ml.pdf>, §1.1.9, Theorem (a), pp. 18–19 ($\Gamma \vdash_c A$ implies $\Gamma^g \vdash A^g$, where disjunction is translated as $\neg A^g \to \neg B^g \to \bot$ and classical logic is minimal logic plus stability axioms for atoms, §1.1.8, p. 12).
- G. Ferreira and P. Oliva, "On Various Negative Translations", in S. van Bakel, S. Berardi and U. Berger (eds.), *Classical Logic and Computation 2010 (CL&C'10)*, Electronic Proceedings in Theoretical Computer Science 47, 2011, pp. 21–33, <https://doi.org/10.4204/EPTCS.47.4>, <https://arxiv.org/pdf/1101.5442v1>, §6.3, p. 31 (embedding into minimal logic; their translation on p. 22 writes $\neg\neg(A^{\mathrm{GG}} \vee B^{\mathrm{GG}})$ and $\neg\neg\exists x\, A^{\mathrm{GG}}$ with no separate $\bot$ clause, noting in §6.2, pp. 30–31, the intuitionistic equivalence with Gentzen's $\{\vee, \exists\}$-free clauses and $\bot \mapsto \bot$).
