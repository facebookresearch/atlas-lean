# Classical equivalence of a formula and its Gödel–Gentzen translation

Fix a first-order signature $L$. For every $L$-formula $A$ (closed or with free variables),

$$\vdash_c A \leftrightarrow g(A)$$

in [natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md), where $B \leftrightarrow C$ abbreviates $(B \to C) \wedge (C \to B)$ and $g$ is the [Gödel–Gentzen negative translation](goedel-gentzen-translation.md).

## Remarks

The source's claims beyond the statement above. The biconditional $A \leftrightarrow g(A)$ does not hold in intuitionistic first-order logic in general, so $g$ is not the identity up to intuitionistic equivalence: for an atomic formula $P$, $g(P) = \neg\neg P$, and $\neg\neg P \to P$ is not intuitionistically valid (Bezhanishvili and de Jongh, §2, p. 7; see also Moschovakis, §2.1 and §4.1); similarly, $\neg(\neg A \wedge \neg B)$ and $\neg \forall x\, \neg A$ are intuitionistically weaker than $A \vee B$ and $\exists x\, A$ (Avigad, *Classical and constructive logic*, §7, p. 19; Gaspar, §1.3, paragraph 1.6, p. 17).

## Depends on

- [Natural deduction for classical first-order logic](natural-deduction-for-classical-first-order-logic.md)
- [Gödel–Gentzen negative translation of first-order formulas](goedel-gentzen-translation.md)

## Proof depends on

None.

## Sources

- J. Moschovakis, *Intuitionistic Logic*, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision 16 December 2022), §4.1 (classical predicate logic proves $A \leftrightarrow g(A)$, using $\neg$ primitive with no $\bot$ and $g(\neg A) = \neg g(A)$) and §2.1.
- J. Gaspar, *Proof interpretations: theoretical and practical aspects*, PhD dissertation, Technische Universität Darmstadt, December 2011, <https://www2.mathematik.tu-darmstadt.de/~kohlenbach/Gaspar-Thesis.pdf>, §2.4, Theorem 2.12, p. 56 ($\mathsf{CL} \vdash A \leftrightarrow A^{\mathrm{GG}}$), and §1.3, paragraph 1.6, p. 17.
- S. R. Buss, "An Introduction to Proof Theory", Chapter I in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 1–78, author's copy at <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf>, §3.1.4, p. 67 ($A^-$ is classically equivalent to $A$, with $(\neg B)^- = \neg(B^-)$ and no separate clause for $\bot$).
- J. Avigad, *Classical and constructive logic*, lecture notes, Carnegie Mellon University, 19 September 2000 (revised 2 November 2001), <https://www.andrew.cmu.edu/user/avigad/Teaching/classical.pdf>, §7, Theorem 7.1(1) and the first-order extension below it, p. 19.
- J. Avigad and S. Feferman, "Gödel's functional ('Dialectica') interpretation", Chapter VI in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998 (not read; unverified), authors' draft of 20 July 1999 at <https://www.andrew.cmu.edu/user/avigad/Papers/dialect.pdf>, §2.1, p. 6 (treating $\bot$ as an atomic formula, so $\bot^N = \neg\neg\bot$).
- N. Bezhanishvili and D. de Jongh, *Intuitionistic Logic*, lecture notes, ILLC Prepublication Series PP-2006-25, Institute for Logic, Language and Computation, Universiteit van Amsterdam, 2006, <https://eprints.illc.uva.nl/id/eprint/200/1/PP-2006-25.text.pdf>, §2, p. 7 (failure of $\neg\neg\varphi \to \varphi$ in intuitionistic logic).
