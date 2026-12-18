# Intuitionistic double-negation stability of Gödel–Gentzen translations

Fix a first-order signature $L$. For every $L$-formula $A$ (closed or with free variables), writing $\neg B$ for $B \to \bot$ and $B \leftrightarrow C$ for $(B \to C) \wedge (C \to B)$,

$$\vdash_i g(A) \leftrightarrow \neg\neg g(A)$$

in [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md), where $g$ is the [Gödel–Gentzen negative translation](goedel-gentzen-translation.md).

## Remarks

The source's claims beyond the statement above. In Schwichtenberg's natural deduction presentation (§1.1.8, Theorem (Stability), pp. 12–13; §1.1.9, Lemma (Stability of $A^g$), p. 18, which uses $\bot^g = \bot$ and the intuitionistically equivalent disjunction clause $\neg A^g \to \neg B^g \to \bot$), the stability implication $\neg\neg g(A) \to g(A)$ is derivable already in minimal logic, without ex falso quodlibet.

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)
- [Gödel–Gentzen negative translation of first-order formulas](goedel-gentzen-translation.md)

## Proof depends on

None.

## Sources

- J. Moschovakis, *Intuitionistic Logic*, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision 16 December 2022), §4.1 (intuitionistic predicate logic proves $g(A) \leftrightarrow \neg\neg g(A)$, using $\neg$ primitive with no $\bot$ and $g(\neg A) = \neg g(A)$).
- S. R. Buss, "An Introduction to Proof Theory", Chapter I in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 1–78, author's copy at <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf>, §3.1.4, Lemma, p. 67 ($LJ \vdash \neg\neg A^- \to A^-$, with $(\neg B)^- = \neg(B^-)$ and no separate clause for $\bot$).
- J. Gaspar, *Proof interpretations: theoretical and practical aspects*, PhD dissertation, Technische Universität Darmstadt, December 2011, <https://www2.mathematik.tu-darmstadt.de/~kohlenbach/Gaspar-Thesis.pdf>, §2.2, p. 51 ($\mathsf{IL} \vdash \neg\neg A^{\mathrm{GG}} \leftrightarrow A^{\mathrm{GG}}$).
- H. Schwichtenberg, *Mathematical Logic*, lecture notes, Mathematisches Institut der LMU München, Wintersemester 2025, <https://www.mathematik.uni-muenchen.de/~schwicht/lectures/logic/ws25/ml.pdf>, §1.1.8, Theorem (Stability), pp. 12–13, and §1.1.9, Lemma (Stability of $A^g$), p. 18 ($\vdash \neg\neg A^g \to A^g$ in minimal logic, using $\bot^g = \bot$ and curried disjunction $(A \vee B)^g = \neg A^g \to \neg B^g \to \bot$).
