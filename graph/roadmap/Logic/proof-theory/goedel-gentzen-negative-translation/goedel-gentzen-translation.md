# Gödel–Gentzen negative translation of first-order formulas

Fix a first-order signature $L$, with function symbols and relation symbols (either set may be empty), and take its $L$-formulas as in [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md): primitive logical symbols $\bot$, $\wedge$, $\vee$, $\to$, $\forall$ and $\exists$, atomic formulas $r(t_1, \dots, t_l)$ for $l$-ary relation symbols $r$ of $L$ and $L$-terms $t_1, \dots, t_l$ (including $l = 0$ for propositional letters, with no built-in equality), and formulas identified up to renaming of bound variables. Write $\neg A$ as an abbreviation for $A \to \bot$.

The *Gödel–Gentzen negative translation* is the map $A \mapsto g(A)$ from $L$-formulas to $L$-formulas defined by structural recursion:

- $g(\bot) = \bot$;
- $g(P) = \neg\neg P$ for every atomic formula $P = r(t_1, \dots, t_l)$;
- $g(A \wedge B) = g(A) \wedge g(B)$;
- $g(A \vee B) = \neg(\neg g(A) \wedge \neg g(B))$;
- $g(A \to B) = g(A) \to g(B)$;
- $g(\forall x\, A) = \forall x\, g(A)$;
- $g(\exists x\, A) = \neg \forall x\, \neg g(A)$.

For any set $\Gamma$ of $L$-formulas (empty, finite or infinite), its image under $g$ is

$$g(\Gamma) = \{g(B) : B \in \Gamma\}.$$

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None.

## Sources

- J. Moschovakis, *Intuitionistic Logic*, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision 16 December 2022), §4.1 (inductive definition of $g(A)$ with $\neg$ primitive, no $\bot$ and $g(\neg A) = \neg g(A)$).
- J. Gaspar, *Proof interpretations: theoretical and practical aspects*, PhD dissertation, Technische Universität Darmstadt, December 2011, <https://www2.mathematik.tu-darmstadt.de/~kohlenbach/Gaspar-Thesis.pdf>, §2.2, Definition 2.5(1), pp. 51–52 (exact clauses of $A^{\mathrm{GG}}$ with $\bot^{\mathrm{GG}} \equiv \bot$ and $\Gamma^{\mathrm{GG}} = \{A^{\mathrm{GG}} : A \in \Gamma\}$).
- J. Avigad, *Classical and constructive logic*, lecture notes, Carnegie Mellon University, 19 September 2000 (revised 2 November 2001), <https://www.andrew.cmu.edu/user/avigad/Teaching/classical.pdf>, §7, pp. 18–19 (clauses with $\bot^N = \bot$, extended to first-order logic).
- S. R. Buss, "An Introduction to Proof Theory", Chapter I in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 1–78, author's copy at <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf>, §3.1, p. 64 ($\bot$ primitive and $\neg A$ abbreviating $A \supset \bot$) and §3.1.4, p. 67 (definition of $A^-$, with $(\neg B)^- = \neg(B^-)$ and no separate clause for $\bot$).
- G. Ferreira and P. Oliva, "On Various Negative Translations", in S. van Bakel, S. Berardi and U. Berger (eds.), *Classical Logic and Computation 2010 (CL&C'10)*, Electronic Proceedings in Theoretical Computer Science 47, 2011, pp. 21–33, <https://doi.org/10.4204/EPTCS.47.4>, <https://arxiv.org/pdf/1101.5442v1>, §1.2, p. 23, and §6.2, pp. 30–31 (Gentzen's $\{\vee, \exists\}$-free clauses and the $\bot \mapsto \bot$ convention).
