# Natural deduction and the intuitionistic sequent calculus with cut derive the same sequents

For every finite set $\Gamma$ of formulas and every formula $\varphi$, possibly with free variables, $\Gamma \vdash \varphi$ in [natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md) if and only if $\Gamma \vdash^+_L \varphi$, that is, the sequent $\Gamma \Rightarrow \varphi$ has a proof (possibly using the rule (Cut)) in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md).

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)
- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)

## Proof depends on

- [Weakening in natural deduction for intuitionistic first-order logic](weakening-in-natural-deduction-for-iqc.md)

## Sources

- J. H. Gallier, "Constructive logics. Part I: A tutorial on proof systems and typed λ-calculi", *Theoretical Computer Science* 110(2) (1993), 249–339, doi:10.1016/0304-3975(93)90011-H (not read; unverified); read as the author's copy, dated 13 November 2012, <https://www.cis.upenn.edu/~cis5150/conslog1.pdf>, whose numbering and page numbers are used: Section 5 (pp. 18–25), Section 6 (pp. 25–28), and Section 7 (Definitions 7.1 and 7.6, pp. 28–32; transformations $\mathcal{N}$ and $\mathcal{G}$ extended to quantifiers, pp. 34–36). Gallier's natural deduction system $\mathcal{N}_i$ labels assumptions in contexts and restricts ($\bot$-elim) to conclusions different from $\bot$, and his sequent calculus $\mathcal{G}_i^{\supset,\wedge,\vee,\forall,\exists,\bot,\mathrm{cut}}$ uses multiset antecedents with explicit left contraction, a two-formula left conjunction rule, and ($\bot$: right) in place of (L$\bot$); here contexts and antecedents are finite sets without structural rules, as on the linked pages.
- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006, doi:10.1016/S0049-237X(06)X8001-1 (not read; unverified)); read in the lecture notes dated May 1998, <https://port70.net/%7Ensz/articles/other/sorensen_urzyczyn_curry_howard_lecture_1999.pdf>, whose page numbers are used: Section 7.2, Proposition 7.2.2 (pp. 110–112, proving $\Gamma \vdash \varphi$ if and only if $\Gamma \vdash^+_L \varphi$ for the propositional fragment) and Section 9.3 (pp. 146–149, Theorems 9.3.1 and 9.3.6 for first-order logic, stated without proof).
