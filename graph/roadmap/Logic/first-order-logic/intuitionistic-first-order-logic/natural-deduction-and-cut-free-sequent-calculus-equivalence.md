# Natural deduction and the cut-free intuitionistic sequent calculus derive the same sequents

For every finite set $\Gamma$ of formulas and every formula $\varphi$, possibly with free variables, $\Gamma \vdash \varphi$ in [natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md) if and only if $\Gamma \vdash_L \varphi$, that is, the sequent $\Gamma \Rightarrow \varphi$ has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md) in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md).

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)
- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Proof depends on

- [Natural deduction and the intuitionistic sequent calculus with cut derive the same sequents](natural-deduction-and-sequent-calculus-with-cut.md)
- [Cut elimination for the intuitionistic first-order sequent calculus with set antecedents](cut-elimination-for-intuitionistic-sequent-calculus-with-set-antecedents.md)

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006, doi:10.1016/S0049-237X(06)X8001-1 (not read; unverified)); read in the lecture notes dated May 1998, <https://port70.net/%7Ensz/articles/other/sorensen_urzyczyn_curry_howard_lecture_1999.pdf>, whose page numbers are used: Section 9.3, Theorem 9.3.6 (p. 149, which also includes a Hilbert-style system and omits the proof), with the notation $\vdash_L$ of Definition 7.2.1 (p. 109) carried over to first-order logic on p. 146.
- J. H. Gallier, "Constructive logics. Part I: A tutorial on proof systems and typed λ-calculi", *Theoretical Computer Science* 110(2) (1993), 249–339, doi:10.1016/0304-3975(93)90011-H (not read; unverified); read as the author's copy, dated 13 November 2012, <https://www.cis.upenn.edu/~cis5150/conslog1.pdf>, whose numbering and page numbers are used: Section 7 (Definitions 7.1 and 7.6, pp. 28–32; transformations $\mathcal{N}$ and $\mathcal{G}$, pp. 34–36) and Section 8 (Theorem 8.1, p. 36; Definition 8.8 and Lemma 8.9, pp. 41–42). Gallier's natural deduction system $\mathcal{N}_i$ labels assumptions in contexts and restricts ($\bot$-elim) to conclusions different from $\bot$, and his cut-free set-antecedent system $\mathcal{GK}_i$ repeats the principal formula in left rules and uses the two-formula left conjunction rule.
