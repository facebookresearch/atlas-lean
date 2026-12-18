# Cut elimination for the intuitionistic first-order sequent calculus with set antecedents

For every finite set $\Gamma$ of formulas and every formula $\varphi$ in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md), if $\Gamma \vdash^+_L \varphi$, then $\Gamma \vdash_L \varphi$, that is, the sequent $\Gamma \Rightarrow \varphi$ has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md).

## Depends on

- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Proof depends on

- [Admissibility of cut in the cut-free intuitionistic first-order sequent calculus](admissibility-of-cut-in-intuitionistic-sequent-calculus.md)

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006, doi:10.1016/S0049-237X(06)X8001-1 (not read; unverified)); read in the lecture notes dated May 1998, <https://port70.net/%7Ensz/articles/other/sorensen_urzyczyn_curry_howard_lecture_1999.pdf>, whose page numbers are used: Section 9.3, Theorem 9.3.1 (p. 147, stated without proof; the propositional case is Theorem 7.3.1, Section 7.3, p. 113, proved in Section 7.6, Theorem 7.6.6, p. 124).
- F. Pfenning, "Structural Cut Elimination: I. Intuitionistic and Classical Logic", *Information and Computation* 157(1–2) (2000), 84–141, doi:10.1006/inco.1999.2832, <https://www.cs.cmu.edu/~fp/papers/ic00.pdf> (published article copy with journal pagination): Appendix B.1, Theorem 8 (pp. 134–136). Pfenning's calculus `G3+` uses multiset antecedents, repeats the principal formula in the premises of left rules, and includes primitive $\top$ and $\neg$; here antecedents are finite sets and the language has only $\bot, \wedge, \vee, \to, \forall, \exists$.
- B. van den Berg, *Proof Theory*, University of Amsterdam lecture notes, 2018, Chapter 13, <https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Proof_Theory_2018/handout_9.pdf>: Section 2, Theorem 2.4 (p. 4, stated for the set-antecedent intuitionistic first-order sequent calculus with atomic initial sequents and the two-formula left conjunction rule).
