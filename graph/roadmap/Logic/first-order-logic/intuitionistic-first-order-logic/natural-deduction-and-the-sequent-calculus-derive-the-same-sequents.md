# Natural deduction and the intuitionistic sequent calculus derive the same sequents

For every finite set $\Gamma$ of formulas and every formula $\varphi$, possibly with free variables, $\Gamma \vdash \varphi$ in [natural deduction for IQC](natural-deduction-for-intuitionistic-first-order-logic.md) if and only if $\Gamma \vdash_L \varphi$, that is, the sequent $\Gamma \Rightarrow \varphi$ has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md) in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md).

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)
- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Proof depends on

- [Weakening in natural deduction for intuitionistic first-order logic](weakening-in-natural-deduction-for-iqc.md)

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006, doi:10.1016/S0049-237X(06)X8001-1 (not read; unverified)); read in the lecture notes dated May 1998, <https://port70.net/%7Ensz/articles/other/sorensen_urzyczyn_curry_howard_lecture_1999.pdf>, whose page numbers are used: Section 9.3, p. 149 (Theorem 9.3.6: natural deduction, the sequent calculus and a Hilbert-style system derive the same $\Gamma \vdash \varphi$, whose proof the source omits), with the notation $\vdash_L$ of Definition 7.2.1, p. 109, carried over to first-order logic on p. 146.

## Expansion

Closure of natural deduction for IQC under weakening ([Weakening in natural deduction for intuitionistic first-order logic](weakening-in-natural-deduction-for-iqc.md), via [Substitution in natural deduction for intuitionistic first-order logic](substitution-in-natural-deduction-for-iqc.md)) is linked under `## Proof depends on`. This page becomes ready once the remaining sequent-calculus proof prerequisites are stated for these exact rules, each backed by a settling source or a checked Lean proof:

- equivalence of [natural deduction for IQC](natural-deduction-for-intuitionistic-first-order-logic.md) with the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md) with (Cut), $\Gamma \vdash \varphi$ if and only if $\Gamma \vdash^+_L \varphi$: Sørensen and Urzyczyn state and prove only the propositional case (Proposition 7.2.2, pp. 110–112), while Gallier's first-order translations (Sections 5–7 of the 2012 author copy of *Constructive Logics, Part I*) use multiset antecedents with explicit contraction and a two-formula left conjunction rule;
- cut elimination for the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md): every sequent with a proof has a cut-free proof (Sørensen and Urzyczyn Theorem 9.3.1, p. 147, stated without proof; the propositional case is Theorem 7.3.1, Section 7.3, p. 113, proved in Section 7.6, Theorem 7.6.6, p. 124), together with either a settling source proving the structural lemmas and cut admissibility directly for this presentation (arbitrary-formula axioms, finite-set antecedents, projection left conjunction, non-retaining left rules) or a sourced transfer to a presentation whose cut elimination is proved. Leads: the node [cut elimination for the intuitionistic sequent calculus LJ](../../proof-theory/cut-elimination-for-the-intuitionistic-sequent-calculus.md) (contexts as lists or multisets with structural rules), B. van den Berg's *Proof Theory* lecture notes (Chapter 13, Section 2, atomic initial sequents and two-formula left conjunction), F. Pfenning's *Structural Cut Elimination: I* (multiset antecedents retaining the principal formula in left rules, with primitive $\top$ and $\neg$), and A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory* (not read; unverified).
