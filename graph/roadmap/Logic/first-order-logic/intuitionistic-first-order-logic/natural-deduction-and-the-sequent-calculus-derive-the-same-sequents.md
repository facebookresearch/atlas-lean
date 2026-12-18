# Natural deduction and the intuitionistic sequent calculus derive the same sequents

For every finite set $\Gamma$ of formulas and every formula $\varphi$, possibly with free variables, $\Gamma \vdash \varphi$ in [natural deduction for IQC](natural-deduction-for-intuitionistic-first-order-logic.md) if and only if $\Gamma \vdash_L \varphi$, that is, the sequent $\Gamma \Rightarrow \varphi$ has a [cut-free proof](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md) in the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md).

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)
- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998, with their page numbers: Section 9.3, p. 149 (Theorem 9.3.6: natural deduction, the sequent calculus and a Hilbert-style system derive the same $\Gamma \vdash \varphi$, whose proof the source omits), with the notation $\vdash_L$ of Definition 7.2.1, p. 109, carried over to first-order logic on p. 146.

## Expansion

This page becomes ready once its proof prerequisites are stated, neither of which the notes prove for first-order logic:

- closure of natural deduction for IQC under weakening, from $\Gamma \vdash \varphi$ to $\Gamma, \psi \vdash \varphi$, which the printed proof of the propositional equivalence with (Cut) uses for the left rules of the sequent calculus (Proposition 7.2.2, pp. 110–112); the notes state and prove weakening for propositional natural deduction only (Lemma 2.2.7, p. 28);
- cut elimination for the [intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md): every sequent with a proof has a cut-free proof (Theorem 9.3.1, p. 147, stated without proof; the notes prove the propositional case in Section 7.6). Leads: the node [cut elimination for the intuitionistic sequent calculus LJ](../../proof-theory/cut-elimination-for-the-intuitionistic-sequent-calculus.md), which leaves to its expansion a presentation of LJ with contexts as lists or multisets and the structural rules they need, so that a transfer to sets as antecedents without structural rules is needed; and A. S. Troelstra and H. Schwichtenberg, *Basic Proof Theory*, on natural deduction, sequent calculi and cut elimination, not read for this page.
