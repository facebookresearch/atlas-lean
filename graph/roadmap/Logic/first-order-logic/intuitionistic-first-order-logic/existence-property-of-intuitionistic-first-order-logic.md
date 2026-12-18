# Existence property of intuitionistic first-order logic

Let $\varphi$ be a formula and $x$ a variable, as in [natural deduction for IQC](natural-deduction-for-intuitionistic-first-order-logic.md). If $\vdash \exists x\, \varphi$ in natural deduction for IQC, that is, $\exists x\, \varphi$ is derivable from the empty context, then there is a term $t$ such that $\vdash \varphi[x := t]$.

## Remarks

The page reads $\vdash$ as derivability in natural deduction: Sørensen and Urzyczyn write Corollary 9.3.2 with $\vdash$ and no named proof system (p. 147), and Theorem 9.3.6 says that natural deduction, the sequent calculus and a Hilbert-style system derive the same $\Gamma \vdash \varphi$ (p. 149).

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

- [Intuitionistic first-order sequent calculus with set antecedents](intuitionistic-sequent-calculus-with-set-antecedents.md)
- [Cut-free proofs in the intuitionistic first-order sequent calculus](cut-free-proofs-in-the-intuitionistic-sequent-calculus.md)
- [Natural deduction and the cut-free intuitionistic sequent calculus derive the same sequents](natural-deduction-and-cut-free-sequent-calculus-equivalence.md)
- [Cut-free proofs of an existential formula without assumptions end with the existential right rule](cut-free-proofs-of-existential-formulas-end-with-exists-right.md)

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998, with their page numbers: Section 9.3, pp. 147–149 (Corollary 9.3.2, the existence property, and its proof on p. 148, which observes that the last rule of a cut-free proof of $\vdash \exists x\, \varphi$ must be (∃R); Theorem 9.3.6, the equivalence of the proof systems).
