# Intuitionistic first-order sequent calculus with set antecedents

Formulas, terms and the substitution $\varphi[x := t]$ are those of [natural deduction for IQC](natural-deduction-for-intuitionistic-first-order-logic.md): formulas over a first-order signature $L$ without equality, built from $\bot$ and the atomic formulas with $\to$, $\wedge$, $\vee$, $\forall x$ and $\exists x$, and identified up to renaming of bound variables. A sequent $\Gamma \Rightarrow \varphi$ consists of a set $\Gamma$ of formulas, its antecedent, and a single formula $\varphi$; the page assumes that $\Gamma$ is finite. $\Gamma, \varphi$ is $\Gamma \cup \{\varphi\}$, and $\Gamma$ may already contain $\varphi$. The intuitionistic sequent calculus has the following axiom and rules, for all finite sets $\Gamma$, formulas $\varphi$, $\psi$, $\sigma$, variables $x$ and terms $t$; there are no weakening, contraction or exchange rules.

1. (Axiom) $\Gamma, \varphi \Rightarrow \varphi$;
2. (L∧) from $\Gamma, \varphi \Rightarrow \sigma$ infer $\Gamma, \varphi \wedge \psi \Rightarrow \sigma$, and from $\Gamma, \psi \Rightarrow \sigma$ infer $\Gamma, \varphi \wedge \psi \Rightarrow \sigma$;
3. (R∧) from $\Gamma \Rightarrow \varphi$ and $\Gamma \Rightarrow \psi$ infer $\Gamma \Rightarrow \varphi \wedge \psi$;
4. (L∨) from $\Gamma, \varphi \Rightarrow \sigma$ and $\Gamma, \psi \Rightarrow \sigma$ infer $\Gamma, \varphi \vee \psi \Rightarrow \sigma$;
5. (R∨) from $\Gamma \Rightarrow \varphi$ infer $\Gamma \Rightarrow \varphi \vee \psi$, and from $\Gamma \Rightarrow \psi$ infer $\Gamma \Rightarrow \varphi \vee \psi$;
6. (L→) from $\Gamma \Rightarrow \varphi$ and $\Gamma, \psi \Rightarrow \sigma$ infer $\Gamma, \varphi \to \psi \Rightarrow \sigma$;
7. (R→) from $\Gamma, \varphi \Rightarrow \psi$ infer $\Gamma \Rightarrow \varphi \to \psi$;
8. (L⊥) $\Gamma, \bot \Rightarrow \sigma$;
9. (∀L) from $\Gamma, \varphi[x := t] \Rightarrow \sigma$ infer $\Gamma, \forall x\, \varphi \Rightarrow \sigma$;
10. (∀R) from $\Gamma \Rightarrow \varphi$ infer $\Gamma \Rightarrow \forall x\, \varphi$, if $x$ is not free in any formula of $\Gamma$;
11. (∃L) from $\Gamma, \varphi \Rightarrow \sigma$ infer $\Gamma, \exists x\, \varphi \Rightarrow \sigma$, if $x$ is not free in $\sigma$ or in any formula of $\Gamma$;
12. (∃R) from $\Gamma \Rightarrow \varphi[x := t]$ infer $\Gamma \Rightarrow \exists x\, \varphi$;
13. (Cut) from $\Gamma \Rightarrow \varphi$ and $\Gamma, \varphi \Rightarrow \sigma$ infer $\Gamma \Rightarrow \sigma$.

A proof of a sequent $\Gamma \Rightarrow \varphi$ is a tree whose nodes are labelled by sequents, whose root is labelled $\Gamma \Rightarrow \varphi$, and in which the label of each node is obtained from the labels of its children by the axiom or one of the rules; the page assumes that proofs are finite trees. Write $\Gamma \vdash^+_L \varphi$ if the sequent $\Gamma \Rightarrow \varphi$ has a proof; the subscript $L$ names the sequent calculus, as in the source, not the signature.

## Remarks

The page adds that antecedents are finite and that proofs are finite trees. Sørensen and Urzyczyn define a sequent as a pair of sets of formulas and a proof as a tree labelled by sequents whose nodes match the rules (Definition 7.1.1, p. 106), and say that they use conventions similar to those of natural deduction (p. 107), whose contexts are finite sets of formulas and whose formal proofs are finite trees (Definition 2.2.4, p. 26).

## Depends on

- [Natural deduction for intuitionistic first-order logic](natural-deduction-for-intuitionistic-first-order-logic.md)

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998, with their page numbers: Section 7.1, pp. 106–108 (Definition 7.1.1, sequents and proofs; Warning 7.1.3, on the structural rules that sequents of sequences need and sequents of sets do not); Section 7.2, pp. 109–110 (Definition 7.2.1, the intuitionistic sequents, the axiom and the propositional rules); Section 9.3, p. 147 (the intuitionistic quantifier rules). The source writes $\Gamma \vdash \varphi$ for the sequent $\Gamma \Rightarrow \varphi$.
