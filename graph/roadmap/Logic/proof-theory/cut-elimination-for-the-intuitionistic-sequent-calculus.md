# Cut elimination for the intuitionistic sequent calculus LJ

This node covers Gentzen's sequent calculus LJ for intuitionistic first-order logic and its cut
elimination theorem (Hauptsatz).

LJ is the special case of the classical sequent calculus LK in which every succedent contains at
most one formula. The main result: for a first-order language whose symbols have decidable
equality, every sequent $\Gamma \Rightarrow \Delta$, with $\Delta$ empty or a single formula, that
is derivable in LJ has a derivation of the same sequent in LJ that uses no instance of the cut rule.
Every connective and both quantifiers are in scope, with the eigenvariable (freshness) conditions of
the quantifier rules; no bound on the size of the cut-free derivation is part of the statement.

## Depends on

None.

## Proof depends on

- [Deleting an LJ cut against an initial sequent](lj-cut-against-an-initial-sequent.md)

## Expansion

The related page on cut-free proofs treats a presentation with set contexts and exactly one conclusion, which cannot represent a sequent $\Gamma \Rightarrow$ with empty succedent. Cut-free derivations for lists with at most one conclusion remain to be defined here. The initial-sequent lemma handles the case where a premise of the displayed cut rule is an initial sequent. A complete expansion still needs one fixed presentation of first-order LJ, including its structural rules and quantifier freshness conditions; general cut admissibility; cut elimination for both empty and singleton succedents; and the subformula property as a corollary.

## Related topics

- [Cut-free proofs in the intuitionistic first-order sequent calculus](../first-order-logic/intuitionistic-first-order-logic/cut-free-proofs-in-the-intuitionistic-sequent-calculus.md): a presentation with set contexts and exactly one conclusion.

## Sources

- J. von Plato, *The development of proof theory*, Stanford Encyclopedia of Philosophy,
  substantive revision 13 October 2014, section on natural deduction and sequent calculus.
  <https://plato.stanford.edu/entries/proof-theory-development/>
