# Kreisel's theorem on provably total functions

Peano arithmetic and [Heyting arithmetic](heyting-arithmetic.md) have the same provably total recursive functions: for a primitive recursive
$t_f$, $\mathrm{PA} \vdash \forall x\, \exists y\, t_f(x, y) = 0$ exactly when $\mathrm{HA} \vdash \forall x\, \exists y\, t_f(x, y) = 0$. The same holds for every sentence $\forall x\, \exists y\, R(x, y)$
with $R$ primitive recursive, and in particular, taking $R$ to be $\bot$, the consistency of HA is equivalent to that of PA.

Here $\mathrm{PA}$ and $\mathrm{HA}$ denote Peano and Heyting arithmetic with the same primitive
recursive function symbols and defining equations. The variables $x$ and $y$ range over natural
numbers, $t_f$ is the test for an algorithm computing the recursive function $f$, and a primitive
recursive predicate is written as a zero test for a primitive recursive function. The symbol $\bot$
denotes falsity.

## Depends on

- [Heyting arithmetic](heyting-arithmetic.md)
- [Peano arithmetic](../../first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)
- [Provability from a set of formulas](../../first-order-logic/first-order-natural-deduction/provable.md)
- [Provably total functions of Peano arithmetic](../../../ComputerScience/type-systems-and-lambda-calculi/system-t/provably-total-functions-of-peano-arithmetic.md)

## Proof depends on

- [Intuitionistic natural deduction with equality](iderivable.md)
- [Classical natural deduction](../../first-order-logic/first-order-natural-deduction/derivable.md)
- [Primitive recursive presentations](represents.md)
- [Decidability of equality in Heyting arithmetic](basic-properties/decidable-equality-in-heyting-arithmetic.md)
- [Markov's rule for closed formulas in Heyting arithmetic](basic-properties/markov-s-rule-for-closed-formulas-in-heyting-arithmetic.md)
- [Gödel–Gentzen negative translation of first-order formulas](../goedel-gentzen-negative-translation/goedel-gentzen-translation.md)
- [Gödel–Gentzen negative translation for first-order theories](../goedel-gentzen-negative-translation/goedel-gentzen-translation-for-first-order-theories.md)

## Expansion

Two proof prerequisites remain:

- **Soundness of Friedman's $A$-translation for HA.** Let $A$ and $B$ be HA formulas, possibly
  with free variables in common. The translation $B \mapsto B^A$ sends $\bot$ to $A$ and each
  equation $s=t$ between terms to $(s=t) \vee A$. It commutes with $\wedge$, $\vee$, $\to$,
  $\forall$ and $\exists$, renaming bound variables to avoid capturing free variables of $A$.
  If $\mathrm{HA} \vdash B$, then $\mathrm{HA} \vdash B^A$.
- **Markov's rule with parameters for HA.** Let $\vec x$ be a finite tuple of distinct number
  variables, $y$ another number variable and $R(\vec x,y)$ a primitive recursive predicate.
  Write $\neg C$ for $C \to \bot$ for any formula $C$.
  If $\mathrm{HA} \vdash \forall \vec x\, \neg\neg \exists y\, R(\vec x,y)$,
  then $\mathrm{HA} \vdash \forall \vec x\, \exists y\, R(\vec x,y)$.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Theorem 11.4.2 (Kreisel, 1958) with its proof, the remark after it, and Corollary 11.4.3.
- J. Avigad and S. Feferman, "Gödel's functional (“Dialectica”) interpretation", in S. R. Buss (ed.), *Handbook of Proof Theory*, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 337–405, <https://doi.org/10.1016/S0049-237X(98)80020-7>: Theorem 2.1.1, Corollary 2.1.2 and its proof 2.1.3 (the negative translation of PA derivations into HA).
