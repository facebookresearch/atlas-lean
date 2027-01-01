# Pattern and E-matching

Let $(E,T)$ be an [E-graph](e-graph.md). A *pattern* is a term over the same function symbols, possibly with variables. A *substitution* is a finite partial map $\beta$ from variables to ground terms. If $\beta$ is defined on all variables of a pattern $p$, then $\beta(p)$ is the ground term that results from $p$ when each variable $x$ is replaced by $\beta(x)$.

A substitution $\beta$ that is defined on all variables of $p$ *E-matches* $p$ with a represented term $t\in T$ if

$$
E\models\beta(p)=t .
$$

The term $\beta(p)$ and the values of $\beta$ need not be represented. Two substitutions $\beta,\gamma$ with the same domain are *equal up to $E$* if $E\models\beta(x)=\gamma(x)$ for all $x$ in the domain. If $\beta$ E-matches $p$ with $t$, then so does every substitution that is equal to it up to $E$. *E-matching* is the task of finding, up to this equality, the substitutions with domain the variables of $p$ that E-match $p$ with $t$.

In quantifier instantiation let $\forall\vec x\,F$ be a formula with a pattern $p$ whose variables are among $\vec x$, and let $\beta$ be a substitution that is defined on all variables in $\vec x$. The *instance* $\beta(F)$ results from $F$ when each free occurrence of a variable $x$ in $\vec x$ is replaced by $\beta(x)$; other free variables of $F$ stay. It is considered relevant if $\beta$ E-matches $p$ with some represented term. E-matching itself gives values for the variables of $p$ only, so it assigns every quantified variable only if all of them occur in $p$.

## Depends on

- [E-graph](e-graph.md)
- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Equational consequence and E-algebras](../../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md), for $E\models s=t$

## Proof depends on

- [Equational consequence and E-algebras](../../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md), for the invariance under equality up to $E$

## Expansion

First compare the definitions with Section 2 of the cited paper, in particular the values that a substitution may have and the equality up to $E$.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 2 (not read; unverified), for patterns and E-matching.
