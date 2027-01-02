# Propositional Hilbert-type calculi and their theorems

A propositional Hilbert-type calculus is given by finitely many axioms and finitely many rules, and its theorems are the formulas obtained from substitution instances of the axioms by substitution instances of the rules.

**Setting.** A *propositional language* $L$ consists of a countably infinite set of variables and finitely many connectives, each with a finite arity; connectives of arity $0$ are allowed and are called *constants*. Formulas over $L$ are built from variables by the connectives. A *substitution* over $L$ is a function $\sigma$ from variables to formulas over $L$; $A\sigma$ is the formula obtained from $A$ by replacing every occurrence of every variable $X$ by $\sigma(X)$ at the same time.

**Definition.** A **propositional Hilbert-type calculus** $C$ over $L$ consists of a finite set of formulas over $L$, its *axioms*, and a finite set of *rules* $A_1,\dots,A_n/B$ with $n\ge1$, where $A_1,\dots,A_n,B$ are formulas over $L$. The set $\mathrm{Thm}(C)$ of its **theorems** is the least set of formulas over $L$ such that, for every substitution $\sigma$ over $L$:

1. $A\sigma\in\mathrm{Thm}(C)$ for every axiom $A$ of $C$;
2. if $A_1,\dots,A_n/B$ is a rule of $C$ and $A_1\sigma,\dots,A_n\sigma\in\mathrm{Thm}(C)$, then $B\sigma\in\mathrm{Thm}(C)$.

The same substitution is applied to the premises and to the conclusion of a rule. The set $\mathrm{Thm}(C)$ is closed under substitution: if $A\in\mathrm{Thm}(C)$ and $\tau$ is a substitution over $L$, then $A\tau\in\mathrm{Thm}(C)$.

If $L'$ is a language that contains $L$, the axioms and rules of $C$ also define a calculus over $L'$. Its theorems may contain the additional connectives, because substitutions over $L'$ are used.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Closure under substitution is an induction on the generation of $A$. For formulas over $L$, $(B\sigma)\tau=B\rho$ with $\rho(X)=\sigma(X)\tau$. So applying $\tau$ to an instance of an axiom or of a rule gives another instance of the same axiom or rule.

## Sources

- M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional Logics", in A. Avron, N. Dershowitz and A. Rabinovich (eds.), *Pillars of Computer Science*, Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129, <https://doi.org/10.1007/978-3-540-78127-1_7>, Definitions 2 and 4 of arXiv:1908.01200v1 (not read; unverified): propositional languages, calculi and their theorems.
