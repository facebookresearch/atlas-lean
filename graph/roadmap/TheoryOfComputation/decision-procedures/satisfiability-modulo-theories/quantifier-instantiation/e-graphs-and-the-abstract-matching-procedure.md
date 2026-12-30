# E-graphs, E-matching and the abstract matching procedure

Fix a set of function symbols with arities; symbols of arity $0$ are constants, and ground terms are the terms without variables. An *E-graph* $(E, T)$ consists of a finite set $E$ of equations between ground terms and a finite set $T$ of ground terms, closed under subterms, that contains both sides of every equation of $E$. The terms in $T$ are the *represented* terms. For $t, t' \in T$ write $t \sim t'$ if $E \models t = t'$; this is the [congruence closure](../congruence-closure-decides-conjunctions-of.md) of $E$ on $T$. Let $\mathrm{class}(t) = \{t' \in T : t' \sim t\}$, and let $\mathrm{find}(t)$ be a chosen element of $\mathrm{class}(t)$ that depends on the class only.

A *pattern* is a term, possibly with variables, and a *substitution* is a finite partial map from variables to ground terms. A substitution $\beta$ that is defined on all variables of a pattern $p$ *E-matches* $p$ with $t \in T$ if $E \models \beta(p) = t$. *E-matching* is the task of finding, up to $E$-equality of the values, the substitutions of the variables of $p$ that E-match $p$ with $t$. In quantifier instantiation the instance $\beta(F)$ of a formula $\forall \vec x\, F$ with pattern $p$ is considered relevant if $\beta$ E-matches $p$ with some represented term.

The *abstract matching procedure* computes, for a pattern $p$, a term $t \in T$ and a finite set $S$ of substitutions with values in $T$, a set $\mathrm{match}(p, t, S)$ of substitutions with values in $T$:

- for a variable $x$, $\mathrm{match}(x, t, S)$ consists of the $\beta \cup \{x \mapsto t\}$ for the $\beta \in S$ that are not defined at $x$, and of the $\beta \in S$ that are defined at $x$ and satisfy $\mathrm{find}(\beta(x)) = \mathrm{find}(t)$;
- for a pattern $f(p_1, \dots, p_n)$ with $n \ge 0$,

    $$
    \mathrm{match}(f(p_1, \dots, p_n), t, S) = \bigcup_{\substack{f(t_1, \dots, t_n) \in \mathrm{class}(t)}} \mathrm{match}(p_n, t_n, \dots\, \mathrm{match}(p_1, t_1, S) \dots) .
    $$

For a constant $c$ this is $S$ if $c \in \mathrm{class}(t)$, and $\emptyset$ otherwise. The procedure is started with the set $\{\emptyset\}$ that contains only the empty substitution. As $\mathrm{match}$ only extends members of its third argument, $\mathrm{match}(p, t, \emptyset) = \emptyset$.

## Depends on

- [Congruence closure decides conjunctions of ground equalities](../congruence-closure-decides-conjunctions-of.md)
- [Equational consequence and E-algebras](../../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md), for $E \models s = t$

## Expansion

A good expansion first compares the definitions with Section 2 of the paper of de Moura and Bjørner, which starts the procedure from $\emptyset$ instead of $\{\emptyset\}$.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 2 and Section 2.1 with Figure 1 (not read; unverified), for E-graphs, patterns, E-matching and the procedure.

The start from $\{\emptyset\}$, and the set $T$ as a separate datum, are defined here.
