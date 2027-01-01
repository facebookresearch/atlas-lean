# E-graph

Fix a set of function symbols with arities; symbols of arity $0$ are constants, and ground terms are the terms without variables. For a set $E$ of equations between ground terms, write $E\models s=t$ if the equation $s=t$ holds in every structure for these symbols in which all equations of $E$ hold.

An *E-graph* $(E,T)$ consists of a finite set $E$ of equations between ground terms and a finite set $T$ of ground terms, closed under subterms, that contains both sides of every equation of $E$. The terms in $T$ are the *represented* terms. For $t,t'\in T$ write

$$
t\sim t'\quad\Longleftrightarrow\quad E\models t=t'.
$$

This is an equivalence relation on $T$. It is the congruence closure of $E$ on $T$, in the following sense. Consider the equivalence relations $R$ on $T$ with these two properties:

- $(s,t)\in R$ for every equation $s=t$ in $E$;
- if two terms $f(s_1,\dots,s_n)$ and $f(t_1,\dots,t_n)$ with $n\ge1$ are both in $T$ and $(s_i,t_i)\in R$ for all $i$, then $(f(s_1,\dots,s_n),f(t_1,\dots,t_n))\in R$.

There is a least such relation $R$, and it is $\sim$. The arguments $s_i$ and $t_i$ are in $T$, since $T$ is closed under subterms.

For $t\in T$ let $\mathrm{class}(t)=\{t'\in T:t'\sim t\}$, and let $\mathrm{find}(t)$ be a chosen element of $\mathrm{class}(t)$ that depends on the class only. So $t\sim t'$ if and only if $\mathrm{find}(t)=\mathrm{find}(t')$.

## Depends on

- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Equational consequence and E-algebras](../../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md), for $E\models s=t$

## Proof depends on

- [Congruence closure decides conjunctions of ground equalities](../congruence-closure-decides-conjunctions-of.md), for the description of $\sim$ as a congruence closure

## Expansion

First compare the definition with Section 2 of the cited paper, in particular whether the represented terms are a separate datum there.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 2 (not read; unverified), for E-graphs and the functions class and find.

The set $T$ as a separate datum is a choice made here.
