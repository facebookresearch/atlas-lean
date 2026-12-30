# Abstract matching procedure

Let $(E,T)$ be an [E-graph](e-graph.md) with the functions $\mathrm{class}$ and $\mathrm{find}$. The *abstract matching procedure* computes, for a [pattern](pattern-and-e-matching.md) $p$, a represented term $t\in T$ and a finite set $S$ of substitutions with values in $T$, a finite set $\mathrm{match}(p,t,S)$ of substitutions with values in $T$. It is defined by recursion on $p$:

- for a variable $x$, $\mathrm{match}(x,t,S)$ consists of the $\beta\cup\{x\mapsto t\}$ for the $\beta\in S$ that are not defined at $x$, and of the $\beta\in S$ that are defined at $x$ and satisfy $\mathrm{find}(\beta(x))=\mathrm{find}(t)$;
- for a constant $c$, $\mathrm{match}(c,t,S)=S$ if $c\in\mathrm{class}(t)$, and $\mathrm{match}(c,t,S)=\emptyset$ otherwise;
- for a pattern $f(p_1,\dots,p_n)$ with $n\ge1$,

    $$
    \mathrm{match}(f(p_1,\dots,p_n),t,S)=\bigcup_{f(t_1,\dots,t_n)\in\mathrm{class}(t)}\mathrm{match}(p_n,t_n,\dots\,\mathrm{match}(p_1,t_1,S)\dots).
    $$

To E-match $p$ with $t$ the procedure is started with the set $\{\emptyset\}$ that contains only the empty substitution. Every member of $\mathrm{match}(p,t,S)$ extends a member of $S$, so $\mathrm{match}(p,t,\emptyset)=\emptyset$.

## Depends on

- [E-graph](e-graph.md)
- [Pattern and E-matching](pattern-and-e-matching.md), for patterns and substitutions

## Proof depends on

This page gives a definition; that the values are finite sets and that every member extends a member of $S$ follow by induction on the pattern.

## Expansion

First compare the definition with Section 2.1 and Figure 1 of the cited paper, which starts the procedure from $\emptyset$ instead of $\{\emptyset\}$.

## Sources

- L. de Moura and N. Bjørner, *Efficient E-matching for SMT solvers*, in Automated Deduction (CADE-21), LNCS 4603, Springer, 2007, 183–198, <https://leodemoura.github.io/files/ematching.pdf>, Section 2.1 with Figure 1 (not read; unverified), for the procedure.

The start from $\{\emptyset\}$ is defined here.
