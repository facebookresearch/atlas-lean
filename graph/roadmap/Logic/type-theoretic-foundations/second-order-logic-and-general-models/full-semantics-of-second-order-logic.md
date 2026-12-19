# Full semantics of second-order logic

Let $L$ be a vocabulary and $\mathfrak M$ an $L$-structure in the sense of first-order logic, with a nonempty domain $M$. An *assignment* $s$ sends each individual variable to an element of $M$, each $n$-ary relation variable to a subset of $M^n$, and each $n$-ary function variable to a function $M^n \to M$; $s(P/X)$, $s(a/x)$ and $s(f/F)$ denote $s$ changed at one variable. The value of a term under $s$ is defined as in first-order logic, with $F(t_1, \ldots, t_n)$ evaluated by $s(F)$. Satisfaction $\mathfrak M \models_s \varphi$ of a [second-order formula](second-order-formulas.md) is defined by the first-order clauses together with:

- $\mathfrak M \models_s X(t_1, \ldots, t_n)$ if and only if the tuple of values of $t_1, \ldots, t_n$ under $s$ belongs to $s(X)$;
- $\mathfrak M \models_s \exists X\,\varphi$, for $X$ of arity $n$, if and only if $\mathfrak M \models_{s(P/X)} \varphi$ for some $P \subseteq M^n$;
- $\mathfrak M \models_s \exists F\,\varphi$, for $F$ of arity $n$, if and only if $\mathfrak M \models_{s(f/F)} \varphi$ for some function $f \colon M^n \to M$;

and dually for the universal second-order quantifiers. A sentence $\varphi$ is true in $\mathfrak M$, $\mathfrak M \models \varphi$, if $\mathfrak M \models_s \varphi$ for all (equivalently, some) assignments $s$. A formula is *valid* if it is satisfied in every structure under every assignment, and two formulas are logically equivalent if their biconditional is valid.

## Depends on

- [Formulas of second-order logic](second-order-formulas.md)

## Sources

- J. Väänänen, *Second-order and Higher-order Logic*, Stanford Encyclopedia of Philosophy, substantive revision 31 August 2024, <https://plato.stanford.edu/entries/logic-higher-order/>, §3 "The Semantics of Second-Order Logic": L-structures, assignments, Definition 2 (the truth definition) and the definitions of truth of a sentence, validity and logical equivalence that follow it.
