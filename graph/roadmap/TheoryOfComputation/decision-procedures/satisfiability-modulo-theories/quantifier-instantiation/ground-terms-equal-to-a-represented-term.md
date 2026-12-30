# Ground terms that are equal to a represented term of an E-graph

Let $(E, T)$ be an [E-graph](e-graphs-and-the-abstract-matching-procedure.md), and let $s = f(s_1, \dots, s_n)$, $n \ge 0$, be any ground term, represented or not. For $t \in T$ the following are equivalent:

1. $E \models s = t$;
2. there is a term $f(t_1, \dots, t_n) \in \mathrm{class}(t)$ with $E \models s_i = t_i$ for $1 \le i \le n$.

In particular every ground term that is $E$-equal to a represented term has a represented term with the same head symbol in the same class, and its arguments are $E$-equal to represented terms as well.

## Depends on

- [E-graphs, E-matching and the abstract matching procedure](e-graphs-and-the-abstract-matching-procedure.md)

## Proof depends on

- [Equational consequence and E-algebras](../../../../Logic/first-order-logic/equational-logic/equational-consequence-and-e-algebras.md)

## Expansion

A good expansion constructs a model of $E$ whose elements are the classes of represented terms together with formal terms over them, in which two ground terms have the same value exactly if they are $E$-equal.

## Sources

- ATLAS, [Congruence closure decides conjunctions of ground equalities](../congruence-closure-decides-conjunctions-of.md), for the congruence closure only. The main result is derived here.
