# Monadic second-order logic on relational structures

A relational vocabulary $\sigma$ assigns an arity $r\geq 0$ to each relation name $R$. A $\sigma$-structure consists of a universe $A$ and, for each such $R$, a relation $R^A\subseteq A^r$.

In monadic second-order logic (MSO) over $\sigma$, individual variables range over elements of $A$, and set variables range over subsets of $A$. Besides equality and the predicates $R(x_1,\ldots,x_r)$, one can test membership $x\in X$. Formulas use Boolean connectives and can quantify over either sort of variable. The first-order fragment uses only individual variables.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, [*String-to-String Interpretations With Polynomial-Size Output*](https://doi.org/10.4230/LIPIcs.ICALP.2019.106), ICALP 2019, §2.1, p. 106:3, “Relational vocabularies and logic”.
