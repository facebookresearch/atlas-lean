# Supported models are the fixed points of the immediate-consequence operator

Let $P$ be a [finite ground normal logic program](normal-logic-program.md) over a set of atoms: a finite set of rules, each with a head atom and finite sets of positive and of negated body atoms. An interpretation $I$ is any set of atoms, and the body of a rule holds in $I$ when all its positive body atoms are in $I$ and none of its negated body atoms is. The [immediate-consequence operator](immediate-consequence-operator-of-a-normal-program.md) maps $I$ to $T_P(I)$, the set of heads of the rules of $P$ whose bodies hold in $I$. $I$ is a model of $P$ when the head of every rule of $P$ whose body holds in $I$ is in $I$; $I$ is [supported](supported-models.md) by $P$ when every atom of $I$ is the head of some rule of $P$ whose body holds in $I$; and a supported model of $P$ is a model of $P$ supported by $P$. Let $I$ be an interpretation.

1. $I$ is [supported](supported-models.md) by $P$ if and only if $I \subseteq T_P(I)$.
2. $I$ is a supported model of $P$ if and only if $T_P(I) = I$.

## Sources

- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, winter semester 2004/05, <https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf>, Proposition 2.19 and its proof.
