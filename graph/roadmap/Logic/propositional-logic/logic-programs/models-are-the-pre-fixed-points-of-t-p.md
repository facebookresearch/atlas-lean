# Models are the pre-fixed points of the immediate-consequence operator

Let $P$ be a [finite ground normal logic program](normal-logic-program.md), a finite set of rules $a \leftarrow b_1, \dots, b_m, \mathrm{not}\ c_1, \dots, \mathrm{not}\ c_n$ over a set of atoms, and let an interpretation be any set $I$ of atoms. The body of such a rule is true in $I$ if $b_1, \dots, b_m \in I$ and $c_1, \dots, c_n \notin I$; $I$ is a [model](models-of-a-normal-logic-program.md) of $P$ if it contains the head of every rule of $P$ whose body is true in $I$; and the [immediate-consequence operator](immediate-consequence-operator-of-a-normal-program.md) maps $I$ to the set $T_P(I)$ of the heads of the rules of $P$ whose body is true in $I$. Then $I$ is a model of $P$ if and only if $T_P(I) \subseteq I$.

**Proof.** Both sides say that the head of every rule whose body is true in $I$ belongs to $I$.

## Remarks

In the source (Hitzler, Definitions 2.1 and 2.4 and Proposition 2.5), a normal logic program is a finite set of universally quantified clauses $A \leftarrow A_1, \dots, A_n, \neg B_1, \dots, \neg B_m$ over a first-order language, an interpretation is a subset of its Herbrand base, $T_P(I)$ is the set of ground atoms $A$ for which some ground instance $A \leftarrow \mathit{body}$ of a clause of $P$ has $I \models \mathit{body}$, and the models of $P$ are exactly the pre-fixed points of $T_P$. A finite ground program is the case without variables, in which the ground instances are the rules themselves.

## Sources

- P. Hitzler, *Operator-based semantics for logic programs*, lecture notes, TU Dresden, winter semester 2004/05, <https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf>, Definitions 2.1 and 2.4 and Proposition 2.5.
