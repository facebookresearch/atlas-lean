# Deterministic bi-tag systems and polynomial-time universality

A Neary–Woods bi-tag system is a deterministic rewriting system over disjoint alphabets $A$ and $E$ with productions $P(a) = a$ and $P(e, a) \in A E \cup A A E$ (halting on $e_h \in E$), simulating single-tape Turing machines in $O(t^3)$ time.

**Definition (Neary–Woods, Definition 1).** A *bi-tag system* is a tuple $B = (A, E, e_h, P)$ where:

- $A$ and $E$ are disjoint finite nonempty alphabets;
- $e_h \in E$ is the designated halting symbol;
- $P$ is a deterministic partial production map defined on $A \cup ((E \setminus \{e_h\}) \times A)$ and undefined on $\{e_h\} \times A$, assigning:
  1. $P(a) = a$ for every $a \in A$ (deleting the leading symbol $a$ and appending $a$ at the right end);
  2. $P(e, a) \in A E \cup A A E$ for every $e \in E \setminus \{e_h\}$ and $a \in A$ (deleting the leading pair $e a$ and appending a word of the form $a' e'$ or $a' a'' e'$ with $a', a'' \in A$ and $e' \in E$).

A *configuration* (dataword) of $B$ is a finite word $W \in A^* (A E \cup E A) A^*$ (containing exactly one symbol from $E$ and at least one symbol from $A$). At each step:

- if $W = a W'$ with $a \in A$, then $W$ rewrites to $W' a$;
- if $W = e a W'$ with $e \in E \setminus \{e_h\}$ and $a \in A$, then $W$ rewrites to $W' P(e, a)$;
- if $W = e_h a W'$, the system halts.

Neary and Woods proved that deterministic bi-tag systems simulate arbitrary deterministic single-tape Turing machines running in time $t$ in time $O(t^3)$ and space $O(t)$ (via clockwise Turing machines), while their single-symbol rotation rule $P(a) = a$ and length-$2$ context-sensitive rule $P(e, a) \in A E \cup A A E$ allow compact direct interpretation by small universal Turing machines.

## Depends on

- [Tag systems and cyclic tag systems](../../ram-and-alternative-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Woods–Neary polynomial-time simulation of Turing machines by 2-tag systems](woods-neary-polynomial-time-two-tag-simulation.md)

## Proof depends on

- [Woods–Neary polynomial-time simulation of Turing machines by 2-tag systems](woods-neary-polynomial-time-two-tag-simulation.md)

## Sources

- T. Neary and D. Woods, "Four small universal Turing machines", *Fundamenta Informaticae* 91(1):123–144, 2009, [doi:10.3233/FI-2009-0036](https://doi.org/10.3233/FI-2009-0036) (Section 2, Definitions 2.2–2.3 and Theorem 2.1: bi-tag systems simulate Turing machines in time $O(t^3)$).
- D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, [doi:10.1016/j.tcs.2008.09.051](https://doi.org/10.1016/j.tcs.2008.09.051) (Section 2: bi-tag systems).
