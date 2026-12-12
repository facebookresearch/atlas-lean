# Neary–Woods small polynomial-time universal Turing machines

By simulating deterministic bi-tag systems instead of $2$-tag systems, Neary and Woods constructed strongly universal Turing machines in the classes $(15, 2)$, $(9, 3)$, $(6, 4)$, and $(5, 5)$ (the last with only $22$ transition rules), all running in polynomial time $O(t^6)$.

**Theorem (Neary–Woods).** Strongly universal deterministic single-tape Turing machines (with finitely initialized blank-background tapes and explicit halting transitions) exist in the state-symbol classes

$$
(15, 2),\qquad (9, 3),\qquad (6, 4),\qquad (5, 5),
$$

where the $(5, 5)$ machine improves on Rogozhin's $(5, 5)$ machine by one transition rule (using $22$ transition rules instead of $23$), and $(15, 2)$, $(9, 3)$, $(6, 4)$ strictly reduce the state counts for $2$-, $3$-, and $4$-symbol strongly universal machines below all prior $2$-tag simulators. Moreover, each machine simulates any deterministic single-tape Turing machine running in time $t$ in polynomial time $O(t^6)$.

Together with Rogozhin's $(4, 6)$ and $(2, 18)$ machines and Kudlek–Rogozhin's $(3, 9)$ machine, these form the classical upper boundary curve of smallest known strongly universal Turing machines: $(15, 2)$, $(9, 3)$, $(6, 4)$, $(5, 5)$, $(4, 6)$, $(3, 9)$, and $(2, 18)$.

**Proof sketch.** Each machine directly interprets a universal deterministic bi-tag system $B = (A, E, e_h, P)$ whose dataword in $A^*(AE \cup EA)A^*$ is encoded in unary on the right of the tape and whose production table is stored on the left. Because bi-tag systems rotate individual $A$-symbols unchanged ($P(a) = a$) and perform a table lookup only when the unique $E$-symbol reaches the front ($P(e, a) \in AE \cup AAE$, halting on $e_h$), the simulator eliminates the separate symbol-skipping states required by $2$-tag simulators, saving states across the $2$-, $3$-, and $4$-symbol machines while preserving polynomial simulation time $O(t^6)$.

## Depends on

- [Deterministic bi-tag systems and polynomial-time universality](../tag-and-counter-universality/bi-tag-systems-and-universality.md)
- [Rogozhin's small universal Turing machines](rogozhin-small-universal-turing-machines.md)

## Proof depends on

- [Deterministic bi-tag systems and polynomial-time universality](../tag-and-counter-universality/bi-tag-systems-and-universality.md)
- [State-symbol complexity and strong, semi-weak, and weak universality](state-symbol-complexity-of-universal-turing-machines.md)

## Sources

- T. Neary and D. Woods, "Four small universal Turing machines", *Fundamenta Informaticae* 91(1):123–144, 2009, [doi:10.3233/FI-2009-0036](https://doi.org/10.3233/FI-2009-0036) (Theorems 1–4: explicit strongly universal machines in $(15, 2)$, $(9, 3)$, $(6, 4)$, and $(5, 5)$ with $O(t^6)$ simulation time).
- D. Woods and T. Neary, "The complexity of small universal Turing machines: a survey", *Theoretical Computer Science* 410(4–5):443–450, 2009, [doi:10.1016/j.tcs.2008.09.051](https://doi.org/10.1016/j.tcs.2008.09.051) (Section 2 and Table 1: smallest strongly universal Turing machine curve).
