# Counter machines with terminal states

A *counter machine* $M$ is given by

- a finite set $Q$ of states, an initial state $q_{\mathsf{ini}} \in Q$ and a set $H \subseteq Q$ of terminal states;
- a finite set $C = \{c_0, \dots, c_{N-1}\}$ of counters, where $N > 1$;
- for each state $q \in Q - H$, a finite nonempty set $I_q \subseteq \mathit{Op}_C \times Q$ of instructions.

Each operation in $\mathit{Op}_C$ has one of the forms $c_i^{++}$ (increment counter $c_i$ by one), $c_i^{--}$ (decrement counter $c_i$ by one) and $c_i^{??}$ (test whether counter $c_i$ is empty), for some $i < N$. A state may have several instructions. The page assumes that a terminal state has no instructions: $I_q = \varnothing$ for $q \in H$.

A *configuration* of $M$ is a pair $\langle q, \vec c\,\rangle$ of a state $q \in Q$ and an $N$-tuple $\vec c = \langle c_0, \dots, c_{N-1}\rangle$ of natural numbers, the current contents of the counters. As in the source, $c_i$ denotes both the $i$-th counter and its content.

## Remarks

The source's claims beyond the statement above. The source gives each state $q \in Q - H$ a finite nonempty set $I_q \subseteq \mathit{Op}_C \times Q$ of instructions and defines no instructions for the terminal states (p. 465); the page adds that $I_q$ is empty for $q \in H$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 4, pp. 465–466, the definitions of a counter machine, which the source also calls a Minsky machine after M. Minsky, *Finite and Infinite Machines*, Prentice-Hall, 1967 (its reference [27]), and of its configurations.
