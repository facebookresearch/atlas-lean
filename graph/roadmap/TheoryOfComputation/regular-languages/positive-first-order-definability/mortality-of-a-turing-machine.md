# Mortality of a deterministic Turing machine

Let $M$ have a finite tape alphabet $\Gamma$, a finite state set $Q$ and a partial deterministic transition table. For a state $q$ and scanned symbol $a$, there is at most one transition $(q,a,q',b,d)$: it writes $b$, changes to $q'$ and moves the head in direction $d$, left or right. If there is no applicable transition, the machine halts. A finite configuration specifies the tape contents, the head position and the state; no initial or final state is designated.

The machine is *mortal* if there is a single $n\in\mathbb N$ such that from every finite configuration it halts after at most $n$ transitions.

## Depends on

None.

## Proof depends on

None.

## Sources

- Denis Kuperberg, [*Positive First-order Logic on Words and Graphs*](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §6.2, p. 7:24.
