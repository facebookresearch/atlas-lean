# Valid accepting computations of a Turing machine

Let $M$ be a deterministic Turing machine with one tape and one read-write head.
It never writes a blank, accepts by halting and can halt only after an odd number
of moves, at least three. Let $S$ be its state set, $s_0$ its initial state and
$F \subseteq S$ its accepting states. The tape alphabet $T$ includes the blank,
is disjoint from $S$ and contains the input alphabet $A$ as a proper subset.

Use a tape infinite in both directions. Write $b$ for the blank, which is
not an input letter. In a reachable configuration with nonempty support,
let $w$ be the inscription from the first nonblank cell through the last,
in left-to-right order. Use the following convention for placing the state
$s\in S$ in the configuration word:

- On the support, write $u s v$ where $w=uv$ and $v$ starts at the scanned cell.
- On the blank immediately to the left of the support, write $s b w$.
- On the blank immediately to its right, write $w s$.
- On an entirely blank tape, write $s$ alone.

Use no other padding. Take a separator $\# \notin T \cup S$.

The language $\mathrm{VALC}(M)$ consists of the words

$$
\# w_1 \# w_2 \# \cdots \# w_{2n} \#
$$

where $n \ge 2$ is an integer, each $w_i$ encodes a configuration, $w_1=s_0 x$
for some input $x \in A^*$ (possibly empty), $w_{2n}$ encodes a configuration
in a state in $F$ with no defined next move, and for
$1 \le i < 2n$ the configuration encoded by $w_{i+1}$ follows from that encoded
by $w_i$ in one move of $M$.

## Depends on

- [Cell view of a two-way tape](../../../turing-machines/single-tape/equivalent-tape-representations/to-tape-2.md)
- [Cells of an input tape](../../../turing-machines/single-tape/equivalent-tape-representations/nth-to-tape-mk.md)
- [Halting on an input](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
- [One step of a single-tape Turing machine](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md)

## Proof depends on

None.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, p. 97, machine assumptions, state placement and definition of $\mathrm{VALC}(M)$ before Example 9. The boundary notation above makes the scanned blank explicit on the left and implicit on the right.
