# Valid accepting computations of a Turing machine

Let $M$ be a deterministic Turing machine with one tape and one read-write head.
It never writes a blank, accepts by halting and can halt only after an odd number
of moves, at least three. Let $S$ be its state set, $s_0$ its initial state and
$F \subseteq S$ its accepting states. The tape alphabet $T$ includes the blank,
is disjoint from $S$ and contains the input alphabet $A$ as a proper subset.

Write a configuration as $u s v$ with $u,v \in T^*$ and $s \in S$. The word $uv$
records the tape inscription on its support, with the state inserted just before
the scanned symbol. A state at the right end marks the blank immediately after
the inscription. Take a separator $\# \notin T \cup S$.

The language $\mathrm{VALC}(M)$ consists of the words

$$
\# w_1 \# w_2 \# \cdots \# w_{2n} \#
$$

where $n \ge 2$ is an integer, each $w_i$ encodes a configuration, $w_1=s_0 x$
for some input $x \in A^*$ (possibly empty), $w_{2n} \in T^* F T^*$, and for
$1 \le i < 2n$ the configuration encoded by $w_{i+1}$ follows from that encoded
by $w_i$ in one move of $M$.

## Depends on

- [Halting on an input](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
- [One step of a single-tape Turing machine](../../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md)

## Proof depends on

None.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, p. 97, conventions and definition of $\mathrm{VALC}(M)$ before Example 9.
