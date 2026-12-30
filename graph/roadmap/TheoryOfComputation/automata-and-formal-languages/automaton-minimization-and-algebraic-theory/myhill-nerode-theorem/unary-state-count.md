# Minimum state count for a unary language

Let $S$ be a set of nonnegative integers. A positive integer $d$ is a **period from** a
nonnegative integer $i$ if, for every integer $n\ge i$,

$$
n\in S \quad\Longleftrightarrow\quad n+d\in S.
$$

Suppose such a period exists. Let $b$ be the least threshold $i$ admitting any period, and
let $p$ be the least period from $b$.

Over the one-letter alphabet $\{a\}$, the smallest complete deterministic finite automaton
accepting exactly the language $\{a^n : n\in S\}$ has $b+p$ states. Here $a^0$ is the empty word.

## Sources

- M. Chrobak, *Finite automata and unary languages*, Theoretical Computer Science 47 (1986),
  149–158.
