# Nondeterministic two-counter machines and recurring computations

A nondeterministic two-counter machine has two counters over $\mathbb{N}$ and finitely many numbered instructions; a computation is recurring if it returns to the first instruction infinitely often.

**Definition.** A *nondeterministic two-counter machine* $M$ consists of two counters $C$ and $D$, which hold natural numbers, and a sequence of $n$ instructions, numbered $1, \dots, n$. Each instruction is of one of two sorts:

- a *nonjump instruction* increments or decrements one of the two counters and names two instructions; after executing it, $M$ proceeds nondeterministically to one of these two instructions;
- a *jump instruction* names one of the two counters and two instructions, and passes control to the first of them if that counter is zero and to the second otherwise; it changes neither counter.

A *configuration* of $M$ is a triple $(i, c, d)$ with $1 \le i \le n$ and $c, d \in \mathbb{N}$, giving the value of the location counter and the values of $C$ and $D$. The configurations that may follow $(i, c, d)$ are those that executing instruction $i$ produces: if instruction $i$ is a nonjump instruction naming instructions $j$ and $k$, they are $(j, c', d')$ and $(k, c', d')$, where $(c', d')$ is obtained from $(c, d)$ by the increment or decrement, provided $c', d' \ge 0$ (so a decrement of a counter holding $0$ is followed by no configuration); if it is a jump instruction, it is the single configuration $(i', c, d)$, where $i'$ is the instruction the zero test selects. A *computation* of $M$ is an infinite sequence of configurations that starts with the initial configuration $(1, 0, 0)$ and in which each configuration may follow the one before it. A computation is *recurring* if the location counter has the value $1$ in infinitely many of its configurations (Section 5.1 of the source).

The source describes the instructions in words and says that the relation between consecutive configurations "is defined in the obvious way"; this page reads a jump instruction as a zero test with two targets that changes neither counter.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Alur and D. L. Dill, "A theory of timed automata", *Theoretical Computer Science* 126(2):183–235, 1994, doi:[10.1016/0304-3975(94)90010-8](https://doi.org/10.1016/0304-3975(94)90010-8): Section 5.1, pp. 210–211 (nondeterministic 2-counter machines, configurations, computations and recurring computations).
