# Untimed output language of a delay-block automaton

The untimed output language $U(A)$ of an automaton with delay blocks $A$ over an alphabet $\Sigma$ consists of the finite words obtained by erasing the timestamps of its timed output words. Thus $\sigma_1\cdots\sigma_n\in U(A)$ exactly when there are timestamps $s_1\le\cdots\le s_n$ in $\mathbb N$ such that $(\sigma_1,s_1)\cdots(\sigma_n,s_n)\in L(A)$. Erasure keeps the order of **output**, not the order of transitions. It takes the empty timed word to the empty word.

## Example

In Example 2 of the source, each trip around a cycle schedules $a,b,c$ in that order with delays $0,1,2$. There are no ticks, and the start is the only accepting location. After $n$ trips all the $a$'s appear at time $0$, all the $b$'s at time $1$, and all the $c$'s at time $2$. The untimed language is $\{a^n b^n c^n:n\ge 0\}$.

## Depends on

- [Timed output language of a delay-block automaton](timed-output-language.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §2, “Discrete Timed words” and “Output languages of ADBs”; §1, Example 2 and Figure 2.
