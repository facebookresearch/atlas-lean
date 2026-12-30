# Distributed automata whose graph emptiness agrees with their path emptiness

Let $\mathcal A=(Q,q_0,(\delta_a)_{a\in\Sigma},F)$ be a [distributed automaton](distributed-automata.md) over $1$-relational graphs. Let $\mathcal A'$ have the states $Q\cup\{\bot\}$ with $\bot\notin Q$, the initial state $q_0$, the accepting states $F$, and the local transition functions

$$
\delta'_a(q,S)=\begin{cases}\delta_a(q,S)&\text{if }q\in Q,\ S\subseteq Q\text{ and }|S|\le1,\\ \bot&\text{otherwise.}\end{cases}
$$

Then:

1. $\mathcal A'$ and $\mathcal A$ accept the same $\Sigma$-labeled directed paths;
2. $\mathcal A'$ accepts some pointed graph if and only if $\mathcal A$ accepts some directed path.

## Depends on

- [Distributed automata](distributed-automata.md)

## Expansion

Compare the automaton with the monovisioned automata of the cited lemmas, whose proof first passes to trees. The proof here follows incoming edges backwards from the distinguished node.

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; in the numbering of arXiv:1705.02609v2, Lemmas 6 and 7, Section 5 (not read; unverified), for the idea of a rejecting state that is entered when two different states are seen.
- Both assertions are derived here.
